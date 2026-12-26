// macOS process supervisor only. No HTTP, CLI parsing, model or protocol.
// The caller's arguments go to Bend. No worker listens on a named endpoint.
#include <array>
#include <cerrno>
#include <cstdio>
#include <cstdlib>
#include <filesystem>
#include <span>
#include <system_error>

#include <crt_externs.h>
#include <fcntl.h>
#include <mach-o/dyld.h>
#include <signal.h>
#include <spawn.h>
#include <sys/event.h>
#include <sys/socket.h>
#include <sys/wait.h>
#include <unistd.h>

namespace {
void check(int error) {
    if (error)
        throw std::system_error(error, std::generic_category());
}

std::filesystem::path home() {
    uint32_t size = 0;
    _NSGetExecutablePath(nullptr, &size);
    std::string path(size, '\0');
    if (_NSGetExecutablePath(path.data(), &size))
        throw std::runtime_error("cannot locate bison");
    return std::filesystem::canonical(path.c_str()).parent_path();
}

struct Supervisor {
    std::array<pid_t, 3> children{};
    int events;
    int life[2];
    std::filesystem::path dir = home();

    Supervisor() {
        // Leave 0..2 occupied before allocating the pipe and the socketpairs.
        for (int fd = 0; fd < 3; ++fd)
            if (fcntl(fd, F_GETFD) < 0 && open("/dev/null", O_RDWR) < 0)
                check(errno);
        if (pipe(life))
            check(errno);
        events = kqueue();
        if (events < 0 || signal(SIGCHLD, SIG_DFL) == SIG_ERR)
            check(errno);
        sigset_t stops;
        sigemptyset(&stops);
        for (int sig : {SIGINT, SIGTERM, SIGHUP}) {
            struct kevent stop;
            EV_SET(&stop, sig, EVFILT_SIGNAL, EV_ADD, 0, 0, nullptr);
            if (kevent(events, &stop, 1, nullptr, 0, nullptr) < 0)
                check(errno);
            sigaddset(&stops, sig);
            if (signal(sig, SIG_DFL) == SIG_ERR)
                check(errno);
        }
        if (sigprocmask(SIG_BLOCK, &stops, nullptr))
            check(errno);
    }

    void start(pid_t &pid, const char *name, std::span<const int> streams, char **args = nullptr) {
        auto binary = (dir / name).string();
        char *worker[] = {binary.data(), nullptr};
        posix_spawnattr_t attr;
        posix_spawn_file_actions_t actions;
        check(posix_spawnattr_init(&attr));
        sigset_t empty;
        sigemptyset(&empty);
        check(posix_spawnattr_setsigmask(&attr, &empty));
        check(posix_spawnattr_setflags(&attr, POSIX_SPAWN_CLOEXEC_DEFAULT | POSIX_SPAWN_SETSIGMASK));
        check(posix_spawn_file_actions_init(&actions));
        check(posix_spawn_file_actions_adddup2(&actions, life[0], STDIN_FILENO));
        check(posix_spawn_file_actions_addinherit_np(&actions, STDOUT_FILENO));
        check(posix_spawn_file_actions_addinherit_np(&actions, STDERR_FILENO));
        // Sources are in increasing order above 4; no dup overwrites a later source.
        int dest = 3;
        for (int fd : streams)
            check(posix_spawn_file_actions_adddup2(&actions, fd, dest++));
        pid_t child;
        int error = posix_spawn(&child, binary.c_str(), &actions, &attr, args ? args : worker, *_NSGetEnviron());
        posix_spawn_file_actions_destroy(&actions);
        posix_spawnattr_destroy(&attr);
        check(error);
        pid = child;
    }

    int run(char **args) {
        std::array<int, 5> bend, workers;
        for (size_t i = 0; i < bend.size(); ++i) {
            int ends[2];
            if (socketpair(AF_UNIX, SOCK_STREAM, 0, ends))
                check(errno);
            bend[i] = ends[0];
            workers[i] = ends[1];
        }
        start(children[1], "bison-words", std::span(workers).first(4));
        start(children[2], "bison-muscle", std::span(workers).last(1));
        start(children[0], "bison-bend", bend, args);
        for (int fd : bend)
            close(fd);
        for (int fd : workers)
            close(fd);
        close(life[0]);
        // Only this supervisor holds life[1]. All three monitor its EOF
        // independently, including when SIGKILL prevents cleanup below.
        // Watch process exits directly. SIGCHLD's default disposition can
        // leave sigwait asleep even when there are waitable children.
        for (pid_t pid : children) {
            struct kevent exit;
            EV_SET(&exit, pid, EVFILT_PROC, EV_ADD | EV_ONESHOT, NOTE_EXIT, 0, nullptr);
            if (kevent(events, &exit, 1, nullptr, 0, nullptr) < 0 && errno != ESRCH)
                check(errno);
        }
        // Also collect an early startup failure that preceded registration.
        int status;
        pid_t ended = waitpid(-1, &status, WNOHANG);
        if (ended == 0) {
            struct kevent event;
            while (kevent(events, nullptr, 0, &event, 1, nullptr) < 0)
                if (errno != EINTR)
                    check(errno);
            if (event.filter == EVFILT_SIGNAL)
                return 128 + int(event.ident);
            do {
                ended = waitpid(pid_t(event.ident), &status, 0);
            } while (ended < 0 && errno == EINTR);
        }
        if (ended < 0)
            check(errno);
        bool server = ended == children[0];
        for (auto &pid : children)
            if (pid == ended)
                pid = 0;
        if (!server)
            std::fprintf(stderr, "bison: worker stopped\n");
        return server && WIFEXITED(status) ? WEXITSTATUS(status) : 1;
    }

    ~Supervisor() {
        // Only unreaped direct children: never signal a recycled PID. Kill
        // even a stopped worker, including after a partial launch.
        for (auto pid : children)
            if (pid > 0 && kill(pid, SIGKILL) && errno != ESRCH)
                std::perror("bison: kill");
        for (auto pid : children)
            if (pid > 0)
                while (waitpid(pid, nullptr, 0) < 0 && errno == EINTR) {}
    }
};
} // namespace

int main(int, char **argv) {
    try {
        return Supervisor{}.run(argv);
    } catch (const std::exception &error) {
        std::fprintf(stderr, "bison: launch: %s\n", error.what());
        return 1;
    }
}
