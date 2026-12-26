import Base

# Logits as probabilities in whole millionths: six places. The native
# pproof_softmax_laws cover row isolation, shape, bits and indexing.
# F32 operations are opaque; the laws make no claim of numerical accuracy.

def top(xs: List<&2, F32>, +most: F32) -> F32:
  match xs:
    case Nil{}:
      most
    case x <> rest:
      top(rest, F32.max(x, most))

def weigh(xs: List<&2, F32>, +most: F32) -> List<&2, F32>:
  match xs:
    case Nil{}:
      Nil{}
    case x <> rest:
      F32.exp((x - most : F32)) <> weigh(rest, most)

def sum(xs: List<&2, F32>, acc: F32) -> F32:
  match xs:
    case Nil{}:
      acc
    case x <> rest:
      sum(rest, (acc + x : F32))

def parts(xs: List<&2, F32>, +all: F32) -> List<&2, Nat>:
  match xs:
    case Nil{}:
      Nil{}
    case x <> rest:
      F32.to_nat((x / all * 1000000.0 + 0.5 : F32)) <> parts(rest, all)

# MLX gives the bits of its numbers.
def number(x: U32) -> F32:
  match x:
    case U32{bits}:
      F32{bits}

def numbers(xs: List<&2, U32>) -> List<&2, F32>:
  match xs:
    case Nil{}:
      Nil{}
    case x <> rest:
      number(x) <> numbers(rest)

def of_logits(+logits: List<&2, F32>) -> List<&2, Nat>:
  +weights = weigh(logits, top(logits, F32.neg(1000000.0)))
  parts(weights, sum(weights, 0.0))

def shares(rows: List<&2, List<&2, U32>>) -> List<&2, List<&2, Nat>>:
  match rows:
    case Nil{}:
      Nil{}
    case row <> rest:
      of_logits(numbers(row)) <> shares(rest)
