# Bison: all the pure decision rules. Check the running entry separately
# with `bend main.bend --verdict`. Neither check calls the model.
import ./LAWS.bend as Laws
import ./kernel_proof.bend as Kernel
import ./session_proof.bend as Session
import ./wire_proof.bend as Wire
import ./json_proof.bend as Json
import ./prompt_proof.bend as Prompt
import ./protocol_proof.bend as Protocol
import ./pproof_softmax.bend as Shares
import ./backend_proof.bend as Transport
import ./images_proof.bend as Images
