/-
  SHAKE256-DRBG - Deterministic Random Bit Generator based on SHAKE256.
  Pure Lean implementation.

  This implements a simple but cryptographically sound DRBG using SHAKE256
  as the underlying primitive. Since SHAKE256 is already an XOF (Extendable
  Output Function), it naturally supports arbitrary-length output generation.

  Design:
  - State: Keccak sponge state after absorbing seed
  - Generate: Squeeze bytes from the sponge, applying keccakF as needed
  - Reseed: Mix new entropy by absorbing it into current state
-/

import Shake256

namespace Drbg

-- DRBG state wraps the Keccak state
structure State where
  keccakState : KeccakState
  -- Track position within current rate block for efficient squeezing
  position : Nat
  -- Reseed counter for security
  reseedCounter : Nat
deriving Repr

-- Initialize DRBG with a seed
def init (seed : Array UInt8) : State :=
  let state := Shake256.absorb seed
  { keccakState := state, position := 0, reseedCounter := 1 }

-- Initialize with seed and personalization string
def initWithPersonalization (seed : Array UInt8) (personalization : Array UInt8) : State :=
  let combined := seed ++ personalization
  init combined

-- Generate random bytes, returning updated state and output
def generate (s : State) (numBytes : Nat) : State × Array UInt8 := Id.run do
  dbg_trace s!"DEBUG: Drbg.generate starting, numBytes={numBytes}"
  let mut state := s.keccakState
  let mut pos := s.position
  let mut result : Array UInt8 := #[]
  let mut loopCount : Nat := 0

  dbg_trace s!"DEBUG: Drbg.generate entering loop, pos={pos}, rate={Shake256.rate}"
  while result.size < numBytes do
    loopCount := loopCount + 1
    dbg_trace s!"DEBUG: loop {loopCount}, result.size={result.size}, pos={pos}"

    -- If we've used all bytes at current position, permute
    if pos >= Shake256.rate then
      dbg_trace "DEBUG: calling keccakF..."
      state := Keccak.keccakF state
      dbg_trace "DEBUG: keccakF done"
      pos := 0

    -- Extract bytes from current position
    let available := min (Shake256.rate - pos) (numBytes - result.size)
    dbg_trace s!"DEBUG: available={available}"
    let bytes := Shake256.lanesToBytes state.lanes Shake256.rate
    dbg_trace s!"DEBUG: lanesToBytes done, bytes.size={bytes.size}"
    for i in [pos : pos + available] do
      if i < bytes.size then
        result := result.push bytes[i]!
    dbg_trace s!"DEBUG: after push, result.size={result.size}"
    pos := pos + available

  dbg_trace s!"DEBUG: Drbg.generate done, loopCount={loopCount}"
  ({ keccakState := state, position := pos, reseedCounter := s.reseedCounter }, result)

-- Generate a single random byte
def generateByte (s : State) : State × UInt8 :=
  let (s', bytes) := generate s 1
  (s', bytes[0]!)

-- Generate random UInt32
def generateUInt32 (s : State) : State × UInt32 := Id.run do
  let (s', bytes) := generate s 4
  let mut val : UInt32 := 0
  for i in [0:4] do
    val := val ||| (bytes[i]!.toUInt32 <<< (8 * i).toUInt32)
  (s', val)

-- Generate random UInt64
def generateUInt64 (s : State) : State × UInt64 := Id.run do
  let (s', bytes) := generate s 8
  let mut val : UInt64 := 0
  for i in [0:8] do
    val := val ||| (bytes[i]!.toUInt64 <<< (8 * i).toUInt64)
  (s', val)

-- Generate random number in range [0, bound)
def generateBounded (s : State) (bound : Nat) : State × Nat := Id.run do
  if bound == 0 then
    return (s, 0)

  -- Determine how many bytes we need
  let bytesNeeded := (Nat.log2 bound) / 8 + 1
  let maxVal := 2 ^ (bytesNeeded * 8)

  -- Rejection sampling to avoid bias
  let mut state := s
  let mut result : Nat := 0
  let mut found := false

  -- Try up to 256 times (should almost never need more than a few)
  for _ in [0:256] do
    if !found then
      let (s', bytes) := generate state bytesNeeded
      state := s'
      result := 0
      for i in [0:bytesNeeded] do
        result := result + (bytes[i]!.toNat <<< (8 * i))
      -- Accept if value is in valid range to avoid modulo bias
      if result < (maxVal / bound) * bound then
        result := result % bound
        found := true

  (state, result)

-- Reseed the DRBG with additional entropy
def reseed (s : State) (additionalEntropy : Array UInt8) : State :=
  -- Mix current state with new entropy by absorbing
  let currentBytes := Shake256.lanesToBytes s.keccakState.lanes Shake256.rate
  let combined := currentBytes ++ additionalEntropy
  let newState := Shake256.absorb combined
  { keccakState := newState, position := 0, reseedCounter := s.reseedCounter + 1 }

-- Fill an array with random bytes
def fillArray (s : State) (size : Nat) : State × Array UInt8 :=
  generate s size

-- Generate random permutation (Fisher-Yates shuffle)
def shuffle {α : Type} [Inhabited α] (s : State) (arr : Array α) : State × Array α := Id.run do
  let n := arr.size
  if n <= 1 then
    return (s, arr)

  let mut state := s
  let mut result := arr

  for i in [0 : n - 1] do
    let remaining := n - i
    let (s', j) := generateBounded state remaining
    state := s'
    let swapIdx := i + j
    -- Swap elements at i and swapIdx
    let tmp := result[i]!
    result := result.set! i result[swapIdx]!
    result := result.set! swapIdx tmp

  (state, result)

end Drbg
