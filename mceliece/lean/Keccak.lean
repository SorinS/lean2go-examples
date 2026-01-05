/-
  Keccak-f[1600] permutation - the core of SHA-3 and SHAKE256.
  Pure Lean implementation for lean2go testing.
-/

-- Keccak state: 5x5 array of 64-bit lanes (1600 bits total)
structure KeccakState where
  lanes : Array UInt64  -- 25 lanes (5x5)
deriving Repr

namespace KeccakState

def empty : KeccakState :=
  { lanes := Array.mk (List.replicate 25 0) }

def get (s : KeccakState) (x y : Nat) : UInt64 :=
  s.lanes[x + 5 * y]!

def set (s : KeccakState) (x y : Nat) (v : UInt64) : KeccakState :=
  { lanes := s.lanes.set! (x + 5 * y) v }

end KeccakState

namespace Keccak

-- Rotation offsets for rho step
def rotationOffsets : Array (Array Nat) := #[
  #[0, 36, 3, 41, 18],
  #[1, 44, 10, 45, 2],
  #[62, 6, 43, 15, 61],
  #[28, 55, 25, 21, 56],
  #[27, 20, 39, 8, 14]
]

-- Round constants for iota step (24 rounds)
def roundConstants : Array UInt64 := #[
  0x0000000000000001, 0x0000000000008082, 0x800000000000808a, 0x8000000080008000,
  0x000000000000808b, 0x0000000080000001, 0x8000000080008081, 0x8000000000008009,
  0x000000000000008a, 0x0000000000000088, 0x0000000080008009, 0x000000008000000a,
  0x000000008000808b, 0x800000000000008b, 0x8000000000008089, 0x8000000000008003,
  0x8000000000008002, 0x8000000000000080, 0x000000000000800a, 0x800000008000000a,
  0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008
]

-- Rotate left for UInt64
def rotl64 (x : UInt64) (n : Nat) : UInt64 :=
  let n := n % 64
  (x <<< n.toUInt64) ||| (x >>> (64 - n).toUInt64)

-- θ (theta) step: column parity mixing
def theta (s : KeccakState) : KeccakState := Id.run do
  -- Compute column parities
  let mut c : Array UInt64 := Array.mk (List.replicate 5 0)
  for x in [0:5] do
    c := c.set! x (s.get x 0 ^^^ s.get x 1 ^^^ s.get x 2 ^^^ s.get x 3 ^^^ s.get x 4)

  -- Compute d values and XOR into state
  let mut result := s
  for x in [0:5] do
    let d := c[(x + 4) % 5]! ^^^ rotl64 c[(x + 1) % 5]! 1
    for y in [0:5] do
      result := result.set x y (result.get x y ^^^ d)
  result

-- ρ (rho) step: bit rotation
def rho (s : KeccakState) : KeccakState := Id.run do
  let mut result := s
  for x in [0:5] do
    for y in [0:5] do
      let offset := rotationOffsets[x]![y]!
      result := result.set x y (rotl64 (result.get x y) offset)
  result

-- π (pi) step: lane permutation
def pi (s : KeccakState) : KeccakState := Id.run do
  let mut result := KeccakState.empty
  for x in [0:5] do
    for y in [0:5] do
      result := result.set y ((2 * x + 3 * y) % 5) (s.get x y)
  result

-- χ (chi) step: nonlinear mixing
def chi (s : KeccakState) : KeccakState := Id.run do
  let mut result := KeccakState.empty
  for y in [0:5] do
    for x in [0:5] do
      let v := s.get x y ^^^ ((~~~ s.get ((x + 1) % 5) y) &&& s.get ((x + 2) % 5) y)
      result := result.set x y v
  result

-- ι (iota) step: add round constant
def iota (s : KeccakState) (round : Nat) : KeccakState :=
  s.set 0 0 (s.get 0 0 ^^^ roundConstants[round]!)

-- One round of Keccak-f
def round (s : KeccakState) (r : Nat) : KeccakState :=
  iota (chi (pi (rho (theta s)))) r

-- Full Keccak-f[1600] permutation (24 rounds)
def keccakF (s : KeccakState) : KeccakState := Id.run do
  let mut state := s
  for r in [0:24] do
    state := round state r
  state

end Keccak
