/-
  SHAKE256 - Extendable Output Function (XOF) based on Keccak.
  Pure Lean implementation.

  SHAKE256 parameters:
  - Capacity: 512 bits (64 bytes)
  - Rate: 1088 bits (136 bytes)
  - Suffix: 0x1F (SHAKE domain separator)
-/

import Keccak

namespace Shake256

-- SHAKE256 rate in bytes (1600 - 512) / 8 = 136
def rate : Nat := 136

-- Convert bytes to state lanes (little-endian)
def bytesToLanes (bytes : Array UInt8) : Array UInt64 := Id.run do
  let mut lanes : Array UInt64 := Array.mk (List.replicate 25 0)
  let numBytes := min bytes.size (rate)
  for i in [0:numBytes] do
    let laneIdx := i / 8
    let byteIdx := i % 8
    let byteVal := bytes[i]!.toUInt64
    lanes := lanes.set! laneIdx (lanes[laneIdx]! ||| (byteVal <<< (8 * byteIdx).toUInt64))
  lanes

-- Convert state lanes to bytes (little-endian)
def lanesToBytes (lanes : Array UInt64) (numBytes : Nat) : Array UInt8 := Id.run do
  let mut result : Array UInt8 := #[]
  for i in [0:numBytes] do
    let laneIdx := i / 8
    let byteIdx := i % 8
    if laneIdx < lanes.size then
      let byte := ((lanes[laneIdx]! >>> (8 * byteIdx).toUInt64) &&& 0xff).toUInt8
      result := result.push byte
    else
      result := result.push 0
  result

-- XOR bytes into state
def xorBytesIntoState (s : KeccakState) (bytes : Array UInt8) : KeccakState := Id.run do
  let lanes := bytesToLanes bytes
  let mut result := s
  for i in [0:25] do
    let x := i % 5
    let y := i / 5
    result := result.set x y (result.get x y ^^^ lanes[i]!)
  result

-- Pad the message with SHAKE256 padding
-- SHAKE uses 0x1F as domain separator, then pad10*1
def padMessage (msg : Array UInt8) : Array (Array UInt8) := Id.run do
  let mut blocks : Array (Array UInt8) := #[]
  let mut remaining := msg

  -- Process full blocks
  while remaining.size >= rate do
    let block := remaining.extract 0 rate
    blocks := blocks.push block
    remaining := remaining.extract rate remaining.size

  -- Create final padded block
  let mut lastBlock : Array UInt8 := remaining
  -- Add SHAKE256 domain separator (0x1F)
  lastBlock := lastBlock.push 0x1F
  -- Pad with zeros
  while lastBlock.size < rate - 1 do
    lastBlock := lastBlock.push 0x00
  -- Add final bit (0x80)
  if lastBlock.size < rate then
    lastBlock := lastBlock.push 0x80
  else
    -- Need to set the high bit of the last byte
    let lastIdx := lastBlock.size - 1
    lastBlock := lastBlock.set! lastIdx (lastBlock[lastIdx]! ||| 0x80)

  blocks := blocks.push lastBlock
  blocks

-- Absorb phase: process all input blocks
def absorb (msg : Array UInt8) : KeccakState := Id.run do
  let blocks := padMessage msg
  let mut state := KeccakState.empty
  for block in blocks do
    state := xorBytesIntoState state block
    state := Keccak.keccakF state
  state

-- Squeeze phase: extract output bytes
def squeeze (state : KeccakState) (outputLen : Nat) : Array UInt8 := Id.run do
  let mut result : Array UInt8 := #[]
  let mut s := state

  while result.size < outputLen do
    let needed := min rate (outputLen - result.size)
    let bytes := lanesToBytes s.lanes needed
    result := result ++ bytes
    if result.size < outputLen then
      s := Keccak.keccakF s

  result.extract 0 outputLen

-- Main SHAKE256 function
def shake256 (input : Array UInt8) (outputLen : Nat) : Array UInt8 :=
  let state := absorb input
  squeeze state outputLen

-- Convenience function for fixed 32-byte (256-bit) output
def hash256 (input : Array UInt8) : Array UInt8 :=
  shake256 input 32

end Shake256
