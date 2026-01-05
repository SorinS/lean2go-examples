/-
  SHAKE256 and DRBG Demo - Test the pure Lean implementation.
-/

import Shake256
import Drbg

-- Convert bytes to hex string
def bytesToHex (bytes : Array UInt8) : String := Id.run do
  let hexDigit (n : Nat) : Char :=
    if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)
  let mut result : List Char := []
  for b in bytes do
    let n := b.toNat
    result := result ++ [hexDigit (n / 16), hexDigit (n % 16)]
  String.mk result

-- Convert string to bytes
def stringToBytes (s : String) : Array UInt8 :=
  s.toList.toArray.map (fun c => c.toNat.toUInt8)

-- Convert hex string to bytes
def hexToBytes (hex : String) : Array UInt8 := Id.run do
  let hexVal (c : Char) : Nat :=
    if c >= '0' && c <= '9' then c.toNat - 48
    else if c >= 'a' && c <= 'f' then c.toNat - 87
    else if c >= 'A' && c <= 'F' then c.toNat - 55
    else 0
  let chars := hex.toList.toArray
  let mut result : Array UInt8 := #[]
  let mut i := 0
  while i + 1 < chars.size do
    let hi := hexVal chars[i]!
    let lo := hexVal chars[i + 1]!
    result := result.push ((hi * 16 + lo).toUInt8)
    i := i + 2
  result

def main : IO Unit := do
  IO.println "=== SHAKE256 Demo ==="
  IO.println ""

  -- Test 1: Empty input
  IO.println "Test 1: Empty input (32 bytes output)"
  let empty : Array UInt8 := #[]
  let hash1 := Shake256.shake256 empty 32
  IO.println s!"  Input: (empty)"
  IO.println s!"  Output: {bytesToHex hash1}"
  -- Expected: 46b9dd2b0ba88d13233b3feb743eeb243fcd52ea62b81b82b50c27646ed5762f
  IO.println s!"  Expected: 46b9dd2b0ba88d13233b3feb743eeb243fcd52ea62b81b82b50c27646ed5762f"
  IO.println ""

  -- Test 2: Short message "abc"
  IO.println "Test 2: Input \"abc\" (32 bytes output)"
  let abc := stringToBytes "abc"
  let hash2 := Shake256.shake256 abc 32
  IO.println s!"  Input: abc"
  IO.println s!"  Output: {bytesToHex hash2}"
  -- Expected: 483366601360a8771c6863080cc4114d8db44530f8f1e1ee4f94ea37e78b5739
  IO.println s!"  Expected: 483366601360a8771c6863080cc4114d8db44530f8f1e1ee4f94ea37e78b5739"
  IO.println ""

  -- Test 3: Longer output (64 bytes)
  IO.println "Test 3: Input \"abc\" (64 bytes output)"
  let hash3 := Shake256.shake256 abc 64
  IO.println s!"  Output: {bytesToHex hash3}"
  IO.println ""

  -- Test 4: Longer message
  IO.println "Test 4: Input \"The quick brown fox jumps over the lazy dog\""
  let msg := stringToBytes "The quick brown fox jumps over the lazy dog"
  let hash4 := Shake256.shake256 msg 32
  IO.println s!"  Output: {bytesToHex hash4}"
  IO.println ""

  -- Test 5: XOF property - same prefix for different output lengths
  IO.println "Test 5: XOF property - extending output"
  let hash5_16 := Shake256.shake256 abc 16
  let hash5_32 := Shake256.shake256 abc 32
  IO.println s!"  16 bytes: {bytesToHex hash5_16}"
  IO.println s!"  32 bytes: {bytesToHex hash5_32}"
  let prefix_matches := hash5_32.extract 0 16 == hash5_16
  IO.println s!"  Prefix matches: {prefix_matches}"
  IO.println ""

  IO.println "=== SHAKE256 Demo Complete ==="
  IO.println ""

  -- ============================================
  -- DRBG Tests
  -- ============================================
  IO.println "=== DRBG Demo ==="
  IO.println ""

  -- Test 1: Basic DRBG initialization and generation
  IO.println "Test 1: DRBG basic generation"
  let seed := stringToBytes "test seed for DRBG"
  let drbg := Drbg.init seed
  let (drbg2, bytes1) := Drbg.generate drbg 32
  IO.println s!"  Seed: test seed for DRBG"
  IO.println s!"  First 32 bytes: {bytesToHex bytes1}"

  -- Generate more bytes
  let (_, bytes2) := Drbg.generate drbg2 32
  IO.println s!"  Next 32 bytes:  {bytesToHex bytes2}"
  IO.println ""

  -- Test 2: Determinism - same seed produces same output
  IO.println "Test 2: Determinism check"
  let drbg_a := Drbg.init seed
  let drbg_b := Drbg.init seed
  let (_, out_a) := Drbg.generate drbg_a 16
  let (_, out_b) := Drbg.generate drbg_b 16
  IO.println s!"  DRBG A output: {bytesToHex out_a}"
  IO.println s!"  DRBG B output: {bytesToHex out_b}"
  IO.println s!"  Outputs match: {out_a == out_b}"
  IO.println ""

  -- Test 3: Different seeds produce different output
  IO.println "Test 3: Different seeds"
  let seed1 := stringToBytes "seed one"
  let seed2 := stringToBytes "seed two"
  let (_, out1) := Drbg.generate (Drbg.init seed1) 16
  let (_, out2) := Drbg.generate (Drbg.init seed2) 16
  IO.println s!"  Seed 'seed one': {bytesToHex out1}"
  IO.println s!"  Seed 'seed two': {bytesToHex out2}"
  IO.println s!"  Outputs differ: {out1 != out2}"
  IO.println ""

  -- Test 4: Generate UInt32 values
  IO.println "Test 4: Generate UInt32 values"
  let drbg4 := Drbg.init (stringToBytes "uint32 test")
  let (drbg4', val1) := Drbg.generateUInt32 drbg4
  let (drbg4'', val2) := Drbg.generateUInt32 drbg4'
  let (_, val3) := Drbg.generateUInt32 drbg4''
  IO.println s!"  Value 1: {val1}"
  IO.println s!"  Value 2: {val2}"
  IO.println s!"  Value 3: {val3}"
  IO.println ""

  -- Test 5: Generate bounded values
  IO.println "Test 5: Generate bounded values [0, 100)"
  let drbg5 := Drbg.init (stringToBytes "bounded test")
  let (drbg5', b1) := Drbg.generateBounded drbg5 100
  let (drbg5'', b2) := Drbg.generateBounded drbg5' 100
  let (drbg5''', b3) := Drbg.generateBounded drbg5'' 100
  let (drbg5'''', b4) := Drbg.generateBounded drbg5''' 100
  let (_, b5) := Drbg.generateBounded drbg5'''' 100
  IO.println s!"  Values: {b1}, {b2}, {b3}, {b4}, {b5}"
  IO.println ""

  -- Test 6: Shuffle an array
  IO.println "Test 6: Shuffle array [1,2,3,4,5,6,7,8,9,10]"
  let arr := #[1, 2, 3, 4, 5, 6, 7, 8, 9, 10]
  let drbg6 := Drbg.init (stringToBytes "shuffle test")
  let (_, shuffled) := Drbg.shuffle drbg6 arr
  IO.println s!"  Original: {arr.toList}"
  IO.println s!"  Shuffled: {shuffled.toList}"
  IO.println ""

  -- Test 7: Reseed operation
  IO.println "Test 7: Reseed operation"
  let drbg7 := Drbg.init (stringToBytes "original seed")
  let (drbg7', pre_reseed) := Drbg.generate drbg7 16
  let drbg7_reseeded := Drbg.reseed drbg7' (stringToBytes "additional entropy")
  let (_, post_reseed) := Drbg.generate drbg7_reseeded 16
  IO.println s!"  Before reseed: {bytesToHex pre_reseed}"
  IO.println s!"  After reseed:  {bytesToHex post_reseed}"
  IO.println s!"  Outputs differ: {pre_reseed != post_reseed}"
  IO.println ""

  IO.println "=== DRBG Demo Complete ==="
