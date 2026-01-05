/-
  Simple pure-Lean cryptographic implementations for lean2go testing.
  These are for educational/testing purposes only - not production crypto!
-/

-- RC4 Stream Cipher (pure Lean implementation)
-- RC4 is simple enough to implement in pure Lean and demonstrates
-- stateful computation with arrays.

structure RC4State where
  s : Array UInt8  -- 256-byte permutation
  i : UInt8
  j : UInt8
deriving Repr

namespace RC4

-- Initialize the S-box with the key (Key Scheduling Algorithm)
def init (key : List UInt8) : RC4State := Id.run do
  -- Initialize S with identity permutation
  let mut s : Array UInt8 := Array.mk (List.range 256 |>.map (fun n => UInt8.ofNat n))
  let keyLen := key.length
  let keyArr := key.toArray

  -- Key scheduling
  let mut j : UInt8 := 0
  for i in List.range 256 do
    let keyByte := keyArr[i % keyLen]!
    j := j + s[i]! + keyByte
    -- Swap s[i] and s[j]
    let si := s[i]!
    let sj := s[j.toNat]!
    s := s.set! i sj
    s := s.set! j.toNat si

  { s := s, i := 0, j := 0 }

-- Generate next keystream byte (Pseudo-Random Generation Algorithm)
def nextByte (state : RC4State) : UInt8 × RC4State :=
  let i := state.i + 1
  let j := state.j + state.s[i.toNat]!
  let si := state.s[i.toNat]!
  let sj := state.s[j.toNat]!
  -- Swap
  let s := state.s.set! i.toNat sj |>.set! j.toNat si
  let k := s[(si + sj).toNat]!
  (k, { s := s, i := i, j := j })

-- Encrypt/decrypt a list of bytes (XOR with keystream)
def process (key : List UInt8) (data : List UInt8) : List UInt8 := Id.run do
  let mut state := init key
  let mut result : List UInt8 := []
  for byte in data do
    let (k, newState) := nextByte state
    state := newState
    result := result ++ [byte ^^^ k]
  result

-- Convert bytes to hex string
def bytesToHex (bytes : List UInt8) : List Char := Id.run do
  let hexDigit (n : Nat) : Char :=
    if n < 10 then Char.ofNat (48 + n)  -- '0' = 48
    else Char.ofNat (87 + n)  -- 'a' = 97, so 'a' - 10 = 87
  let mut result : List Char := []
  for b in bytes do
    let n := b.toNat
    result := result ++ [hexDigit (n / 16), hexDigit (n % 16)]
  result

-- Convert bytes to string chars (for ASCII text)
def bytesToChars (bytes : List UInt8) : List Char :=
  bytes.map (fun b => Char.ofNat b.toNat)

-- Convert chars to bytes
def charsToBytes (chars : List Char) : List UInt8 :=
  chars.map (fun c => UInt8.ofNat c.toNat)

end RC4

-- Simple XOR cipher (even simpler for testing)
namespace XORCipher

def encrypt (key : List UInt8) (plaintext : List UInt8) : List UInt8 := Id.run do
  let keyLen := key.length
  if keyLen == 0 then return plaintext
  let keyArr := key.toArray
  let mut result : List UInt8 := []
  let mut i := 0
  for byte in plaintext do
    let keyByte := keyArr[i % keyLen]!
    result := result ++ [byte ^^^ keyByte]
    i := i + 1
  result

-- Decryption is the same as encryption for XOR
def decrypt := encrypt

end XORCipher

-- Test data as List Char (avoiding String.toList)
def plaintext : List Char := ['H', 'e', 'l', 'l', 'o', ',', ' ', 'W', 'o', 'r', 'l', 'd', '!']
def key : List Char := ['S', 'e', 'c', 'r', 'e', 't']

def main : IO Unit := do
  IO.println "=== Simple Crypto Demo ==="
  IO.println ""

  IO.println s!"Plaintext: {String.ofList plaintext}"
  IO.println s!"Key: {String.ofList key}"
  IO.println ""

  -- Convert to bytes
  let plaintextBytes := RC4.charsToBytes plaintext
  let keyBytes := RC4.charsToBytes key

  -- RC4 encryption
  IO.println "=== RC4 Cipher ==="
  let encrypted := RC4.process keyBytes plaintextBytes
  IO.println s!"Encrypted (hex): {String.ofList (RC4.bytesToHex encrypted)}"

  -- RC4 decryption (same operation)
  let decrypted := RC4.process keyBytes encrypted
  IO.println s!"Decrypted: {String.ofList (RC4.bytesToChars decrypted)}"
  IO.println ""

  -- XOR cipher test
  IO.println "=== XOR Cipher ==="
  let xorEncrypted := XORCipher.encrypt keyBytes plaintextBytes
  IO.println s!"Encrypted (hex): {String.ofList (RC4.bytesToHex xorEncrypted)}"

  let xorDecrypted := XORCipher.decrypt keyBytes xorEncrypted
  IO.println s!"Decrypted: {String.ofList (RC4.bytesToChars xorDecrypted)}"
  IO.println ""

  -- Verify round-trip
  let success := decrypted == plaintextBytes && xorDecrypted == plaintextBytes
  IO.println s!"Round-trip verification: {if success then "PASSED" else "FAILED"}"

