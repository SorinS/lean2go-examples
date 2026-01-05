/-
  McEliece-348864 Test Program

  This demonstrates the McEliece KEM by:
  1. Generating a keypair
  2. Encapsulating (encrypting) to produce a shared secret and ciphertext
  3. Decapsulating (decrypting) to recover the shared secret
  4. Verifying both sides get the same shared secret
-/

import Mceliece
import Drbg

open Mceliece

def main : IO Unit := do
  IO.println "McEliece-348864 Key Encapsulation Mechanism"
  IO.println "==========================================="
  IO.println ""

  -- Initialize DRBG with a test seed
  let seed : Array UInt8 := #[
    0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08,
    0x09, 0x0a, 0x0b, 0x0c, 0x0d, 0x0e, 0x0f, 0x10,
    0x11, 0x12, 0x13, 0x14, 0x15, 0x16, 0x17, 0x18,
    0x19, 0x1a, 0x1b, 0x1c, 0x1d, 0x1e, 0x1f, 0x20
  ]
  let drbg := Drbg.init seed

  IO.println "Generating keypair..."

  -- Generate keypair
  match mkCryptoKemKeypair drbg with
  | none =>
    IO.println "ERROR: Key generation failed"
  | some (kp, drbg') =>
    IO.println "Key pair generated successfully!"
    IO.println s!"Public key size: {publicKeyBytes} bytes"
    IO.println s!"Secret key size: {secretKeyBytes} bytes"
    IO.println ""

    IO.println "Encapsulating..."

    -- Encapsulate
    match kemEncap drbg' kp.pk with
    | none =>
      IO.println "ERROR: Encapsulation failed"
    | some (result, _) =>
      IO.println "Encapsulation successful!"

      -- Show first bytes of shared secret
      let ss := result.sharedSecret
      IO.print "Shared secret (encap): "
      for i in [0:8] do
        IO.print s!"{(ss.get! i).toHex} "
      IO.println "..."
      IO.println ""

      IO.println "Decapsulating..."

      -- Decapsulate
      match kemDecap result.ciphertext kp.sk with
      | none =>
        IO.println "ERROR: Decapsulation failed"
      | some ss' =>
        IO.println "Decapsulation successful!"

        IO.print "Shared secret (decap): "
        for i in [0:8] do
          IO.print s!"{(ss'.get! i).toHex} "
        IO.println "..."
        IO.println ""

        -- Verify match
        let mut match_ := true
        for i in [0:32] do
          if ss.get! i != ss'.get! i then
            match_ := false

        if match_ then
          IO.println "SUCCESS: Shared secrets match!"
        else
          IO.println "ERROR: Shared secrets do not match!"
