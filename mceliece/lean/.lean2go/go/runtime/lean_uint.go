package runtime

// This file contains UInt operations for the Lean kernel.

// UInt32_decLt_impl implements a < b for UInt32
func UInt32_decLt_impl(a, b *Object) *Object {
	// UInt32 values are stored as boxed uint64
	va := uint32(Unbox(a))
	vb := uint32(Unbox(b))
	if va < vb {
		return Ctor(0) // Decidable.isTrue
	}
	return Ctor(1) // Decidable.isFalse
}

// UInt64_decLe_impl implements a <= b for UInt64
func UInt64_decLe_impl(a, b *Object) *Object {
	va := Unbox(a)
	vb := Unbox(b)
	if va <= vb {
		return Ctor(0) // Decidable.isTrue
	}
	return Ctor(1) // Decidable.isFalse
}

// UInt64_decLt_impl implements a < b for UInt64
func UInt64_decLt_impl(a, b *Object) *Object {
	va := Unbox(a)
	vb := Unbox(b)
	if va < vb {
		return Ctor(0) // Decidable.isTrue
	}
	return Ctor(1) // Decidable.isFalse
}

// UInt64_shiftRight_impl shifts UInt64 right
func UInt64_shiftRight_impl(a, b *Object) *Object {
	return BoxUInt64(Unbox(a) >> Unbox(b))
}

// UInt64_xor_impl XORs two UInt64
func UInt64_xor_impl(a, b *Object) *Object {
	return BoxUInt64(Unbox(a) ^ Unbox(b))
}

// UInt32_decLe_impl implements a <= b for UInt32
func UInt32_decLe_impl(a, b *Object) *Object {
	va := uint32(Unbox(a))
	vb := uint32(Unbox(b))
	if va <= vb {
		return Ctor(0) // Decidable.isTrue
	}
	return Ctor(1) // Decidable.isFalse
}

// UInt8_ofNatCore converts a Nat to UInt8 (modulo 256)
// Signature: (n : Nat) → n < UInt8.size → UInt8
func UInt8_ofNatCore(n, proof *Object) uint8 {
	nat := ObjectToNat(n)
	return uint8(nat.Uint64() & 0xFF)
}

// UInt16_ofNatCore converts a Nat to UInt16 (modulo 65536)
func UInt16_ofNatCore(n, proof *Object) uint16 {
	nat := ObjectToNat(n)
	return uint16(nat.Uint64() & 0xFFFF)
}

// UInt32_ofNatCore converts a Nat to UInt32 (modulo 2^32)
func UInt32_ofNatCore(n, proof *Object) uint32 {
	nat := ObjectToNat(n)
	return uint32(nat.Uint64() & 0xFFFFFFFF)
}

// UInt64_ofNatCore converts a Nat to UInt64
func UInt64_ofNatCore(n, proof *Object) uint64 {
	nat := ObjectToNat(n)
	return nat.Uint64()
}

// USize_ofNatCore converts a Nat to USize
func USize_ofNatCore(n, proof *Object) uint64 {
	nat := ObjectToNat(n)
	return nat.Uint64()
}

// UInt8_toBitVec converts UInt8 to BitVec
// BitVec is represented as a Nat in the runtime
func UInt8_toBitVec(n uint8) *Object {
	return NatOfUInt64(uint64(n))
}

// UInt16_toBitVec converts UInt16 to BitVec
func UInt16_toBitVec(n uint16) *Object {
	return NatOfUInt64(uint64(n))
}

// UInt32_toBitVec converts UInt32 to BitVec
func UInt32_toBitVec(n uint32) *Object {
	return NatOfUInt64(uint64(n))
}

// UInt64_toBitVec converts UInt64 to BitVec
func UInt64_toBitVec(n uint64) *Object {
	return NatOfUInt64(n)
}

// USize_toBitVec converts USize to BitVec
func USize_toBitVec(n uint64) *Object {
	return NatOfUInt64(n)
}
