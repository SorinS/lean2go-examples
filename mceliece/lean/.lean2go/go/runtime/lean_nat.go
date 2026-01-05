package runtime

import "math/big"

// This file contains Nat operations for the Lean kernel.

// Nat_gcd_impl computes GCD of two natural numbers
func Nat_gcd_impl(a, b *Object) *Object {
	x := Unbox(a)
	y := Unbox(b)
	for y != 0 {
		x, y = y, x%y
	}
	return BoxUInt64(x)
}

// Nat_land_impl computes bitwise AND
func Nat_land_impl(a, b *Object) *Object {
	return BoxUInt64(Unbox(a) & Unbox(b))
}

// Nat_lor_impl computes bitwise OR
func Nat_lor_impl(a, b *Object) *Object {
	return BoxUInt64(Unbox(a) | Unbox(b))
}

// Nat_xor_impl computes bitwise XOR
func Nat_xor_impl(a, b *Object) *Object {
	return BoxUInt64(Unbox(a) ^ Unbox(b))
}

// Nat_shiftLeft_impl shifts left (handles big integers)
func Nat_shiftLeft_impl(a, b *Object) *Object {
	an := ObjectToNat(a)
	bn := ObjectToNat(b)
	// Shift amount must fit in uint
	shift := uint(bn.Uint64())
	result := new(big.Int).Lsh(an, shift)
	return NatToObject(result)
}

// Nat_shiftRight_impl shifts right (handles big integers)
func Nat_shiftRight_impl(a, b *Object) *Object {
	an := ObjectToNat(a)
	bn := ObjectToNat(b)
	// Shift amount must fit in uint
	shift := uint(bn.Uint64())
	result := new(big.Int).Rsh(an, shift)
	return NatToObject(result)
}

// Nat_pow_impl computes a^b using big integers to avoid overflow
func Nat_pow_impl(a, b *Object) *Object {
	base := ObjectToNat(a)
	exp := Unbox(b)

	result := big.NewInt(1)
	baseCopy := new(big.Int).Set(base) // Make a copy since we mutate it
	for exp > 0 {
		if exp&1 == 1 {
			result.Mul(result, baseCopy)
		}
		baseCopy.Mul(baseCopy, baseCopy)
		exp >>= 1
	}

	return NatToObject(result)
}

// Nat_nextPowerOfTwo_impl finds next power of 2 >= n
func Nat_nextPowerOfTwo_impl(n *Object) *Object {
	v := Unbox(n)
	if v == 0 {
		return BoxUInt64(1)
	}
	v--
	v |= v >> 1
	v |= v >> 2
	v |= v >> 4
	v |= v >> 8
	v |= v >> 16
	v |= v >> 32
	v++
	return BoxUInt64(v)
}
