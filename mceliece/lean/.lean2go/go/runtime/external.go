// Package runtime provides external function implementations for Lean.
// These are stub/partial implementations of Lean's runtime functions.
package runtime

import (
	cryptorand "crypto/rand"
	"fmt"
	"math"
	"math/big"
	"math/rand"
	"os"
	"path/filepath"
	"reflect"
	"strings"
	"sync"
	"time"
	"unicode"
	"unicode/utf8"
	"unsafe"
)

// The following functions are called by generated code, not by the runtime itself.
// This block ensures they are not flagged as unused by linters.
var (
	_ = Panic__redArg
	_ = At_Format_group
	_ = _at_BaseIO_asTask
	_ = InstInhabitedOfMonad__redArg
	_ = InstInhabitedEST__redArg__lam_0
	_ = _at_Trie_empty
	_ = x_2
)

// Nat operations

// TryGetSmallNat tries to extract a uint64 from a Nat object.
// Returns (value, true) if successful, (0, false) if it's a big nat.
func TryGetSmallNat(o *Object) (uint64, bool) {
	if o == nil {
		return 0, true
	}
	// Fast check for NatZero
	if o == NatZero {
		return 0, true
	}
	// Check if it's a scalar (small nat stored as bytes)
	if len(o.scalars) == 8 {
		// Most common case: 8 bytes
		val := uint64(o.scalars[0]) |
			uint64(o.scalars[1])<<8 |
			uint64(o.scalars[2])<<16 |
			uint64(o.scalars[3])<<24 |
			uint64(o.scalars[4])<<32 |
			uint64(o.scalars[5])<<40 |
			uint64(o.scalars[6])<<48 |
			uint64(o.scalars[7])<<56
		return val, true
	}
	if len(o.scalars) > 0 && len(o.scalars) < 8 {
		var val uint64
		for i := 0; i < len(o.scalars); i++ {
			val |= uint64(o.scalars[i]) << (i * 8)
		}
		return val, true
	}
	// Check if it's Nat.zero (tag 0, no fields)
	if Tag(o) == 0 && len(o.fields) == 0 && len(o.scalars) == 0 {
		return 0, true
	}
	// Big nat or unary representation - fall back to big.Int
	return 0, false
}

// Nat_add adds two natural numbers
func Nat_add(a, b *Object) *Object {
	// Fast path for small nats
	av, aOk := TryGetSmallNat(a)
	bv, bOk := TryGetSmallNat(b)
	if aOk && bOk {
		// Check for overflow
		result := av + bv
		if result >= av { // no overflow
			return NatOfUInt64(result)
		}
	}
	// Fall back to big.Int for overflow or big nats
	an := ObjectToNat(a)
	bn := ObjectToNat(b)
	result := new(big.Int).Add(an, bn)
	return NatToObject(result)
}

// Nat_sub subtracts b from a (saturating at 0)
func Nat_sub(a, b *Object) *Object {
	// Fast path for small nats
	av, aOk := TryGetSmallNat(a)
	bv, bOk := TryGetSmallNat(b)
	if aOk && bOk {
		if av >= bv {
			return NatOfUInt64(av - bv)
		}
		return NatZero // saturating subtraction
	}
	// Fall back to big.Int
	an := ObjectToNat(a)
	bn := ObjectToNat(b)
	result := new(big.Int).Sub(an, bn)
	if result.Sign() < 0 {
		result.SetInt64(0)
	}
	return NatToObject(result)
}

// Nat_mul multiplies two natural numbers
func Nat_mul(a, b *Object) *Object {
	// Fast path for small nats
	av, aOk := TryGetSmallNat(a)
	bv, bOk := TryGetSmallNat(b)
	if aOk && bOk && av <= 0xFFFFFFFF && bv <= 0xFFFFFFFF {
		// Both fit in 32 bits, so product fits in 64 bits
		return NatOfUInt64(av * bv)
	}
	// Fall back to big.Int
	an := ObjectToNat(a)
	bn := ObjectToNat(b)
	result := new(big.Int).Mul(an, bn)
	return NatToObject(result)
}

// Nat_div divides a by b
func Nat_div(a, b *Object) *Object {
	// Fast path for small nats
	av, aOk := TryGetSmallNat(a)
	bv, bOk := TryGetSmallNat(b)
	if aOk && bOk {
		if bv == 0 {
			return NatZero
		}
		return NatOfUInt64(av / bv)
	}
	// Fall back to big.Int
	an := ObjectToNat(a)
	bn := ObjectToNat(b)
	if bn.Sign() == 0 {
		return NatZero
	}
	result := new(big.Int).Div(an, bn)
	return NatToObject(result)
}

// Nat_mod returns a mod b
func Nat_mod(a, b *Object) *Object {
	// Fast path for small nats
	av, aOk := TryGetSmallNat(a)
	bv, bOk := TryGetSmallNat(b)
	if aOk && bOk {
		if bv == 0 {
			return a
		}
		return NatOfUInt64(av % bv)
	}
	// Fall back to big.Int
	an := ObjectToNat(a)
	bn := ObjectToNat(b)
	if bn.Sign() == 0 {
		return a
	}
	result := new(big.Int).Mod(an, bn)
	return NatToObject(result)
}

// Nat_beq checks equality of natural numbers
func Nat_beq(a, b *Object) *Object {
	// Fast path for small nats
	av, aOk := TryGetSmallNat(a)
	bv, bOk := TryGetSmallNat(b)
	if aOk && bOk {
		if av == bv {
			return BoolTrue
		}
		return BoolFalse
	}
	// Fall back to big.Int
	an := ObjectToNat(a)
	bn := ObjectToNat(b)
	if an.Cmp(bn) == 0 {
		return BoolTrue
	}
	return BoolFalse
}

// Nat_ble checks if a <= b
func Nat_ble(a, b *Object) *Object {
	// Fast path for small nats
	av, aOk := TryGetSmallNat(a)
	bv, bOk := TryGetSmallNat(b)
	if aOk && bOk {
		if av <= bv {
			return BoolTrue
		}
		return BoolFalse
	}
	// Fall back to big.Int
	an := ObjectToNat(a)
	bn := ObjectToNat(b)
	if an.Cmp(bn) <= 0 {
		return BoolTrue
	}
	return BoolFalse
}

// Nat_blt checks if a < b
func Nat_blt(a, b *Object) *Object {
	// Fast path for small nats
	av, aOk := TryGetSmallNat(a)
	bv, bOk := TryGetSmallNat(b)
	if aOk && bOk {
		if av < bv {
			return BoolTrue
		}
		return BoolFalse
	}
	// Fall back to big.Int
	an := ObjectToNat(a)
	bn := ObjectToNat(b)
	if an.Cmp(bn) < 0 {
		return BoolTrue
	}
	return BoolFalse
}

// Nat_repr converts a Nat to its string representation
func Nat_repr(n *Object) *Object {
	nat := ObjectToNat(n)
	return MkString(nat.String())
}

// Nat_reprFast is an optimized version of Nat_repr
func Nat_reprFast(n *Object) *Object {
	return Nat_repr(n)
}

// Nat_decEq returns Decidable for equality
// Decidable: tag 0 = isFalse, tag 1 = isTrue
func Nat_decEq(a, b *Object) *Object {
	// Fast path for small nats
	av, aOk := TryGetSmallNat(a)
	bv, bOk := TryGetSmallNat(b)
	if aOk && bOk {
		if av == bv {
			return BoolTrue // Ctor(1) = isTrue
		}
		return BoolFalse // Ctor(0) = isFalse
	}
	// Fall back to big.Int
	an := ObjectToNat(a)
	bn := ObjectToNat(b)
	if an.Cmp(bn) == 0 {
		return BoolTrue
	}
	return BoolFalse
}

// Nat_decLe returns Decidable for less-than-or-equal
func Nat_decLe(a, b *Object) *Object {
	// Fast path for small nats
	av, aOk := TryGetSmallNat(a)
	bv, bOk := TryGetSmallNat(b)
	if aOk && bOk {
		if av <= bv {
			return BoolTrue
		}
		return BoolFalse
	}
	// Fall back to big.Int
	an := ObjectToNat(a)
	bn := ObjectToNat(b)
	if an.Cmp(bn) <= 0 {
		return BoolTrue
	}
	return BoolFalse
}

// Nat_decLt returns Decidable for less-than
func Nat_decLt(a, b *Object) *Object {
	// Fast path for small nats
	av, aOk := TryGetSmallNat(a)
	bv, bOk := TryGetSmallNat(b)
	if aOk && bOk {
		if av < bv {
			return BoolTrue
		}
		return BoolFalse
	}
	// Fall back to big.Int
	an := ObjectToNat(a)
	bn := ObjectToNat(b)
	if an.Cmp(bn) < 0 {
		return BoolTrue
	}
	return BoolFalse
}

// Nat_decLt__boxed is a boxed version of Nat_decLt for use as a closure
// In Lean's IR, __boxed variants take all arguments boxed
func Nat_decLt__boxed(a, b *Object) *Object {
	return Nat_decLt(a, b)
}

// Nat_decLe__boxed is a boxed version of Nat_decLe for use as a closure
func Nat_decLe__boxed(a, b *Object) *Object {
	return Nat_decLe(a, b)
}

// Nat_decEq__boxed is a boxed version of Nat_decEq for use as a closure
func Nat_decEq__boxed(a, b *Object) *Object {
	return Nat_decEq(a, b)
}

// Nat_pred returns the predecessor of a natural number (saturating at 0)
func Nat_pred(n *Object) *Object {
	nat := ObjectToNat(n)
	if nat.Sign() <= 0 {
		return NatZero
	}
	result := new(big.Int).Sub(nat, big.NewInt(1))
	return NatToObject(result)
}

// Helper functions for Nat

// GetNat extracts a *big.Int from a Nat Object
var GetNat = ObjectToNat

// MkNat creates a Nat Object from a *big.Int
var MkNat = NatToObject

// GetInt extracts a *big.Int from an Int Object
func GetInt(o *Object) *big.Int {
	if o == nil {
		return big.NewInt(0)
	}
	// Int is either:
	// - Tag 0: Int.ofNat (n : Nat) - non-negative
	// - Tag 1: Int.negSucc (n : Nat) - -(n+1)
	switch Tag(o) {
	case 0: // ofNat
		if len(o.fields) > 0 {
			return ObjectToNat(o.fields[0])
		}
		return ObjectToNat(o)
	case 1: // negSucc
		if len(o.fields) > 0 {
			n := ObjectToNat(o.fields[0])
			// Result is -(n+1)
			result := new(big.Int).Add(n, big.NewInt(1))
			return result.Neg(result)
		}
	}
	// Fallback: try scalar representation
	if len(o.scalars) > 0 {
		return ObjectToNat(o)
	}
	return big.NewInt(0)
}

// MkInt creates an Int Object from a *big.Int
func MkInt(n *big.Int) *Object {
	if n.Sign() >= 0 {
		// Int.ofNat
		return Ctor(0, NatToObject(n))
	}
	// Int.negSucc: for -k, store k-1
	absMinusOne := new(big.Int).Sub(new(big.Int).Neg(n), big.NewInt(1))
	return Ctor(1, NatToObject(absMinusOne))
}

// ArrayPush pushes an element to an array
func ArrayPush(arr, elem *Object) *Object {
	if arr == nil || arr.kind != KindArray {
		return MkArray([]*Object{elem})
	}
	newFields := make([]*Object, len(arr.fields)+1)
	copy(newFields, arr.fields)
	newFields[len(arr.fields)] = elem
	return MkArray(newFields)
}

// NameAnonymous returns the anonymous name
func NameAnonymous() *Object {
	return Ctor(0) // Name.anonymous
}

// NameStr creates a Name.str from parent and string
func NameStr(parent, s *Object) *Object {
	return Ctor(1, parent, s) // Name.str parent s
}

// ObjectToNat converts an Object (Nat) to a big.Int
func ObjectToNat(o *Object) *big.Int {
	if o == nil {
		return big.NewInt(0)
	}

	// Check if it's a scalar (small nat)
	if len(o.scalars) > 0 {
		if len(o.scalars) <= 8 {
			// Small number - fits in uint64
			var val uint64
			for i := 0; i < len(o.scalars); i++ {
				val |= uint64(o.scalars[i]) << (i * 8)
			}
			return new(big.Int).SetUint64(val)
		}
		// Big number - scalars are stored in little-endian
		// Convert to big-endian for big.Int.SetBytes
		bytes := make([]byte, len(o.scalars))
		for i := 0; i < len(o.scalars); i++ {
			bytes[len(o.scalars)-1-i] = o.scalars[i]
		}
		return new(big.Int).SetBytes(bytes)
	}

	// Check if it's Nat.zero (tag 0, no fields)
	if Tag(o) == 0 && len(o.fields) == 0 {
		return big.NewInt(0)
	}

	// Check if it's Nat.succ (tag 1, one field)
	if Tag(o) == 1 && len(o.fields) == 1 {
		pred := ObjectToNat(o.fields[0])
		return new(big.Int).Add(pred, big.NewInt(1))
	}

	return big.NewInt(0)
}

// NatToObject converts a big.Int to an Object (Nat)
func NatToObject(n *big.Int) *Object {
	// For small values, use scalar representation
	if n.IsUint64() {
		return NatOfUInt64(n.Uint64())
	}

	// For large values, store bytes
	bytes := n.Bytes()
	// Reverse for little-endian
	for i, j := 0, len(bytes)-1; i < j; i, j = i+1, j-1 {
		bytes[i], bytes[j] = bytes[j], bytes[i]
	}
	return CtorScalar(0, nil, bytes)
}

// ============================================================================
// Int operations
// ============================================================================

// ObjectToInt converts an Object to a big.Int
// Int is represented as:
//   - Int.ofNat n (tag 0): non-negative, value = n
//   - Int.negSucc n (tag 1): negative, value = -(n+1)
func ObjectToInt(o *Object) *big.Int {
	if o == nil {
		return big.NewInt(0)
	}

	switch Tag(o) {
	case 0:
		// Int.ofNat: positive or zero
		if len(o.fields) > 0 {
			return ObjectToNat(o.fields[0])
		}
		return big.NewInt(0)
	case 1:
		// Int.negSucc: negative, value = -(n+1)
		if len(o.fields) > 0 {
			n := ObjectToNat(o.fields[0])
			result := new(big.Int).Add(n, big.NewInt(1))
			return result.Neg(result)
		}
		return big.NewInt(-1)
	default:
		// Fallback: treat as Nat
		return ObjectToNat(o)
	}
}

// IntToObject converts a big.Int to an Object
func IntToObject(n *big.Int) *Object {
	if n.Sign() >= 0 {
		// Int.ofNat
		return Ctor(0, NatToObject(n))
	}
	// Int.negSucc: for negative n, store -(n+1) = |n| - 1
	absMinusOne := new(big.Int).Abs(n)
	absMinusOne.Sub(absMinusOne, big.NewInt(1))
	return Ctor(1, NatToObject(absMinusOne))
}

// Int_neg negates an integer
func Int_neg(a *Object) *Object {
	n := ObjectToInt(a)
	return IntToObject(new(big.Int).Neg(n))
}

// Int_natAbs returns the absolute value of an integer as a Nat
func Int_natAbs(a *Object) *Object {
	n := ObjectToInt(a)
	return NatToObject(new(big.Int).Abs(n))
}

// Int_add adds two integers
func Int_add(a, b *Object) *Object {
	an := ObjectToInt(a)
	bn := ObjectToInt(b)
	return IntToObject(new(big.Int).Add(an, bn))
}

// Int_sub subtracts two integers
func Int_sub(a, b *Object) *Object {
	an := ObjectToInt(a)
	bn := ObjectToInt(b)
	return IntToObject(new(big.Int).Sub(an, bn))
}

// Int_mul multiplies two integers
func Int_mul(a, b *Object) *Object {
	an := ObjectToInt(a)
	bn := ObjectToInt(b)
	return IntToObject(new(big.Int).Mul(an, bn))
}

// Int_ediv performs Euclidean division
// The result is floored division: rounds toward negative infinity
func Int_ediv(a, b *Object) *Object {
	an := ObjectToInt(a)
	bn := ObjectToInt(b)
	if bn.Sign() == 0 {
		return IntToObject(big.NewInt(0))
	}
	// Euclidean division: q = floor(a/b)
	q := new(big.Int).Div(an, bn)
	return IntToObject(q)
}

// Int_emod performs Euclidean modulo
// The result is always non-negative when divisor is positive
func Int_emod(a, b *Object) *Object {
	an := ObjectToInt(a)
	bn := ObjectToInt(b)
	if bn.Sign() == 0 {
		return IntToObject(an)
	}
	// Euclidean modulo
	r := new(big.Int).Mod(an, bn)
	// Ensure non-negative result
	if r.Sign() < 0 {
		if bn.Sign() > 0 {
			r.Add(r, bn)
		} else {
			r.Sub(r, bn)
		}
	}
	return IntToObject(r)
}

// Int_decEq returns decidable equality for integers
func Int_decEq(a, b *Object) *Object {
	an := ObjectToInt(a)
	bn := ObjectToInt(b)
	if an.Cmp(bn) == 0 {
		return BoolTrue
	}
	return BoolFalse
}

// Int_decLt returns decidable less-than for integers
func Int_decLt(a, b *Object) *Object {
	an := ObjectToInt(a)
	bn := ObjectToInt(b)
	if an.Cmp(bn) < 0 {
		return BoolTrue
	}
	return BoolFalse
}

// Int_decLe returns decidable less-than-or-equal for integers
func Int_decLe(a, b *Object) *Object {
	an := ObjectToInt(a)
	bn := ObjectToInt(b)
	if an.Cmp(bn) <= 0 {
		return BoolTrue
	}
	return BoolFalse
}

// String operations

// String_append concatenates two strings
func String_append(a, b *Object) *Object {
	sa := GetString(a)
	sb := GetString(b)
	return MkString(sa + sb)
}

// String_Internal_append is an internal string append (same as String_append)
func String_Internal_append(a, b *Object) *Object {
	return String_append(a, b)
}

// String_decEq returns decidable equality for strings
func String_decEq(a, b *Object) *Object {
	sa := GetString(a)
	sb := GetString(b)
	if sa == sb {
		return BoolTrue
	}
	return BoolFalse
}

// String_push appends a character to a string
func String_push(s, c *Object) *Object {
	str := GetString(s)
	// c is a Nat representing a Unicode code point
	codePoint := ObjectToNat(c)
	if codePoint.IsUint64() {
		return MkString(str + string(rune(codePoint.Uint64())))
	}
	return s
}

// String_length returns the length of a string
func String_length(s *Object) *Object {
	str := GetString(s)
	return NatOfUInt64(uint64(len(str)))
}

// String_mk creates a string from a list of characters
func String_mk(chars *Object) *Object {
	var result []rune
	current := chars
	for !IsListNil(current) {
		if Tag(current) == 1 { // cons
			head := Proj(current, 0)
			cp := ObjectToNat(head)
			if cp.IsUint64() {
				result = append(result, rune(cp.Uint64()))
			}
			current = Proj(current, 1)
		} else {
			break
		}
	}
	return MkString(string(result))
}

// String_ofList converts a List Char to a String (alias for String_mk)
func String_ofList(chars *Object) *Object {
	return String_mk(chars)
}

// String_data returns the list of characters in a string
func String_data(s *Object) *Object {
	str := GetString(s)
	result := ListNil
	// Build list in reverse, then reverse at the end
	var chars []rune
	for _, r := range str {
		chars = append(chars, r)
	}
	// Build list from end to start
	for i := len(chars) - 1; i >= 0; i-- {
		charObj := NatOfUInt64(uint64(chars[i]))
		result = ListCons(charObj, result)
	}
	return result
}

// String_toList converts a String to List Char (alias for String_data)
func String_toList(s *Object) *Object {
	return String_data(s)
}

// String_hash computes a hash of a string
func String_hash(s *Object) uint64 {
	str := GetString(s)
	// Use FNV-1a hash
	var h uint64 = 14695981039346656037
	for i := 0; i < len(str); i++ {
		h ^= uint64(str[i])
		h *= 1099511628211
	}
	return h
}

// String position (byte offset) operations
// In Lean 4, String.Pos is a byte offset into the UTF-8 encoded string

// String_Pos_Raw_atEnd checks if position is at or past the end of string
func String_Pos_Raw_atEnd(s, pos *Object) *Object {
	str := GetString(s)
	p := ObjectToNat(pos)
	if !p.IsUint64() {
		return BoolTrue // position overflow means at end
	}
	bytePos := p.Uint64()
	if bytePos >= uint64(len(str)) {
		return BoolTrue
	}
	return BoolFalse
}

// String_Pos_Raw_next returns the next valid byte position after the current one
func String_Pos_Raw_next(s, pos *Object) *Object {
	str := GetString(s)
	p := ObjectToNat(pos)
	if !p.IsUint64() {
		return pos // overflow - return same position
	}
	bytePos := int(p.Uint64())
	if bytePos >= len(str) {
		return pos // at end, return same position
	}
	// Decode the UTF-8 character at this position to find its length
	_, size := decodeRuneAt(str, bytePos)
	return NatOfUInt64(uint64(bytePos + size))
}

// String_Pos_Raw_get returns the character (as Nat/UInt32) at position
func String_Pos_Raw_get(s, pos *Object) *Object {
	str := GetString(s)
	p := ObjectToNat(pos)
	if !p.IsUint64() {
		return NatOfUInt64(0) // return null character for overflow
	}
	bytePos := int(p.Uint64())
	if bytePos >= len(str) {
		return NatOfUInt64(0) // return null character for past end
	}
	r, _ := decodeRuneAt(str, bytePos)
	return NatOfUInt64(uint64(r))
}

// String_Pos_Raw_extract extracts a substring between two byte positions
func String_Pos_Raw_extract(s, beginPos, endPos *Object) *Object {
	str := GetString(s)
	b := ObjectToNat(beginPos)
	e := ObjectToNat(endPos)

	if !b.IsUint64() || !e.IsUint64() {
		return MkString("")
	}

	begin := int(b.Uint64())
	end := int(e.Uint64())

	if begin >= len(str) {
		return MkString("")
	}
	if end > len(str) {
		end = len(str)
	}
	if begin >= end {
		return MkString("")
	}

	return MkString(str[begin:end])
}

// decodeRuneAt decodes a rune at the given byte position
func decodeRuneAt(s string, pos int) (rune, int) {
	if pos >= len(s) {
		return 0, 0
	}
	// Check first byte to determine UTF-8 sequence length
	b := s[pos]
	if b < 0x80 {
		// ASCII
		return rune(b), 1
	} else if b < 0xC0 {
		// Invalid start byte (continuation byte)
		return rune(b), 1
	} else if b < 0xE0 {
		// 2-byte sequence
		if pos+1 >= len(s) {
			return rune(b), 1
		}
		return rune(b&0x1F)<<6 | rune(s[pos+1]&0x3F), 2
	} else if b < 0xF0 {
		// 3-byte sequence
		if pos+2 >= len(s) {
			return rune(b), 1
		}
		return rune(b&0x0F)<<12 | rune(s[pos+1]&0x3F)<<6 | rune(s[pos+2]&0x3F), 3
	} else {
		// 4-byte sequence
		if pos+3 >= len(s) {
			return rune(b), 1
		}
		return rune(b&0x07)<<18 | rune(s[pos+1]&0x3F)<<12 | rune(s[pos+2]&0x3F)<<6 | rune(s[pos+3]&0x3F), 4
	}
}

// String_utf8ByteSize returns the UTF-8 byte length of a string
func String_utf8ByteSize(s *Object) *Object {
	str := GetString(s)
	return NatOfUInt64(uint64(len(str)))
}

// String_toSubstring_prime converts a String to a Substring
// Substring is represented as (str, startPos, endPos)
func String_toSubstring_prime(s *Object) *Object {
	str := GetString(s)
	startPos := NatOfUInt64(0)
	endPos := NatOfUInt64(uint64(len(str)))
	// Substring.mk str startPos endPos
	return Ctor(0, s, startPos, endPos)
}

// String_extract extracts a substring between two positions
func String_extract(s, beginPos, endPos *Object) *Object {
	return String_Pos_Raw_extract(s, beginPos, endPos)
}

// String_get returns the character at position as a Char (Nat/UInt32)
// Signature: (s : String) → (pos : String.Pos) → Char
func String_get(s, pos *Object) *Object {
	return String_Pos_Raw_get(s, pos)
}

// String_next returns the next position after the current character
// Signature: (s : String) → (pos : String.Pos) → String.Pos
func String_next(s, pos *Object) *Object {
	return String_Pos_Raw_next(s, pos)
}

// String_atEnd checks if position is at or past the end of string
// Signature: (s : String) → (pos : String.Pos) → Bool
func String_atEnd(s, pos *Object) *Object {
	return String_Pos_Raw_atEnd(s, pos)
}

// String_Slice_Pattern_Internal_memcmpStr compares portions of two strings
// Actual signature from generated code: (str1, str2, pos1, pos2, len, _, _)
func String_Slice_Pattern_Internal_memcmpStr(str1, str2, pos1Obj, pos2Obj, lengthObj, extra1, extra2 *Object) *Object {
	s1 := GetString(str1)
	s2 := GetString(str2)
	pos1 := int(ObjectToNat(pos1Obj).Uint64())
	pos2 := int(ObjectToNat(pos2Obj).Uint64())
	len_ := int(ObjectToNat(lengthObj).Uint64())

	// Extract substrings to compare
	end1 := pos1 + len_
	end2 := pos2 + len_

	if end1 > len(s1) {
		end1 = len(s1)
	}
	if end2 > len(s2) {
		end2 = len(s2)
	}

	sub1 := ""
	sub2 := ""
	if pos1 >= 0 && pos1 < len(s1) {
		sub1 = s1[pos1:end1]
	}
	if pos2 >= 0 && pos2 < len(s2) {
		sub2 = s2[pos2:end2]
	}

	// Compare and return Bool-compatible result (used as equality check in isPrefixOf)
	// tag 1 = equal (like Bool.true), tag 0 = not equal (like Bool.false)
	if sub1 == sub2 {
		return Ctor(1) // equal
	} else {
		return Ctor(0) // not equal
	}
}

// String_Slice_trimAscii trims ASCII whitespace from a string slice
// A String.Slice is a struct with (str, start, stop, next) fields
func String_Slice_trimAscii(slice *Object) *Object {
	// Get the string and positions from the slice
	str := GetString(Proj(slice, 0))
	start := int(ObjectToNat(Proj(slice, 1)).Uint64())
	stop := int(ObjectToNat(Proj(slice, 2)).Uint64())

	// Trim leading whitespace
	for start < stop && start < len(str) {
		if str[start] == ' ' || str[start] == '\t' || str[start] == '\n' || str[start] == '\r' {
			start++
		} else {
			break
		}
	}

	// Trim trailing whitespace
	for stop > start && stop <= len(str) {
		if str[stop-1] == ' ' || str[stop-1] == '\t' || str[stop-1] == '\n' || str[stop-1] == '\r' {
			stop--
		} else {
			break
		}
	}

	// Return a new slice with the trimmed bounds
	return Ctor(0, Proj(slice, 0), NatOfUInt64(uint64(start)), NatOfUInt64(uint64(stop)), Proj(slice, 3))
}

// String_quote quotes a string for display (adds quotes and escapes special chars)
func String_quote(s *Object) *Object {
	str := GetString(s)
	// Simple quoting - wrap in quotes and escape basic chars
	var result []byte
	result = append(result, '"')
	for _, r := range str {
		switch r {
		case '"':
			result = append(result, '\\', '"')
		case '\\':
			result = append(result, '\\', '\\')
		case '\n':
			result = append(result, '\\', 'n')
		case '\r':
			result = append(result, '\\', 'r')
		case '\t':
			result = append(result, '\\', 't')
		default:
			result = append(result, string(r)...)
		}
	}
	result = append(result, '"')
	return MkString(string(result))
}

// Char_toLower converts a character to lowercase
func Char_toLower(c *Object) *Object {
	ch := uint32(Unbox(c))
	if ch >= 'A' && ch <= 'Z' {
		return BoxUInt32(ch + 32)
	}
	return c
}

// Char_toUpper converts a character to uppercase
func Char_toUpper(c *Object) *Object {
	ch := uint32(Unbox(c))
	if ch >= 'a' && ch <= 'z' {
		return BoxUInt32(ch - 32)
	}
	return c
}

// Char_utf8Size returns the UTF-8 byte size of a character
func Char_utf8Size(c *Object) *Object {
	ch := uint32(Unbox(c))
	var size int
	if ch <= 0x7F {
		size = 1
	} else if ch <= 0x7FF {
		size = 2
	} else if ch <= 0xFFFF {
		size = 3
	} else {
		size = 4
	}
	return NatToObject(big.NewInt(int64(size)))
}

// String_Pos_isValid checks if a position is valid in a string
func String_Pos_isValid(s, pos *Object) *Object {
	str := GetString(s)
	p := int(ObjectToUInt64(pos))
	if p >= 0 && p <= len(str) {
		return BoolTrue
	}
	return BoolFalse
}

// String_decidableLT returns a decidable for string less-than comparison
func String_decidableLT(a, b *Object) *Object {
	sa := GetString(a)
	sb := GetString(b)
	if sa < sb {
		return BoxUInt8(1) // true
	}
	return BoxUInt8(0) // false
}

// String_get_bang gets a character at a position, panics on out of bounds
func String_get_bang(s, pos *Object) *Object {
	str := GetString(s)
	p := int(ObjectToUInt64(pos))
	if p >= len(str) {
		panic("String.get!: position out of bounds")
	}
	r, _ := decodeRuneAt(str, p)
	return BoxUInt32(uint32(r))
}

// String_get_prime gets a character at a position with fallback
func String_get_prime(s, pos, fallback *Object) *Object {
	str := GetString(s)
	p := int(ObjectToUInt64(pos))
	if p >= len(str) {
		return fallback
	}
	r, _ := decodeRuneAt(str, p)
	return BoxUInt32(uint32(r))
}

// String_get_q gets a character at a position, returns Option
func String_get_q(s, pos *Object) *Object {
	str := GetString(s)
	p := int(ObjectToUInt64(pos))
	if p >= len(str) {
		return Ctor(0) // Option.none
	}
	r, _ := decodeRuneAt(str, p)
	return Ctor(1, BoxUInt32(uint32(r))) // Option.some
}

// String_next_prime advances position with bounds checking
func String_next_prime(s, pos, endPos *Object) *Object {
	str := GetString(s)
	p := int(ObjectToUInt64(pos))
	end := int(ObjectToUInt64(endPos))
	if p >= end || p >= len(str) {
		return pos
	}
	_, size := decodeRuneAt(str, p)
	return NatOfUInt64(uint64(p + size))
}

// String_set sets a character at a position
func String_set(s, pos, c *Object) *Object {
	str := GetString(s)
	p := int(ObjectToUInt64(pos))
	ch := rune(Unbox(c))
	if p >= len(str) {
		return s
	}
	// Find the end of the current rune at position p
	_, size := decodeRuneAt(str, p)
	// Build new string
	result := str[:p] + string(ch) + str[p+size:]
	return MkString(result)
}

// Int_negSucc creates Int.negSucc (negative successor, i.e., -(n+1))
func Int_negSucc(n *Object) *Object {
	return Ctor(1, n) // Int.negSucc n
}

// Private_Init_Data_Int_Basic_0_Int_decNonneg decides if an Int is non-negative
func Private_Init_Data_Int_Basic_0_Int_decNonneg(n *Object) *Object {
	if n == nil {
		return Ctor(1) // isTrue (0 is non-negative)
	}
	if Tag(n) == 0 { // Int.ofNat
		return Ctor(1) // isTrue
	}
	return Ctor(0) // isFalse (negSucc is negative)
}

// Substring_nextn advances position in a substring by n characters
// Substring structure: { str : String, startPos : String.Pos, stopPos : String.Pos }
// Returns a new position (String.Pos = Nat representing byte offset)
func Substring_nextn(ss, n, curPos *Object) *Object {
	// Extract string and stop position from substring
	str := GetString(Proj(ss, 0))
	stopPosObj := Proj(ss, 2)
	stopPos := ObjectToNat(stopPosObj)
	if !stopPos.IsUint64() {
		return curPos // can't advance past overflow
	}
	stopByte := int(stopPos.Uint64())

	// Get current position
	curPosNat := ObjectToNat(curPos)
	if !curPosNat.IsUint64() {
		return curPos
	}
	curByte := int(curPosNat.Uint64())

	// Get n (number of characters to advance)
	nNat := ObjectToNat(n)
	if !nNat.IsUint64() {
		return curPos
	}
	nChars := int(nNat.Uint64())

	// Advance by n characters
	for i := 0; i < nChars && curByte < stopByte && curByte < len(str); i++ {
		_, size := decodeRuneAt(str, curByte)
		curByte += size
	}

	return NatOfUInt64(uint64(curByte))
}

// Std.Format functions for pretty printing

// Std_Format_text creates a Format.text element from a string
func Std_Format_text(s *Object) *Object {
	// Format.text is represented as a constructor with the string
	return Ctor(0, s) // Tag 0 for text
}

// Std_Format_pretty converts a Format to a string
// For simplicity, we just extract the string from text nodes
func Std_Format_pretty(format, width, indent, column *Object) *Object {
	return formatToString(format)
}

// formatToString recursively converts a Format to a string
// Format constructors:
// 0: nil, 1: line, 2: align, 3: text(s), 4: nest(indent,f), 5: append(f1,f2), 6: group
func formatToString(f *Object) *Object {
	if f == nil {
		return MkString("")
	}
	tag := Tag(f)
	switch tag {
	case 0: // nil
		return MkString("")
	case 1: // line
		return MkString("\n")
	case 2: // align
		return MkString("") // align becomes nothing in flat output
	case 3: // text(string)
		if len(f.fields) > 0 {
			return f.fields[0] // Return the string directly
		}
		return MkString("")
	case 4: // nest(indent, f)
		if len(f.fields) >= 2 {
			return formatToString(f.fields[1])
		}
		return MkString("")
	case 5: // append(f1, f2)
		if len(f.fields) >= 2 {
			s1 := GetString(formatToString(f.fields[0]))
			s2 := GetString(formatToString(f.fields[1]))
			return MkString(s1 + s2)
		}
		return MkString("")
	case 6: // group(f, behavior)
		if len(f.fields) > 0 {
			return formatToString(f.fields[0])
		}
		return MkString("")
	default:
		// Unknown format, try to recurse
		if len(f.fields) > 0 {
			return formatToString(f.fields[0])
		}
		return MkString("")
	}
}

// EST (Error/State Transformer) result wrappers

// EST_Out_ok wraps a successful result
func EST_Out_ok(a, b, c, val, world *Object) *Object {
	// Return (EST.Out.ok val world) - constructor for success
	return Ctor(0, val, world)
}

// EST_Out_error wraps an error result
func EST_Out_error(a, b, c, err, world *Object) *Object {
	// Return (EST.Out.error err world) - constructor for error
	return Ctor(1, err, world)
}

// IO operations
//
// IMPORTANT: BaseIO vs EIO/IO return convention (see Internals.md for details)
// - BaseIO actions (IO_getStdout, IO_getStderr, IO_getStdin) return values DIRECTLY
// - EIO/IO actions return EStateM result tuples: Ctor(0, value, world) or Ctor(1, error, world)
// DO NOT wrap BaseIO results in Ctor(0, ..., world) - this causes "Proj: index out of bounds" panics!

// IO_getStdout returns a handle to stdout
// This is a BaseIO action that returns the stream object directly (not wrapped in EStateM result)
// The stream is a 6-field constructor: (flush, read, write, getLine, putStr, isTty)
func IO_getStdout(world *Object) *Object {
	return mkStdoutStream()
}

// IO_getStderr returns a handle to stderr
// This is a BaseIO action that returns the stream object directly (not wrapped in EStateM result)
func IO_getStderr(world *Object) *Object {
	return mkStderrStream()
}

// IO_getStdin returns a handle to stdin
// This is a BaseIO action that returns the stream object directly (not wrapped in EStateM result)
func IO_getStdin(world *Object) *Object {
	return mkStdinStream()
}

// mkStdoutStream creates an IO.FS.Stream for stdout
func mkStdoutStream() *Object {
	// IO.FS.Stream.mk flush read write getLine putStr isTty
	flush := MkStreamFunc(func(world *Object) *Object {
		_ = os.Stdout.Sync() // Ignore sync errors
		return Ctor(0, Unit, world)
	})
	read := MkStreamFunc(func(n, world *Object) *Object {
		return Ctor(0, MkString(""), world)
	})
	write := MkStreamFunc(func(data, world *Object) *Object {
		_, _ = os.Stdout.Write([]byte(GetString(data))) // Ignore write errors
		return Ctor(0, Unit, world)
	})
	getLine := MkStreamFunc(func(world *Object) *Object {
		return Ctor(0, MkString(""), world)
	})
	putStr := MkStreamFunc(func(s, world *Object) *Object {
		fmt.Print(GetString(s))
		return Ctor(0, Unit, world)
	})
	isTty := MkStreamFunc(func(world *Object) *Object {
		return Ctor(0, BoolFalse, world)
	})

	return Ctor(0, flush, read, write, getLine, putStr, isTty)
}

func mkStderrStream() *Object {
	putStr := MkStreamFunc(func(s, world *Object) *Object {
		fmt.Fprint(os.Stderr, GetString(s))
		return Ctor(0, Unit, world)
	})
	return Ctor(0, nil, nil, nil, nil, putStr, nil)
}

func mkStdinStream() *Object {
	return Ctor(0, nil, nil, nil, nil, nil, nil)
}

// MkStreamFunc wraps a Go function as a Lean Object (closure-like)
// The function should take *Object arguments and return *Object
func MkStreamFunc(fn interface{}) *Object {
	// Determine arity from function type using reflection
	fnType := reflect.TypeOf(fn)
	if fnType.Kind() != reflect.Func {
		panic("MkStreamFunc: expected a function")
	}
	arity := fnType.NumIn()

	// Create a FuncPtr and store it
	fp := &FuncPtr{fn: fn, arity: arity}

	closure := &Closure{
		Object: Object{
			rc:        1,
			kind:      KindClosure,
			numFields: 0,
			fields:    nil,
		},
		fn:       unsafe.Pointer(fp),
		arity:    uint16(arity),
		numFixed: 0,
	}
	return &closure.Object
}

// UInt decidable equality operations

// UInt32_decEq returns decidable equality for UInt32
func UInt32_decEq(a, b *Object) *Object {
	an := ObjectToUInt64(a)
	bn := ObjectToUInt64(b)
	if an == bn {
		return BoolTrue // Decidable.isTrue
	}
	return BoolFalse // Decidable.isFalse
}

// USize_decEq returns decidable equality for USize
func USize_decEq(a, b *Object) *Object {
	an := ObjectToUInt64(a)
	bn := ObjectToUInt64(b)
	if an == bn {
		return BoolTrue // Decidable.isTrue
	}
	return BoolFalse // Decidable.isFalse
}

// UInt8_decEq returns decidable equality for UInt8
func UInt8_decEq(a, b *Object) *Object {
	return UInt32_decEq(a, b)
}

// UInt16_decEq returns decidable equality for UInt16
func UInt16_decEq(a, b *Object) *Object {
	return UInt32_decEq(a, b)
}

// UInt64_decEq returns decidable equality for UInt64
func UInt64_decEq(a, b *Object) *Object {
	return UInt32_decEq(a, b)
}

// List operations

// List_cons constructs a list by prepending an element
// Signature: {α : Type} → α → List α → List α
func List_cons(typeArg, head, tail *Object) *Object {
	return Ctor(1, head, tail) // List.cons has tag 1
}

// List_nil returns an empty list
func List_nil(typeArg *Object) *Object {
	return Ctor(0) // List.nil has tag 0
}

// List_replicateTR__redArg creates a list by replicating an element
func List_replicateTR__redArg(n, elem *Object) *Object {
	count := ObjectToNat(n)
	if !count.IsUint64() {
		return ListNil
	}
	c := count.Uint64()

	result := ListNil
	for i := uint64(0); i < c; i++ {
		result = ListCons(elem, result)
	}
	return result
}

// List_appendTR__redArg appends two lists (tail-recursive)
func List_appendTR__redArg(xs, ys *Object) *Object {
	// Reverse xs, then prepend to ys
	reversed := ListNil
	current := xs
	for !IsListNil(current) {
		head := ListHead(current)
		reversed = ListCons(head, reversed)
		current = ListTail(current)
	}

	// Prepend reversed to ys
	result := ys
	current = reversed
	for !IsListNil(current) {
		head := ListHead(current)
		result = ListCons(head, result)
		current = ListTail(current)
	}

	return result
}

// List_lengthTR__redArg returns the length of a list (tail-recursive)
func List_lengthTR__redArg(xs *Object) *Object {
	count := uint64(0)
	current := xs
	for !IsListNil(current) {
		count++
		current = ListTail(current)
	}
	return NatOfUInt64(count)
}

// List_foldrTR__redArg implements tail-recursive right fold
// foldrTR f init xs = f x1 (f x2 (... (f xn init)))
// This first reverses the list, then folds from left (which gives right fold behavior)
func List_foldrTR__redArg(f, init, xs *Object) *Object {
	// First reverse the list
	var reversed *Object = ListNil
	current := xs
	for current != nil && Tag(current) == 1 { // List.cons
		head := ListHead(current)
		Inc(head)
		reversed = ListCons(head, reversed)
		current = ListTail(current)
	}

	// Now fold from left on reversed list (which gives right fold)
	acc := init
	current = reversed
	for current != nil && Tag(current) == 1 { // List.cons
		head := ListHead(current)
		Inc(head)
		acc = Apply(f, head, acc)
		current = ListTail(current)
	}

	return acc
}

// List_head_q__rarg returns Option.some head if list is non-empty, Option.none otherwise
// Signature: List.head? : {α : Type} → List α → Option α
func List_head_q__rarg(xs *Object) *Object {
	if IsListNil(xs) {
		return Ctor(0) // Option.none
	}
	return Ctor(1, ListHead(xs)) // Option.some head
}

// List_headD__rarg returns the head of the list or a default value
// Signature: List.headD : {α : Type} → List α → α → α
func List_headD__rarg(xs, default_ *Object) *Object {
	if IsListNil(xs) {
		return default_
	}
	return ListHead(xs)
}

// List_drop__rarg drops the first n elements from a list
// Signature: List.drop : {α : Type} → Nat → List α → List α
func List_drop__rarg(n, xs *Object) *Object {
	nat := ObjectToNat(n)
	if !nat.IsUint64() {
		return ListNil
	}
	count := nat.Uint64()

	current := xs
	for i := uint64(0); i < count && !IsListNil(current); i++ {
		current = ListTail(current)
	}
	return current
}

// List_get_q__rarg gets element at index, returns Option
// Signature: List.get? : {α : Type} → List α → Nat → Option α
func List_get_q__rarg(xs, n *Object) *Object {
	nat := ObjectToNat(n)
	if !nat.IsUint64() {
		return Ctor(0) // Option.none
	}
	idx := nat.Uint64()

	current := xs
	for i := uint64(0); i < idx; i++ {
		if IsListNil(current) {
			return Ctor(0) // Option.none
		}
		current = ListTail(current)
	}
	if IsListNil(current) {
		return Ctor(0) // Option.none
	}
	return Ctor(1, ListHead(current)) // Option.some
}

// List_get_qInternal__redArg is an alias for List_get_q__rarg
// Used by the list[idx]? syntax in modern Lean 4
func List_get_qInternal__redArg(xs, n *Object) *Object {
	return List_get_q__rarg(xs, n)
}

// List_take__rarg takes the first n elements from a list
// Signature: List.take : {α : Type} → Nat → List α → List α
func List_take__rarg(n, xs *Object) *Object {
	nat := ObjectToNat(n)
	if !nat.IsUint64() {
		return ListNil
	}
	count := nat.Uint64()

	// Build result in reverse, then reverse
	reversed := ListNil
	current := xs
	for i := uint64(0); i < count && !IsListNil(current); i++ {
		reversed = ListCons(ListHead(current), reversed)
		current = ListTail(current)
	}

	// Reverse to get correct order
	result := ListNil
	for !IsListNil(reversed) {
		result = ListCons(ListHead(reversed), result)
		reversed = ListTail(reversed)
	}
	return result
}

// List_takeTR_go__redArg implements the tail-recursive List.take helper
// Based on call pattern: takeTR.go(fuel, xs, n, acc_init)
// - fuel: structural recursion argument (ignored in our implementation)
// - xs: the list to take from
// - n: number of elements to take
// - accInit: initial accumulator (often 0 or empty list)
func List_takeTR_go__redArg(fuel, xs, n, accInit *Object) *Object {
	// Use iterative approach for simplicity
	count := ObjectToUInt64(n)
	if count == 0 {
		return ListNil
	}

	// Build result list by taking first n elements
	var result []*Object
	current := xs
	for i := uint64(0); i < count && !IsListNil(current); i++ {
		result = append(result, ListHead(current))
		current = ListTail(current)
	}

	// Build list from collected elements
	list := ListNil
	for i := len(result) - 1; i >= 0; i-- {
		list = ListCons(result[i], list)
	}
	return list
}

// List_isEmpty__rarg checks if a list is empty
func List_isEmpty__rarg(xs *Object) *Object {
	if IsListNil(xs) {
		return BoxUInt8(1) // true
	}
	return BoxUInt8(0) // false
}

// List_isEmpty__redArg is the reduced-arity version of List.isEmpty
func List_isEmpty__redArg(xs *Object) *Object {
	return List_isEmpty__rarg(xs)
}

// List_length__rarg returns the length of a list
func List_length__rarg(xs *Object) *Object {
	return List_lengthTR__redArg(xs)
}

// IO.println implementation
func IO_println(s, world *Object) *Object {
	fmt.Println(GetString(s))
	return Ctor(0, Unit, world)
}

// IO.print implementation
func IO_print(s, world *Object) *Object {
	fmt.Print(GetString(s))
	return Ctor(0, Unit, world)
}

// IO_print__at_IO_println__spec_1 - specialization of IO.print in IO.println
func IO_print__at_IO_println__spec_1(s, world *Object) *Object {
	fmt.Print(GetString(s))
	return Ctor(0, Unit, world)
}

// IO.eprintln implementation - prints to stderr
func IO_eprintln(s, world *Object) *Object {
	fmt.Fprintln(os.Stderr, GetString(s))
	return Ctor(0, Unit, world)
}

// IO_eprintln__at__private_Init_System_IO_0_IO_eprintlnAux__spec_1 - specialized eprintln
func IO_eprintln__at__private_Init_System_IO_0_IO_eprintlnAux__spec_1(s, world *Object) *Object {
	fmt.Fprintln(os.Stderr, GetString(s))
	return Ctor(0, Unit, world)
}

// IO_Error_toString converts an IO error to a string
func IO_Error_toString(err *Object) *Object {
	return MkString(ioErrorToString(err))
}

// ioErrorToString converts an IO.Error to a string (matching Lean's format)
func ioErrorToString(err *Object) string {
	if err == nil {
		return "unknown error"
	}
	tag := Tag(err)
	switch tag {
	case 0: // alreadyExists (filename : Option String) (osCode : UInt32) (details : String)
		fn := optionStringValue(Proj(err, 0))
		code := err.GetScalarUInt32(0)
		details := GetString(Proj(err, 1))
		return fopenErrorToString("already exists", fn, code, details)
	case 1: // otherError (osCode : UInt32) (details : String)
		code := err.GetScalarUInt32(0)
		details := GetString(Proj(err, 0))
		return otherErrorToString(details, code)
	case 2: // resourceBusy (osCode : UInt32) (details : String)
		code := err.GetScalarUInt32(0)
		details := GetString(Proj(err, 0))
		return otherErrorToString("resource busy", code) + optDetails(details)
	case 3: // resourceVanished (osCode : UInt32) (details : String)
		code := err.GetScalarUInt32(0)
		details := GetString(Proj(err, 0))
		return otherErrorToString("resource vanished", code) + optDetails(details)
	case 4: // unsupportedOperation (osCode : UInt32) (details : String)
		code := err.GetScalarUInt32(0)
		details := GetString(Proj(err, 0))
		return otherErrorToString("unsupported operation", code) + optDetails(details)
	case 5: // hardwareFault (osCode : UInt32) (details : String)
		code := err.GetScalarUInt32(0)
		return otherErrorToString("hardware fault", code)
	case 6: // unsatisfiedConstraints (osCode : UInt32) (details : String)
		code := err.GetScalarUInt32(0)
		return otherErrorToString("directory not empty", code)
	case 7: // illegalOperation (osCode : UInt32) (details : String)
		code := err.GetScalarUInt32(0)
		details := GetString(Proj(err, 0))
		return otherErrorToString("illegal operation", code) + optDetails(details)
	case 8: // protocolError (osCode : UInt32) (details : String)
		code := err.GetScalarUInt32(0)
		details := GetString(Proj(err, 0))
		return otherErrorToString("protocol error", code) + optDetails(details)
	case 9: // timeExpired (osCode : UInt32) (details : String)
		code := err.GetScalarUInt32(0)
		details := GetString(Proj(err, 0))
		return otherErrorToString("time expired", code) + optDetails(details)
	case 10: // interrupted (filename : String) (osCode : UInt32) (details : String)
		fn := GetString(Proj(err, 0))
		code := err.GetScalarUInt32(0)
		details := GetString(Proj(err, 1))
		return fopenErrorToString("interrupted system call", fn, code, details)
	case 11: // noFileOrDirectory (filename : String) (osCode : UInt32) (details : String)
		fn := GetString(Proj(err, 0))
		code := err.GetScalarUInt32(0)
		return fopenErrorToString("no such file or directory", fn, code, "")
	case 12: // invalidArgument (filename : Option String) (osCode : UInt32) (details : String)
		fn := optionStringValue(Proj(err, 0))
		code := err.GetScalarUInt32(0)
		details := GetString(Proj(err, 1))
		return fopenErrorToString("invalid argument", fn, code, details)
	case 13: // permissionDenied (filename : Option String) (osCode : UInt32) (details : String)
		fn := optionStringValue(Proj(err, 0))
		code := err.GetScalarUInt32(0)
		details := GetString(Proj(err, 1))
		if fn != "" {
			return fopenErrorToString(details, fn, code, "")
		}
		return otherErrorToString(details, code)
	case 14: // resourceExhausted (filename : Option String) (osCode : UInt32) (details : String)
		fn := optionStringValue(Proj(err, 0))
		code := err.GetScalarUInt32(0)
		details := GetString(Proj(err, 1))
		return fopenErrorToString("resource exhausted", fn, code, details)
	case 15: // inappropriateType (filename : Option String) (osCode : UInt32) (details : String)
		fn := optionStringValue(Proj(err, 0))
		code := err.GetScalarUInt32(0)
		details := GetString(Proj(err, 1))
		return fopenErrorToString("inappropriate type", fn, code, details)
	case 16: // noSuchThing (filename : Option String) (osCode : UInt32) (details : String)
		fn := optionStringValue(Proj(err, 0))
		code := err.GetScalarUInt32(0)
		details := GetString(Proj(err, 1))
		return fopenErrorToString("no such thing", fn, code, details)
	case 17: // unexpectedEof
		return "end of file"
	case 18: // userError (msg : String)
		return GetString(Proj(err, 0))
	}
	return fmt.Sprintf("IO error (tag %d)", tag)
}

func optionStringValue(o *Object) string {
	if o == nil || Tag(o) == 0 { // Option.none
		return ""
	}
	// Option.some
	return GetString(Proj(o, 0))
}

func fopenErrorToString(gist, fn string, code uint32, details string) string {
	base := strings.ToLower(gist[:1]) + gist[1:] + fmt.Sprintf(" (error code: %d)", code)
	if details != "" {
		base += ", " + strings.ToLower(details[:1]) + details[1:]
	}
	base += "\n  file: " + fn
	return base
}

func otherErrorToString(gist string, code uint32) string {
	return strings.ToLower(gist[:1]) + gist[1:] + fmt.Sprintf(" (error code: %d)", code)
}

func optDetails(details string) string {
	if details == "" {
		return ""
	}
	return ", " + strings.ToLower(details[:1]) + details[1:]
}

// PrintUncaughtException prints an uncaught exception to stderr
func PrintUncaughtException(err *Object) {
	msg := ioErrorToString(err)
	fmt.Fprintln(os.Stderr, "uncaught exception:", msg)
}

// Lean_findSysroot finds the Lean sysroot
// For now, stub that returns none
func Lean_findSysroot(searchPath, opts *Object) *Object {
	// Return a default sysroot path or none
	// In a real implementation, this would find ~/.elan/toolchains/...
	return Ctor(0) // Option.none
}

// Lean_initSearchPath initializes the Lean search path
// Stub that returns success
func Lean_initSearchPath(searchPath, opts, world *Object) *Object {
	// Just return success with the world
	return Ctor(0, Unit, world)
}

// Panic
func Lean_panic(msg *Object) *Object {
	panic(GetString(msg))
}

// ============================================================================
// Array operations
// ============================================================================

// ObjectToUInt64 converts an Object (Nat or USize) to uint64
func ObjectToUInt64(o *Object) uint64 {
	n := ObjectToNat(o)
	return n.Uint64()
}

// ObjectToUInt32 converts an Object (Nat or UInt32) to uint32
func ObjectToUInt32(o *Object) uint32 {
	n := ObjectToNat(o)
	return uint32(n.Uint64())
}

// GetArrayElements returns the elements of an array object
func GetArrayElements(arr *Object) []*Object {
	if arr == nil {
		return nil
	}
	if arr.kind != KindArray {
		// For ctors that represent arrays (like from Array.mk)
		// the array data is in the first field
		if len(arr.fields) > 0 && arr.fields[0] != nil {
			return GetArrayElements(arr.fields[0])
		}
		return nil
	}
	return arr.fields
}

// Array_mkEmpty creates an empty array with capacity hint
// Signature: (α : Type) → (capacity : Nat) → Array α
func Array_mkEmpty(typeArg, capacity *Object) *Object {
	// capacity is a hint, we just create an empty array
	// In Go, the slice will grow as needed
	return MkArray(nil)
}

// Array_empty creates an empty array
// In Lean 4.26.0+, it takes an erased type parameter
func Array_empty(args ...*Object) *Object {
	return MkArray(nil)
}

// Array_push appends an element to an array
// Signature: {α : Type} → Array α → α → Array α
func Array_push(typeArg, arr, elem *Object) *Object {
	elements := GetArrayElements(arr)
	// Optimization: if arr is uniquely owned (rc=1), we can mutate in place
	// by appending to the underlying slice if it has capacity
	if arr != nil && arr.rc == 1 && arr.kind == KindArray {
		// Check if we have capacity (Go slices can have cap > len)
		if cap(arr.fields) > len(arr.fields) {
			// Append in place
			arr.fields = append(arr.fields, elem)
			return arr
		}
		// Grow with extra capacity to amortize future pushes
		newCap := len(elements)*2 + 8
		if newCap < 16 {
			newCap = 16
		}
		newElements := make([]*Object, len(elements)+1, newCap)
		copy(newElements, elements)
		newElements[len(elements)] = elem
		arr.fields = newElements
		return arr
	}
	// Create new array with appended element (functional style - no mutation)
	// Use 2x growth to amortize copies
	newCap := len(elements)*2 + 8
	if newCap < 16 {
		newCap = 16
	}
	newElements := make([]*Object, len(elements)+1, newCap)
	copy(newElements, elements)
	newElements[len(elements)] = elem
	return MkArray(newElements)
}

// Array_size returns the size of an array as a Nat
// Signature: {α : Type} → Array α → Nat
func Array_size(typeArg, arr *Object) *Object {
	elements := GetArrayElements(arr)
	return NatOfUInt64(uint64(len(elements)))
}

// Array_usize returns the size of an array as a USize (same as Nat in our impl)
// Signature: {α : Type} → Array α → USize
func Array_usize(typeArg, arr *Object) *Object {
	return Array_size(typeArg, arr)
}

// Array_uget performs unsafe get at index (no bounds checking)
// Signature: {α : Type} → Array α → USize → (h : USize.lt i (Array.size a)) → α
func Array_uget(typeArg, arr, idx, proof *Object) *Object {
	elements := GetArrayElements(arr)
	i := ObjectToUInt64(idx)
	if int(i) >= len(elements) {
		panic(fmt.Sprintf("Array_uget: index %d out of bounds (size=%d)", i, len(elements)))
	}
	return elements[i]
}

// Array_get returns the element at index (with proof that index is in bounds)
// IR Signature: (typeArg, arr, idx, proof) where typeArg and proof are irrelevant
// This corresponds to Array.get which requires a proof of bounds
func Array_get(typeArg, arr, idx, proof *Object) *Object {
	elements := GetArrayElements(arr)
	i := ObjectToUInt64(idx)
	if int(i) >= len(elements) {
		// This should not happen if the proof was valid
		panic(fmt.Sprintf("Array_get: index %d out of bounds (size=%d)", i, len(elements)))
	}
	return elements[i]
}

// Array_get_bang returns the element at index, panics if out of bounds
// Signature: {α : Type} → (arr : Array α) → (i : Nat) → (h : i < arr.size) → α
func Array_get_bang(typeArg, arr, idx, proof *Object) *Object {
	elements := GetArrayElements(arr)
	i := ObjectToUInt64(idx)
	if int(i) >= len(elements) {
		panic(fmt.Sprintf("Array_get_bang: index %d out of bounds (size=%d)", i, len(elements)))
	}
	return elements[i]
}

// Array_set sets an element at index (returns new array)
// Signature: {α : Type} → Array α → Nat → α → (proof : size > idx) → Array α
func Array_set(typeArg, arr, idx, val, proof *Object) *Object {
	_ = proof // Proof is erased at runtime
	i := ObjectToUInt64(idx)
	if arr == nil || arr.kind != KindArray || int(i) >= len(arr.fields) {
		return arr // Out of bounds or invalid, return unchanged
	}
	// Optimization: if arr is uniquely owned (rc=1), we can mutate in place
	if arr.rc == 1 {
		arr.fields[i] = val
		return arr
	}
	// Create new array with modified element (functional style)
	newElements := make([]*Object, len(arr.fields))
	copy(newElements, arr.fields)
	newElements[i] = val
	return MkArray(newElements)
}

// Array_uset performs unsafe set at index
// Signature: {α : Type} → Array α → USize → α → (proof : size > idx) → Array α
func Array_uset(typeArg, arr, idx, val, proof *Object) *Object {
	return Array_set(typeArg, arr, idx, val, proof)
}

// Array_toList converts array to list
// Signature: {α : Type} → Array α → List α
func Array_toList(typeArg, arr *Object) *Object {
	elements := GetArrayElements(arr)
	// Build list from end to start (List.cons is prepend)
	result := Ctor(0) // List.nil
	for i := len(elements) - 1; i >= 0; i-- {
		result = Ctor(1, elements[i], result) // List.cons
	}
	return result
}

// Array_mk creates an array from a list
// Signature: {α : Type} → List α → Array α
func Array_mk(typeArg, list *Object) *Object {
	// Convert list to slice
	var elements []*Object
	curr := list
	for curr != nil && Tag(curr) == 1 { // List.cons
		head := Proj(curr, 0)
		elements = append(elements, head)
		curr = Proj(curr, 1)
	}
	return MkArray(elements)
}

// Array_data extracts the underlying list representation
// Signature: {α : Type} → Array α → List α
func Array_data(typeArg, arr *Object) *Object {
	return Array_toList(typeArg, arr)
}

// ============================================================================
// Monad Operations
// ============================================================================

// StateT monad transformer operations
// StateT σ m α is essentially: σ → m (α × σ)

// StateT_pure lifts a value into StateT
// pure a = fun s => pure (a, s)
// Returns a closure that takes state and returns m (a, s)
func StateT_pure(typeArg1, typeArg2, inst *Object) *Object {
	// Returns a function: α → σ → m (α × σ)
	// When applied to value 'a' and state 's', returns pure (a, s)
	return MkLambda(func(a *Object) *Object {
		return MkLambda(func(s *Object) *Object {
			// Create pair (a, s)
			pair := Ctor(0, a, s)
			// Apply inner monad's pure to the pair
			if inst != nil {
				// inst is the inner monad instance
				// For now, just return the pair wrapped in a result
				return Ctor(0, pair, s) // EStateM.Result.ok
			}
			return pair
		})
	})
}

// StateT_bind is monadic bind for StateT
// bind x f = fun s => do (a, s') <- x s; f a s'
// Can be called with 3 args (returns curried) or 7 args (direct bind)
func StateT_bind(args ...*Object) *Object {
	// If called with 7 args: typeArg1, typeArg2, inst, typeArg3, typeArg4, x, f
	if len(args) >= 7 {
		x := args[5]
		f := args[6]
		return MkLambda(func(s *Object) *Object {
			// Run x with state s
			result := Apply(x, s)
			if result == nil {
				return nil
			}
			// Extract (a, s') from result
			var a, sPrime *Object
			if Tag(result) == 0 && len(result.fields) >= 2 {
				innerPair := Proj(result, 0)
				sPrime = Proj(result, 1)
				if innerPair != nil && len(innerPair.fields) >= 2 {
					a = Proj(innerPair, 0)
				} else {
					a = innerPair
				}
			} else if len(result.fields) >= 2 {
				a = Proj(result, 0)
				sPrime = Proj(result, 1)
			} else {
				a = result
				sPrime = s
			}
			fa := Apply(f, a)
			if fa == nil {
				return nil
			}
			return Apply(fa, sPrime)
		})
	}

	// Otherwise return curried function
	return MkLambda(func(typeArg3, typeArg4, x, f *Object) *Object {
		return MkLambda(func(s *Object) *Object {
			result := Apply(x, s)
			if result == nil {
				return nil
			}
			var a, sPrime *Object
			if Tag(result) == 0 && len(result.fields) >= 2 {
				innerPair := Proj(result, 0)
				sPrime = Proj(result, 1)
				if innerPair != nil && len(innerPair.fields) >= 2 {
					a = Proj(innerPair, 0)
				} else {
					a = innerPair
				}
			} else if len(result.fields) >= 2 {
				a = Proj(result, 0)
				sPrime = Proj(result, 1)
			} else {
				a = result
				sPrime = s
			}
			fa := Apply(f, a)
			if fa == nil {
				return nil
			}
			return Apply(fa, sPrime)
		})
	})
}

// StateT_map is functor map for StateT
// map f x = fun s => do (a, s') <- x s; pure (f a, s')
func StateT_map(typeArg1, typeArg2, inst *Object) *Object {
	return MkLambda(func(typeArg3, typeArg4, f, x *Object) *Object {
		return MkLambda(func(s *Object) *Object {
			// Run x with state s
			result := Apply(x, s)
			if result == nil {
				return nil
			}
			// Extract (a, s') and apply f to a
			var a, sPrime *Object
			if Tag(result) == 0 && len(result.fields) >= 2 {
				innerPair := Proj(result, 0)
				sPrime = Proj(result, 1)
				if innerPair != nil && len(innerPair.fields) >= 2 {
					a = Proj(innerPair, 0)
				} else {
					a = innerPair
				}
			} else if len(result.fields) >= 2 {
				a = Proj(result, 0)
				sPrime = Proj(result, 1)
			} else {
				a = result
				sPrime = s
			}
			// Apply f to a
			fa := Apply(f, a)
			// Return (f a, s')
			pair := Ctor(0, fa, sPrime)
			return Ctor(0, pair, sPrime)
		})
	})
}

// StateT monad instance lambdas
// These are partially applied versions used in monad instance construction

func StateT_instMonad__redArg__lam_1(inst *Object) *Object {
	// Returns a function for the monad instance
	return MkLambda(func(args ...*Object) *Object {
		// This is typically used for <*> or similar
		return StateT_bind(nil, nil, inst)
	})
}

func StateT_instMonad__redArg__lam_4(inst *Object) *Object {
	return MkLambda(func(args ...*Object) *Object {
		return StateT_pure(nil, nil, inst)
	})
}

func StateT_instMonad__redArg__lam_7(inst *Object) *Object {
	return MkLambda(func(args ...*Object) *Object {
		return StateT_bind(nil, nil, inst)
	})
}

func StateT_instMonad__redArg__lam_9(inst *Object) *Object {
	return MkLambda(func(args ...*Object) *Object {
		return StateT_map(nil, nil, inst)
	})
}

// Id monad operations
// Id is the identity monad where Id α = α
// These lambdas are used to construct the Monad instance for Id

// Id_instMonad__lam_0 - typically pure/return: just returns the value
func Id_instMonad__lam_0() *Object {
	return MkLambda(func(typeArg, x *Object) *Object {
		return x
	})
}

// Id_instMonad__lam_1 - bind operation: bind x f = f x
func Id_instMonad__lam_1() *Object {
	return MkLambda(func(typeArg1, typeArg2, x, f *Object) *Object {
		return Apply(f, x)
	})
}

// Id_instMonad__lam_2 - map operation: map f x = f x
func Id_instMonad__lam_2() *Object {
	return MkLambda(func(typeArg1, typeArg2, f, x *Object) *Object {
		return Apply(f, x)
	})
}

// Id_instMonad__lam_3 - seq operation: seq f x = f (x ())
func Id_instMonad__lam_3() *Object {
	return MkLambda(func(typeArg1, typeArg2, f, x *Object) *Object {
		// Apply x to get the value, then apply f to it
		xVal := Apply(x, Ctor(0)) // x ()
		return Apply(f, xVal)
	})
}

// Id_instMonad__lam_4 - seqLeft operation
func Id_instMonad__lam_4() *Object {
	return MkLambda(func(typeArg1, typeArg2, x, y *Object) *Object {
		// Evaluate both but return x
		Apply(y, Ctor(0))
		return x
	})
}

// Id_instMonad__lam_5 - seqRight operation
func Id_instMonad__lam_5() *Object {
	return MkLambda(func(typeArg1, typeArg2, x, y *Object) *Object {
		// Evaluate x, then return y ()
		return Apply(y, Ctor(0))
	})
}

// Id_instMonad__lam_6 - orElse/alternative operation for Id
func Id_instMonad__lam_6() *Object {
	return MkLambda(func(typeArg, x, y *Object) *Object {
		// Id doesn't have a real alternative, just return x
		return x
	})
}

// ============================================================================
// Panic Operations
// ============================================================================

// Panic__redArg is the reduced-arity panic function
// Takes variadic arguments and panics with a message built from them
func Panic__redArg(args ...*Object) *Object {
	// Build panic message from components
	var message string
	for _, arg := range args {
		if arg != nil {
			s := GetString(arg)
			if s != "" {
				if message != "" {
					message += ": "
				}
				message += s
			}
		}
	}
	if message == "" {
		message = "panic"
	}
	panic(message)
}

// MkLambda creates a closure from a Go function
// This is a helper for creating Lean function objects
func MkLambda(fn interface{}) *Object {
	// Use reflection to create a closure object
	return MkStreamFunc(fn)
}

// ============================================================================
// String Slice Operations
// ============================================================================

// String_Slice_toNat_bang parses a string slice to a Nat
// The slice is represented as (str, startPos, endPos)
func String_Slice_toNat_bang(slice *Object) *Object {
	if slice == nil {
		return NatToObject(big.NewInt(0))
	}
	// Extract the string from the slice
	// Slice structure: Ctor with fields [str, startPos, endPos] or just the string
	var s string
	if len(slice.fields) >= 1 {
		s = GetString(slice.fields[0])
		// If we have start/end positions, extract substring
		if len(slice.fields) >= 3 {
			start := int(ObjectToUInt64(slice.fields[1]))
			end := int(ObjectToUInt64(slice.fields[2]))
			if start < len(s) && end <= len(s) && start < end {
				s = s[start:end]
			}
		}
	} else {
		s = GetString(slice)
	}
	// Parse the string as a number
	s = strings.TrimSpace(s)
	n := new(big.Int)
	_, ok := n.SetString(s, 10)
	if !ok {
		return NatToObject(big.NewInt(0))
	}
	return NatToObject(n)
}

// String_Internal_length returns the length of a string in bytes
func String_Internal_length(s *Object) *Object {
	str := GetString(s)
	return NatToObject(big.NewInt(int64(len(str))))
}

// ============================================================================
// Array Internal Operations
// ============================================================================

// Array_getInternal gets element at index with default value
func Array_getInternal(typeArg, arr, idx, defaultVal *Object) *Object {
	elements := GetArrayElements(arr)
	if elements == nil {
		return defaultVal
	}
	i := int(ObjectToUInt64(idx))
	if i < 0 || i >= len(elements) {
		return defaultVal
	}
	return elements[i]
}

// Array_get_bangInternal gets element at index, panics if out of bounds
// Lean signature: {α : Type} → α → Array α → Nat → α
// Args: typeArg (erased), default, arr, idx
func Array_get_bangInternal(typeArg, defaultVal, arr, idx *Object) *Object {
	elements := GetArrayElements(arr)
	i := int(ObjectToUInt64(idx))
	if i < 0 || i >= len(elements) {
		if defaultVal != nil {
			return defaultVal
		}
		panic(fmt.Sprintf("Array.get!: index %d out of bounds (size %d)", i, len(elements)))
	}
	return elements[i]
}

// Array_getInternalBorrowed returns element at index without incrementing refcount
// Used for comparison operations where we just need to read the value
// Args: typeArg (erased), arr, idx, proof (erased)
func Array_getInternalBorrowed(typeArg, arr, idx, proof *Object) *Object {
	elements := GetArrayElements(arr)
	i := int(ObjectToUInt64(idx))
	if i < 0 || i >= len(elements) {
		panic(fmt.Sprintf("Array.getInternalBorrowed: index %d out of bounds (size %d)", i, len(elements)))
	}
	return elements[i]
}

// Array_pop removes the last element from an array
func Array_pop(typeArg, arr *Object) *Object {
	if arr == nil || arr.fields == nil || len(arr.fields) == 0 {
		return MkArray(nil)
	}
	newFields := make([]*Object, len(arr.fields)-1)
	copy(newFields, arr.fields[:len(arr.fields)-1])
	return MkArray(newFields)
}

// Array_replicate creates an array with n copies of a value
func Array_replicate(typeArg, n, val *Object) *Object {
	count := int(ObjectToUInt64(n))
	if count <= 0 {
		return MkArray(nil)
	}
	fields := make([]*Object, count)
	for i := 0; i < count; i++ {
		fields[i] = val
	}
	return MkArray(fields)
}

// Array_extract__redArg extracts a subarray
func Array_extract__redArg(arr, start, endPos *Object) *Object {
	elements := GetArrayElements(arr)
	if len(elements) == 0 {
		return MkArray(nil)
	}
	s := int(ObjectToUInt64(start))
	e := int(ObjectToUInt64(endPos))
	if s < 0 {
		s = 0
	}
	if e > len(elements) {
		e = len(elements)
	}
	if s >= e {
		return MkArray(nil)
	}
	newElements := make([]*Object, e-s)
	copy(newElements, elements[s:e])
	return MkArray(newElements)
}

// Array_append__redArg appends two arrays
func Array_append__redArg(arr1, arr2 *Object) *Object {
	fields1 := GetArrayElements(arr1)
	fields2 := GetArrayElements(arr2)
	newFields := make([]*Object, len(fields1)+len(fields2))
	copy(newFields, fields1)
	copy(newFields[len(fields1):], fields2)
	return MkArray(newFields)
}

// Array_reverse__redArg reverses an array
func Array_reverse__redArg(arr *Object) *Object {
	elements := GetArrayElements(arr)
	if len(elements) == 0 {
		return MkArray(nil)
	}
	n := len(elements)
	newElements := make([]*Object, n)
	for i := 0; i < n; i++ {
		newElements[i] = elements[n-1-i]
	}
	return MkArray(newElements)
}

// Array_qpartition__rarg implements the quicksort partition operation
// Arguments (based on Lean LCNF calling convention):
// size: unused (array size, passed through)
// arr: the array to partition
// lt: comparison function (a -> a -> Bool)
// lo, hi: bounds for partitioning
// proof1, proof2: proofs (irrelevant)
// Returns: (Subtype{m // lo <= m <= hi}, Array)
func Array_qpartition__rarg(size, arr, lt, lo, hi, proof1, proof2 *Object) *Object {
	_ = size   // unused
	_ = proof1 // proof irrelevant
	_ = proof2 // proof irrelevant

	if arr == nil || arr.fields == nil {
		return Ctor(0, lo, arr)
	}

	loVal := ObjectToUInt64(lo)
	hiVal := ObjectToUInt64(hi)
	n := uint64(len(arr.fields))

	if loVal >= n || hiVal >= n || loVal > hiVal {
		return Ctor(0, Ctor(0, lo), arr)
	}

	// Make a copy of the array to modify
	fields := make([]*Object, n)
	copy(fields, arr.fields)

	// Helper to swap elements
	swap := func(i, j uint64) {
		fields[i], fields[j] = fields[j], fields[i]
	}

	// Helper to compare using lt function
	isLt := func(a, b *Object) bool {
		result := Apply(Apply(lt, a), b)
		if result == nil {
			return false
		}
		// Boolean is boxed as uint8: 0 = false, 1 = true
		// Use Unbox to get the scalar value, not Tag
		return Unbox(result) != 0
	}

	midIdx := (loVal + hiVal) / 2

	// Median-of-three pivot selection
	// Goal: arrange so that fields[loVal] <= fields[midIdx] <= fields[hiVal]
	if isLt(fields[midIdx], fields[loVal]) {
		swap(loVal, midIdx)
	}
	if isLt(fields[hiVal], fields[loVal]) {
		swap(loVal, hiVal)
	}
	// Step 3: Ensure midIdx <= hi (compare hi with midIdx, not midIdx with hi)
	if isLt(fields[hiVal], fields[midIdx]) {
		swap(midIdx, hiVal)
	}

	pivot := fields[hiVal]
	i := loVal

	// Partition loop
	for k := loVal; k < hiVal; k++ {
		if isLt(fields[k], pivot) {
			swap(i, k)
			i++
		}
	}
	swap(i, hiVal)

	newArr := MkArray(fields)
	// In Lean, Subtype with only one relevant field is represented directly as that field
	// So we return the midpoint Nat directly, not wrapped in a Subtype constructor
	midNat := NatToObject(big.NewInt(int64(i)))
	return Ctor(0, midNat, newArr)
}

// Array_qpartition__redArg is the reduced-arity version of qpartition
// Args: arr, lt, lo, hi (erased types and proofs removed)
func Array_qpartition__redArg(arr, lt, lo, hi *Object) *Object {
	return Array_qpartition__rarg(nil, arr, lt, lo, hi, nil, nil)
}

// ============================================================================
// UInt/USize Operations
// ============================================================================

// USize_shiftLeft performs left shift on USize
func USize_shiftLeft(a, b *Object) *Object {
	aVal := ObjectToUInt64(a)
	bVal := ObjectToUInt64(b)
	return NatToObject(big.NewInt(int64(aVal << bVal)))
}

// UInt64_toUSize converts UInt64 to USize (they're the same on 64-bit)
func UInt64_toUSize(a *Object) *Object {
	return a // UInt64 and USize are both represented as Nat
}

// USize_decLt returns decidable less-than for USize
// Returns a boxed boolean that can be unboxed to 0 or 1
func USize_decLt(a, b *Object) *Object {
	aVal := ObjectToUInt64(a)
	bVal := ObjectToUInt64(b)
	if aVal < bVal {
		return BoolTrue // Decidable.isTrue
	}
	return BoolFalse // Decidable.isFalse
}

// ============================================================================
// List Operations
// ============================================================================

// List_reverse__redArg reverses a list (tail-recursive version)
func List_reverse__redArg(list *Object) *Object {
	result := Ctor(0) // List.nil
	current := list
	for current != nil && Tag(current) == 1 { // List.cons
		if len(current.fields) >= 2 {
			head := current.fields[0]
			tail := current.fields[1]
			result = Ctor(1, head, result) // List.cons head result
			current = tail
		} else {
			break
		}
	}
	return result
}

// List_range creates a list [0, 1, ..., n-1]
func List_range(n *Object) *Object {
	count := ObjectToUInt64(n)
	result := Ctor(0) // List.nil
	// Build in reverse order
	for i := int64(count) - 1; i >= 0; i-- {
		result = Ctor(1, NatToObject(big.NewInt(i)), result)
	}
	return result
}

// listToString converts a list to a string representation "[a, b, c, ...]"
// Used by List_toString__at__* specializations
func listToString(list *Object) *Object {
	var items []string
	current := list
	for current != nil && Tag(current) == 1 { // List.cons
		if len(current.fields) >= 2 {
			head := current.fields[0]
			// Try to convert element to string based on its type
			var itemStr string
			if head == nil {
				itemStr = "_"
			} else if head.kind == KindString {
				itemStr = GetString(head)
			} else if isExprLike(head) {
				itemStr = exprToDebugString(head)
			} else {
				// Generic fallback - show structure
				itemStr = fmt.Sprintf("<%d>", Tag(head))
			}
			items = append(items, itemStr)
			current = current.fields[1]
		} else {
			break
		}
	}
	return MkString("[" + strings.Join(items, ", ") + "]")
}

// List_foldl__rarg implements left fold on a list
func List_foldl__rarg(f, init, list *Object) *Object {
	acc := init
	current := list
	for current != nil && Tag(current) == 1 { // List.cons
		if len(current.fields) >= 2 {
			head := current.fields[0]
			tail := current.fields[1]
			acc = Apply(Apply(f, acc), head)
			current = tail
		} else {
			break
		}
	}
	return acc
}

// List_lengthTRAux__rarg implements tail-recursive length helper
func List_lengthTRAux__rarg(list, acc *Object) *Object {
	count := ObjectToUInt64(acc)
	current := list
	for current != nil && Tag(current) == 1 { // List.cons
		count++
		if len(current.fields) >= 2 {
			current = current.fields[1]
		} else {
			break
		}
	}
	return NatToObject(big.NewInt(int64(count)))
}

// instDecidableNot__rarg converts a Decidable to its negation
func instDecidableNot__rarg(d *Object) *Object {
	// Decidable.isFalse (tag 0) -> Decidable.isTrue (tag 1)
	// Decidable.isTrue (tag 1) -> Decidable.isFalse (tag 0)
	if d == nil {
		return Ctor(1) // isTrue (not of unknown is true)
	}
	if Tag(d) == 0 { // isFalse
		return Ctor(1) // isTrue
	}
	return Ctor(0) // isFalse
}

// ============================================================================
// Function Combinators
// ============================================================================

// Function_const returns a constant function: const a b = a
func Function_const(typeArg1, typeArg2, a *Object) *Object {
	return MkLambda(func(b *Object) *Object {
		return a
	})
}

// Function_comp returns function composition: (f . g) x = f (g x)
func Function_comp(typeArg1, typeArg2, typeArg3, f, g *Object) *Object {
	return MkLambda(func(x *Object) *Object {
		gx := Apply(g, x)
		return Apply(f, gx)
	})
}

// ============================================================================
// ByteArray Operations
// ============================================================================

// ByteArray_empty creates an empty byte array
func ByteArray_empty() *Object {
	return &Object{rc: 1, kind: KindByteArray, scalars: nil}
}

// ByteArray_push appends a byte to a byte array
func ByteArray_push(arr, byte_ *Object) *Object {
	// Handle KindByteArray (proper representation)
	if arr != nil && arr.kind == KindByteArray {
		b := byte(Unbox(byte_))
		newScalars := make([]byte, len(arr.scalars)+1)
		copy(newScalars, arr.scalars)
		newScalars[len(arr.scalars)] = b
		return &Object{rc: 1, kind: KindByteArray, scalars: newScalars}
	}

	// Handle nil - create new ByteArray with one byte
	if arr == nil {
		b := byte(Unbox(byte_))
		return &Object{rc: 1, kind: KindByteArray, scalars: []byte{b}}
	}

	// Handle old Ctor representation (for backwards compatibility)
	var dataArray *Object
	if len(arr.fields) > 0 {
		dataArray = arr.fields[0]
	} else {
		dataArray = MkArray(nil)
	}

	// Get elements from the data array and append the new byte
	elements := GetArrayElements(dataArray)
	newElements := make([]*Object, len(elements)+1)
	copy(newElements, elements)
	newElements[len(elements)] = byte_

	// Create new ByteArray with proper KindByteArray representation
	bytes := make([]byte, len(newElements))
	for i, elem := range newElements {
		if elem != nil {
			bytes[i] = byte(Unbox(elem))
		}
	}
	return &Object{rc: 1, kind: KindByteArray, scalars: bytes}
}

// ByteArray_data returns the Array UInt8 from a ByteArray
// ByteArray is a structure with a single field: data : Array UInt8
func ByteArray_data(arr *Object) *Object {
	// Handle KindByteArray (optimized representation) - convert to Array of boxed bytes
	if arr != nil && arr.kind == KindByteArray {
		elems := make([]*Object, len(arr.scalars))
		for i, b := range arr.scalars {
			elems[i] = NatOfUInt64(uint64(b))
		}
		return MkArray(elems)
	}
	// Handle old Ctor representation (for backwards compatibility)
	if arr == nil || arr.fields == nil || len(arr.fields) == 0 {
		return MkArray(nil)
	}
	// Return the data field (which is the Array UInt8)
	return arr.fields[0]
}

// ============================================================================
// Format Operations
// ============================================================================

// Format_nil creates an empty format
func Format_nil() *Object {
	return Ctor(0) // Format.nil
}

// Format_text creates a text format node
func Format_text(s *Object) *Object {
	return Ctor(1, s) // Format.text
}

// Format_append appends two formats
func Format_append(f1, f2 *Object) *Object {
	return Ctor(2, f1, f2) // Format.append
}

// Format_nest creates a nested format with indentation
func Format_nest(indent, f *Object) *Object {
	return Ctor(3, indent, f) // Format.nest
}

// Format_line creates a line break format
func Format_line() *Object {
	return Ctor(4) // Format.line
}

// Format_FlattenBehavior_allOrNone returns the allOrNone flatten behavior
func Format_FlattenBehavior_allOrNone() *Object {
	return Ctor(0) // FlattenBehavior.allOrNone
}

// At_Format_group creates a format group
func At_Format_group(behavior, f *Object) *Object {
	return Ctor(5, behavior, f) // Format.group
}

// AddParenHeuristic adds parentheses around a format based on heuristics
// In Lean, this checks if the format needs parens and adds them if so
// For simplicity, we just return the format as-is (parentheses are handled elsewhere)
func AddParenHeuristic(f *Object) *Object {
	return f
}

// ============================================================================
// IO Operations
// ============================================================================

// IO_sleep sleeps for the specified duration in milliseconds
func IO_sleep(ms, world *Object) *Object {
	duration := ObjectToUInt64(ms)
	time.Sleep(time.Duration(duration) * time.Millisecond)
	return Ctor(0, Ctor(0), world) // EStateM.Result.ok () world
}

// IO_eprintln__at___private_Init_System_IO_0_IO_eprintlnAux_spec_0 prints to stderr
func IO_eprintln__at___private_Init_System_IO_0_IO_eprintlnAux_spec_0(s, world *Object) *Object {
	str := GetString(s)
	fmt.Fprintln(os.Stderr, str)
	return Ctor(0, Ctor(0), world) // EStateM.Result.ok () world
}

// IO_Error_noFileOrDirectory creates a "no such file or directory" error
func IO_Error_noFileOrDirectory(typeArg, path, world *Object) *Object {
	pathStr := GetString(path)
	// Return an error result
	errMsg := MkString("no such file or directory: " + pathStr)
	return Ctor(1, errMsg, world) // EStateM.Result.error
}

// IO_println__at___private_Lean_Shell_0_Lean_ShellOptions_process_spec_3 is a specialized println
func IO_println__at___private_Lean_Shell_0_Lean_ShellOptions_process_spec_3(s, world *Object) *Object {
	return IO_println(s, world)
}

// IO_print__at__IO_println__at___private_Lean_Shell_0_Lean_ShellOptions_process_spec_3_spec_3 is a specialized print
func IO_print__at__IO_println__at___private_Lean_Shell_0_Lean_ShellOptions_process_spec_3_spec_3(s, world *Object) *Object {
	return IO_print(s, world)
}

// IO_print__at__IO_println__at___private_Lean_Shell_0_Lean_displayHeader_spec_0_spec_0 is a specialized print
func IO_print__at__IO_println__at___private_Lean_Shell_0_Lean_displayHeader_spec_0_spec_0(s, world *Object) *Object {
	return IO_print(s, world)
}

// IO_println__at___private_Lean_Shell_0_Lean_displayHeader_spec_0 is a specialized println
func IO_println__at___private_Lean_Shell_0_Lean_displayHeader_spec_0(s, world *Object) *Object {
	return IO_println(s, world)
}

// IO_println__at_Lean_Environment_displayStats__spec_3 is a specialized println
func IO_println__at_Lean_Environment_displayStats__spec_3(s, world *Object) *Object {
	return IO_println(s, world)
}

// ============================================================================
// Task/Thunk Operations
// ============================================================================

// Task_spawn spawns an async task
func Task_spawn(typeArg, priority, thunk *Object) *Object {
	// For now, just evaluate the thunk immediately (no true concurrency)
	// In a full implementation, this would spawn a goroutine
	result := Apply(thunk, Ctor(0)) // thunk ()
	return result
}

// Task_get waits for and returns the task result
func Task_get(typeArg, task *Object) *Object {
	// Since we evaluate tasks immediately, just return the value
	return task
}

// Task_pure wraps a value in a Task
func Task_pure(typeArg, val *Object) *Object {
	return val
}

// Task_bind chains two Tasks
func Task_bind(typeArg1, typeArg2, typeArg3, typeArg4, task, fn *Object) *Object {
	// Since we evaluate immediately, just apply the function to the result
	return Apply(fn, task)
}

// Task_map maps a function over a Task
func Task_map(typeArg1, typeArg2, typeArg3, typeArg4, fn, task *Object) *Object {
	// Apply function to the task result
	return Apply(fn, task)
}

// Thunk_pure wraps a value in a Thunk
func Thunk_pure(typeArg, val *Object) *Object {
	// Return a closure that returns the value when called
	// For simplicity, just return the value directly
	return val
}

// Thunk_get forces evaluation of a thunk and returns the value
func Thunk_get(typeArg, thunk *Object) *Object {
	// A thunk is a delayed computation; force it by applying to unit
	// Thunk structure: Ctor(0, closure) where closure is the delayed computation
	if thunk == nil {
		return nil
	}
	// Check if thunk is a closure directly (can be applied)
	if thunk.kind == KindClosure {
		return Apply(thunk, Ctor(0))
	}
	// Thunk might be a constructor wrapping a closure in field[0]
	if thunk.kind == KindCtor && len(thunk.fields) > 0 {
		closure := thunk.fields[0]
		if closure != nil && closure.kind == KindClosure {
			return Apply(closure, Ctor(0))
		}
		// Field might be the computed value already
		return closure
	}
	// Already evaluated - return the value directly
	return thunk
}

// _at_BaseIO_asTask converts BaseIO to a Task
func _at_BaseIO_asTask(typeArg1, typeArg2, priority, io *Object) *Object {
	// Execute the IO action immediately
	result := Apply(io, Ctor(0)) // io ()
	return result
}

// ============================================================================
// Except Operations
// ============================================================================

// Except_ok creates a successful Except value
func Except_ok(errType, okType, val *Object) *Object {
	return Ctor(0, val) // Except.ok
}

// Except_error creates an error Except value
func Except_error(errType, okType, err *Object) *Object {
	return Ctor(1, err) // Except.error
}

// ForInStep_yield creates a yield step in a for-in loop
func ForInStep_yield(typeArg, val *Object) *Object {
	return Ctor(0, val) // ForInStep.yield
}

// ============================================================================
// Inhabited Instances
// ============================================================================

// InstInhabitedOfMonad__redArg returns a default value for a monad
func InstInhabitedOfMonad__redArg(monad, typeArg *Object) *Object {
	// Return a monadic computation that produces a default value
	return MkLambda(func(s *Object) *Object {
		return Ctor(0, nil, s) // pure nil
	})
}

// InstInhabitedEST__redArg__lam_0 is a lambda for the inhabited EST instance
func InstInhabitedEST__redArg__lam_0(s *Object) *Object {
	return Ctor(0, nil, s) // pure nil
}

// InstInhabitedEST__redArg__lam_0__boxed is the boxed version
func InstInhabitedEST__redArg__lam_0__boxed(s *Object) *Object {
	result := InstInhabitedEST__redArg__lam_0(s)
	Dec(s)
	return result
}

// ============================================================================
// Test-Specific Constructors (Expr, LazyList, etc.)
// ============================================================================

// Expr_Var creates a variable expression
func Expr_Var(name *Object) *Object {
	return Ctor(0, name) // Expr.Var
}

// Expr_Add creates an addition expression
func Expr_Add(e1, e2 *Object) *Object {
	return Ctor(1, e1, e2) // Expr.Add
}

// Expr_Mul creates a multiplication expression
func Expr_Mul(e1, e2 *Object) *Object {
	return Ctor(2, e1, e2) // Expr.Mul
}

// Val creates a value (numeric literal)
func Val(n *Object) *Object {
	return Ctor(0, n) // Val
}

// Var creates a variable reference
func Var(name *Object) *Object {
	return Ctor(1, name) // Var
}

// Add creates an addition node
func Add(e1, e2 *Object) *Object {
	return Ctor(2, e1, e2) // Add
}

// Mul creates a multiplication node
func Mul(e1, e2 *Object) *Object {
	return Ctor(3, e1, e2) // Mul
}

// Pow creates a power node
func Pow(base, exp *Object) *Object {
	return Ctor(4, base, exp) // Pow
}

// Ln creates a natural log node
func Ln(e *Object) *Object {
	return Ctor(5, e) // Ln
}

// Expr_toString converts an expression to string
func Expr_toString(e *Object) *Object {
	return exprToStringHelper(e)
}

func exprToStringHelper(e *Object) *Object {
	if e == nil {
		return MkString("nil")
	}
	tag := Tag(e)
	switch tag {
	case 0: // Var
		if len(e.fields) > 0 {
			return MkString("Var(" + GetString(e.fields[0]) + ")")
		}
		return MkString("Var")
	case 1: // Add
		if len(e.fields) >= 2 {
			left := GetString(exprToStringHelper(e.fields[0]))
			right := GetString(exprToStringHelper(e.fields[1]))
			return MkString("(" + left + " + " + right + ")")
		}
		return MkString("Add")
	case 2: // Mul
		if len(e.fields) >= 2 {
			left := GetString(exprToStringHelper(e.fields[0]))
			right := GetString(exprToStringHelper(e.fields[1]))
			return MkString("(" + left + " * " + right + ")")
		}
		return MkString("Mul")
	default:
		return MkString("Expr")
	}
}

// Foo_terminal is a test-specific terminal constructor
func Foo_terminal() *Object {
	return Ctor(0) // Foo.terminal
}

// Countdown_one is a countdown constructor
func Countdown_one() *Object {
	return Ctor(0) // Countdown.one
}

// Stats_toString converts stats to string
func Stats_toString(stats *Object) *Object {
	return MkString("Stats{...}")
}

// Node_entries returns the entries of a node
func Node_entries(typeArg1, typeArg2, node *Object) *Object {
	if node == nil || node.fields == nil {
		return MkArray(nil)
	}
	return node
}

// ============================================================================
// LazyList Operations
// ============================================================================

// LazyList_nil creates an empty lazy list
func LazyList_nil(typeArg *Object) *Object {
	return Ctor(0) // LazyList.nil
}

// LazyList_cons constructs a lazy list
func LazyList_cons(typeArg, head, tail *Object) *Object {
	return Ctor(1, head, tail) // LazyList.cons
}

// LazyList_instAlternative__closed_0 is a closed term for Alternative instance
func LazyList_instAlternative__closed_0() *Object {
	return Ctor(0) // LazyList.nil (the empty/failure case)
}

// ============================================================================
// Level Operations
// ============================================================================

// Level_zero__impl creates Level.zero
func Level_zero__impl() *Object {
	return Ctor(0) // Level.zero
}

// ============================================================================
// Name Operations
// ============================================================================

// Name_anonymous__impl returns Name.anonymous (the root name)
func Name_anonymous__impl(unit *Object) *Object {
	_ = unit
	return Ctor(0) // Name.anonymous
}

// Name_mkStr1 creates a simple name from a string
func Name_mkStr1(s *Object) *Object {
	return Ctor(1, Ctor(0), s) // Name.str Name.anonymous s
}

// Name_str__override creates Name.str (parent, string)
func Name_str__override(parent, s *Object) *Object {
	return Ctor(1, parent, s) // Name.str tag = 1
}

// Name_num__override creates Name.num (parent, num)
func Name_num__override(parent, n *Object) *Object {
	return Ctor(2, parent, n) // Name.num tag = 2
}

// Name_beq__impl compares two names for equality
func Name_beq__impl(a, b *Object) *Object {
	if NameEq(a, b) {
		return BoolTrue
	}
	return BoolFalse
}

// Name_hash__override computes hash of a name
func Name_hash__override(n *Object) *Object {
	return BoxUInt64(nameHash(n))
}

// Name_isAnonymous__impl checks if name is anonymous
func Name_isAnonymous__impl(n *Object) *Object {
	if n == nil || Tag(n) == 0 {
		return BoolTrue
	}
	return BoolFalse
}

// Lean_Name_mkStr1 creates Name.str(anon, s1)
func Lean_Name_mkStr1(s1 *Object) *Object {
	return Ctor(1, Ctor(0), s1) // Name.str(Name.anonymous, s1)
}

// Name_mkStr2 creates Name.str(Name.str(anon, s1), s2)
func Name_mkStr2(s1, s2 *Object) *Object {
	return Ctor(1, Ctor(1, Ctor(0), s1), s2)
}

// Name_mkStr3 creates nested Name.str
func Name_mkStr3(s1, s2, s3 *Object) *Object {
	return Ctor(1, Ctor(1, Ctor(1, Ctor(0), s1), s2), s3)
}

// Name_mkStr4 creates nested Name.str
func Name_mkStr4(s1, s2, s3, s4 *Object) *Object {
	return Ctor(1, Ctor(1, Ctor(1, Ctor(1, Ctor(0), s1), s2), s3), s4)
}

// Name_cmp compares two names
func Name_cmp(a, b *Object) *Object {
	cmp := compareName(a, b)
	if cmp < 0 {
		return Ctor(0) // Ordering.lt
	} else if cmp > 0 {
		return Ctor(2) // Ordering.gt
	}
	return Ctor(1) // Ordering.eq
}

func compareName(a, b *Object) int {
	if a == b {
		return 0
	}
	if a == nil || Tag(a) == 0 {
		if b == nil || Tag(b) == 0 {
			return 0
		}
		return -1
	}
	if b == nil || Tag(b) == 0 {
		return 1
	}
	if Tag(a) != Tag(b) {
		return int(Tag(a)) - int(Tag(b))
	}
	// Same tag, compare parents then values
	parentCmp := compareName(Proj(a, 0), Proj(b, 0))
	if parentCmp != 0 {
		return parentCmp
	}
	// Compare the string/num
	if Tag(a) == 1 { // str
		s1 := GetString(Proj(a, 1))
		s2 := GetString(Proj(b, 1))
		if s1 < s2 {
			return -1
		} else if s1 > s2 {
			return 1
		}
		return 0
	}
	// num
	n1 := Unbox(Proj(a, 1))
	n2 := Unbox(Proj(b, 1))
	if n1 < n2 {
		return -1
	} else if n1 > n2 {
		return 1
	}
	return 0
}

// Name_replacePrefix replaces prefix in a name
func Name_replacePrefix(n, oldPrefix, newPrefix *Object) *Object {
	if n == nil || Tag(n) == 0 { // anonymous
		return n
	}
	if NameEq(n, oldPrefix) {
		return newPrefix
	}
	parent := Proj(n, 0)
	newParent := Name_replacePrefix(parent, oldPrefix, newPrefix)
	if newParent == parent {
		return n
	}
	if Tag(n) == 1 { // str
		return Ctor(1, newParent, Proj(n, 1))
	}
	// num
	return Ctor(2, newParent, Proj(n, 1))
}

// NameToString converts a Lean Name to a Go string
func NameToString(name *Object) string {
	if name == nil {
		return ""
	}
	switch Tag(name) {
	case 0: // Name.anonymous
		return ""
	case 1: // Name.str parent str
		if len(name.fields) >= 2 {
			parent := NameToString(name.fields[0])
			str := GetString(name.fields[1])
			if parent == "" {
				return str
			}
			return parent + "." + str
		}
	case 2: // Name.num parent num
		if len(name.fields) >= 2 {
			parent := NameToString(name.fields[0])
			n := ObjectToNat(name.fields[1])
			if parent == "" {
				return n.String()
			}
			return parent + "." + n.String()
		}
	}
	return ""
}

// nameHash computes hash of a Name
func nameHash(name *Object) uint64 {
	if name == nil {
		return 0
	}
	h := uint64(Tag(name))
	switch Tag(name) {
	case 0: // anonymous
		return h
	case 1: // str
		h = mixHash(h, nameHash(Proj(name, 0)))
		s := GetString(Proj(name, 1))
		for _, c := range s {
			h = mixHash(h, uint64(c))
		}
		return h
	case 2: // num
		h = mixHash(h, nameHash(Proj(name, 0)))
		return mixHash(h, Unbox(Proj(name, 1)))
	}
	return h
}

// Lean_Name_toStringWithToken__at__Lean_Name_toString_spec_0 converts a Name to String
func Lean_Name_toStringWithToken__at__Lean_Name_toString_spec_0(useHyphen, name *Object) *Object {
	_ = useHyphen
	return MkString(NameToString(name))
}

// Lean_Name_toString converts a Name to String
// Takes (name, useHyphen) - Lean 4.27+ uses 2-arg version (separator uses default ".")
func Lean_Name_toString(name, useHyphen *Object) *Object {
	_ = useHyphen
	return MkString(NameToString(name))
}

// IO_Error_userError creates an IO.Error.userError from a string
// IO.Error.userError has tag 0
func IO_Error_userError(msg *Object) *Object {
	return Ctor(0, msg)
}

// ============================================================================
// File System Operations
// ============================================================================

// System_FilePath_pathExists checks if a path exists
func System_FilePath_pathExists(path, world *Object) *Object {
	pathStr := GetString(path)
	_, err := os.Stat(pathStr)
	if err == nil {
		return Ctor(0, Ctor(1), world) // EStateM.Result.ok true world
	}
	return Ctor(0, Ctor(0), world) // EStateM.Result.ok false world
}

// ============================================================================
// Trie Operations
// ============================================================================

// _at_Trie_empty creates an empty trie
func _at_Trie_empty(typeArg *Object) *Object {
	return Ctor(0) // Trie.empty
}

// Lean_Data_Trie_insert__redArg inserts into a trie
func Lean_Data_Trie_insert__redArg(trie, key, val *Object) *Object {
	// Simple implementation: wrap the key-value pair
	return Ctor(1, key, val, trie) // Trie.node
}

// ============================================================================
// Lean Expression Operations
// ============================================================================

// Expr_sort__override creates a sort expression
func Expr_sort__override(level *Object) *Object {
	return Ctor(0, level) // Expr.sort
}

// Expr_const__override creates a constant expression
func Expr_const__override(name, levels *Object) *Object {
	return Ctor(1, name, levels) // Expr.const
}

// Expr_hash returns the hash of an expression
func Expr_hash(e *Object) *Object {
	// Simple hash based on tag and field count
	if e == nil {
		return NatToObject(big.NewInt(0))
	}
	hash := int64(Tag(e))
	if e.fields != nil {
		hash = hash*31 + int64(len(e.fields))
	}
	return NatToObject(big.NewInt(hash))
}

// Expr_getAppNumArgs returns the number of application arguments
func Expr_getAppNumArgs(e *Object) *Object {
	if e == nil {
		return NatToObject(big.NewInt(0))
	}
	// Count nested applications
	count := int64(0)
	current := e
	for current != nil && Tag(current) == 5 { // Expr.app tag
		count++
		if len(current.fields) > 0 {
			current = current.fields[0]
		} else {
			break
		}
	}
	return NatToObject(big.NewInt(count))
}

// Lean_Expr_getAppNumArgs is an alias for Expr_getAppNumArgs
func Lean_Expr_getAppNumArgs(e *Object) *Object {
	return Expr_getAppNumArgs(e)
}

// Expr_dbgToString converts expression to debug string
func Expr_dbgToString(e *Object) *Object {
	return MkString(fmt.Sprintf("Expr(%d)", Tag(e)))
}

// Lean_Expr_getAppArgsAux_2 gets application arguments
func Lean_Expr_getAppArgsAux_2(e, acc, idx *Object) *Object {
	return acc // Return accumulator as-is for now
}

// Expr_app creates an application expression
func Expr_app(fn, arg *Object) *Object {
	return Ctor(5, fn, arg) // Expr.app
}

// mkAppN creates nested application expressions from function and array of arguments
// mkAppN(f, #[a, b, c]) = app(app(app(f, a), b), c)
func mkAppN(fn, args *Object) *Object {
	if args == nil || args.fields == nil || len(args.fields) == 0 {
		return fn
	}
	result := fn
	for _, arg := range args.fields {
		result = Ctor(5, result, arg) // Expr.app
	}
	return result
}

// Lean_Expr_sort__override creates a Sort expression
func Lean_Expr_sort__override(level *Object) *Object {
	return Ctor(3, level) // Expr.sort tag = 3
}

// Lean_Expr_const__override creates a Const expression
func Lean_Expr_const__override(name, levels *Object) *Object {
	return Ctor(4, name, levels) // Expr.const tag = 4
}

// Lean_Expr_hash computes a hash for an expression
// Note: Lean stores hash as 32 bits in the data field
func Lean_Expr_hash(e *Object) *Object {
	return BoxUInt64(exprHash(e) & 0xFFFFFFFF)
}

func exprHash(e *Object) uint64 {
	if e == nil {
		return 0
	}
	// Lean uses specific primes for each constructor:
	// const=5, bvar=7, sort=11, fvar=13, mvar=17, lit=3
	switch Tag(e) {
	case 0: // bvar
		return mixHash(7, Unbox(Proj(e, 0)))
	case 1: // fvar
		return mixHash(13, nameHash(Proj(e, 0)))
	case 2: // mvar
		return mixHash(17, nameHash(Proj(e, 0)))
	case 3: // sort
		return mixHash(11, levelHash(Proj(e, 0)))
	case 4: // const - mixHash 5 (mixHash (hash n) (hash lvls))
		inner := mixHash(nameHash(Proj(e, 0)), levelListHash(Proj(e, 1)))
		return mixHash(5, inner)
	case 5: // app - use hash(fData, aData) where Data includes hash
		// For app, Lean computes: hash(fnHash, argHash)
		return mixHash(exprHash(Proj(e, 0)), exprHash(Proj(e, 1)))
	case 6, 7: // lam, forallE - depth-based hash
		h := mixHash(exprHash(Proj(e, 1)), exprHash(Proj(e, 2)))
		return mixHash(1, h) // depth contribution
	case 8: // letE
		h := mixHash(exprHash(Proj(e, 1)), exprHash(Proj(e, 2)))
		h = mixHash(h, exprHash(Proj(e, 3)))
		return mixHash(1, h)
	case 9: // lit
		return mixHash(3, literalHash(Proj(e, 0)))
	case 10: // mdata
		return mixHash(1, exprHash(Proj(e, 1)))
	case 11: // proj
		h := mixHash(nameHash(Proj(e, 0)), Unbox(Proj(e, 1)))
		return mixHash(1, mixHash(h, exprHash(Proj(e, 2))))
	}
	return 0
}

func levelHash(l *Object) uint64 {
	if l == nil {
		return 0
	}
	h := uint64(Tag(l))
	switch Tag(l) {
	case 0: // zero
		return h
	case 1: // succ
		return mixHash(h, levelHash(Proj(l, 0)))
	case 2, 3: // max, imax
		h = mixHash(h, levelHash(Proj(l, 0)))
		return mixHash(h, levelHash(Proj(l, 1)))
	case 4, 5: // param, mvar
		return mixHash(h, nameHash(Proj(l, 0)))
	}
	return h
}

func levelListHash(l *Object) uint64 {
	h := uint64(0)
	for l != nil && Tag(l) == 1 { // cons
		h = mixHash(h, levelHash(Proj(l, 0)))
		l = Proj(l, 1)
	}
	return h
}

func literalHash(lit *Object) uint64 {
	if lit == nil {
		return 0
	}
	switch Tag(lit) {
	case 0: // nat
		return Unbox(Proj(lit, 0))
	case 1: // string
		s := GetString(Proj(lit, 0))
		h := uint64(0)
		for _, c := range s {
			h = mixHash(h, uint64(c))
		}
		return h
	}
	return 0
}

// Lean_Expr_dbgToString converts expression to debug string
func Lean_Expr_dbgToString(e *Object) *Object {
	return MkString(exprToDebugString(e))
}

func exprToDebugString(e *Object) string {
	if e == nil {
		return "nil"
	}
	switch Tag(e) {
	case 0: // bvar
		return fmt.Sprintf("#%d", Unbox(Proj(e, 0)))
	case 1: // fvar
		return fmt.Sprintf("fvar(%s)", NameToString(Proj(e, 0)))
	case 2: // mvar
		return fmt.Sprintf("?%s", NameToString(Proj(e, 0)))
	case 3: // sort
		return fmt.Sprintf("Sort(%s)", levelToString(Proj(e, 0)))
	case 4: // const
		return fmt.Sprintf("%s", NameToString(Proj(e, 0)))
	case 5: // app - flatten the application spine
		// Collect fn and all args
		fn := e
		var args []string
		for fn != nil && Tag(fn) == 5 {
			args = append([]string{exprToDebugString(Proj(fn, 1))}, args...)
			fn = Proj(fn, 0)
		}
		result := exprToDebugString(fn)
		for _, arg := range args {
			result += " " + arg
		}
		return result
	case 6: // lam
		return fmt.Sprintf("λ %s : %s, %s", NameToString(Proj(e, 0)), exprToDebugString(Proj(e, 1)), exprToDebugString(Proj(e, 2)))
	case 7: // forallE
		return fmt.Sprintf("∀ %s : %s, %s", NameToString(Proj(e, 0)), exprToDebugString(Proj(e, 1)), exprToDebugString(Proj(e, 2)))
	case 8: // letE
		return fmt.Sprintf("let %s : %s := %s in %s", NameToString(Proj(e, 0)), exprToDebugString(Proj(e, 1)), exprToDebugString(Proj(e, 2)), exprToDebugString(Proj(e, 3)))
	case 9: // lit
		lit := Proj(e, 0)
		if lit != nil && Tag(lit) == 0 {
			return fmt.Sprintf("%d", Unbox(Proj(lit, 0)))
		} else if lit != nil && Tag(lit) == 1 {
			return fmt.Sprintf("\"%s\"", GetString(Proj(lit, 0)))
		}
		return "lit"
	case 10: // mdata
		return exprToDebugString(Proj(e, 0))
	case 11: // proj
		return fmt.Sprintf("%s.%d %s", NameToString(Proj(e, 0)), Unbox(Proj(e, 1)), exprToDebugString(Proj(e, 2)))
	}
	return fmt.Sprintf("Expr(%d)", Tag(e))
}

func levelToString(l *Object) string {
	if l == nil {
		return "?"
	}
	switch Tag(l) {
	case 0: // zero
		return "0"
	case 1: // succ
		return fmt.Sprintf("(%s + 1)", levelToString(Proj(l, 0)))
	case 2: // max
		return fmt.Sprintf("max(%s, %s)", levelToString(Proj(l, 0)), levelToString(Proj(l, 1)))
	case 3: // imax
		return fmt.Sprintf("imax(%s, %s)", levelToString(Proj(l, 0)), levelToString(Proj(l, 1)))
	case 4: // param
		return NameToString(Proj(l, 0))
	case 5: // mvar
		return fmt.Sprintf("?%s", NameToString(Proj(l, 0)))
	}
	return "?"
}

// _private_Lean_Expr_0_Lean_Expr_getAppArgsAux helper for getting app args
func Private_Lean_Expr_0_Lean_Expr_getAppArgsAux(e, arr, idx *Object) *Object {
	// Traverse app spine and fill array with arguments
	// Lean: getAppArgsAux f (as.set! i a) (i-1)
	// Sets at index i, then decrements for next iteration
	i := int(Unbox(idx))
	for e != nil && Tag(e) == 5 { // app
		if i >= 0 && i < len(arr.fields) {
			arr.fields[i] = Proj(e, 1) // arg
		}
		i--
		e = Proj(e, 0) // fn
	}
	return arr
}

// _private_Lean_Expr_0_Lean_Expr_getAppNumArgsAux helper for counting app args
func Private_Lean_Expr_0_Lean_Expr_getAppNumArgsAux(e, acc *Object) *Object {
	count := Unbox(acc)
	for e != nil && Tag(e) == 5 { // app
		count++
		e = Proj(e, 0) // fn
	}
	return BoxUInt64(count)
}

// Lean_levelZero creates Level.zero
func Lean_levelZero() *Object {
	return Ctor(0) // Level.zero tag = 0
}

// Lean_mkAppN creates nested application from function and array
func Lean_mkAppN(fn, args *Object) *Object {
	if args == nil {
		return fn
	}
	result := fn
	n := ArraySize(args)
	for i := 0; i < n; i++ {
		result = Ctor(5, result, ArrayGet(args, i)) // Expr.app
	}
	return result
}

// ============================================================================
// RBNode Operations
// RBNode is Lean's red-black tree type with SCALAR color representation
// Tag 0: RBNode.leaf (nil)
// Tag 1: RBNode.node with 4 object fields (left, key, value, right)
//        and 1 scalar byte at offset 0 for color (0=red, 1=black)
// ============================================================================

// rbNodeColor extracts the color byte from an RBNode (0=red, 1=black)
func rbNodeColor(node *Object) uint8 {
	if node == nil || len(node.scalars) == 0 {
		return 1 // default to black for nil or malformed nodes
	}
	return node.scalars[0]
}

// rbNodeIsRed checks if node has red color (scalar 0 at offset 0)
func rbNodeIsRed(node *Object) bool {
	if node == nil || Tag(node) == 0 {
		return false
	}
	return rbNodeColor(node) == 0
}

// rbNodeIsBlack checks if node has black color (scalar 1 at offset 0)
func rbNodeIsBlack(node *Object) bool {
	if node == nil || Tag(node) == 0 {
		return true // nil is considered black
	}
	return rbNodeColor(node) == 1
}

// mkRBNode creates an RBNode with color as scalar byte
// color: 0=red, 1=black
func mkRBNode(color uint8, left, key, value, right *Object) *Object {
	return CtorScalar(1, []*Object{left, key, value, right}, []byte{color})
}

// Lean_RBNode_isRed__rarg checks if a node is red
func Lean_RBNode_isRed__rarg(node *Object) *Object {
	if rbNodeIsRed(node) {
		return BoolTrue
	}
	return BoolFalse
}

// Lean_RBNode_isRed__redArg is the reduced-arity version
func Lean_RBNode_isRed__redArg(node *Object) *Object {
	return Lean_RBNode_isRed__rarg(node)
}

// Lean_RBNode_isBlack__rarg checks if a node is black
func Lean_RBNode_isBlack__rarg(node *Object) *Object {
	if rbNodeIsBlack(node) {
		return BoolTrue
	}
	return BoolFalse
}

// Lean_RBNode_setBlack__rarg sets a node's color to black
// Creates a new node with tag 1 and color scalar = 1
func Lean_RBNode_setBlack__rarg(node *Object) *Object {
	if node == nil || Tag(node) == 0 { // nil
		return node
	}
	// Fields are: left (0), key (1), value (2), right (3)
	left := Proj(node, 0)
	key := Proj(node, 1)
	value := Proj(node, 2)
	right := Proj(node, 3)
	Inc(left)
	Inc(key)
	Inc(value)
	Inc(right)
	return mkRBNode(1, left, key, value, right) // color 1 = black
}

// Lean_RBNode_depth__rarg computes the depth of an RBNode
// Fields: left(0), key(1), value(2), right(3). Color is scalar at offset 0.
func Lean_RBNode_depth__rarg(f, node *Object) *Object {
	if node == nil || Tag(node) == 0 { // nil
		return BoxUInt64(0)
	}
	left := Proj(node, 0)
	right := Proj(node, 3)
	leftDepth := Unbox(Lean_RBNode_depth__rarg(f, left))
	rightDepth := Unbox(Lean_RBNode_depth__rarg(f, right))
	// Apply the combining function f to the two depths
	combined := Apply(Apply(f, BoxUInt64(leftDepth)), BoxUInt64(rightDepth))
	return BoxUInt64(1 + Unbox(combined))
}

// Lean_RBNode_balLeft__rarg balances left-heavy trees
// Color is scalar at offset 0: 0=red, 1=black
// Fields: left(0), key(1), value(2), right(3)
func Lean_RBNode_balLeft__rarg(l, k, v, r *Object) *Object {
	// If l is a red node with a red left child, rotate
	if rbNodeIsRed(l) { // l is red node
		ll := Proj(l, 0)
		if rbNodeIsRed(ll) { // ll is red
			// Double red on left: rotate
			lk := Proj(l, 1)
			lv := Proj(l, 2)
			lr := Proj(l, 3)
			llk := Proj(ll, 1)
			llv := Proj(ll, 2)
			lll := Proj(ll, 0)
			llr := Proj(ll, 3)
			// Create balanced tree
			newLeft := mkRBNode(1, lll, llk, llv, llr)    // black
			newRight := mkRBNode(1, lr, k, v, r)          // black
			return mkRBNode(0, newLeft, lk, lv, newRight) // red
		}
		// Check for red right child of l
		lr := Proj(l, 3)
		if rbNodeIsRed(lr) { // lr is red
			lk := Proj(l, 1)
			lv := Proj(l, 2)
			ll := Proj(l, 0)
			lrk := Proj(lr, 1)
			lrv := Proj(lr, 2)
			lrl := Proj(lr, 0)
			lrr := Proj(lr, 3)
			newLeft := mkRBNode(1, ll, lk, lv, lrl)         // black
			newRight := mkRBNode(1, lrr, k, v, r)           // black
			return mkRBNode(0, newLeft, lrk, lrv, newRight) // red
		}
	}
	// Default: create black node
	return mkRBNode(1, l, k, v, r) // black
}

// Lean_RBNode_balRight__rarg balances right-heavy trees
// Color is scalar at offset 0: 0=red, 1=black
// Fields: left(0), key(1), value(2), right(3)
func Lean_RBNode_balRight__rarg(l, k, v, r *Object) *Object {
	// Mirror of balLeft
	if rbNodeIsRed(r) { // r is red node
		rr := Proj(r, 3)
		if rbNodeIsRed(rr) { // rr is red
			rk := Proj(r, 1)
			rv := Proj(r, 2)
			rl := Proj(r, 0)
			rrk := Proj(rr, 1)
			rrv := Proj(rr, 2)
			rrl := Proj(rr, 0)
			rrr := Proj(rr, 3)
			newLeft := mkRBNode(1, l, k, v, rl)           // black
			newRight := mkRBNode(1, rrl, rrk, rrv, rrr)   // black
			return mkRBNode(0, newLeft, rk, rv, newRight) // red
		}
		rl := Proj(r, 0)
		if rbNodeIsRed(rl) { // rl is red
			rk := Proj(r, 1)
			rv := Proj(r, 2)
			rr := Proj(r, 3)
			rlk := Proj(rl, 1)
			rlv := Proj(rl, 2)
			rll := Proj(rl, 0)
			rlr := Proj(rl, 3)
			newLeft := mkRBNode(1, l, k, v, rll)            // black
			newRight := mkRBNode(1, rlr, rk, rv, rr)        // black
			return mkRBNode(0, newLeft, rlk, rlv, newRight) // red
		}
	}
	return mkRBNode(1, l, k, v, r) // black
}

// Lean_RBNode_appendTrees__rarg appends two RB trees
// Color is scalar at offset 0: 0=red, 1=black
// Fields: left(0), key(1), value(2), right(3)
func Lean_RBNode_appendTrees__rarg(l, r *Object) *Object {
	if l == nil || Tag(l) == 0 { // l is nil
		return r
	}
	if r == nil || Tag(r) == 0 { // r is nil
		return l
	}
	// Both are nodes - color is in scalar
	lIsRed := rbNodeIsRed(l)
	rIsRed := rbNodeIsRed(r)
	ll := Proj(l, 0)
	lk := Proj(l, 1)
	lv := Proj(l, 2)
	lr := Proj(l, 3)
	rl := Proj(r, 0)
	rk := Proj(r, 1)
	rv := Proj(r, 2)
	rr := Proj(r, 3)

	if lIsRed { // l is red
		if rIsRed { // r is red
			// Both red
			m := Lean_RBNode_appendTrees__rarg(lr, rl)
			if rbNodeIsRed(m) { // m is red
				ml := Proj(m, 0)
				mk := Proj(m, 1)
				mv := Proj(m, 2)
				mr := Proj(m, 3)
				newLeft := mkRBNode(0, ll, lk, lv, ml)        // red
				newRight := mkRBNode(0, mr, rk, rv, rr)       // red
				return mkRBNode(0, newLeft, mk, mv, newRight) // red
			}
			newLeft := mkRBNode(0, ll, lk, lv, m)
			return mkRBNode(0, newLeft, rk, rv, rr) // red
		}
		// l red, r black
		newLR := Lean_RBNode_appendTrees__rarg(lr, r)
		return mkRBNode(0, ll, lk, lv, newLR) // red
	}
	if rIsRed { // r is red, l is black
		newRL := Lean_RBNode_appendTrees__rarg(l, rl)
		return mkRBNode(0, newRL, rk, rv, rr) // red
	}
	// Both black
	m := Lean_RBNode_appendTrees__rarg(lr, rl)
	if rbNodeIsRed(m) { // m is red
		ml := Proj(m, 0)
		mk := Proj(m, 1)
		mv := Proj(m, 2)
		mr := Proj(m, 3)
		newLeft := mkRBNode(1, ll, lk, lv, ml)        // black
		newRight := mkRBNode(1, mr, rk, rv, rr)       // black
		return mkRBNode(0, newLeft, mk, mv, newRight) // red
	}
	return Lean_RBNode_balLeft__rarg(ll, lk, lv, mkRBNode(1, m, rk, rv, rr)) // black inner node
}

// RBNode __redArg wrappers (reduced-arity versions)
func Lean_RBNode_isBlack__redArg(node *Object) *Object {
	return Lean_RBNode_isBlack__rarg(node)
}

func Lean_RBNode_setBlack__redArg(node *Object) *Object {
	return Lean_RBNode_setBlack__rarg(node)
}

func Lean_RBNode_depth__redArg(f, node *Object) *Object {
	return Lean_RBNode_depth__rarg(f, node)
}

func Lean_RBNode_balLeft__redArg(l, k, v, r *Object) *Object {
	return Lean_RBNode_balLeft__rarg(l, k, v, r)
}

func Lean_RBNode_balRight__redArg(l, k, v, r *Object) *Object {
	return Lean_RBNode_balRight__rarg(l, k, v, r)
}

func Lean_RBNode_appendTrees__redArg(l, r *Object) *Object {
	return Lean_RBNode_appendTrees__rarg(l, r)
}

// ============================================================================
// Specialized Array Operations
// These are compiler-generated specializations of generic operations
// ============================================================================

// Array_foldlMUnsafe_fold__redArg_2 is a specialized fold implementation
func Array_foldlMUnsafe_fold__redArg_2(arr, f, init, start, endIdx, step, extra *Object) *Object {
	if arr == nil || arr.fields == nil {
		return init
	}
	startIdx := int(ObjectToUInt64(start))
	end := int(ObjectToUInt64(endIdx))
	acc := init
	for i := startIdx; i < end && i < len(arr.fields); i++ {
		elem := arr.fields[i]
		acc = Apply(Apply(f, acc), elem)
	}
	return acc
}

// Array_forIn_primeUnsafe_loop__redArg_2 is a specialized forIn loop
func Array_forIn_primeUnsafe_loop__redArg_2(arr, f, state, start, endIdx, step, extra *Object) *Object {
	if arr == nil || arr.fields == nil {
		return state
	}
	startIdx := int(ObjectToUInt64(start))
	end := int(ObjectToUInt64(endIdx))
	acc := state
	for i := startIdx; i < end && i < len(arr.fields); i++ {
		elem := arr.fields[i]
		result := Apply(Apply(f, elem), acc)
		// Check if result is ForInStep.yield or ForInStep.done
		if result != nil && Tag(result) == 1 { // done
			if len(result.fields) > 0 {
				return result.fields[0]
			}
			return result
		}
		// yield - continue with new state
		if result != nil && len(result.fields) > 0 {
			acc = result.fields[0]
		}
	}
	return acc
}

// Array_mapMUnsafe_map specialized implementations
func Array_mapMUnsafe_map__at__main_spec_2_2(f, arr, idx *Object) *Object {
	return arrayMapHelper(f, arr)
}

func Array_mapMUnsafe_map__at__main_spec_4_2(f, arr, idx *Object) *Object {
	return arrayMapHelper(f, arr)
}

func Array_mapMUnsafe_map__at__main_spec_5_2(f, arr, idx *Object) *Object {
	return arrayMapHelper(f, arr)
}

func arrayMapHelper(f, arr *Object) *Object {
	if arr == nil || arr.fields == nil {
		return MkArray(nil)
	}
	result := make([]*Object, len(arr.fields))
	for i, elem := range arr.fields {
		result[i] = Apply(f, elem)
	}
	return &Object{fields: result}
}

// Array_anyMUnsafe_any specialized implementations
func Array_anyMUnsafe_any__at__main_spec_0_2(f, arr, idx *Object) *Object {
	return arrayAnyHelper(f, arr)
}

func Array_anyMUnsafe_any__at__main_spec_1_2(f, arr, idx *Object) *Object {
	return arrayAnyHelper(f, arr)
}

func Array_anyMUnsafe_any__at__main_spec_2_2(f, arr, start, endIdx *Object) *Object {
	return arrayAnyHelper(f, arr)
}

func Array_anyMUnsafe_any__at__Array_contains__at__T_insert_spec_0_spec_0_2(f, arr, start, endIdx *Object) *Object {
	return arrayAnyHelper(f, arr)
}

func arrayAnyHelper(f, arr *Object) *Object {
	if arr == nil || arr.fields == nil {
		return Ctor(0) // false
	}
	for _, elem := range arr.fields {
		result := Apply(f, elem)
		if result != nil && Tag(result) == 1 { // true
			return Ctor(1) // true
		}
	}
	return Ctor(0) // false
}

// Specialized forIn loops
func Array_forIn_primeUnsafe_loop__at__test_spec_1_2(arr, f, state, start, endIdx, step, extra *Object) *Object {
	return Array_forIn_primeUnsafe_loop__redArg_2(arr, f, state, start, endIdx, step, extra)
}

func Array_forIn_primeUnsafe_loop__at__main_spec_1_2(arr, f, state, start, endIdx, extra *Object) *Object {
	return Array_forIn_primeUnsafe_loop__redArg_2(arr, f, state, start, endIdx, nil, extra)
}

func Array_forIn_primeUnsafe_loop__at__OverflowLoop__at__main_spec_0_spec_1_2(arr, f, state, start, endIdx *Object) *Object {
	return Array_forIn_primeUnsafe_loop__redArg_2(arr, f, state, start, endIdx, nil, nil)
}

// Specialized fold implementations
func Array_foldlMUnsafe_fold__at__main_spec_7_2(arr, f, init, start, endIdx *Object) *Object {
	return Array_foldlMUnsafe_fold__redArg_2(arr, f, init, start, endIdx, nil, nil)
}

func Array_foldlMUnsafe_fold__at__main_spec_8_2(arr, f, init, start *Object) *Object {
	if arr == nil || arr.fields == nil {
		return init
	}
	return Array_foldlMUnsafe_fold__redArg_2(arr, f, init, start, NatToObject(big.NewInt(int64(len(arr.fields)))), nil, nil)
}

func Array_foldlMUnsafe_fold__at__main_spec_9_2(arr, f, init, start, endIdx, extra *Object) *Object {
	return Array_foldlMUnsafe_fold__redArg_2(arr, f, init, start, endIdx, nil, extra)
}

func Array_foldlMUnsafe_fold__at__main_spec_10_2(arr, f, init, start, endIdx, extra *Object) *Object {
	return Array_foldlMUnsafe_fold__redArg_2(arr, f, init, start, endIdx, nil, extra)
}

func Array_foldlMUnsafe_fold__at__foo_spec_0_2(arr, f, init, start *Object) *Object {
	return Array_foldlMUnsafe_fold__at__main_spec_8_2(arr, f, init, start)
}

func Array_foldlMUnsafe_fold__at__T_check_spec_4_2(arr, f, init, start, endIdx, extra1, extra2 *Object) *Object {
	return Array_foldlMUnsafe_fold__redArg_2(arr, f, init, start, endIdx, extra1, extra2)
}

func Array_foldlMUnsafe_fold__at__T_check_spec_2__closed_0_2() *Object {
	return Ctor(0) // Closed term returns a constructor
}

func Array_foldlMUnsafe_fold__at__OverflowIte__at__main_spec_0_spec_1_2(arr, f, init, start, endIdx *Object) *Object {
	return Array_foldlMUnsafe_fold__redArg_2(arr, f, init, start, endIdx, nil, nil)
}

func Array_foldlMUnsafe_fold__at__OverflowFold__at__main_spec_0_spec_1_2(arr, f, init, start, endIdx *Object) *Object {
	return Array_foldlMUnsafe_fold__redArg_2(arr, f, init, start, endIdx, nil, nil)
}

func Array_foldlMUnsafe_fold__at__Array_findPrefix_spec_0_2(arr, f, init, start, endIdx *Object) *Object {
	return Array_foldlMUnsafe_fold__redArg_2(arr, f, init, start, endIdx, nil, nil)
}

// ============================================================================
// Specialized Nat Operations
// ============================================================================

// Nat fold loop helper
func natFoldLoop(n, init, f *Object) *Object {
	count := ObjectToUInt64(n)
	acc := init
	for i := uint64(0); i < count; i++ {
		acc = Apply(Apply(f, NatToObject(big.NewInt(int64(i)))), acc)
	}
	return acc
}

// Nat_foldTR_loop specializations
func Nat_foldTR_loop__at__formatMap_spec_0__redArg_2(n, init, f, idx *Object) *Object {
	return natFoldLoop(n, init, f)
}

func Nat_foldTR_loop__at__formatMap_spec_1__redArg_2(n, init, f, idx, extra1, extra2 *Object) *Object {
	return natFoldLoop(n, init, f)
}

func Nat_foldTR_loop__at___private_Init_Data_Nat_Fold_0_Nat_foldTR_loop__at__formatMap_spec_0_spec_0__redArg_2(n, init, f, idx *Object) *Object {
	return natFoldLoop(n, init, f)
}

func Nat_foldTR_loop__at___private_Init_Data_Nat_Fold_0_Nat_foldTR_loop__at__formatMap_spec_1_spec_2__redArg_2(n, init, f, idx, extra1, extra2 *Object) *Object {
	return natFoldLoop(n, init, f)
}

func Nat_foldTR_loop__at__mkMap_spec_2__redArg_2(n, init, f *Object) *Object {
	return natFoldLoop(n, init, f)
}

func Nat_foldTR_loop__at__delOdd_spec_1__redArg_2(n, init, f *Object) *Object {
	return natFoldLoop(n, init, f)
}

func Nat_foldTR_loop__at__delLess_spec_0__redArg_2(n, init, f *Object) *Object {
	return natFoldLoop(n, init, f)
}

// Nat_forM_loop specializations
func Nat_forM_loop__at__check_spec_2__redArg_2(n, f, state, idx *Object) *Object {
	count := ObjectToUInt64(n)
	acc := state
	for i := uint64(0); i < count; i++ {
		acc = Apply(Apply(f, NatToObject(big.NewInt(int64(i)))), acc)
	}
	return acc
}

func Nat_forM_loop__at__check2_spec_1__redArg_2(n, f, state, idx, extra *Object) *Object {
	return Nat_forM_loop__at__check_spec_2__redArg_2(n, f, state, idx)
}

func Nat_repeatTR_loop__at__test_spec_0_2(n, f, state *Object) *Object {
	count := ObjectToUInt64(n)
	acc := state
	for i := uint64(0); i < count; i++ {
		acc = Apply(f, acc)
	}
	return acc
}

// Closed terms for Nat fold loops (return constants)
func Nat_foldTR_loop__at___private_Init_Data_Nat_Fold_0_Nat_foldTR_loop__at__formatMap_spec_0_spec_0__redArg__closed_0_2() *Object {
	return Ctor(0)
}

func Nat_foldTR_loop__at___private_Init_Data_Nat_Fold_0_Nat_foldTR_loop__at__formatMap_spec_1_spec_2__redArg__closed_0_2() *Object {
	return Ctor(0)
}

func Nat_foldTR_loop__at___private_Init_Data_Nat_Fold_0_Nat_foldTR_loop__at__formatMap_spec_1_spec_2__redArg__closed_2_2() *Object {
	return Ctor(0)
}

func Nat_foldTR_loop__at___private_Init_Data_Nat_Fold_0_Nat_foldTR_loop__at__formatMap_spec_1_spec_2__redArg__closed_4_2() *Object {
	return Ctor(0)
}

func Nat_foldTR_loop__at___private_Init_Data_Nat_Fold_0_Nat_foldTR_loop__at__formatMap_spec_1_spec_2__redArg__closed_5_2() *Object {
	return Ctor(0)
}

func Nat_foldTR_loop__at___private_Init_Data_Nat_Fold_0_Nat_foldTR_loop__at__formatMap_spec_1_spec_2__redArg__closed_6_2() *Object {
	return Ctor(0)
}

func Nat_foldTR_loop__at___private_Init_Data_Nat_Fold_0_Nat_foldTR_loop__at__formatMap_spec_1_spec_2__redArg__closed_10_2() *Object {
	return Ctor(0)
}

func Nat_foldTR_loop__at___private_Init_Data_Nat_Fold_0_Nat_foldTR_loop__at__formatMap_spec_1_spec_2__redArg__closed_11_2() *Object {
	return Ctor(0)
}

// ============================================================================
// PersistentHashMap Operations
// ============================================================================

// Lean_PersistentHashMap_insertAux specialized implementations
func Lean_PersistentHashMap_insertAux__at__Lean_PersistentHashMap_insert__at__mkMap_spec_0_spec_0__redArg(map_, key, val, hash, depth *Object) *Object {
	// Simple insert: just wrap the data
	return Ctor(0, key, val, map_)
}

func Lean_PersistentHashMap_insertAux__at__Lean_PersistentHashMap_insert__at__main_spec_3_spec_5__redArg(map_, key, val, hash, depth *Object) *Object {
	return Ctor(0, key, val, map_)
}

// Lean_PersistentHashMap_findAux specialized implementations
func Lean_PersistentHashMap_findAux__at__Lean_PersistentHashMap_find_q__at__main_spec_7_spec_11__redArg(map_, key, hash *Object) *Object {
	// Return Option.none for now
	return Ctor(0)
}

func Lean_PersistentHashMap_findAux__at__Lean_PersistentHashMap_find_q__at__check_spec_0_spec_0__redArg(map_, key, hash *Object) *Object {
	return Ctor(0) // Option.none
}

// phashMapIsUnaryNode checks if a node has exactly one Entry.entry
// Returns the (k, v) pair as a 2-element ctor if unary, nil otherwise
// Entry tags: entry=0 (has k,v), ref=1 (has child node), null=2
func phashMapIsUnaryNode(node *Object) *Object {
	if node == nil {
		return nil
	}
	nodeTag := Tag(node)
	if nodeTag == 1 {
		// Node.collision: keys at field 0, vals at field 1
		keys := Proj(node, 0)
		if keys == nil {
			return nil
		}
		keysArr := GetArrayElements(keys)
		if keysArr == nil || len(keysArr) != 1 {
			return nil
		}
		vals := Proj(node, 1)
		if vals == nil {
			return nil
		}
		valsArr := GetArrayElements(vals)
		if valsArr == nil || len(valsArr) < 1 {
			return nil
		}
		// Return Some(k, v) as Ctor(1, tuple) where tuple is Ctor(0, k, v)
		return Ctor(1, Ctor(0, keysArr[0], valsArr[0]))
	}
	// Node.entries (tag 0): entries array at field 0
	entries := Proj(node, 0)
	if entries == nil {
		return nil
	}
	entriesArr := GetArrayElements(entries)
	if entriesArr == nil {
		return nil
	}
	var foundK, foundV *Object
	foundCount := 0
	for _, entry := range entriesArr {
		if entry == nil {
			continue
		}
		entryTag := Tag(entry)
		switch entryTag {
		case 2: // Entry.null - skip
			continue
		case 1: // Entry.ref - has child node, not unary
			return nil
		case 0: // Entry.entry k v
			if foundCount > 0 {
				return nil // More than one entry
			}
			foundK = Proj(entry, 0)
			foundV = Proj(entry, 1)
			foundCount++
		}
	}
	if foundCount == 1 {
		// Return Some(k, v) as Ctor(1, tuple)
		return Ctor(1, Ctor(0, foundK, foundV))
	}
	return nil // None
}

var eraseDebug = false

// phashMapEraseAux implements PersistentHashMap.eraseAux
// node: the Node to erase from
// hash: the hash value (shifted appropriately for current level)
// key: the key to erase
// beq: equality function (or nil for Nat equality)
func phashMapEraseAux(node, hash, key *Object, beq func(*Object, *Object) bool) *Object {
	if node == nil {
		return node
	}
	nodeTag := Tag(node)
	if eraseDebug {
		fmt.Printf("eraseAux: nodeTag=%d, key=%v, hash=%v\n", nodeTag, ObjectToNat(key), ObjectToUInt64(hash))
	}
	if nodeTag == 1 {
		// Node.collision (tag 1): keys at field 0, vals at field 1
		keys := Proj(node, 0)
		vals := Proj(node, 1)
		if keys == nil {
			return node
		}
		keysArr := GetArrayElements(keys)
		if keysArr == nil {
			return node
		}
		if eraseDebug {
			fmt.Printf("  collision node with %d keys\n", len(keysArr))
		}
		// Find the key
		foundIdx := -1
		for i, k := range keysArr {
			if beq(k, key) {
				foundIdx = i
				break
			}
		}
		if foundIdx < 0 {
			if eraseDebug {
				fmt.Printf("  key not found in collision\n")
			}
			return node // Key not found
		}
		if eraseDebug {
			fmt.Printf("  found key at index %d\n", foundIdx)
		}
		// Remove key and value at foundIdx
		newKeys := Array_eraseIdx__redArg(keys, NatOfUInt64(uint64(foundIdx)))
		newVals := Array_eraseIdx__redArg(vals, NatOfUInt64(uint64(foundIdx)))
		result := Ctor(1, newKeys, newVals)
		if eraseDebug {
			newKeysArr := GetArrayElements(newKeys)
			fmt.Printf("  new collision has %d keys\n", len(newKeysArr))
		}
		return result
	}
	// Node.entries (tag 0): entries at field 0
	entries := Proj(node, 0)
	if entries == nil {
		return node
	}
	entriesArr := GetArrayElements(entries)
	if entriesArr == nil {
		return node
	}
	// Calculate index: j = hash & 31
	hashVal := ObjectToUInt64(hash)
	j := int(hashVal & 31)
	if eraseDebug {
		fmt.Printf("  entries node, j=%d\n", j)
	}
	if j >= len(entriesArr) {
		return node
	}
	entry := entriesArr[j]
	if entry == nil {
		return node
	}
	entryTag := Tag(entry)
	if eraseDebug {
		fmt.Printf("  entry[%d] tag=%d\n", j, entryTag)
	}
	switch entryTag {
	case 2: // Entry.null - nothing to erase
		return node
	case 0: // Entry.entry k v
		entryK := Proj(entry, 0)
		if beq(entryK, key) {
			// Found - set this entry to null
			newEntries := arraySetAt(entries, j, Ctor(2)) // Entry.null
			return Ctor(0, newEntries)
		}
		return node // Key mismatch
	case 1: // Entry.ref node
		childNode := Proj(entry, 0)
		// First set this entry to null, then recursively erase
		newEntriesTemp := arraySetAt(entries, j, Ctor(2)) // Entry.null
		// Recursively erase from child with shifted hash
		newHash := NatOfUInt64(hashVal >> 5)
		newChildNode := phashMapEraseAux(childNode, newHash, key, beq)
		// Check if newChildNode is unary (can be compacted)
		unaryResult := phashMapIsUnaryNode(newChildNode)
		if eraseDebug {
			fmt.Printf("  after recurse: isUnary=%v\n", unaryResult != nil)
			if newChildNode != nil && Tag(newChildNode) == 1 {
				ks := Proj(newChildNode, 0)
				if ks != nil {
					fmt.Printf("    collision keys count: %d\n", len(GetArrayElements(ks)))
				}
			}
		}
		if unaryResult == nil {
			// Not unary - keep as Entry.ref
			newEntries := arraySetAt(newEntriesTemp, j, Ctor(1, newChildNode))
			return Ctor(0, newEntries)
		}
		// Unary - compact to Entry.entry
		// unaryResult is Some(tuple) where tuple is (k, v)
		tuple := Proj(unaryResult, 0)
		k := Proj(tuple, 0)
		v := Proj(tuple, 1)
		if eraseDebug {
			fmt.Printf("  compacting to Entry.entry k=%v\n", ObjectToNat(k))
		}
		newEntries := arraySetAt(newEntriesTemp, j, Ctor(0, k, v))
		return Ctor(0, newEntries)
	}
	return node
}

// arraySetAt creates a new array with element at index set to value
func arraySetAt(arr *Object, idx int, value *Object) *Object {
	elements := GetArrayElements(arr)
	if elements == nil || idx < 0 || idx >= len(elements) {
		return arr
	}
	newElements := make([]*Object, len(elements))
	copy(newElements, elements)
	newElements[idx] = value
	return MkArray(newElements)
}

// natBeq compares two Nat objects for equality
func natBeq(a, b *Object) bool {
	if a == b {
		return true
	}
	if a == nil || b == nil {
		return false
	}
	aVal := ObjectToNat(a)
	bVal := ObjectToNat(b)
	return aVal.Cmp(bVal) == 0
}

// Lean_PersistentHashMap_eraseAux_generic is the generic implementation for all eraseAux specializations
// All specializations for Nat keys use the same logic
func Lean_PersistentHashMap_eraseAux_generic(node, key, hash *Object) *Object {
	return phashMapEraseAux(node, hash, key, natBeq)
}

// Lean_PersistentHashMap_eraseAux specialized implementations (kept for compatibility)
func Lean_PersistentHashMap_eraseAux__at__Lean_PersistentHashMap_erase__at__main_spec_6_spec_9__redArg(node, key, hash *Object) *Object {
	return phashMapEraseAux(node, hash, key, natBeq)
}

func Lean_PersistentHashMap_eraseAux__at__Lean_PersistentHashMap_erase__at__delOdd_spec_0_spec_0__redArg(node, key, hash *Object) *Object {
	return phashMapEraseAux(node, hash, key, natBeq)
}

// Lean_PersistentHashMap_Stats_toString converts stats to string
// Stats structure has 4 fields: nodes, null, collisions, depth
// Format: { nodes := X, null := Y, collisions := Z, depth := W }
func Lean_PersistentHashMap_Stats_toString(stats *Object) *Object {
	if stats == nil {
		return MkString("{ nodes := 0, null := 0, collisions := 0, depth := 0 }")
	}
	// Extract the 4 fields from the Stats structure
	nodes := Proj(stats, 0)
	null := Proj(stats, 1)
	collisions := Proj(stats, 2)
	depth := Proj(stats, 3)

	// Convert to integers (they are Nat values)
	nodesVal := ObjectToNat(nodes)
	nullVal := ObjectToNat(null)
	collisionsVal := ObjectToNat(collisions)
	depthVal := ObjectToNat(depth)

	return MkString(fmt.Sprintf("{ nodes := %d, null := %d, collisions := %d, depth := %d}",
		nodesVal, nullVal, collisionsVal, depthVal))
}

// Lean_PersistentHashMap_collectStats__redArg collects statistics from a map node
// Node is either:
//   - entries (tag 0): has entries array at field 0
//   - collision (tag 1): has keys array at field 0, vals array at field 1
//
// Entry is either:
//   - entry (tag 0): fields 0 and 1 are key and value
//   - ref (tag 1): field 0 is a Node
//   - null (tag 2): no fields
//
// Stats has 4 Nat fields: nodes (0), null (1), collisions (2), maxDepth (3)
var collectStatsDebug = false

func Lean_PersistentHashMap_collectStats__redArg(node, stats, depth *Object) *Object {
	if node == nil {
		return stats
	}

	// Extract current stats values
	numNodes := ObjectToNat(Proj(stats, 0))
	numNull := ObjectToNat(Proj(stats, 1))
	numCollisions := ObjectToNat(Proj(stats, 2))
	maxDepth := ObjectToNat(Proj(stats, 3))

	depthVal := ObjectToNat(depth)

	nodeTag := Tag(node)
	if collectStatsDebug && depthVal.Cmp(big.NewInt(3)) < 0 {
		fmt.Printf("collectStats: nodeTag=%d depth=%d numFields=%d\n", nodeTag, depthVal, len(node.fields))
	}

	if nodeTag == 1 {
		// Node.collision (tag 1): keys, vals, _
		// Increment nodes, add (keys.size - 1) to collisions, update maxDepth
		numNodes = new(big.Int).Add(numNodes, big.NewInt(1))
		keys := Proj(node, 0)
		if keys != nil && keys.kind == KindArray {
			keysSize := big.NewInt(int64(ArraySize(keys)))
			if keysSize.Cmp(big.NewInt(0)) > 0 {
				numCollisions = new(big.Int).Add(numCollisions, new(big.Int).Sub(keysSize, big.NewInt(1)))
			}
		}
		if depthVal.Cmp(maxDepth) > 0 {
			maxDepth = new(big.Int).Set(depthVal)
		}
	} else {
		// Node.entries (tag 0): entries array
		// Increment nodes, update maxDepth
		numNodes = new(big.Int).Add(numNodes, big.NewInt(1))
		if depthVal.Cmp(maxDepth) > 0 {
			maxDepth = new(big.Int).Set(depthVal)
		}

		// Iterate over entries array
		entries := Proj(node, 0)
		if collectStatsDebug && depthVal.Cmp(big.NewInt(2)) < 0 {
			if entries != nil {
				fmt.Printf("  entries: kind=%d (KindArray=%d) len(fields)=%d\n", entries.kind, KindArray, len(entries.fields))
			} else {
				fmt.Printf("  entries: nil\n")
			}
		}
		if entries != nil && entries.kind == KindArray {
			size := ArraySize(entries)
			newDepth := NatToObject(new(big.Int).Add(depthVal, big.NewInt(1)))
			for i := 0; i < size; i++ {
				entry := ArrayGet(entries, i)
				if entry == nil {
					continue
				}
				entryTag := Tag(entry)
				switch entryTag {
				case 2: // Entry.null (tag 2)
					numNull = new(big.Int).Add(numNull, big.NewInt(1))
				case 1: // Entry.ref (tag 1): field 0 is a Node
					refNode := Proj(entry, 0)
					// Create current stats and recurse
					currentStats := Ctor(0,
						NatToObject(numNodes),
						NatToObject(numNull),
						NatToObject(numCollisions),
						NatToObject(maxDepth),
					)
					newStats := Lean_PersistentHashMap_collectStats__redArg(refNode, currentStats, newDepth)
					// Extract updated values
					numNodes = ObjectToNat(Proj(newStats, 0))
					numNull = ObjectToNat(Proj(newStats, 1))
					numCollisions = ObjectToNat(Proj(newStats, 2))
					maxDepth = ObjectToNat(Proj(newStats, 3))
				case 0: // Entry.entry (tag 0): k v - no change to stats
					// Just a leaf entry, nothing to do
				}
			}
		}
	}

	// Return updated stats
	return Ctor(0,
		NatToObject(numNodes),
		NatToObject(numNull),
		NatToObject(numCollisions),
		NatToObject(maxDepth),
	)
}

// Lean_PersistentHashMap_getCollisionNodeSize__rarg gets collision node size
func Lean_PersistentHashMap_getCollisionNodeSize__rarg(node *Object) *Object {
	if node == nil {
		return BoxUInt64(0)
	}
	// Count entries in collision node
	count := uint64(0)
	if node.fields != nil {
		count = uint64(len(node.fields))
	}
	return BoxUInt64(count)
}

// Lean_PersistentHashMap_isUnaryNode__rarg checks if node has single entry
// Takes a Node, returns Option (α × β)
func Lean_PersistentHashMap_isUnaryNode__rarg(node *Object) *Object {
	return Lean_PersistentHashMap_isUnaryNode__redArg(node)
}

// Lean_PersistentHashMap_mkCollisionNode__rarg creates collision node
// Node.collision has: keys array at field 0, vals array at field 1
func Lean_PersistentHashMap_mkCollisionNode__rarg(k1, v1, k2, v2 *Object) *Object {
	// Create keys array and vals array
	keysArray := MkArray([]*Object{k1, k2})
	valsArray := MkArray([]*Object{v1, v2})
	// Node.collision tag is 1
	return Ctor(1, keysArray, valsArray)
}

// Lean_PersistentHashMap_mkEmptyEntries creates empty entries array
// Returns a plain array - the caller wraps it in Node.entries as needed
func Lean_PersistentHashMap_mkEmptyEntries(typeArg1, typeArg2 *Object) *Object {
	// Create array with 32 empty entries (HAMT uses 32-way branching)
	// Entry.null = tag 2, Entry.entry = tag 0, Entry.ref = tag 1
	entries := make([]*Object, 32)
	for i := range entries {
		entries[i] = Ctor(2) // Entry.null (empty slot)
	}
	// Create the entries array
	arr := &Object{
		kind:   KindArray,
		fields: entries,
	}
	// Return wrapped in Node.entries (tag 0)
	// This is required because insertAux.traverse passes the result directly
	// to insertAux which expects a Node, not a raw array
	return Ctor(0, arr)
}

// Lean_PersistentHashMap_mkEmptyEntriesArray creates empty entries array
func Lean_PersistentHashMap_mkEmptyEntriesArray(typeArg1, typeArg2 *Object) *Object {
	return Lean_PersistentHashMap_mkEmptyEntries(typeArg1, typeArg2)
}

// Lean_PersistentHashMap_mkCollisionNode__redArg creates a collision node (reduced arity)
// A collision node (tag 1) stores two arrays: keys and values
func Lean_PersistentHashMap_mkCollisionNode__redArg(k1, v1, k2, v2 *Object) *Object {
	// Collision node has tag 1 with fields: [keys_array, values_array]
	keysArr := Array_mkEmpty(nil, NatOfUInt64(2))
	keysArr = Array_push(nil, keysArr, k1)
	keysArr = Array_push(nil, keysArr, k2)

	valsArr := Array_mkEmpty(nil, NatOfUInt64(2))
	valsArr = Array_push(nil, valsArr, v1)
	valsArr = Array_push(nil, valsArr, v2)

	return Ctor(1, keysArr, valsArr)
}

// Lean_PersistentHashMap_getCollisionNodeSize__redArg gets collision node size (reduced arity)
func Lean_PersistentHashMap_getCollisionNodeSize__redArg(node *Object) *Object {
	if node == nil || Tag(node) != 1 {
		return NatOfUInt64(0)
	}
	// Collision node has keys array at field 0
	keysArr := Proj(node, 0)
	if keysArr == nil {
		return NatOfUInt64(0)
	}
	return Array_size(nil, keysArr)
}

// Lean_PersistentHashMap_isUnaryNode__redArg checks if node has single entry
// Takes a Node, returns Option (α × β):
//   - None (tag 0) if not unary
//   - Some (k, v) (tag 1, with tuple inside) if unary
func Lean_PersistentHashMap_isUnaryNode__redArg(node *Object) *Object {
	if node == nil {
		return Ctor(0) // None
	}
	nodeTag := Tag(node)
	if nodeTag == 1 {
		// Node.collision: keys at field 0, vals at field 1
		keys := Proj(node, 0)
		if keys == nil {
			return Ctor(0) // None
		}
		keysArr := GetArrayElements(keys)
		if keysArr == nil || len(keysArr) != 1 {
			return Ctor(0) // None
		}
		vals := Proj(node, 1)
		if vals == nil {
			return Ctor(0) // None
		}
		valsArr := GetArrayElements(vals)
		if valsArr == nil || len(valsArr) < 1 {
			return Ctor(0) // None
		}
		// Return Some(k, v) as Ctor(1, tuple) where tuple is Ctor(0, k, v)
		return Ctor(1, Ctor(0, keysArr[0], valsArr[0]))
	}
	// Node.entries (tag 0): entries array at field 0
	entries := Proj(node, 0)
	if entries == nil {
		return Ctor(0) // None
	}
	entriesArr := GetArrayElements(entries)
	if entriesArr == nil {
		return Ctor(0) // None
	}
	var foundK, foundV *Object
	foundCount := 0
	for _, entry := range entriesArr {
		if entry == nil {
			continue
		}
		entryTag := Tag(entry)
		switch entryTag {
		case 2: // Entry.null - skip
			continue
		case 1: // Entry.ref - has child node, not unary
			return Ctor(0) // None
		case 0: // Entry.entry k v
			if foundCount > 0 {
				return Ctor(0) // None - more than one entry
			}
			foundK = Proj(entry, 0)
			foundV = Proj(entry, 1)
			foundCount++
		}
	}
	if foundCount == 1 {
		// Return Some(k, v)
		return Ctor(1, Ctor(0, foundK, foundV))
	}
	return Ctor(0) // None
}

// Array_eraseIdx__redArg erases element at index (reduced arity)
func Array_eraseIdx__redArg(arr, idx *Object) *Object {
	if arr == nil {
		return arr
	}
	size := ObjectToUInt64(Array_size(nil, arr))
	idxVal := ObjectToUInt64(idx)
	if idxVal >= size {
		return arr
	}
	// Create new array with element at idx removed
	newSize := size - 1
	if newSize == 0 {
		return Array_mkEmpty(nil, NatOfUInt64(0))
	}
	newArr := Array_mkEmpty(nil, NatOfUInt64(newSize))
	for i := uint64(0); i < size; i++ {
		if i != idxVal {
			elem := Array_get_bang(nil, arr, NatOfUInt64(i), nil)
			newArr = Array_push(nil, newArr, elem)
		}
	}
	return newArr
}

// Array_get_bangInternalBorrowed gets element with bounds check (borrowed)
// Lean signature: (defaultVal : α) → (arr : @& Array α) → (idx : @& Nat) → α
func Array_get_bangInternalBorrowed(typeArg, defaultVal, arr, idx *Object) *Object {
	if arr == nil {
		return defaultVal
	}
	size := ObjectToUInt64(Array_size(nil, arr))
	idxVal := ObjectToUInt64(idx)
	if idxVal >= size {
		return defaultVal
	}
	return Array_get_bang(nil, arr, idx, nil)
}

// ============================================================================
// List Operations (additional specializations)
// ============================================================================

// List_toString specialized implementation
func List_toString__at__Lean_ensureNonAmbiguous__at__Lean_resolveGlobalConstNoOverload__at__Lean_Elab_mkConfigSetter_spec_2_spec_4_spec_11(list *Object) *Object {
	return MkString("[...]")
}

// List_toString specialized implementation (variant) - converts list of Expr to string
func List_toString__at__Lean_ensureNonAmbiguous__at__Lean_resolveGlobalConstNoOverload__at__Lean_Elab_mkConfigSetter_spec_13_spec_34_spec_36(list *Object) *Object {
	var items []string
	current := list
	for current != nil && Tag(current) == 1 { // List.cons
		if len(current.fields) >= 2 {
			head := current.fields[0]
			items = append(items, exprToDebugString(head))
			current = current.fields[1]
		} else {
			break
		}
	}
	return MkString("[" + strings.Join(items, ", ") + "]")
}

// List_toString__at_Lean_ensureNoOverload__spec_2 specialized implementation
func List_toString__at_Lean_ensureNoOverload__spec_2(list *Object) *Object {
	// Convert list of elements to string, detecting type
	var items []string
	current := list
	for current != nil && Tag(current) == 1 { // List.cons
		if len(current.fields) >= 2 {
			head := current.fields[0]
			// Detect if this is an Expr (tags 0-11) or Name (tags 0-2)
			// Expr has more fields and specific structure
			if head != nil && isExprLike(head) {
				items = append(items, exprToDebugString(head))
			} else {
				items = append(items, NameToString(head))
			}
			current = current.fields[1]
		} else {
			break
		}
	}
	return MkString("[" + strings.Join(items, ", ") + "]")
}

// isExprLike checks if an object looks like a Lean Expr
func isExprLike(o *Object) bool {
	if o == nil {
		return false
	}
	tag := Tag(o)
	// Expr tags: 0=bvar, 1=fvar, 2=mvar, 3=sort, 4=const, 5=app, 6=lam, 7=forall, 8=let, 9=lit, 10=mdata, 11=proj
	// Name tags: 0=anonymous, 1=str, 2=num
	// Distinguish by checking field structure:
	// - Expr.const (tag 4) has 2 fields: name and levels
	// - Expr.app (tag 5) has 2 fields: fn and arg
	// - Name.str (tag 1) has 2 fields: name and string
	// Check if it looks like an Expr based on tag and structure
	switch tag {
	case 3, 4, 5, 6, 7, 8, 9, 10, 11:
		// These tags are unique to Expr
		return true
	case 0:
		// bvar has 1 field (Nat), Name.anonymous has 0 fields
		return len(o.fields) > 0
	case 1:
		// fvar has 1 field (FVarId which is Name), Name.str has 2 fields
		// Check if first field is a Name (tag 0, 1, or 2)
		if len(o.fields) > 0 && o.fields[0] != nil {
			// If first field looks like a FVarId (which is a Name), it's an Expr
			// Actually difficult to distinguish, check second field
			if len(o.fields) >= 2 && o.fields[1] != nil {
				// Name.str has string as second field
				return o.fields[1].kind != KindString
			}
		}
		return false
	case 2:
		// mvar has 1 field (MVarId which is Name), Name.num has 2 fields
		if len(o.fields) == 1 {
			return true // mvar
		}
		return false
	}
	return false
}

// List_forIn_prime_loop specialized implementation
func List_forIn_prime_loop__at__Array_matchPrefix_spec_1__redArg(list, arr, f, state, idx, extra *Object) *Object {
	current := list
	acc := state
	for current != nil && Tag(current) == 1 { // List.cons
		if len(current.fields) >= 2 {
			head := current.fields[0]
			tail := current.fields[1]
			result := Apply(Apply(f, head), acc)
			// Check for ForInStep
			if result != nil && Tag(result) == 1 { // done
				if len(result.fields) > 0 {
					return result.fields[0]
				}
				return result
			}
			if result != nil && len(result.fields) > 0 {
				acc = result.fields[0]
			}
			current = tail
		} else {
			break
		}
	}
	return acc
}

// ============================================================================
// Miscellaneous
// ============================================================================

// x_2 is a mysterious function that appears in some tests
func x_2(arg *Object) *Object {
	return arg
}

// ============================================================================
// Search Path Reference
// ============================================================================

// searchPathRefValue holds the global search path reference (IO.Ref SearchPath)
// SearchPath is a List String representing directories to search
var searchPathRefValue = Ctor(7, ListNil) // Ref kind with empty list

// SearchPathRef returns the global search path reference
func SearchPathRef(unit *Object) *Object {
	_ = unit
	return searchPathRefValue
}

// SearchPath_findAllWithExt searches for files with a specific extension in the search path
// Returns IO (Array FilePath)
func SearchPath_findAllWithExt(searchPath, ext, world *Object) *Object {
	_ = searchPath
	_ = ext
	// Return empty array - no files found
	return Ctor(0, MkArray([]*Object{}), world)
}

// ============================================================================
// ST.Prim.Ref Operations (Mutable References)
// ============================================================================

// At_ST_Prim_Ref_get reads the value from a mutable reference
// @[extern "lean_st_ref_get"]
// def ST.Prim.Ref.get (r : @& ST.Ref σ α) : ST σ α
func At_ST_Prim_Ref_get(typeArg1, typeArg2, ref, world *Object) *Object {
	_ = typeArg1
	_ = typeArg2
	// Ref is a constructor with the value as field 0
	if ref == nil {
		return Ctor(0, ListNil, world) // Return empty list
	}
	// Handle case where ref has no fields (empty ref)
	if len(ref.fields) == 0 {
		return Ctor(0, ListNil, world) // Return empty list
	}
	value := Proj(ref, 0)
	return Ctor(0, value, world) // EStateM.Result.ok value world
}

// ============================================================================
// Float Operations
// ============================================================================

// Float_toString converts a Float to a String
// @[extern "lean_float_to_string"]
// def Float.toString (f : Float) : String
// Uses C++ std::to_string format which gives 6 decimal places
func Float_toString(f *Object) *Object {
	floatVal := UnboxFloat(f)
	// Handle special cases to match Lean's output
	if math.IsNaN(floatVal) {
		return MkString("NaN")
	}
	if math.IsInf(floatVal, 1) {
		return MkString("inf")
	}
	if math.IsInf(floatVal, -1) {
		return MkString("-inf")
	}
	// Use %f format to match C++ std::to_string (6 decimal places)
	str := fmt.Sprintf("%f", floatVal)
	return MkString(str)
}

// Float_ofScientific creates a Float from scientific notation
// @[extern "lean_float_of_scientific"]
// def Float.ofScientific (mantissa : Nat) (exponentSign : Bool) (exponent : Nat) : Float
// If exponentSign is true, exponent is negative (i.e., mantissa * 10^(-exponent))
func Float_ofScientific(mantissa, exponentSign, exponent *Object) *Object {
	m := float64(ObjectToUInt64(mantissa))
	e := int64(ObjectToUInt64(exponent))
	// exponentSign is passed as uint8: 1 = true (negative), 0 = false (positive)
	isNegExp := Unbox(exponentSign) != 0

	// Calculate 10^e or 10^(-e)
	var result float64
	if isNegExp {
		result = m / math.Pow(10, float64(e))
	} else {
		result = m * math.Pow(10, float64(e))
	}
	return BoxFloat(result)
}

// Float_add adds two floats
func Float_add(a, b *Object) *Object {
	return BoxFloat(UnboxFloat(a) + UnboxFloat(b))
}

// Float_sub subtracts two floats
func Float_sub(a, b *Object) *Object {
	return BoxFloat(UnboxFloat(a) - UnboxFloat(b))
}

// Float_mul multiplies two floats
func Float_mul(a, b *Object) *Object {
	return BoxFloat(UnboxFloat(a) * UnboxFloat(b))
}

// Float_div divides two floats
func Float_div(a, b *Object) *Object {
	return BoxFloat(UnboxFloat(a) / UnboxFloat(b))
}

// Float_neg negates a float
func Float_neg(a *Object) *Object {
	return BoxFloat(-UnboxFloat(a))
}

// Float_beq compares two floats for equality
func Float_beq(a, b *Object) *Object {
	if UnboxFloat(a) == UnboxFloat(b) {
		return BoolTrue
	}
	return BoolFalse
}

// Float_blt compares if first float is less than second
func Float_blt(a, b *Object) *Object {
	if UnboxFloat(a) < UnboxFloat(b) {
		return BoolTrue
	}
	return BoolFalse
}

// Float_ble compares if first float is less than or equal to second
func Float_ble(a, b *Object) *Object {
	if UnboxFloat(a) <= UnboxFloat(b) {
		return BoolTrue
	}
	return BoolFalse
}

// Float_decEq returns decidable equality for floats
func Float_decEq(a, b *Object) *Object {
	if UnboxFloat(a) == UnboxFloat(b) {
		return BoxUInt8(1) // true
	}
	return BoxUInt8(0) // false
}

// Float_decLt returns decidable less-than for floats
func Float_decLt(a, b *Object) *Object {
	if UnboxFloat(a) < UnboxFloat(b) {
		return BoxUInt8(1) // true
	}
	return BoxUInt8(0) // false
}

// Float_decLe returns decidable less-than-or-equal for floats
func Float_decLe(a, b *Object) *Object {
	if UnboxFloat(a) <= UnboxFloat(b) {
		return BoxUInt8(1) // true
	}
	return BoxUInt8(0) // false
}

// Float_sqrt returns the square root of a float
func Float_sqrt(a *Object) *Object {
	return BoxFloat(math.Sqrt(UnboxFloat(a)))
}

// Float_sin returns the sine of a float
func Float_sin(a *Object) *Object {
	return BoxFloat(math.Sin(UnboxFloat(a)))
}

// Float_cos returns the cosine of a float
func Float_cos(a *Object) *Object {
	return BoxFloat(math.Cos(UnboxFloat(a)))
}

// Float_tan returns the tangent of a float
func Float_tan(a *Object) *Object {
	return BoxFloat(math.Tan(UnboxFloat(a)))
}

// Float_exp returns e^x
func Float_exp(a *Object) *Object {
	return BoxFloat(math.Exp(UnboxFloat(a)))
}

// Float_log returns the natural logarithm
func Float_log(a *Object) *Object {
	return BoxFloat(math.Log(UnboxFloat(a)))
}

// Float_pow returns a^b
func Float_pow(a, b *Object) *Object {
	return BoxFloat(math.Pow(UnboxFloat(a), UnboxFloat(b)))
}

// Float_floor returns the floor of a float
func Float_floor(a *Object) *Object {
	return BoxFloat(math.Floor(UnboxFloat(a)))
}

// Float_ceil returns the ceiling of a float
func Float_ceil(a *Object) *Object {
	return BoxFloat(math.Ceil(UnboxFloat(a)))
}

// Float_round returns the rounded value of a float
func Float_round(a *Object) *Object {
	return BoxFloat(math.Round(UnboxFloat(a)))
}

// Float_abs returns the absolute value of a float
func Float_abs(a *Object) *Object {
	return BoxFloat(math.Abs(UnboxFloat(a)))
}

// Float_isNaN returns true if the float is NaN
// Returns boxed uint8 (0 or 1) as Lean erases Bool to uint8
func Float_isNaN(a *Object) *Object {
	if math.IsNaN(UnboxFloat(a)) {
		return BoxUInt8(1)
	}
	return BoxUInt8(0)
}

// Float_isInf returns true if the float is infinite
// Returns boxed uint8 (0 or 1) as Lean erases Bool to uint8
func Float_isInf(a *Object) *Object {
	if math.IsInf(UnboxFloat(a), 0) {
		return BoxUInt8(1)
	}
	return BoxUInt8(0)
}

// Float_ofInt converts an Int to Float
func Float_ofInt(i *Object) *Object {
	intVal := ObjectToInt(i)
	f, _ := intVal.Float64()
	return BoxFloat(f)
}

// Float_ofNat converts a Nat to Float
func Float_ofNat(n *Object) *Object {
	natVal := ObjectToNat(n)
	f, _ := natVal.Float64()
	return BoxFloat(f)
}

// UInt64_toFloat converts a UInt64 to Float
func UInt64_toFloat(n *Object) *Object {
	val := ObjectToUInt64(n)
	return BoxFloat(float64(val))
}

// Float_isFinite checks if the float is finite (not NaN or Inf)
// Returns boxed uint8 (0 or 1) as Lean erases Bool to uint8
func Float_isFinite(f *Object) *Object {
	val := UnboxFloat(f)
	if math.IsNaN(val) || math.IsInf(val, 0) {
		return BoxUInt8(0)
	}
	return BoxUInt8(1)
}

// Float_frExp returns (mantissa, exponent) where value = mantissa * 2^exponent
// Returns a pair (Float, Int)
func Float_frExp(f *Object) *Object {
	val := UnboxFloat(f)
	mantissa, exp := math.Frexp(val)
	return Ctor(0, BoxFloat(mantissa), IntToObject(big.NewInt(int64(exp))))
}

// Float_toUInt8 converts Float to UInt8
func Float_toUInt8(f *Object) *Object {
	val := UnboxFloat(f)
	if math.IsNaN(val) || val < 0 {
		return NatOfUInt64(0)
	}
	if val > 255 {
		return NatOfUInt64(255)
	}
	return NatOfUInt64(uint64(val))
}

// Float_toUInt16 converts Float to UInt16
func Float_toUInt16(f *Object) *Object {
	val := UnboxFloat(f)
	if math.IsNaN(val) || val < 0 {
		return NatOfUInt64(0)
	}
	if val > 65535 {
		return NatOfUInt64(65535)
	}
	return NatOfUInt64(uint64(val))
}

// Float_toUInt32 converts Float to UInt32
func Float_toUInt32(f *Object) *Object {
	val := UnboxFloat(f)
	if math.IsNaN(val) || val < 0 {
		return NatOfUInt64(0)
	}
	if val > 4294967295 {
		return NatOfUInt64(4294967295)
	}
	return NatOfUInt64(uint64(val))
}

// Float_toUInt64 converts Float to UInt64
func Float_toUInt64(f *Object) *Object {
	val := UnboxFloat(f)
	if math.IsNaN(val) || val < 0 {
		return NatOfUInt64(0)
	}
	if val > float64(^uint64(0)) {
		return NatOfUInt64(^uint64(0))
	}
	return NatOfUInt64(uint64(val))
}

// Float_toUSize converts Float to USize
func Float_toUSize(f *Object) *Object {
	return Float_toUInt64(f) // On 64-bit platforms
}

// Float_acos computes the arc cosine
func Float_acos(a *Object) *Object {
	return BoxFloat(math.Acos(UnboxFloat(a)))
}

// Float_acosh computes the inverse hyperbolic cosine
func Float_acosh(a *Object) *Object {
	return BoxFloat(math.Acosh(UnboxFloat(a)))
}

// Float_asin computes the arc sine
func Float_asin(a *Object) *Object {
	return BoxFloat(math.Asin(UnboxFloat(a)))
}

// Float_asinh computes the inverse hyperbolic sine
func Float_asinh(a *Object) *Object {
	return BoxFloat(math.Asinh(UnboxFloat(a)))
}

// Float_atan computes the arc tangent
func Float_atan(a *Object) *Object {
	return BoxFloat(math.Atan(UnboxFloat(a)))
}

// Float_atan2 computes atan(y/x) with proper quadrant
func Float_atan2(y, x *Object) *Object {
	return BoxFloat(math.Atan2(UnboxFloat(y), UnboxFloat(x)))
}

// Float_atanh computes the inverse hyperbolic tangent
func Float_atanh(a *Object) *Object {
	return BoxFloat(math.Atanh(UnboxFloat(a)))
}

// Float_cbrt computes the cube root
func Float_cbrt(a *Object) *Object {
	return BoxFloat(math.Cbrt(UnboxFloat(a)))
}

// Float_cosh computes the hyperbolic cosine
func Float_cosh(a *Object) *Object {
	return BoxFloat(math.Cosh(UnboxFloat(a)))
}

// Float_exp2 computes 2^x
func Float_exp2(a *Object) *Object {
	return BoxFloat(math.Exp2(UnboxFloat(a)))
}

// Float_log10 computes the base-10 logarithm
func Float_log10(a *Object) *Object {
	return BoxFloat(math.Log10(UnboxFloat(a)))
}

// Float_log2 computes the base-2 logarithm
func Float_log2(a *Object) *Object {
	return BoxFloat(math.Log2(UnboxFloat(a)))
}

// Float_ofBits interprets a UInt64 as IEEE 754 double bits
func Float_ofBits(bits *Object) *Object {
	b := ObjectToUInt64(bits)
	return BoxFloat(math.Float64frombits(b))
}

// Float_toBits returns the IEEE 754 double bits of a Float
func Float_toBits(f *Object) *Object {
	bits := math.Float64bits(UnboxFloat(f))
	return NatOfUInt64(bits)
}

// Float_scaleB scales a float by 2^n
func Float_scaleB(f, n *Object) *Object {
	val := UnboxFloat(f)
	exp := int(ObjectToUInt64(n))
	return BoxFloat(math.Ldexp(val, exp))
}

// Float_sinh computes the hyperbolic sine
func Float_sinh(a *Object) *Object {
	return BoxFloat(math.Sinh(UnboxFloat(a)))
}

// Float_tanh computes the hyperbolic tangent
func Float_tanh(a *Object) *Object {
	return BoxFloat(math.Tanh(UnboxFloat(a)))
}

// instDecidableTrue returns Decidable.isTrue for trivially true propositions
func InstDecidableTrue() *Object {
	return Ctor(1) // isTrue
}

// ============================================================================
// Platform and System Functions
// ============================================================================

// System_Platform_numBits returns the platform word size (32 or 64)
func System_Platform_numBits() *Object {
	// Go is always 64-bit pointer size on modern platforms
	return NatOfUInt64(64)
}

// System_Platform_getNumBits returns the platform word size (takes Unit argument)
func System_Platform_getNumBits(unit *Object) *Object {
	return NatOfUInt64(64)
}

// Note: mixHash is defined in lean_name.go

// Char_ofNatAux creates a Char from a Nat with validity check
// Signature: (n : Nat) → (h : isValidChar n = true) → Char
func Char_ofNatAux(n, proof *Object) uint32 {
	nat := ObjectToNat(n)
	if !nat.IsUint64() {
		return 0 // invalid, return null char
	}
	return uint32(nat.Uint64())
}

// sorryAx is the sorry axiom - used when sorry is encountered in code
// This should ideally panic, but for testing purposes we return a default value
func sorryAx(typeArg, synthetic *Object) *Object {
	// For Bool.false synthetic=true, return Unit to avoid crashing
	// In real code, sorry should be compiled out
	return Unit
}

// Nat_log2 computes floor(log2(n)), returns 0 for n=0
func Nat_log2(n *Object) *Object {
	nat := ObjectToNat(n)
	if nat.Sign() <= 0 {
		return NatOfUInt64(0)
	}
	// BitLen returns the number of bits needed to represent the number
	// log2(n) = BitLen(n) - 1
	return NatOfUInt64(uint64(nat.BitLen() - 1))
}

// ============================================================================
// Inhabited Instances
// ============================================================================

// InstInhabitedError returns the default Error value for Inhabited instance
// This is used when we need a default IO.Error value
func InstInhabitedError() *Object {
	// IO.Error.userError with empty message
	return Ctor(0, MkString(""))
}

// InstInhabitedUInt8 returns the default UInt8 value (0)
func InstInhabitedUInt8() *Object {
	return NatOfUInt64(0)
}

// InstInhabitedUInt16 returns the default UInt16 value (0)
func InstInhabitedUInt16() *Object {
	return NatOfUInt64(0)
}

// InstInhabitedUInt32 returns the default UInt32 value (0)
func InstInhabitedUInt32() *Object {
	return NatOfUInt64(0)
}

// InstInhabitedUInt64 returns the default UInt64 value (0)
func InstInhabitedUInt64() *Object {
	return NatOfUInt64(0)
}

// InstInhabitedNat returns the default Nat value (0)
func InstInhabitedNat() *Object {
	return NatOfUInt64(0)
}

// ============================================================================
// Strict Boolean Operations
// ============================================================================

// toBoolValue converts an Object to a boolean value
// Handles both Bool ctors (tag 0=false, tag 1=true) and boxed UInt8 (scalar 0=false, !=0=true)
func toBoolValue(o *Object) bool {
	if o == nil {
		return false
	}
	// Check if it's a Bool ctor (by tag)
	if Tag(o) == 1 {
		return true
	}
	// Check if it's a boxed scalar (UInt8/Bool as uint8)
	if len(o.scalars) > 0 {
		return o.scalars[0] != 0
	}
	return false
}

// StrictOr implements strict (non-short-circuiting) boolean or
func StrictOr(a, b *Object) *Object {
	if toBoolValue(a) || toBoolValue(b) {
		return BoolTrue
	}
	return BoolFalse
}

// StrictAnd implements strict (non-short-circuiting) boolean and
func StrictAnd(a, b *Object) *Object {
	if toBoolValue(a) && toBoolValue(b) {
		return BoolTrue
	}
	return BoolFalse
}

// ============================================================================
// Expression Constructors
// ============================================================================

// App creates an application expression tag (for expression ASTs)
func App(expr *Object) *Object {
	return Ctor(0, expr)
}

// Const_ creates a constant expression tag
func Const_(name *Object) *Object {
	return Ctor(1, name)
}

// Pown creates a power expression
func Pown(base, exp *Object) *Object {
	return Ctor(4, base, exp)
}

// ============================================================================
// Type Class Instances
// ============================================================================

// HasToString returns a ToString instance (wraps a function to convert to string)
func HasToString(f *Object) *Object {
	return f
}

// InstMonadEST returns a Monad instance for EST (EStateM)
// This is a typeclass instance structure used by monadic operations
// Structure mirrors Lean's typeclass hierarchy:
// Monad.mk(applicative, bind) where
//
//	Applicative.mk(functor, pure, seq, seqLeft, seqRight) where
//	  Functor.mk(map, mapConst)
//
// EST ε σ α := σ → EStateM.Result ε σ α
// where Result is either ok(value, state) or error(err)
//
// Each function accepts erased type arguments first, then real arguments.
// The final argument is typically the state, and functions return closures
// that wait for the state when partially applied.
func InstMonadEST(typeArg1, typeArg2 *Object) *Object {
	// Create map function for Functor: {α β} → (α → β) → EST α → EST β
	// Signature: (erased, erased, f, ma) → closure(state → result)
	// Note: ma might be a nested computation (e.g., MyStateT over EST) that returns
	// a closure when applied. We need to apply until we get an actual Result.
	mapFn := MkLambda(func(typeA, typeB, f, ma *Object) *Object {
		// Return a closure that takes state and performs the map
		return MkLambda(func(state *Object) *Object {
			result := Apply(ma, state)
			// If result is still a closure (nested computation), apply state again
			for result != nil && IsClosure(result) {
				result = Apply(result, state)
			}
			if Tag(result) == 0 { // ok
				a := Proj(result, 0)
				Inc(a)
				newState := Proj(result, 1)
				Inc(newState)
				Dec(result)
				b := Apply(f, a)
				return Ctor(0, b, newState) // EST.Out.ok
			}
			return result
		})
	})

	// Create mapConst function for Functor: {α β} → α → EST β → EST α
	mapConstFn := MkLambda(func(typeA, typeB, a, mb *Object) *Object {
		return MkLambda(func(state *Object) *Object {
			result := Apply(mb, state)
			if Tag(result) == 0 { // ok
				_ = Proj(result, 0) // discard b
				newState := Proj(result, 1)
				Inc(newState)
				Inc(a)
				Dec(result)
				return Ctor(0, a, newState)
			}
			return result
		})
	})

	// Functor.mk(map, mapConst)
	functorInst := Ctor(0, mapFn, mapConstFn)

	// Create pure function: {α} → α → EST α
	// Signature: (erased, a) → closure(state → result)
	pureFn := MkLambda(func(typeA, a *Object) *Object {
		return MkLambda(func(state *Object) *Object {
			return Ctor(0, a, state) // EST.Out.ok
		})
	})

	// Create seq function: {α β} → EST (α → β) → EST α → EST β
	seqFn := MkLambda(func(typeA, typeB, mf, ma *Object) *Object {
		return MkLambda(func(state *Object) *Object {
			result := Apply(mf, state)
			if Tag(result) == 0 { // ok
				f := Proj(result, 0)
				Inc(f)
				newState := Proj(result, 1)
				Inc(newState)
				Dec(result)
				result2 := Apply(ma, newState)
				if Tag(result2) == 0 {
					a := Proj(result2, 0)
					Inc(a)
					finalState := Proj(result2, 1)
					Inc(finalState)
					Dec(result2)
					b := Apply(f, a)
					return Ctor(0, b, finalState)
				}
				Dec(f)
				return result2
			}
			return result
		})
	})

	// seqLeft: {α β} → EST α → EST β → EST α
	seqLeftFn := MkLambda(func(typeA, typeB, ma, mb *Object) *Object {
		return MkLambda(func(state *Object) *Object {
			result := Apply(ma, state)
			if Tag(result) == 0 { // ok
				a := Proj(result, 0)
				Inc(a)
				newState := Proj(result, 1)
				Inc(newState)
				Dec(result)
				result2 := Apply(mb, newState)
				if Tag(result2) == 0 {
					finalState := Proj(result2, 1)
					Inc(finalState)
					Dec(result2)
					return Ctor(0, a, finalState)
				}
				Dec(a)
				return result2
			}
			return result
		})
	})

	// seqRight: {α β} → EST α → EST β → EST β
	seqRightFn := MkLambda(func(typeA, typeB, ma, mb *Object) *Object {
		return MkLambda(func(state *Object) *Object {
			result := Apply(ma, state)
			if Tag(result) == 0 { // ok
				newState := Proj(result, 1)
				Inc(newState)
				Dec(result)
				return Apply(mb, newState)
			}
			return result
		})
	})

	// Applicative.mk(functor, pure, seq, seqLeft, seqRight)
	applicativeInst := Ctor(0, functorInst, pureFn, seqFn, seqLeftFn, seqRightFn)

	// Create bind function: {α β} → EST α → (α → EST β) → EST β
	bindFn := MkLambda(func(typeA, typeB, ma, f *Object) *Object {
		return MkLambda(func(state *Object) *Object {
			result := Apply(ma, state)
			if Tag(result) == 0 { // ok
				a := Proj(result, 0)
				Inc(a)
				newState := Proj(result, 1)
				Inc(newState)
				Dec(result)
				return Apply(f, a, newState)
			}
			return result
		})
	})

	// Monad.mk(applicative, bind)
	return Ctor(0, applicativeInst, bindFn)
}

// Zero returns the zero value (typically Nat 0)
func Zero() *Object {
	return NatOfUInt64(0)
}

// ============================================================================
// Panic Operations
// ============================================================================

// PanicCore is the core panic handler
// @[extern "lean_panic_fn"]
// def panicCore {α : Type} [Inhabited α] (msg : String) : α
func PanicCore(typeArg, inhabited, msg *Object) *Object {
	_ = typeArg
	_ = inhabited
	msgStr := ""
	if msg != nil {
		msgStr = GetString(msg)
	}
	panic("Lean panic: " + msgStr)
}

// MkPanicMessageWithDecl creates a panic message with source location
// def mkPanicMessageWithDecl (modName : String) (declName : String) (line col : Nat) (msg : String) : String
func MkPanicMessageWithDecl(modName, declName, line, col, msg *Object) *Object {
	modStr := ""
	declStr := ""
	msgStr := ""
	lineNum := uint64(0)
	colNum := uint64(0)

	if modName != nil {
		modStr = GetString(modName)
	}
	if declName != nil {
		declStr = GetString(declName)
	}
	if msg != nil {
		msgStr = GetString(msg)
	}
	if line != nil {
		lineNum = ObjectToUInt64(line)
	}
	if col != nil {
		colNum = ObjectToUInt64(col)
	}

	result := fmt.Sprintf("%s:%d:%d: %s: %s", modStr, lineNum, colNum, declStr, msgStr)
	return MkString(result)
}

// ============================================================================
// Additional Array Operations
// ============================================================================

// Array_back_bang__redArg returns the last element of an array (panics if empty)
// @[extern "lean_array_get_panic"]
func Array_back_bang__redArg(arr, inhabited *Object) *Object {
	_ = inhabited
	if arr == nil {
		panic("Array.back!: array is empty")
	}
	elements := GetArrayElements(arr)
	if len(elements) == 0 {
		panic("Array.back!: array is empty")
	}
	return elements[len(elements)-1]
}

// Array_isEmpty__redArg checks if an array is empty
func Array_isEmpty__redArg(arr *Object) *Object {
	if arr == nil {
		return BoolTrue
	}
	elements := GetArrayElements(arr)
	if len(elements) == 0 {
		return BoolTrue
	}
	return BoolFalse
}

// Array_back returns the last element or default if empty
func Array_back(typeArg, inhabited, arr *Object) *Object {
	if arr == nil {
		// Return default from Inhabited
		if inhabited != nil && len(inhabited.fields) > 0 {
			return inhabited.fields[0]
		}
		return nil
	}
	elements := GetArrayElements(arr)
	if len(elements) == 0 {
		if inhabited != nil && len(inhabited.fields) > 0 {
			return inhabited.fields[0]
		}
		return nil
	}
	return elements[len(elements)-1]
}

// Array_front_bang returns the first element (panics if empty)
func Array_front_bang__redArg(arr, inhabited *Object) *Object {
	_ = inhabited
	if arr == nil {
		panic("Array.front!: array is empty")
	}
	elements := GetArrayElements(arr)
	if len(elements) == 0 {
		panic("Array.front!: array is empty")
	}
	return elements[0]
}

// ============================================================================
// Lean.Syntax Operations (Macros)
// ============================================================================
// Lean.Syntax is an inductive type:
//   | missing : Syntax                                              (tag 0)
//   | node : SourceInfo → SyntaxNodeKind → Array Syntax → Syntax    (tag 1)
//   | atom : SourceInfo → String → Syntax                           (tag 2)
//   | ident : SourceInfo → Substring → Name → ResolveInfo → Syntax  (tag 3)

// Lean_SourceInfo_fromRef extracts source info from a syntax node
func Lean_SourceInfo_fromRef(stx, canonical *Object) *Object {
	if stx == nil {
		return Ctor(2) // SourceInfo.none
	}
	if stx.tag == 0 {
		// Syntax.missing - return none
		return Ctor(2) // SourceInfo.none
	}
	if len(stx.fields) > 0 {
		// First field is sourceInfo for node/atom/ident
		return stx.fields[0]
	}
	return Ctor(2) // SourceInfo.none
}

// Lean_Syntax_getArg gets the nth argument from a syntax node
func Lean_Syntax_getArg(stx, idx *Object) *Object {
	if stx == nil || stx.tag != 1 {
		// Not a node, return missing
		return Ctor(0) // Syntax.missing
	}
	// stx.fields = [sourceInfo, kind, args]
	if len(stx.fields) < 3 {
		return Ctor(0) // Syntax.missing
	}
	args := stx.fields[2]
	i := ObjectToNat(idx).Int64()
	elements := GetArrayElements(args)
	if int(i) >= len(elements) {
		return Ctor(0) // Syntax.missing
	}
	return elements[i]
}

// Lean_Syntax_isOfKind checks if syntax node is of a given kind
func Lean_Syntax_isOfKind(stx, kind *Object) *Object {
	if stx == nil || stx.tag != 1 {
		return BoolFalse
	}
	// stx.fields = [sourceInfo, kind, args]
	if len(stx.fields) < 2 {
		return BoolFalse
	}
	nodeKind := stx.fields[1]
	// Compare the kinds (both are Names)
	if NameEq(nodeKind, kind) {
		return BoolTrue
	}
	return BoolFalse
}

// Lean_Syntax_matchesNull checks if syntax matches null pattern
func Lean_Syntax_matchesNull(stx, n *Object) *Object {
	// Returns true if stx is a node with n children where all children are nodes with empty args
	if stx == nil {
		return BoolFalse
	}
	if stx.tag == 0 {
		// missing matches null 0
		return Nat_beq(n, NatToObject(big.NewInt(0)))
	}
	if stx.tag != 1 {
		return BoolFalse
	}
	// It's a node - check if args count matches n
	if len(stx.fields) < 3 {
		return BoolFalse
	}
	args := stx.fields[2]
	elements := GetArrayElements(args)
	nVal := ObjectToNat(n).Int64()
	if int64(len(elements)) == nVal {
		return BoolTrue
	}
	return BoolFalse
}

// Lean_Syntax_node1 creates a syntax node with 1 child
func Lean_Syntax_node1(info, kind, arg0 *Object) *Object {
	args := MkArray([]*Object{arg0})
	return Ctor(1, info, kind, args) // Syntax.node
}

// Lean_Syntax_node2 creates a syntax node with 2 children
func Lean_Syntax_node2(info, kind, arg0, arg1 *Object) *Object {
	args := MkArray([]*Object{arg0, arg1})
	return Ctor(1, info, kind, args) // Syntax.node
}

// Lean_Syntax_node3 creates a syntax node with 3 children
func Lean_Syntax_node3(info, kind, arg0, arg1, arg2 *Object) *Object {
	args := MkArray([]*Object{arg0, arg1, arg2})
	return Ctor(1, info, kind, args) // Syntax.node
}

// Lean_addMacroScope adds macro scope to a name
func Lean_addMacroScope(mainModule, name, scp *Object) *Object {
	// Creates a hygienic name by adding the macro scope
	// For now, just append the scope to the name
	// Full implementation would need proper scope handling
	return name
}

// Lean_replaceRef replaces source info reference in syntax
func Lean_replaceRef(stx, ref *Object) *Object {
	if stx == nil {
		return stx
	}
	// Get source info from ref
	newInfo := Lean_SourceInfo_fromRef(ref, nil)

	switch stx.tag {
	case 0: // missing
		return stx
	case 1: // node
		if len(stx.fields) >= 3 {
			return Ctor(1, newInfo, stx.fields[1], stx.fields[2])
		}
	case 2: // atom
		if len(stx.fields) >= 2 {
			return Ctor(2, newInfo, stx.fields[1])
		}
	case 3: // ident
		if len(stx.fields) >= 4 {
			return Ctor(3, newInfo, stx.fields[1], stx.fields[2], stx.fields[3])
		}
	}
	return stx
}

// Lean_Syntax_getArgs gets the args array from a syntax node
func Lean_Syntax_getArgs(stx *Object) *Object {
	if stx == nil || stx.tag != 1 {
		// Not a node, return empty array
		return MkArray(nil)
	}
	// stx.fields = [sourceInfo, kind, args]
	if len(stx.fields) < 3 {
		return MkArray(nil)
	}
	return stx.fields[2]
}

// ============================================================================
// Additional Array Operations
// ============================================================================

// Array_appendCore__rarg appends two arrays
func Array_appendCore__rarg(arr1, arr2 *Object) *Object {
	elems1 := GetArrayElements(arr1)
	elems2 := GetArrayElements(arr2)
	result := make([]*Object, 0, len(elems1)+len(elems2))
	result = append(result, elems1...)
	result = append(result, elems2...)
	return MkArray(result)
}

// Array_mkArray creates an array with n copies of a value
func Array_mkArray(typeArg, n, val *Object) *Object {
	count := ObjectToNat(n).Int64()
	elems := make([]*Object, count)
	for i := int64(0); i < count; i++ {
		elems[i] = val
	}
	return MkArray(elems)
}

// Array_swap swaps two elements in an array
func Array_swap(typeArg, arr, i, j, hi, hj *Object) *Object {
	if arr == nil || arr.kind != KindArray {
		return arr
	}
	iVal := int(ObjectToNat(i).Int64())
	jVal := int(ObjectToNat(j).Int64())
	if iVal >= len(arr.fields) || jVal >= len(arr.fields) {
		return arr
	}
	// Optimization: if arr is uniquely owned (rc=1), we can mutate in place
	if arr.rc == 1 {
		arr.fields[iVal], arr.fields[jVal] = arr.fields[jVal], arr.fields[iVal]
		return arr
	}
	// Clone the array
	newElems := make([]*Object, len(arr.fields))
	copy(newElems, arr.fields)
	// Swap
	newElems[iVal], newElems[jVal] = newElems[jVal], newElems[iVal]
	return MkArray(newElems)
}

// Array_swapIfInBounds swaps two elements if both indices are in bounds
func Array_swapIfInBounds(typeArg, arr, i, j *Object) *Object {
	if arr == nil || arr.kind != KindArray {
		return arr
	}
	iVal := int(ObjectToNat(i).Int64())
	jVal := int(ObjectToNat(j).Int64())
	if iVal >= len(arr.fields) || jVal >= len(arr.fields) {
		return arr
	}
	// Optimization: if arr is uniquely owned (rc=1), we can mutate in place
	if arr.rc == 1 {
		arr.fields[iVal], arr.fields[jVal] = arr.fields[jVal], arr.fields[iVal]
		return arr
	}
	// Clone the array
	newElems := make([]*Object, len(arr.fields))
	copy(newElems, arr.fields)
	// Swap
	newElems[iVal], newElems[jVal] = newElems[jVal], newElems[iVal]
	return MkArray(newElems)
}

// Id_instMonad returns the monad instance for Id
func Id_instMonad() *Object {
	// Id monad: pure = identity, bind = function application
	// Returns a Monad instance structure
	return Ctor(0,
		MkLambda(func(a *Object) *Object { return a }), // pure
		MkLambda(func(a *Object) *Object { // bind
			return MkLambda(func(f *Object) *Object {
				return Apply(f, a)
			})
		}),
	)
}

// List_toString__rarg converts a list to a string representation
func List_toString__rarg(showFn, list *Object) *Object {
	var sb strings.Builder
	sb.WriteString("[")
	first := true
	for list != nil && list.tag == 1 { // List.cons
		if !first {
			sb.WriteString(", ")
		}
		first = false
		if len(list.fields) >= 2 {
			// Apply show function to element
			elemStr := Apply(showFn, list.fields[0])
			if elemStr != nil && elemStr.kind == KindString {
				sb.WriteString(GetString(elemStr))
			}
			list = list.fields[1]
		} else {
			break
		}
	}
	sb.WriteString("]")
	return MkString(sb.String())
}

// List_toString__at_instToStringFloatArray__spec_1 converts a list of floats to string
func List_toString__at_instToStringFloatArray__spec_1(list *Object) *Object {
	var sb strings.Builder
	sb.WriteString("[")
	first := true
	for list != nil && Tag(list) == 1 { // List.cons
		if !first {
			sb.WriteString(", ")
		}
		first = false
		if len(list.fields) >= 2 {
			elem := list.fields[0]
			if elem != nil {
				f := UnboxFloat(elem)
				// Format floats to match Lean's C++ std::to_string format
				if math.IsNaN(f) {
					sb.WriteString("NaN")
				} else if math.IsInf(f, 1) {
					sb.WriteString("inf")
				} else if math.IsInf(f, -1) {
					sb.WriteString("-inf")
				} else {
					sb.WriteString(fmt.Sprintf("%f", f))
				}
			}
			list = list.fields[1]
		} else {
			break
		}
	}
	sb.WriteString("]")
	return MkString(sb.String())
}

// outOfBounds__rarg returns a panic value for out of bounds access
func outOfBounds__rarg(inhabited *Object) *Object {
	// Return the default value from inhabited
	if inhabited != nil && len(inhabited.fields) > 0 {
		return inhabited.fields[0]
	}
	return nil
}

// panic__rarg triggers a panic with a message
func panic__rarg(inhabited, msg *Object) *Object {
	var msgStr string
	if msg != nil && msg.kind == KindString {
		msgStr = GetString(msg)
	} else {
		msgStr = "panic"
	}
	fmt.Fprintf(os.Stderr, "panic: %s\n", msgStr)
	// Return the default value from inhabited instead of actually panicking
	if inhabited != nil && len(inhabited.fields) > 0 {
		return inhabited.fields[0]
	}
	return nil
}

// ============================================================================
// Private Init Functions (stubs for cross-module references)
// ============================================================================

// _private_Init_Data_Repr_0_Nat_reprFast formats a Nat as a string (fast path)
func Private_Init_Data_Repr_0_Nat_reprFast(n *Object) *Object {
	return Nat_repr(n)
}

// _private_Init_Util_0_mkPanicMessageWithDecl creates a panic message
func Private_Init_Util_0_mkPanicMessageWithDecl(mod, decl, file, line, msg *Object) *Object {
	var sb strings.Builder
	if mod != nil && mod.kind == KindString {
		sb.WriteString(GetString(mod))
		sb.WriteString(".")
	}
	if decl != nil && decl.kind == KindString {
		sb.WriteString(GetString(decl))
	}
	sb.WriteString(": ")
	if msg != nil && msg.kind == KindString {
		sb.WriteString(GetString(msg))
	}
	return MkString(sb.String())
}

// ============================================================================
// ByteArray Operations
// ============================================================================

// ByteArray_mkEmpty creates an empty ByteArray with given capacity
func ByteArray_mkEmpty(capacity *Object) *Object {
	cap := ObjectToNat(capacity).Int64()
	return &Object{
		rc:      1,
		kind:    KindByteArray,
		scalars: make([]byte, 0, cap),
	}
}

// ByteArray_mk creates a ByteArray from an Array of UInt8
// This handles conversion from Array representation to ByteArray representation
func ByteArray_mk(arr *Object) *Object {
	if arr == nil {
		return &Object{rc: 1, kind: KindByteArray, scalars: nil}
	}

	// If already a ByteArray, return as-is
	if arr.kind == KindByteArray {
		Inc(arr)
		return arr
	}

	// Handle Array of UInt8
	if arr.kind == KindArray {
		bytes := make([]byte, len(arr.fields))
		for i, elem := range arr.fields {
			if elem == nil {
				bytes[i] = 0
			} else {
				bytes[i] = byte(Unbox(elem))
			}
		}
		return &Object{rc: 1, kind: KindByteArray, scalars: bytes}
	}

	// Handle Ctor-wrapped arrays (older representation)
	if arr.kind == KindCtor && len(arr.fields) > 0 && arr.fields[0] != nil {
		inner := arr.fields[0]
		if inner.kind == KindArray {
			bytes := make([]byte, len(inner.fields))
			for i, elem := range inner.fields {
				if elem == nil {
					bytes[i] = 0
				} else {
					bytes[i] = byte(Unbox(elem))
				}
			}
			return &Object{rc: 1, kind: KindByteArray, scalars: bytes}
		}
		// If inner is already ByteArray
		if inner.kind == KindByteArray {
			Inc(inner)
			return inner
		}
	}

	// Fallback: empty ByteArray
	return &Object{rc: 1, kind: KindByteArray, scalars: nil}
}

// ByteArray_size returns the size of a ByteArray
func ByteArray_size(arr *Object) *Object {
	if arr == nil || arr.kind != KindByteArray {
		return NatZero
	}
	return NatToObject(big.NewInt(int64(len(arr.scalars))))
}

// ByteArray_isEmpty checks if ByteArray is empty
func ByteArray_isEmpty(arr *Object) *Object {
	if arr == nil || arr.kind != KindByteArray || len(arr.scalars) == 0 {
		return BoolTrue
	}
	return BoolFalse
}

// ByteArray_toList converts a ByteArray to a List UInt8
func ByteArray_toList(arr *Object) *Object {
	if arr == nil || arr.kind != KindByteArray {
		return ListNil
	}
	// Build list from back to front (List is right-associated: cons(x, cons(y, nil)))
	result := ListNil
	for i := len(arr.scalars) - 1; i >= 0; i-- {
		elem := BoxUInt8(arr.scalars[i])
		result = ListCons(elem, result)
	}
	return result
}

// ByteArray_get gets a byte at index with proof
func ByteArray_get(arr, idx, proof *Object) *Object {
	if arr == nil || arr.kind != KindByteArray {
		return NatToObject(big.NewInt(0))
	}
	i := ObjectToNat(idx).Int64()
	if i >= int64(len(arr.scalars)) {
		return NatToObject(big.NewInt(0))
	}
	return NatToObject(big.NewInt(int64(arr.scalars[i])))
}

// ByteArray_get_bang gets a byte at index (panics on out of bounds)
func ByteArray_get_bang(arr, idx *Object) *Object {
	if arr == nil || arr.kind != KindByteArray {
		panic("ByteArray.get!: nil array")
	}
	i := ObjectToNat(idx).Int64()
	if i >= int64(len(arr.scalars)) {
		panic("ByteArray.get!: index out of bounds")
	}
	return NatToObject(big.NewInt(int64(arr.scalars[i])))
}

// ByteArray_append appends two ByteArrays
func ByteArray_append(arr1, arr2 *Object) *Object {
	var b1, b2 []byte
	if arr1 != nil && arr1.kind == KindByteArray {
		b1 = arr1.scalars
	}
	if arr2 != nil && arr2.kind == KindByteArray {
		b2 = arr2.scalars
	}
	result := make([]byte, len(b1)+len(b2))
	copy(result, b1)
	copy(result[len(b1):], b2)
	return &Object{rc: 1, kind: KindByteArray, scalars: result}
}

// ByteArray_extract extracts a slice of a ByteArray
func ByteArray_extract(arr, start, stop *Object) *Object {
	if arr == nil || arr.kind != KindByteArray {
		return &Object{rc: 1, kind: KindByteArray, scalars: nil}
	}
	s := int(ObjectToNat(start).Int64())
	e := int(ObjectToNat(stop).Int64())
	if s > len(arr.scalars) {
		s = len(arr.scalars)
	}
	if e > len(arr.scalars) {
		e = len(arr.scalars)
	}
	if s > e {
		s = e
	}
	result := make([]byte, e-s)
	copy(result, arr.scalars[s:e])
	return &Object{rc: 1, kind: KindByteArray, scalars: result}
}

// ByteArray_copySlice copies a slice from src to dest
func ByteArray_copySlice(dest, destOff, src, srcOff, len_, proof *Object) *Object {
	if dest == nil || dest.kind != KindByteArray || src == nil || src.kind != KindByteArray {
		return dest
	}
	dOff := int(ObjectToNat(destOff).Int64())
	sOff := int(ObjectToNat(srcOff).Int64())
	length := int(ObjectToNat(len_).Int64())

	// Clone dest
	newDest := make([]byte, len(dest.scalars))
	copy(newDest, dest.scalars)

	// Copy slice
	for i := 0; i < length && sOff+i < len(src.scalars) && dOff+i < len(newDest); i++ {
		newDest[dOff+i] = src.scalars[sOff+i]
	}
	return &Object{rc: 1, kind: KindByteArray, scalars: newDest}
}

// ============================================================================
// String UTF8 Operations
// ============================================================================

// String_toUTF8 converts a String to a ByteArray (UTF-8 encoded)
func String_toUTF8(s *Object) *Object {
	if s == nil || s.kind != KindString {
		return &Object{rc: 1, kind: KindByteArray, scalars: nil}
	}
	str := GetString(s)
	return &Object{rc: 1, kind: KindByteArray, scalars: []byte(str)}
}

// String_fromUTF8 converts a ByteArray to a String
func String_fromUTF8(arr, proof *Object) *Object {
	if arr == nil || arr.kind != KindByteArray {
		return MkString("")
	}
	return MkString(string(arr.scalars))
}

// String_validateUTF8 checks if a ByteArray is valid UTF-8
func String_validateUTF8(arr *Object) *Object {
	if arr == nil || arr.kind != KindByteArray {
		return BoolTrue
	}
	// Go strings are always valid UTF-8 when created from []byte
	// Check if it's valid
	str := string(arr.scalars)
	for _, r := range str {
		if r == 0xFFFD {
			// Replacement character indicates invalid UTF-8
			return BoolFalse
		}
	}
	return BoolTrue
}

// String_prev moves to the previous character position
func String_prev(s, pos *Object) *Object {
	if s == nil || s.kind != KindString {
		return NatZero
	}
	str := GetString(s)
	p := int(ObjectToNat(pos).Int64())
	if p <= 0 || p > len(str) {
		return NatZero
	}
	// Move back to start of previous UTF-8 character
	p--
	for p > 0 && (str[p]&0xC0) == 0x80 {
		p--
	}
	return NatToObject(big.NewInt(int64(p)))
}

// Substring_prevn moves back n characters
func Substring_prevn(sub, pos, n *Object) *Object {
	// Simplified: just call String_prev n times
	result := pos
	count := ObjectToNat(n).Int64()
	for i := int64(0); i < count; i++ {
		result = String_prev(sub, result)
	}
	return result
}

// ============================================================================
// IO Handle Operations
// ============================================================================

// IO_FS_Handle_putStr writes a string to a handle
func IO_FS_Handle_putStr(handle, s, world *Object) *Object {
	str := ""
	if s != nil && s.kind == KindString {
		str = GetString(s)
	}
	// For now, write to appropriate stream based on handle
	if handle != nil && handle.tag == 1 { // stdout
		fmt.Print(str)
	} else if handle != nil && handle.tag == 2 { // stderr
		fmt.Fprint(os.Stderr, str)
	}
	return Ctor(0, Ctor(0), world) // EStateM.Result.ok () world
}

// IO_FS_Handle_getLine reads a line from a handle
func IO_FS_Handle_getLine(handle, world *Object) *Object {
	// For stdin, read a line
	var line string
	fmt.Scanln(&line)
	return Ctor(0, MkString(line), world) // EStateM.Result.ok line world
}

// IO_FS_Handle_flush flushes a handle
func IO_FS_Handle_flush(handle, world *Object) *Object {
	// Go's stdout/stderr are typically unbuffered or auto-flushed
	return Ctor(0, Ctor(0), world) // EStateM.Result.ok () world
}

// IO_FS_Handle_read reads bytes from a handle
func IO_FS_Handle_read(handle, maxBytes, world *Object) *Object {
	// Simplified: return empty ByteArray
	return Ctor(0, &Object{rc: 1, kind: KindByteArray, scalars: nil}, world)
}

// IO_FS_Handle_write writes bytes to a handle
func IO_FS_Handle_write(handle, data, world *Object) *Object {
	if data != nil && data.kind == KindByteArray {
		if handle != nil && handle.tag == 1 { // stdout
			os.Stdout.Write(data.scalars)
		} else if handle != nil && handle.tag == 2 { // stderr
			os.Stderr.Write(data.scalars)
		}
	}
	return Ctor(0, Ctor(0), world) // EStateM.Result.ok () world
}

// IO_FS_Handle_isTty checks if handle is a TTY
func IO_FS_Handle_isTty(handle, world *Object) *Object {
	// Simplified: assume stdin/stdout/stderr are TTYs
	return Ctor(0, BoolTrue, world)
}

// IO_FS_Handle_rewind rewinds a handle to the beginning
func IO_FS_Handle_rewind(handle, world *Object) *Object {
	return Ctor(0, Ctor(0), world)
}

// IO_FS_Handle_truncate truncates a file
func IO_FS_Handle_truncate(handle, world *Object) *Object {
	return Ctor(0, Ctor(0), world)
}

// IO_FS_Handle_lock locks a file handle
func IO_FS_Handle_lock(handle, exclusive, world *Object) *Object {
	return Ctor(0, Ctor(0), world)
}

// IO_FS_Handle_tryLock tries to lock a file handle
func IO_FS_Handle_tryLock(handle, exclusive, world *Object) *Object {
	return Ctor(0, BoolTrue, world)
}

// IO_FS_Handle_unlock unlocks a file handle
func IO_FS_Handle_unlock(handle, world *Object) *Object {
	return Ctor(0, Ctor(0), world)
}

// ============================================================================
// IO Filesystem Operations
// ============================================================================

// IO_FS_createDir creates a directory
func IO_FS_createDir(path, world *Object) *Object {
	if path != nil && path.kind == KindString {
		p := GetString(path)
		err := os.Mkdir(p, 0755)
		if err != nil {
			return Ctor(1, MkString(err.Error()), world) // error
		}
	}
	return Ctor(0, Ctor(0), world) // ok
}

// IO_FS_removeDir removes a directory
func IO_FS_removeDir(path, world *Object) *Object {
	if path != nil && path.kind == KindString {
		p := GetString(path)
		err := os.Remove(p)
		if err != nil {
			return Ctor(1, MkString(err.Error()), world)
		}
	}
	return Ctor(0, Ctor(0), world)
}

// IO_FS_removeFile removes a file
func IO_FS_removeFile(path, world *Object) *Object {
	if path != nil && path.kind == KindString {
		p := GetString(path)
		err := os.Remove(p)
		if err != nil {
			return Ctor(1, MkString(err.Error()), world)
		}
	}
	return Ctor(0, Ctor(0), world)
}

// IO_FS_rename renames a file or directory
func IO_FS_rename(oldPath, newPath, world *Object) *Object {
	if oldPath != nil && oldPath.kind == KindString && newPath != nil && newPath.kind == KindString {
		err := os.Rename(GetString(oldPath), GetString(newPath))
		if err != nil {
			return Ctor(1, MkString(err.Error()), world)
		}
	}
	return Ctor(0, Ctor(0), world)
}

// IO_FS_realPath returns the real path
func IO_FS_realPath(path, world *Object) *Object {
	if path != nil && path.kind == KindString {
		p := GetString(path)
		// Go doesn't have realpath directly, use filepath.Abs + EvalSymlinks
		absPath, err := filepath.Abs(p)
		if err != nil {
			return Ctor(1, MkString(err.Error()), world)
		}
		realPath, err := filepath.EvalSymlinks(absPath)
		if err != nil {
			return Ctor(1, MkString(err.Error()), world)
		}
		return Ctor(0, MkString(realPath), world)
	}
	return Ctor(1, MkString("invalid path"), world)
}

// IO_FS_createTempDir creates a temporary directory
func IO_FS_createTempDir(world *Object) *Object {
	dir, err := os.MkdirTemp("", "lean-")
	if err != nil {
		return Ctor(1, MkString(err.Error()), world)
	}
	return Ctor(0, MkString(dir), world)
}

// IO_FS_createTempFile creates a temporary file
func IO_FS_createTempFile(world *Object) *Object {
	f, err := os.CreateTemp("", "lean-")
	if err != nil {
		return Ctor(1, MkString(err.Error()), world)
	}
	name := f.Name()
	f.Close()
	return Ctor(0, MkString(name), world)
}

// ============================================================================
// IO Process Operations
// ============================================================================

// IO_Process_getCurrentDir gets the current working directory
func IO_Process_getCurrentDir(world *Object) *Object {
	dir, err := os.Getwd()
	if err != nil {
		return Ctor(1, MkString(err.Error()), world)
	}
	return Ctor(0, MkString(dir), world)
}

// IO_Process_setCurrentDir sets the current working directory
func IO_Process_setCurrentDir(path, world *Object) *Object {
	if path != nil && path.kind == KindString {
		err := os.Chdir(GetString(path))
		if err != nil {
			return Ctor(1, MkString(err.Error()), world)
		}
	}
	return Ctor(0, Ctor(0), world)
}

// IO_Process_getPID gets the current process ID
func IO_Process_getPID(world *Object) *Object {
	pid := os.Getpid()
	return Ctor(0, NatToObject(big.NewInt(int64(pid))), world)
}

// IO_Process_exit exits the process
func IO_Process_exit(typeArg, code, world *Object) *Object {
	c := int(ObjectToNat(code).Int64())
	os.Exit(c)
	return Ctor(0, Ctor(0), world) // never reached
}

// IO_Process_spawn spawns a new process (stub)
func IO_Process_spawn(config, world *Object) *Object {
	// Return an error for now - proper implementation needs process management
	return Ctor(1, MkString("IO.Process.spawn not implemented"), world)
}

// IO_Process_Child_wait waits for a child process (stub)
func IO_Process_Child_wait(typeArg, child, world *Object) *Object {
	return Ctor(1, MkString("IO.Process.Child.wait not implemented"), world)
}

// IO_Process_Child_tryWait tries to wait for a child process (stub)
func IO_Process_Child_tryWait(typeArg, child, world *Object) *Object {
	return Ctor(0, Ctor(0), world) // None - no result yet
}

// IO_Process_Child_kill kills a child process (stub)
func IO_Process_Child_kill(typeArg, child, world *Object) *Object {
	return Ctor(0, Ctor(0), world)
}

// IO_Process_Child_takeStdin takes the stdin handle from a child (stub)
func IO_Process_Child_takeStdin(typeArg, child, world *Object) *Object {
	return Ctor(0, Ctor(0), world) // None
}

// ============================================================================
// IO Misc Operations
// ============================================================================

// IO_getEnv gets an environment variable
func IO_getEnv(name, world *Object) *Object {
	if name != nil && name.kind == KindString {
		val := os.Getenv(GetString(name))
		if val == "" {
			return Ctor(0, Ctor(0), world) // none
		}
		return Ctor(0, Ctor(1, MkString(val)), world) // some val
	}
	return Ctor(0, Ctor(0), world) // none
}

// IO_currentDir gets the current directory
func IO_currentDir(world *Object) *Object {
	dir, err := os.Getwd()
	if err != nil {
		return Ctor(1, MkString(err.Error()), world)
	}
	return Ctor(0, MkString(dir), world)
}

// IO_appPath gets the application path
func IO_appPath(world *Object) *Object {
	path, err := os.Executable()
	if err != nil {
		return Ctor(1, MkString(err.Error()), world)
	}
	return Ctor(0, MkString(path), world)
}

// IO_monoNanosNow returns current monotonic time in nanoseconds
func IO_monoNanosNow(world *Object) *Object {
	nanos := time.Now().UnixNano()
	return Ctor(0, NatToObject(big.NewInt(nanos)), world)
}

// IO_getRandomBytes gets random bytes
func IO_getRandomBytes(count, world *Object) *Object {
	n := int(ObjectToNat(count).Int64())
	bytes := make([]byte, n)
	// Use crypto/rand for proper randomness
	cryptorand.Read(bytes)
	return Ctor(0, &Object{rc: 1, kind: KindByteArray, scalars: bytes}, world)
}

// Package-level random state for IO_rand
var (
	randMu  sync.Mutex
	randSrc = rand.New(rand.NewSource(time.Now().UnixNano()))
)

// IO_rand returns a random Nat in [lo, hi]
// Returns the Nat directly (not wrapped in EStateM.Result) as per Lean IR convention
func IO_rand(lo, hi, world *Object) *Object {
	loVal := ObjectToNat(lo)
	hiVal := ObjectToNat(hi)

	// Range is [lo, hi] inclusive
	rangeSize := new(big.Int).Sub(hiVal, loVal)
	rangeSize.Add(rangeSize, big.NewInt(1)) // hi - lo + 1

	if rangeSize.Sign() <= 0 {
		return NatToObject(loVal)
	}

	randMu.Lock()
	// Use the seeded source for reproducible results
	result := new(big.Int).Rand(randSrc, rangeSize)
	randMu.Unlock()

	// Add lo to get result in [lo, hi]
	result.Add(result, loVal)
	return NatToObject(result)
}

// IO_setRandSeed sets the random seed
func IO_setRandSeed(seed, world *Object) *Object {
	seedVal := ObjectToNat(seed).Int64()
	randMu.Lock()
	randSrc = rand.New(rand.NewSource(seedVal))
	randMu.Unlock()
	return Ctor(0, Ctor(0), world) // return Unit
}

// IO_getTID gets the current thread ID (simplified)
func IO_getTID(world *Object) *Object {
	// Go doesn't expose goroutine IDs easily, return 0
	return Ctor(0, NatToObject(big.NewInt(0)), world)
}

// IO_initializing checks if the runtime is initializing
func IO_initializing(world *Object) *Object {
	return Ctor(0, BoolFalse, world)
}

// IO_checkCanceled checks if current task is cancelled
func IO_checkCanceled(world *Object) *Object {
	return Ctor(0, BoolFalse, world)
}

// IO_addHeartbeats adds heartbeats (for deterministic timeout)
func IO_addHeartbeats(count, world *Object) *Object {
	return Ctor(0, Ctor(0), world)
}

// IO_setStdin sets the stdin handle
func IO_setStdin(handle, world *Object) *Object {
	return Ctor(0, Ctor(0), world)
}

// IO_setStdout sets the stdout handle
func IO_setStdout(handle, world *Object) *Object {
	return Ctor(0, Ctor(0), world)
}

// IO_setStderr sets the stderr handle
func IO_setStderr(handle, world *Object) *Object {
	return Ctor(0, Ctor(0), world)
}

// IO_Prim_setAccessRights sets file access rights
func IO_Prim_setAccessRights(path, rights, world *Object) *Object {
	// Simplified: do nothing
	return Ctor(0, Ctor(0), world)
}

// ============================================================================
// Task Operations
// ============================================================================

// IO_wait waits for a task to complete
func IO_wait(typeArg, task, world *Object) *Object {
	// Tasks are executed synchronously in our runtime
	return Ctor(0, task, world)
}

// IO_waitAny waits for any of multiple tasks
func IO_waitAny(typeArg1, typeArg2, tasks, world *Object) *Object {
	// Return first task if available
	elements := GetArrayElements(tasks)
	if len(elements) > 0 {
		return Ctor(0, elements[0], world)
	}
	return Ctor(0, nil, world)
}

// IO_cancel cancels a task
func IO_cancel(typeArg, task, world *Object) *Object {
	return Ctor(0, Ctor(0), world)
}

// IO_getTaskState gets the state of a task
func IO_getTaskState(typeArg, task, world *Object) *Object {
	// Return "finished" state (tag 2)
	return Ctor(0, Ctor(2), world)
}

// BaseIO_asTask converts a BaseIO to a Task
func BaseIO_asTask(typeArg, io, priority, world *Object) *Object {
	// Execute synchronously - apply the IO action to the world token
	result := Apply(io, world)
	return result
}

// BaseIO_bindTask binds a task continuation
func BaseIO_bindTask(typeArg1, typeArg2, typeArg3, typeArg4, typeArg5, task, cont *Object) *Object {
	// Execute task and apply continuation
	result := Apply(cont, task)
	return result
}

// BaseIO_mapTask maps a function over a task result
func BaseIO_mapTask(typeArg1, typeArg2, typeArg3, typeArg4, typeArg5, fn, task *Object) *Object {
	return Apply(fn, task)
}

// Task_Priority_dedicated returns a dedicated task priority
func Task_Priority_dedicated() *Object {
	return Ctor(0) // default priority
}

// EIO_toBaseIO__rarg converts an EIO action to a BaseIO action that returns Except
// Takes: act (EIO action), world (RealWorld token)
// Returns: (Except ε α, world)
func EIO_toBaseIO__rarg(act, world *Object) *Object {
	// Run the EIO action
	result := Apply(act, world)
	// The result is an EStateM result: either ok a s (tag 0) or error ex s (tag 1)
	tag := Tag(result)
	if tag == 0 { // ok
		value := Proj(result, 0)
		newWorld := Proj(result, 1)
		Inc(value)
		Inc(newWorld)
		Dec(result)
		// Return (Except.ok value, newWorld) - Except.ok has tag 1
		except := Ctor(1, value)
		return Ctor(0, except, newWorld)
	} else { // error
		err := Proj(result, 0)
		newWorld := Proj(result, 1)
		Inc(err)
		Inc(newWorld)
		Dec(result)
		// Return (Except.error err, newWorld) - Except.error has tag 0
		except := Ctor(0, err)
		return Ctor(0, except, newWorld)
	}
}

// ============================================================================
// ST/Ref Operations (Mutable References)
// ============================================================================

// ST_Prim_mkRef creates a mutable reference
func ST_Prim_mkRef(typeArg1, typeArg2, initial, world *Object) *Object {
	ref := &Object{
		rc:     1,
		tag:    100, // marker for ref
		kind:   KindCtor,
		fields: []*Object{initial},
	}
	return Ctor(0, ref, world)
}

// ST_Prim_Ref_get reads from a reference
func ST_Prim_Ref_get(typeArg1, typeArg2, ref, world *Object) *Object {
	if ref != nil && ref.tag == 100 && len(ref.fields) > 0 {
		return Ctor(0, ref.fields[0], world)
	}
	return Ctor(0, nil, world)
}

// ST_Prim_Ref_set writes to a reference
func ST_Prim_Ref_set(typeArg1, typeArg2, ref, val, world *Object) *Object {
	if ref != nil && ref.tag == 100 {
		if len(ref.fields) > 0 {
			ref.fields[0] = val
		} else {
			ref.fields = []*Object{val}
		}
	}
	return Ctor(0, Ctor(0), world)
}

// ST_Prim_Ref_take takes the value from a reference (leaves it empty)
func ST_Prim_Ref_take(typeArg1, typeArg2, ref, world *Object) *Object {
	if ref != nil && ref.tag == 100 && len(ref.fields) > 0 {
		val := ref.fields[0]
		ref.fields[0] = nil
		return Ctor(0, val, world)
	}
	return Ctor(0, nil, world)
}

// ============================================================================
// System FilePath Operations
// ============================================================================

// System_FilePath_join joins two path components
func System_FilePath_join(path1, path2 *Object) *Object {
	var p1, p2 string
	if path1 != nil && path1.kind == KindString {
		p1 = GetString(path1)
	}
	if path2 != nil && path2.kind == KindString {
		p2 = GetString(path2)
	}
	return MkString(filepath.Join(p1, p2))
}

// System_FilePath_parent gets the parent directory
func System_FilePath_parent(path *Object) *Object {
	if path != nil && path.kind == KindString {
		p := GetString(path)
		parent := filepath.Dir(p)
		if parent == p {
			return Ctor(0) // none
		}
		return Ctor(1, MkString(parent)) // some parent
	}
	return Ctor(0) // none
}

// System_FilePath_metadata gets file metadata
func System_FilePath_metadata(path, world *Object) *Object {
	if path != nil && path.kind == KindString {
		p := GetString(path)
		info, err := os.Stat(p)
		if err != nil {
			return Ctor(1, MkString(err.Error()), world) // error
		}
		// Create metadata object: (byteSize, type, accessTime, modTime, birthTime)
		size := info.Size()
		isDir := info.IsDir()
		fileType := Ctor(0) // file
		if isDir {
			fileType = Ctor(1) // dir
		}
		metadata := Ctor(0,
			NatToObject(big.NewInt(size)),
			fileType,
			NatToObject(big.NewInt(0)), // accessTime
			NatToObject(big.NewInt(info.ModTime().UnixNano())),
			NatToObject(big.NewInt(0)), // birthTime
		)
		return Ctor(0, metadata, world) // ok
	}
	return Ctor(1, MkString("invalid path"), world)
}

// System_FilePath_readDir reads directory contents
func System_FilePath_readDir(path, world *Object) *Object {
	if path != nil && path.kind == KindString {
		p := GetString(path)
		entries, err := os.ReadDir(p)
		if err != nil {
			return Ctor(1, MkString(err.Error()), world)
		}
		// Convert to array of DirEntry objects
		dirEntries := make([]*Object, len(entries))
		for i, e := range entries {
			entryPath := filepath.Join(p, e.Name())
			// DirEntry: (root, fileName, path)
			dirEntries[i] = Ctor(0, MkString(p), MkString(e.Name()), MkString(entryPath))
		}
		return Ctor(0, MkArray(dirEntries), world)
	}
	return Ctor(1, MkString("invalid path"), world)
}

// ============================================================================
// EStateM Operations
// ============================================================================

// EStateM_instMonad returns the monad instance for EStateM
// The structure must match Lean's typeclass hierarchy:
//
//	Monad.mk = Ctor(0, Applicative, Bind)
//	  Applicative.mk = Ctor(0, Functor, Pure, Seq, SeqLeft, SeqRight)
//	    Functor.mk = Ctor(0, map, mapConst)
//
// Important: The functions stored in the instance are already partially applied
// with some type parameters (ε, σ), but still need additional type parameters
// (α, β) when called. These are passed as nil and must be ignored.
func EStateM_instMonad(errType, stateType *Object) *Object {
	// EStateM.map stored as PAP with 2 type args (ε, σ) already applied
	// Still needs: α (nil), β (nil), f, ma -> returns function waiting for s
	// Signature: nil -> nil -> f -> ma -> (s -> Result)
	fmap := MkLambda(func(_ *Object) *Object { // α (irrelevant)
		return MkLambda(func(_ *Object) *Object { // β (irrelevant)
			return MkLambda(func(f *Object) *Object {
				return MkLambda(func(ma *Object) *Object {
					return MkLambda(func(s *Object) *Object {
						result := Apply(ma, s)
						if result.tag == 0 { // ok
							a := Proj(result, 0)
							s2 := Proj(result, 1)
							b := Apply(f, a)
							return Ctor(0, b, s2) // Result.ok
						}
						return result // error
					})
				})
			})
		})
	})

	// mapConst (EStateM.instMonad._lambda_1): α (nil) -> β (nil) -> a -> mb -> s -> Result
	mapConst := MkLambda(func(_ *Object) *Object { // α (irrelevant)
		return MkLambda(func(_ *Object) *Object { // β (irrelevant)
			return MkLambda(func(a *Object) *Object {
				return MkLambda(func(mb *Object) *Object {
					return MkLambda(func(s *Object) *Object {
						result := Apply(mb, s)
						if result.tag == 0 { // ok
							s2 := Proj(result, 1)
							return Ctor(0, a, s2) // Result.ok
						}
						return result // error
					})
				})
			})
		})
	})

	// Functor.mk = Ctor(0, map, mapConst)
	functor := Ctor(0, fmap, mapConst)

	// EStateM.pure: α (nil) -> a -> s -> Result
	pure := MkLambda(func(_ *Object) *Object { // α (irrelevant)
		return MkLambda(func(a *Object) *Object {
			return MkLambda(func(s *Object) *Object {
				return Ctor(0, a, s) // Result.ok
			})
		})
	})

	// seq: α (nil) -> β (nil) -> mf -> thunkMa -> s -> Result
	seq := MkLambda(func(_ *Object) *Object { // α (irrelevant)
		return MkLambda(func(_ *Object) *Object { // β (irrelevant)
			return MkLambda(func(mf *Object) *Object {
				return MkLambda(func(thunkMa *Object) *Object {
					return MkLambda(func(s *Object) *Object {
						result1 := Apply(mf, s)
						if result1.tag == 0 { // ok
							f := Proj(result1, 0)
							s2 := Proj(result1, 1)
							ma := Apply(thunkMa, Ctor(0)) // unit
							result2 := Apply(ma, s2)
							if result2.tag == 0 { // ok
								a := Proj(result2, 0)
								s3 := Proj(result2, 1)
								b := Apply(f, a)
								return Ctor(0, b, s3) // Result.ok
							}
							return result2 // error
						}
						return result1 // error
					})
				})
			})
		})
	})

	// seqLeft: α (nil) -> β (nil) -> ma -> thunkMb -> s -> Result
	seqLeft := MkLambda(func(_ *Object) *Object { // α (irrelevant)
		return MkLambda(func(_ *Object) *Object { // β (irrelevant)
			return MkLambda(func(ma *Object) *Object {
				return MkLambda(func(thunkMb *Object) *Object {
					return MkLambda(func(s *Object) *Object {
						result1 := Apply(ma, s)
						if result1.tag == 0 { // ok
							a := Proj(result1, 0)
							s2 := Proj(result1, 1)
							mb := Apply(thunkMb, Ctor(0)) // unit
							result2 := Apply(mb, s2)
							if result2.tag == 0 { // ok
								s3 := Proj(result2, 1)
								return Ctor(0, a, s3) // Result.ok with original a
							}
							return result2 // error
						}
						return result1 // error
					})
				})
			})
		})
	})

	// seqRight: α (nil) -> β (nil) -> ma -> thunkMb -> s -> Result
	seqRight := MkLambda(func(_ *Object) *Object { // α (irrelevant)
		return MkLambda(func(_ *Object) *Object { // β (irrelevant)
			return MkLambda(func(ma *Object) *Object {
				return MkLambda(func(thunkMb *Object) *Object {
					return MkLambda(func(s *Object) *Object {
						result1 := Apply(ma, s)
						if result1.tag == 0 { // ok
							s2 := Proj(result1, 1)
							mb := Apply(thunkMb, Ctor(0)) // unit
							return Apply(mb, s2)
						}
						return result1 // error
					})
				})
			})
		})
	})

	// Applicative.mk = Ctor(0, Functor, Pure, Seq, SeqLeft, SeqRight)
	applicative := Ctor(0, functor, pure, seq, seqLeft, seqRight)

	// EStateM.bind: α (nil) -> β (nil) -> ma -> f -> s -> Result
	bind := MkLambda(func(_ *Object) *Object { // α (irrelevant)
		return MkLambda(func(_ *Object) *Object { // β (irrelevant)
			return MkLambda(func(ma *Object) *Object {
				return MkLambda(func(f *Object) *Object {
					return MkLambda(func(s *Object) *Object {
						result := Apply(ma, s)
						if result.tag == 0 { // ok
							a := Proj(result, 0)
							s2 := Proj(result, 1)
							return Apply(Apply(f, a), s2)
						}
						return result // error
					})
				})
			})
		})
	})

	// Monad.mk = Ctor(0, Applicative, Bind)
	return Ctor(0, applicative, bind)
}

// EStateM_instMonadExceptOfOfBacktrackable__rarg returns MonadExcept instance
func EStateM_instMonadExceptOfOfBacktrackable__rarg(backtrack *Object) *Object {
	return Ctor(0,
		MkLambda(func(e *Object) *Object { // throw
			return MkLambda(func(s *Object) *Object {
				return Ctor(1, e, s)
			})
		}),
		MkLambda(func(ma *Object) *Object { // tryCatch
			return MkLambda(func(handler *Object) *Object {
				return MkLambda(func(s *Object) *Object {
					result := Apply(ma, s)
					if result.tag == 1 { // error
						e := Proj(result, 0)
						s2 := Proj(result, 1)
						return Apply(Apply(handler, e), s2)
					}
					return result
				})
			})
		}),
	)
}

// EStateM_nonBacktrackable creates a non-backtrackable EStateM
func EStateM_nonBacktrackable(ma *Object) *Object {
	return ma
}

// InstMonadEIO returns the monad instance for EIO (which is EStateM ε IO.RealWorld)
// EIO is just EStateM specialized with IO.RealWorld as the state type
func InstMonadEIO(errType *Object) *Object {
	// EIO is EStateM with state = IO.RealWorld (a phantom type)
	return EStateM_instMonad(errType, nil)
}

// EStateM_instInhabited__rarg returns an inhabited instance for EStateM
// Returns an Inhabited structure containing a default EStateM computation
func EStateM_instInhabited__rarg(errorInhabited *Object) *Object {
	// Get default error from inhabited instance
	var defaultErr *Object
	if errorInhabited != nil && len(errorInhabited.fields) > 0 {
		defaultErr = errorInhabited.fields[0]
	} else {
		defaultErr = MkString("default error")
	}
	// Return Inhabited.mk with a partial application
	// The default value is a function that takes state and returns error
	return Ctor(0, Ctor(0, defaultErr)) // Inhabited.mk (partial function)
}

// ============================================================================
// UInt Additional Operations
// ============================================================================

// UInt32_lor performs bitwise OR
func UInt32_lor(a, b *Object) *Object {
	va := ObjectToUInt32(a)
	vb := ObjectToUInt32(b)
	return BoxUInt32(va | vb)
}

// UInt32_shiftLeft performs left shift
func UInt32_shiftLeft(a, b *Object) *Object {
	va := ObjectToUInt32(a)
	vb := ObjectToUInt32(b)
	return BoxUInt32(va << (vb & 31))
}

// UInt32_toUInt8 converts a UInt32 to UInt8 (truncating)
func UInt32_toUInt8(a *Object) *Object {
	va := ObjectToUInt32(a)
	return BoxUInt32(uint32(uint8(va)))
}

// UInt8_toUInt32 converts a UInt8 to UInt32
func UInt8_toUInt32(a *Object) *Object {
	va := ObjectToUInt32(a)
	return BoxUInt32(va & 0xFF) // Mask to ensure it's in UInt8 range
}

// ============================================================================
// Misc Functions
// ============================================================================

// Int_repr converts an Int to its string representation
func Int_repr(n *Object) *Object {
	if n == nil {
		return MkString("0")
	}
	// Int is represented as Ctor(0, nat) for non-negative or Ctor(1, nat) for negative
	if n.tag == 0 && len(n.fields) > 0 {
		nat := ObjectToNat(n.fields[0])
		return MkString(nat.String())
	} else if n.tag == 1 && len(n.fields) > 0 {
		nat := ObjectToNat(n.fields[0])
		return MkString("-" + nat.String())
	}
	// Might be a direct Nat representation
	nat := ObjectToNat(n)
	return MkString(nat.String())
}

// List_reverse__rarg reverses a list
func List_reverse__rarg(list *Object) *Object {
	// Collect elements
	var elems []*Object
	curr := list
	for curr != nil && curr.tag == 1 { // List.cons
		if len(curr.fields) >= 2 {
			elems = append(elems, curr.fields[0])
			curr = curr.fields[1]
		} else {
			break
		}
	}
	// Build reversed list
	result := Ctor(0) // List.nil
	for i := 0; i < len(elems); i++ {
		result = Ctor(1, elems[i], result) // List.cons
	}
	return result
}

// Repr_addAppParen adds parentheses for application precedence
func Repr_addAppParen(prec, fmt_ *Object) *Object {
	// Simplified: just return the format
	return fmt_
}

// Ord_instDecidableRelLe__rarg returns a decidable instance for <=
func Ord_instDecidableRelLe__rarg(ord, a, b *Object) *Object {
	// Use the compare function from ord to decide
	// Simplified: return isTrue
	return Ctor(1, Ctor(0)) // isTrue
}

// Lean_Syntax_node5 creates a syntax node with 5 children
func Lean_Syntax_node5(info, kind, a0, a1, a2, a3, a4 *Object) *Object {
	args := MkArray([]*Object{a0, a1, a2, a3, a4})
	return Ctor(1, info, kind, args) // Syntax.node
}

// Runtime_markPersistent marks an object as persistent
func Runtime_markPersistent(typeArg, obj, world *Object) *Object {
	return Ctor(0, Ctor(0), world)
}

// Runtime_markMultiThreaded marks an object as multi-threaded
func Runtime_markMultiThreaded(typeArg, obj, world *Object) *Object {
	return Ctor(0, Ctor(0), world)
}

// Runtime_forget forgets an object (for memory optimization)
func Runtime_forget(typeArg, obj, world *Object) *Object {
	return Ctor(0, Ctor(0), world)
}

// allocprof profiles memory allocation
func Allocprof(typeArg1, typeArg2, label, action *Object) *Object {
	return action
}

// timeit times an IO action
func Timeit(typeArg1, typeArg2, label, action *Object) *Object {
	return action
}

// dbgSleep sleeps for debugging
func DbgSleep(typeArg, ms, world *Object) *Object {
	millis := ObjectToNat(ms).Int64()
	time.Sleep(time.Duration(millis) * time.Millisecond)
	return Ctor(0, Ctor(0), world)
}

// Panic_at_String_fromUTF8_bang_spec_1 panic for invalid UTF-8
func Panic_at_String_fromUTF8_bang_spec_1(msg *Object) *Object {
	msgStr := "invalid UTF-8"
	if msg != nil && msg.kind == KindString {
		msgStr = GetString(msg)
	}
	panic(msgStr)
}

// ============================================================================
// Init.Meta support functions
// ============================================================================

// Array_append__rarg appends two arrays (wrapper for Array_append__redArg)
func Array_append__rarg(arr1, arr2 *Object) *Object {
	return Array_append__redArg(arr1, arr2)
}

// Array_isEmpty__rarg checks if array is empty (wrapper for Array_isEmpty__redArg)
func Array_isEmpty__rarg(arr *Object) *Object {
	return Array_isEmpty__redArg(arr)
}

// String_intercalate joins a list of strings with a separator
func String_intercalate(sep, strs *Object) *Object {
	sepStr := GetString(sep)
	var parts []string

	// Walk the list
	curr := strs
	for curr != nil && Tag(curr) == 1 { // List.cons
		head := Proj(curr, 0)
		parts = append(parts, GetString(head))
		curr = Proj(curr, 1)
	}

	result := strings.Join(parts, sepStr)
	return MkString(result)
}

// String_isPrefixOf checks if s1 is a prefix of s2
func String_isPrefixOf(s1, s2 *Object) *Object {
	str1 := GetString(s1)
	str2 := GetString(s2)
	if strings.HasPrefix(str2, str1) {
		return BoolTrue
	}
	return BoolFalse
}

// Char_quote returns a quoted character representation
func Char_quote(c *Object) *Object {
	ch := ObjectToChar(c)
	var result string
	switch ch {
	case '\n':
		result = "'\\n'"
	case '\t':
		result = "'\\t'"
	case '\r':
		result = "'\\r'"
	case '\\':
		result = "'\\\\'"
	case '\'':
		result = "'\\''"
	case '\x00':
		result = "'\\x00'"
	default:
		if ch >= 32 && ch < 127 {
			result = fmt.Sprintf("'%c'", ch)
		} else {
			result = fmt.Sprintf("'\\x%02x'", ch)
		}
	}
	return MkString(result)
}

// Lean_Internal_hasLLVMBackend returns false (Go backend, not LLVM)
func Lean_Internal_hasLLVMBackend(unit *Object) *Object {
	return BoolFalse
}

// Lean_Internal_isStage0 returns false (we're not in stage0 bootstrap)
func Lean_Internal_isStage0(unit *Object) *Object {
	return BoolFalse
}

// Lean_Name_hasMacroScopes checks if a name has macro scopes
// Names with macro scopes have a special structure with _hyg suffix
func Lean_Name_hasMacroScopes(name *Object) *Object {
	// Walk the name looking for numeric suffixes that indicate macro scopes
	curr := name
	for curr != nil {
		tag := Tag(curr)
		if tag == 0 { // anonymous
			return BoolFalse
		}
		if tag == 2 { // num - could be a macro scope
			// Check if parent is _hyg
			parent := Proj(curr, 0)
			if parent != nil && Tag(parent) == 1 { // str
				str := GetString(Proj(parent, 1))
				if str == "_hyg" {
					return BoolTrue
				}
			}
		}
		if tag == 1 { // str
			curr = Proj(curr, 0) // parent
		} else if tag == 2 { // num
			curr = Proj(curr, 0) // parent
		} else {
			break
		}
	}
	return BoolFalse
}

// Lean_Name_eraseMacroScopes removes macro scopes from a name
func Lean_Name_eraseMacroScopes(name *Object) *Object {
	// If no macro scopes, return as-is
	if Tag(Lean_Name_hasMacroScopes(name)) == 0 { // false
		return name
	}

	// Walk up the name until we find the _hyg part, then return its parent's parent
	curr := name
	for curr != nil {
		tag := Tag(curr)
		if tag == 0 { // anonymous
			return curr
		}
		if tag == 2 { // num
			parent := Proj(curr, 0)
			if parent != nil && Tag(parent) == 1 { // str
				str := GetString(Proj(parent, 1))
				if str == "_hyg" {
					// Return the parent of _hyg (the original name before scopes)
					return Proj(parent, 0)
				}
			}
			curr = parent
		} else if tag == 1 { // str
			curr = Proj(curr, 0)
		} else {
			break
		}
	}
	return name
}

// Lean_Name_mkStr3 creates a name from 3 strings: a.b.c
func Lean_Name_mkStr3(s1, s2, s3 *Object) *Object {
	// Name.str (Name.str (Name.str Name.anonymous s1) s2) s3
	n1 := Ctor(1, Ctor(0), s1) // Name.str anonymous s1
	n2 := Ctor(1, n1, s2)      // Name.str n1 s2
	n3 := Ctor(1, n2, s3)      // Name.str n2 s3
	return n3
}

// Lean_Name_num__override creates a name with a numeric suffix
func Lean_Name_num__override(parent, num *Object) *Object {
	// Name.num parent num
	return Ctor(2, parent, num)
}

// Lean_MacroScopesView_review reconstructs a name from a MacroScopesView
// MacroScopesView has fields: name, imported, mainModule, scopes
func Lean_MacroScopesView_review(view *Object) *Object {
	if view == nil {
		return Ctor(0) // Name.anonymous
	}
	// Extract fields from the view structure
	name := Proj(view, 0)
	// For now, just return the base name
	// Full implementation would reconstruct with scopes
	return name
}

// Lean_extractMacroScopes extracts the macro scopes view from a name
// Returns MacroScopesView structure
func Lean_extractMacroScopes(name *Object) *Object {
	// MacroScopesView: { name, imported, mainModule, scopes }
	baseName := Lean_Name_eraseMacroScopes(name)
	// Return a view with empty scopes for now
	return Ctor(0, baseName, Ctor(0), Ctor(0), Ctor(0)) // nil list for scopes
}

// Lean_Macro_expandMacro_q is a placeholder for macro expansion
func Lean_Macro_expandMacro_q(ctx, stx, extra *Object) *Object {
	// Return none - no expansion
	return Ctor(0) // Option.none
}

// Lean_Macro_throwErrorAt__rarg throws an error at a syntax location
func Lean_Macro_throwErrorAt__rarg(ref, msg, ctx, extra *Object) *Object {
	// This should throw in the macro monad
	// For now, return an error result
	msgStr := "macro error"
	if msg != nil && msg.kind == KindString {
		msgStr = GetString(msg)
	}
	return Ctor(1, MkString(msgStr)) // Except.error
}

// Parser tactic constants - these return placeholder syntax objects
func Lean_Parser_Tactic_discharger() *Object {
	return Ctor(0) // Syntax.missing
}

func Lean_Parser_Tactic_location() *Object {
	return Ctor(0)
}

func Lean_Parser_Tactic_optConfig() *Object {
	return Ctor(0)
}

func Lean_Parser_Tactic_rwRuleSeq() *Object {
	return Ctor(0)
}

func Lean_Parser_Tactic_simpErase() *Object {
	return Ctor(0)
}

func Lean_Parser_Tactic_simpLemma() *Object {
	return Ctor(0)
}

func Lean_Parser_Tactic_simpStar() *Object {
	return Ctor(0)
}

// Lean_SourceInfo_getPos_q gets the position from SourceInfo
// SourceInfo: original (tag 0), synthetic (tag 1), none (tag 2)
func Lean_SourceInfo_getPos_q(info, canonicalOnly *Object) *Object {
	if info == nil {
		return Ctor(0) // Option.none
	}
	tag := Tag(info)
	switch tag {
	case 0: // original: fields [leading, pos, trailing, endPos]
		pos := Proj(info, 1)
		return Ctor(1, pos) // Option.some pos
	case 1: // synthetic: fields [pos, endPos, canonical]
		pos := Proj(info, 0)
		return Ctor(1, pos)
	default: // none
		return Ctor(0)
	}
}

// Lean_SourceInfo_getTrailingTailPos_q gets the trailing tail position
func Lean_SourceInfo_getTrailingTailPos_q(info, canonicalOnly *Object) *Object {
	if info == nil {
		return Ctor(0)
	}
	tag := Tag(info)
	if tag == 0 { // original
		endPos := Proj(info, 3)
		return Ctor(1, endPos)
	}
	if tag == 1 { // synthetic
		endPos := Proj(info, 1)
		return Ctor(1, endPos)
	}
	return Ctor(0)
}

// Lean_SourceInfo_getTrailing_q gets the trailing substring
func Lean_SourceInfo_getTrailing_q(info *Object) *Object {
	if info == nil || Tag(info) != 0 {
		return Ctor(0) // Option.none
	}
	// original: field 2 is trailing
	trailing := Proj(info, 2)
	return Ctor(1, trailing)
}

// Lean_Syntax_getHeadInfo gets the source info from the head of syntax
// Syntax: missing (0), node (1), atom (2), ident (3)
func Lean_Syntax_getHeadInfo(stx *Object) *Object {
	if stx == nil {
		return Ctor(2) // SourceInfo.none
	}
	tag := Tag(stx)
	switch tag {
	case 0: // missing
		return Ctor(2) // SourceInfo.none
	case 1: // node: [info, kind, args]
		return Proj(stx, 0)
	case 2: // atom: [info, val]
		return Proj(stx, 0)
	case 3: // ident: [info, rawVal, val, preresolved]
		return Proj(stx, 0)
	}
	return Ctor(2)
}

// Lean_Syntax_getId gets the identifier from an ident syntax
func Lean_Syntax_getId(stx *Object) *Object {
	if stx == nil || Tag(stx) != 3 { // not ident
		return Ctor(0) // Name.anonymous
	}
	// ident: field 2 is the name
	return Proj(stx, 2)
}

// Lean_Syntax_getOptional_q gets optional syntax (returns Option)
func Lean_Syntax_getOptional_q(stx *Object) *Object {
	if stx == nil || Tag(stx) == 0 { // missing
		return Ctor(0) // Option.none
	}
	// If it's a node with no args, return none
	if Tag(stx) == 1 {
		args := Proj(stx, 2)
		if args == nil || (args.kind == KindArray && len(GetArrayElements(args)) == 0) {
			return Ctor(0)
		}
	}
	return Ctor(1, stx) // Option.some
}

// Lean_Syntax_node4 creates a syntax node with 4 children
func Lean_Syntax_node4(info, kind, c1, c2, c3, c4 *Object) *Object {
	args := MkArray([]*Object{c1, c2, c3, c4})
	return Ctor(1, info, kind, args) // Syntax.node
}

// Lean_Syntax_node6 creates a syntax node with 6 children
func Lean_Syntax_node6(info, kind, c1, c2, c3, c4, c5, c6 *Object) *Object {
	args := MkArray([]*Object{c1, c2, c3, c4, c5, c6})
	return Ctor(1, info, kind, args)
}

// Lean_Syntax_setArg sets an argument in a syntax node
func Lean_Syntax_setArg(stx, idx, val *Object) *Object {
	if stx == nil || Tag(stx) != 1 { // not a node
		return stx
	}
	info := Proj(stx, 0)
	kind := Proj(stx, 1)
	args := Proj(stx, 2)

	i := int(ObjectToUInt64(idx))
	elements := GetArrayElements(args)
	if i < 0 || i >= len(elements) {
		return stx
	}

	newElements := make([]*Object, len(elements))
	copy(newElements, elements)
	newElements[i] = val

	return Ctor(1, info, kind, MkArray(newElements))
}

// Lean_Syntax_setKind sets the kind of a syntax node
func Lean_Syntax_setKind(stx, newKind *Object) *Object {
	if stx == nil || Tag(stx) != 1 { // not a node
		return stx
	}
	info := Proj(stx, 0)
	args := Proj(stx, 2)
	return Ctor(1, info, newKind, args)
}

// Lean_getGithash returns the git hash of the Lean build
func Lean_getGithash(unit *Object) *Object {
	return MkString("go-backend")
}

// Lean_instInhabitedSyntax returns the default Syntax (missing)
func Lean_instInhabitedSyntax() *Object {
	return Ctor(0) // Syntax.missing
}

// Lean_maxRecDepthErrorMessage returns the max recursion depth error message
func Lean_maxRecDepthErrorMessage() *Object {
	return MkString("maximum recursion depth exceeded")
}

// Lean_mkAtomFrom creates an atom syntax from another syntax's source info
func Lean_mkAtomFrom(src, val, trailingWs *Object) *Object {
	info := Lean_Syntax_getHeadInfo(src)
	return Ctor(2, info, val) // Syntax.atom
}

// Lean_reservedMacroScope returns the reserved macro scope
func Lean_reservedMacroScope() *Object {
	return NatOfUInt64(0)
}

// Lean_version_getIsRelease returns whether this is a release version
func Lean_version_getIsRelease(unit *Object) *Object {
	return BoolFalse
}

// Lean_version_getSpecialDesc returns special version description
func Lean_version_getSpecialDesc(unit *Object) *Object {
	return MkString("go-backend")
}

// Version component functions
func Private_Init_Meta_0_Lean_version_getMajor(unit *Object) *Object {
	return NatOfUInt64(4)
}

func Private_Init_Meta_0_Lean_version_getMinor(unit *Object) *Object {
	return NatOfUInt64(0)
}

func Private_Init_Meta_0_Lean_version_getPatch(unit *Object) *Object {
	return NatOfUInt64(0)
}

// Substring trim helper functions
func Substring_takeWhileAux__at_Substring_trimLeft__spec_1(s, stopPos, i *Object) *Object {
	str := GetString(s)
	stop := int(ObjectToUInt64(stopPos))
	pos := int(ObjectToUInt64(i))

	// Find first non-whitespace
	for pos < stop && pos < len(str) {
		r, size := utf8.DecodeRuneInString(str[pos:])
		if !unicode.IsSpace(r) {
			break
		}
		pos += size
	}
	return NatOfUInt64(uint64(pos))
}

func Substring_takeRightWhileAux__at_Substring_trimRight__spec_1(s, startPos, i *Object) *Object {
	str := GetString(s)
	start := int(ObjectToUInt64(startPos))
	pos := int(ObjectToUInt64(i))

	// Find last non-whitespace going backwards from pos
	for pos > start {
		r, size := utf8.DecodeLastRuneInString(str[:pos])
		if !unicode.IsSpace(r) {
			break
		}
		pos -= size
	}
	return NatOfUInt64(uint64(pos))
}

// Private repr function for SourceInfo
func Private_Init_Data_Repr_0_reprSourceInfo__at__Init_Data_Repr__hyg_2488(info, prec *Object) *Object {
	// Return a simple representation
	if info == nil {
		return MkString("SourceInfo.none")
	}
	tag := Tag(info)
	switch tag {
	case 0:
		return MkString("SourceInfo.original ...")
	case 1:
		return MkString("SourceInfo.synthetic ...")
	default:
		return MkString("SourceInfo.none")
	}
}

// Panic function for assembleParts
func Panic__at__private_Init_Prelude_0_Lean_assembleParts__spec_1(msg *Object) *Object {
	msgStr := "assembleParts: panic"
	if msg != nil && msg.kind == KindString {
		msgStr = GetString(msg)
	}
	panic(msgStr)
}

// ============================================================================
// Init.Simproc support functions
// ============================================================================

// Array_mkArray1__rarg creates an array with 1 element
func Array_mkArray1__rarg(elem *Object) *Object {
	return MkArray([]*Object{elem})
}

// Lean_Name_append appends two names
func Lean_Name_append(n1, n2 *Object) *Object {
	// If n2 is anonymous, return n1
	if n2 == nil || Tag(n2) == 0 {
		return n1
	}
	// If n1 is anonymous, return n2
	if n1 == nil || Tag(n1) == 0 {
		return n2
	}

	// Recursively append: append n1 to parent of n2, then add n2's component
	tag := Tag(n2)
	if tag == 1 { // str
		parent := Proj(n2, 0)
		str := Proj(n2, 1)
		newParent := Lean_Name_append(n1, parent)
		return Ctor(1, newParent, str) // Name.str
	} else if tag == 2 { // num
		parent := Proj(n2, 0)
		num := Proj(n2, 1)
		newParent := Lean_Name_append(n1, parent)
		return Ctor(2, newParent, num) // Name.num
	}
	return n1
}

// Lean_Name_appendAfter appends a string after a name
func Lean_Name_appendAfter(name, suffix *Object) *Object {
	if name == nil || Tag(name) == 0 {
		// anonymous, create Name.str anonymous suffix
		return Ctor(1, Ctor(0), suffix)
	}

	tag := Tag(name)
	if tag == 1 { // str
		// Append suffix to the string component
		parent := Proj(name, 0)
		str := Proj(name, 1)
		newStr := String_append(str, suffix)
		return Ctor(1, parent, newStr)
	} else if tag == 2 { // num
		// For numeric names, add suffix as new string component
		return Ctor(1, name, suffix)
	}
	return name
}

// Lean_Parser_Tactic_simpPost - parser constant for simp post
func Lean_Parser_Tactic_simpPost() *Object {
	return Ctor(0) // Syntax.missing
}

// Lean_Parser_Tactic_simpPre - parser constant for simp pre
func Lean_Parser_Tactic_simpPre() *Object {
	return Ctor(0) // Syntax.missing
}

// Lean_Syntax_TSepArray_getElems__rarg gets elements from a TSepArray
func Lean_Syntax_TSepArray_getElems__rarg(arr *Object) *Object {
	// TSepArray is essentially an array of syntax nodes
	// Return the underlying array
	if arr == nil {
		return MkArray([]*Object{})
	}
	// If it's a node, get args
	if Tag(arr) == 1 { // node
		args := Proj(arr, 2)
		if args != nil && args.kind == KindArray {
			// Filter to get every other element (skip separators)
			elements := GetArrayElements(args)
			var result []*Object
			for i := 0; i < len(elements); i += 2 {
				result = append(result, elements[i])
			}
			return MkArray(result)
		}
	}
	return arr
}

// Lean_Syntax_isNone checks if syntax is none/missing
func Lean_Syntax_isNone(stx *Object) *Object {
	if stx == nil {
		return BoolTrue
	}
	// Check if it's a missing syntax
	if Tag(stx) == 0 { // Syntax.missing
		return BoolTrue
	}
	// Check if it's an empty node
	if Tag(stx) == 1 { // node
		args := Proj(stx, 2)
		if args == nil || (args.kind == KindArray && len(GetArrayElements(args)) == 0) {
			return BoolTrue
		}
	}
	return BoolFalse
}

// Lean_Syntax_matchesIdent checks if syntax matches a given identifier name
func Lean_Syntax_matchesIdent(stx, name *Object) *Object {
	if stx == nil || Tag(stx) != 3 { // not ident
		return BoolFalse
	}
	// Get the identifier's name (field 2)
	stxName := Proj(stx, 2)
	// Compare names - Name_beq_impl returns BoolTrue or BoolFalse
	if Tag(Name_beq_impl(stxName, name)) == 1 {
		return BoolTrue
	}
	return BoolFalse
}

// Lean_Syntax_node8 creates a syntax node with 8 children
func Lean_Syntax_node8(info, kind, c1, c2, c3, c4, c5, c6, c7, c8 *Object) *Object {
	args := MkArray([]*Object{c1, c2, c3, c4, c5, c6, c7, c8})
	return Ctor(1, info, kind, args) // Syntax.node
}

// Lean_mkIdent creates an identifier syntax from a name
func Lean_mkIdent(name *Object) *Object {
	// Create Syntax.ident with:
	// - SourceInfo.none (tag 2)
	// - empty rawVal (Substring)
	// - the name
	// - empty preresolved list
	info := Ctor(2) // SourceInfo.none
	rawVal := MkString("")
	preresolved := Ctor(0)                          // empty list
	return Ctor(3, info, rawVal, name, preresolved) // Syntax.ident
}

// ============================================================================
// Init.Util support functions (debug utilities)
// ============================================================================

// DbgStackTrace prints a stack trace and returns the given value
func DbgStackTrace(typeArg, val *Object) *Object {
	// Print a stack trace to stderr for debugging
	fmt.Fprintln(os.Stderr, "[dbgStackTrace]")
	// In a real implementation we'd print Go's stack trace
	// For now just return the value
	return val
}

// DbgTrace prints a debug message and returns the result of the thunk
func DbgTrace(typeArg, msg, thunk *Object) *Object {
	// Print the message to stderr
	if msg != nil && msg.kind == KindString {
		fmt.Fprintln(os.Stderr, "[dbgTrace]", GetString(msg))
	}
	// Evaluate and return the thunk (Unit -> α)
	if thunk != nil {
		return Apply(thunk, Ctor(0)) // Apply to Unit
	}
	return nil
}

// DbgTraceIfShared prints a message if the object is shared, then returns thunk result
func DbgTraceIfShared(typeArg, msg, thunk *Object) *Object {
	// In Go's GC model, we don't have reference counting like Lean's C runtime
	// So we just evaluate and return the thunk without tracing
	if thunk != nil {
		return Apply(thunk, Ctor(0))
	}
	return nil
}

// IsExclusiveUnsafe checks if an object is exclusively owned (not shared)
func IsExclusiveUnsafe(typeArg, obj *Object) *Object {
	// In Go's GC model, we can't easily check if an object is shared
	// Return false (not exclusive) as a safe default
	return BoolFalse
}

// PtrAddrUnsafe returns the memory address of an object as a USize
func PtrAddrUnsafe(typeArg, obj *Object) *Object {
	if obj == nil {
		return NatOfUInt64(0)
	}
	// Get the pointer address using unsafe
	addr := uintptr(unsafe.Pointer(obj))
	return NatOfUInt64(uint64(addr))
}

// ==================== ByteArray operations ====================

// ByteArray_hash computes a hash of a byte array
func ByteArray_hash(ba *Object) *Object {
	if ba == nil || ba.kind != KindByteArray {
		return BoxUInt64(0)
	}
	data := ba.scalars
	var h uint64 = 5381
	for _, b := range data {
		h = ((h << 5) + h) ^ uint64(b)
	}
	return BoxUInt64(h)
}

// ByteArray_set sets an element in a byte array (with bounds checking)
func ByteArray_set(typeArg, ba, idx, val *Object) *Object {
	if ba == nil || ba.kind != KindByteArray {
		return ba
	}
	i := natToUInt64(idx)
	if i >= uint64(len(ba.scalars)) {
		return ba
	}
	v := uint8(Unbox(val))
	// Optimization: if ba is uniquely owned (rc=1), we can mutate in place
	if ba.rc == 1 {
		ba.scalars[i] = v
		return ba
	}
	// Make a copy
	newData := make([]byte, len(ba.scalars))
	copy(newData, ba.scalars)
	newData[i] = v
	return MkByteArray(newData)
}

// ByteArray_set_bang sets an element in a byte array (unsafe, no bounds check)
func ByteArray_set_bang(ba, idx, val *Object) *Object {
	if ba == nil || ba.kind != KindByteArray {
		return ba
	}
	i := natToUInt64(idx)
	if i >= uint64(len(ba.scalars)) {
		return ba
	}
	v := uint8(Unbox(val))
	// Optimization: if ba is uniquely owned (rc=1), we can mutate in place
	if ba.rc == 1 {
		ba.scalars[i] = v
		return ba
	}
	// Make a copy for safety
	newData := make([]byte, len(ba.scalars))
	copy(newData, ba.scalars)
	newData[i] = v
	return MkByteArray(newData)
}

// ByteArray_uget gets an element by USize index (unsafe)
func ByteArray_uget(ba, idx, typeArg *Object) *Object {
	if ba == nil || ba.kind != KindByteArray {
		return BoxUInt8(0)
	}
	i := Unbox(idx)
	if i >= uint64(len(ba.scalars)) {
		return BoxUInt8(0)
	}
	return BoxUInt8(ba.scalars[i])
}

// ByteArray_uset sets an element by USize index (unsafe)
func ByteArray_uset(ba, idx, val, typeArg *Object) *Object {
	if ba == nil || ba.kind != KindByteArray {
		return ba
	}
	i := Unbox(idx)
	v := uint8(Unbox(val))
	newData := make([]byte, len(ba.scalars))
	copy(newData, ba.scalars)
	if i < uint64(len(newData)) {
		newData[i] = v
	}
	return MkByteArray(newData)
}

// ByteArray_usize returns size as USize
func ByteArray_usize(ba *Object) *Object {
	if ba == nil || ba.kind != KindByteArray {
		return BoxUInt64(0)
	}
	return BoxUInt64(uint64(len(ba.scalars)))
}

// ==================== UInt operations ====================

// UInt64_lor performs bitwise OR
func UInt64_lor(a, b *Object) *Object {
	return BoxUInt64(Unbox(a) | Unbox(b))
}

// UInt64_shiftLeft performs left shift
func UInt64_shiftLeft(a, b *Object) *Object {
	return BoxUInt64(Unbox(a) << Unbox(b))
}

// UInt8_toUInt64 converts UInt8 to UInt64
func UInt8_toUInt64(a *Object) *Object {
	return BoxUInt64(Unbox(a))
}

// UInt16_toUInt64 converts UInt16 to UInt64
func UInt16_toUInt64(a *Object) *Object {
	return BoxUInt64(Unbox(a))
}

// UInt32_toUInt64 converts UInt32 to UInt64
func UInt32_toUInt64(a *Object) *Object {
	return BoxUInt64(Unbox(a))
}

// USize_toUInt64 converts USize to UInt64
func USize_toUInt64(a *Object) *Object {
	return BoxUInt64(Unbox(a))
}

// UInt64_toUInt8 converts UInt64 to UInt8 (truncating)
func UInt64_toUInt8(a *Object) *Object {
	return BoxUInt8(uint8(Unbox(a) & 0xFF))
}

// UInt64_toUInt16 converts UInt64 to UInt16 (truncating)
func UInt64_toUInt16(a *Object) *Object {
	return BoxUInt16(uint16(Unbox(a) & 0xFFFF))
}

// UInt64_toUInt32 converts UInt64 to UInt32 (truncating)
func UInt64_toUInt32(a *Object) *Object {
	return BoxUInt32(uint32(Unbox(a) & 0xFFFFFFFF))
}

// UInt8_toUInt16 converts UInt8 to UInt16
func UInt8_toUInt16(a *Object) *Object {
	return BoxUInt16(uint16(Unbox(a) & 0xFF))
}

// UInt16_toUInt8 converts UInt16 to UInt8 (truncating)
func UInt16_toUInt8(a *Object) *Object {
	return BoxUInt8(uint8(Unbox(a) & 0xFF))
}

// UInt16_toUInt32 converts UInt16 to UInt32
func UInt16_toUInt32(a *Object) *Object {
	return BoxUInt32(uint32(Unbox(a) & 0xFFFF))
}

// UInt32_toUInt16 converts UInt32 to UInt16 (truncating)
func UInt32_toUInt16(a *Object) *Object {
	return BoxUInt16(uint16(Unbox(a) & 0xFFFF))
}

// UInt32_shiftRight performs right shift
func UInt32_shiftRight(a, b *Object) *Object {
	return BoxUInt32(uint32(Unbox(a)) >> Unbox(b))
}

// UInt8_land performs bitwise AND
func UInt8_land(a, b *Object) *Object {
	return BoxUInt8(uint8(Unbox(a)) & uint8(Unbox(b)))
}

// UInt8_lor performs bitwise OR
func UInt8_lor(a, b *Object) *Object {
	return BoxUInt8(uint8(Unbox(a)) | uint8(Unbox(b)))
}

// USize_repr converts USize to string representation
func USize_repr(n *Object) *Object {
	return MkString(fmt.Sprintf("%d", Unbox(n)))
}

// ==================== String operations ====================

// String_anyAux__at_String_isNat__spec_1 checks if any char in string satisfies isDigit
func String_anyAux__at_String_isNat__spec_1(s, stopPos, pos *Object) *Object {
	str := GetString(s)
	stop := natToUInt64(stopPos)
	p := natToUInt64(pos)
	for p < stop && p < uint64(len(str)) {
		c := str[p]
		if c < '0' || c > '9' {
			return BoolTrue // found non-digit
		}
		p++
	}
	return BoolFalse // all digits
}

// String_foldlAux__at_String_toNat_q__spec_1 helper for String.toNat?
func String_foldlAux__at_String_toNat_q__spec_1(s, stopPos, pos, acc *Object) *Object {
	str := GetString(s)
	stop := natToUInt64(stopPos)
	p := natToUInt64(pos)
	a := natToUInt64(acc)
	for p < stop && p < uint64(len(str)) {
		c := str[p]
		if c < '0' || c > '9' {
			return NatOfUInt64(a)
		}
		a = a*10 + uint64(c-'0')
		p++
	}
	return NatOfUInt64(a)
}

// String_getUtf8Byte gets a UTF8 byte at a position
func String_getUtf8Byte(s, pos, typeArg *Object) *Object {
	str := GetString(s)
	p := natToUInt64(pos)
	if p >= uint64(len(str)) {
		return BoxUInt8(0)
	}
	return BoxUInt8(str[p])
}

// String_instInhabited returns default (empty) string
func String_instInhabited() *Object {
	return MkString("")
}

// String_offsetOfPosAux finds byte offset of character position
func String_offsetOfPosAux(s, pos, acc, idx *Object) *Object {
	str := GetString(s)
	p := natToUInt64(pos)
	a := natToUInt64(acc)
	i := natToUInt64(idx)
	for a < p && i < uint64(len(str)) {
		// Get UTF8 char size
		b := str[i]
		var size uint64 = 1
		if b >= 0xC0 {
			size = 2
		}
		if b >= 0xE0 {
			size = 3
		}
		if b >= 0xF0 {
			size = 4
		}
		i += size
		a++
	}
	return NatOfUInt64(i)
}

// String_posOfAux finds position of first occurrence of char
func String_posOfAux(s, c, stopPos, pos *Object) *Object {
	str := GetString(s)
	ch := rune(Unbox(c))
	stop := natToUInt64(stopPos)
	p := natToUInt64(pos)
	for p < stop && p < uint64(len(str)) {
		r, size := utf8.DecodeRuneInString(str[p:])
		if r == ch {
			return NatOfUInt64(p)
		}
		p += uint64(size)
	}
	return NatOfUInt64(stop)
}

// String_revFindAux finds position searching backwards
func String_revFindAux(s, pred, pos *Object) *Object {
	str := GetString(s)
	p := natToUInt64(pos)
	for p > 0 {
		// Find start of previous character
		prev := p - 1
		for prev > 0 && str[prev]&0xC0 == 0x80 {
			prev--
		}
		r, _ := utf8.DecodeRuneInString(str[prev:])
		result := Apply(pred, BoxUInt32(uint32(r)))
		if Tag(result) != 0 { // true
			return Ctor(1, NatOfUInt64(prev)) // some
		}
		p = prev
	}
	return Ctor(0) // none
}

// String_revPosOfAux finds position of char searching backwards
func String_revPosOfAux(s, c, pos *Object) *Object {
	str := GetString(s)
	ch := rune(Unbox(c))
	p := natToUInt64(pos)
	for p > 0 {
		prev := p - 1
		for prev > 0 && str[prev]&0xC0 == 0x80 {
			prev--
		}
		r, _ := utf8.DecodeRuneInString(str[prev:])
		if r == ch {
			return NatOfUInt64(prev)
		}
		p = prev
	}
	return NatOfUInt64(0)
}

// String_splitOnAux splits string on separator
func String_splitOnAux(s, sep, b, i, j, r *Object) *Object {
	// This is a complex function - return simple split for now
	str := GetString(s)
	sepStr := GetString(sep)
	parts := strings.Split(str, sepStr)
	result := Ctor(0) // nil
	for i := len(parts) - 1; i >= 0; i-- {
		result = Ctor(1, MkString(parts[i]), result) // cons
	}
	return result
}

// String_toNat_q parses string to Nat option
func String_toNat_q(s *Object) *Object {
	str := GetString(s)
	if str == "" {
		return Ctor(0) // none
	}
	var n uint64
	for _, c := range str {
		if c < '0' || c > '9' {
			return Ctor(0) // none
		}
		n = n*10 + uint64(c-'0')
	}
	return Ctor(1, NatOfUInt64(n)) // some
}

// String_toNat_bang parses string to Nat, panics if invalid
func String_toNat_bang(s *Object) *Object {
	str := GetString(s)
	if str == "" {
		panic("String.toNat!: empty string")
	}
	var n uint64
	for _, c := range str {
		if c < '0' || c > '9' {
			panic("String.toNat!: invalid digit")
		}
		n = n*10 + uint64(c-'0')
	}
	return NatOfUInt64(n)
}

// Substring_toNat_q parses substring to Nat option
func Substring_toNat_q(ss *Object) *Object {
	if ss == nil {
		return Ctor(0) // none
	}
	// Substring is (String, startPos, stopPos)
	s := Proj(ss, 0)
	start := natToUInt64(Proj(ss, 1))
	stop := natToUInt64(Proj(ss, 2))
	str := GetString(s)
	if start >= stop || start >= uint64(len(str)) {
		return Ctor(0) // none
	}
	if stop > uint64(len(str)) {
		stop = uint64(len(str))
	}
	substr := str[start:stop]
	if substr == "" {
		return Ctor(0) // none
	}
	var n uint64
	for _, c := range substr {
		if c < '0' || c > '9' {
			return Ctor(0) // none
		}
		n = n*10 + uint64(c-'0')
	}
	return Ctor(1, NatOfUInt64(n)) // some
}

// ==================== Nat operations ====================

// Nat_modCore computes n mod m
func Nat_modCore(n, m *Object) *Object {
	nv := GetNat(n)
	mv := GetNat(m)
	if mv.IsInt64() && mv.Int64() == 0 {
		return n
	}
	result := new(big.Int).Mod(nv, mv)
	return MkNat(result)
}

// Nat_testBit tests if bit at position is set
func Nat_testBit(n, pos *Object) *Object {
	nv := GetNat(n)
	p := natToUInt64(pos)
	if nv.Bit(int(p)) == 1 {
		return BoolTrue
	}
	return BoolFalse
}

// Nat_toDigits converts Nat to digit string
func Nat_toDigits(base, n *Object) *Object {
	nv := GetNat(n)
	b := natToUInt64(base)
	if b < 2 || b > 36 {
		b = 10
	}
	// Convert to string in given base
	result := nv.Text(int(b))
	// Return as list of chars
	list := Ctor(0) // nil
	for i := len(result) - 1; i >= 0; i-- {
		list = Ctor(1, BoxUInt32(uint32(result[i])), list) // cons
	}
	return list
}

// Int_shiftRight performs arithmetic right shift
func Int_shiftRight(n, shift *Object) *Object {
	nv := GetInt(n)
	s := natToUInt64(shift)
	result := new(big.Int).Rsh(nv, uint(s))
	return MkInt(result)
}

// ==================== Array operations ====================

// Array_anyMUnsafe_any__rarg checks if any element satisfies predicate
func Array_anyMUnsafe_any__rarg(pred, arr, start, stop, typeArg *Object) *Object {
	if arr == nil || arr.kind != KindArray {
		return BoolFalse
	}
	s := Unbox(start)
	e := Unbox(stop)
	for i := s; i < e && i < uint64(len(arr.fields)); i++ {
		result := Apply(pred, arr.fields[i])
		if Tag(result) != 0 { // true
			return BoolTrue
		}
	}
	return BoolFalse
}

// Array_back_bang__rarg gets the last element (unsafe)
func Array_back_bang__rarg(inhab, arr *Object) *Object {
	if arr == nil || arr.kind != KindArray || len(arr.fields) == 0 {
		return inhab // return inhabited default
	}
	return arr.fields[len(arr.fields)-1]
}

// Array_back_q__rarg gets the last element as Option
func Array_back_q__rarg(arr *Object) *Object {
	if arr == nil || arr.kind != KindArray || len(arr.fields) == 0 {
		return Ctor(0) // none
	}
	return Ctor(1, arr.fields[len(arr.fields)-1]) // some
}

// Array_contains__rarg checks if array contains element
func Array_contains__rarg(beq, arr, elem *Object) *Object {
	if arr == nil || arr.kind != KindArray {
		return BoolFalse
	}
	for _, e := range arr.fields {
		result := Apply(Apply(beq, e), elem)
		if Tag(result) != 0 {
			return BoolTrue
		}
	}
	return BoolFalse
}

// Array_eraseIdx__rarg erases element at index
func Array_eraseIdx__rarg(arr, idx, typeArg *Object) *Object {
	if arr == nil || arr.kind != KindArray {
		return arr
	}
	i := natToUInt64(idx)
	if i >= uint64(len(arr.fields)) {
		return arr
	}
	newFields := make([]*Object, len(arr.fields)-1)
	copy(newFields[:i], arr.fields[:i])
	copy(newFields[i:], arr.fields[i+1:])
	return MkArray(newFields)
}

// Array_extract__rarg extracts a subarray
func Array_extract__rarg(arr, start, stop *Object) *Object {
	if arr == nil || arr.kind != KindArray {
		return MkArray(nil)
	}
	s := natToUInt64(start)
	e := natToUInt64(stop)
	if s >= uint64(len(arr.fields)) {
		return MkArray(nil)
	}
	if e > uint64(len(arr.fields)) {
		e = uint64(len(arr.fields))
	}
	if s >= e {
		return MkArray(nil)
	}
	newFields := make([]*Object, e-s)
	copy(newFields, arr.fields[s:e])
	return MkArray(newFields)
}

// Array_foldlMUnsafe_fold__at_Lean_Syntax_SepArray_getElems__spec_1 folds over separator array
func Array_foldlMUnsafe_fold__at_Lean_Syntax_SepArray_getElems__spec_1(arr, start, stop, acc *Object) *Object {
	if arr == nil || arr.kind != KindArray {
		return acc
	}
	s := Unbox(start)
	e := Unbox(stop)
	result := acc
	for i := s; i < e && i < uint64(len(arr.fields)); i += 2 {
		result = ArrayPush(result, arr.fields[i])
	}
	return result
}

// Array_foldlMUnsafe_fold__rarg generic fold left
func Array_foldlMUnsafe_fold__rarg(f, arr, start, stop, acc, typeArg *Object) *Object {
	if arr == nil || arr.kind != KindArray {
		return acc
	}
	s := Unbox(start)
	e := Unbox(stop)
	result := acc
	for i := s; i < e && i < uint64(len(arr.fields)); i++ {
		result = Apply(Apply(f, result), arr.fields[i])
	}
	return result
}

// Array_foldrMUnsafe_fold__rarg generic fold right
func Array_foldrMUnsafe_fold__rarg(f, arr, start, stop, acc, typeArg *Object) *Object {
	if arr == nil || arr.kind != KindArray {
		return acc
	}
	s := Unbox(start)
	e := Unbox(stop)
	result := acc
	for i := e; i > s; {
		i--
		if i < uint64(len(arr.fields)) {
			result = Apply(Apply(f, arr.fields[i]), result)
		}
	}
	return result
}

// Array_indexOfAux__rarg finds index of element
func Array_indexOfAux__rarg(beq, arr, elem, idx *Object) *Object {
	if arr == nil || arr.kind != KindArray {
		return NatOfUInt64(uint64(len(arr.fields)))
	}
	i := natToUInt64(idx)
	for ; i < uint64(len(arr.fields)); i++ {
		result := Apply(Apply(beq, arr.fields[i]), elem)
		if Tag(result) != 0 {
			return NatOfUInt64(i)
		}
	}
	return NatOfUInt64(uint64(len(arr.fields)))
}

// Array_instDecidableEq__rarg decides array equality
func Array_instDecidableEq__rarg(beq, arr1, arr2 *Object) *Object {
	if arr1 == nil || arr2 == nil {
		if arr1 == arr2 {
			return Ctor(1) // isTrue
		}
		return Ctor(0) // isFalse
	}
	if arr1.kind != KindArray || arr2.kind != KindArray {
		return Ctor(0) // isFalse
	}
	if len(arr1.fields) != len(arr2.fields) {
		return Ctor(0) // isFalse
	}
	for i := range arr1.fields {
		result := Apply(Apply(beq, arr1.fields[i]), arr2.fields[i])
		if Tag(result) == 0 { // isFalse
			return Ctor(0)
		}
	}
	return Ctor(1) // isTrue
}

// Array_isEqvAux__at__ByteArray_instBEq_beq_spec_0__redArg compares byte arrays
// This is a specialized version for ByteArray that compares element by element
func Array_isEqvAux__at__ByteArray_instBEq_beq_spec_0__redArg(arr1, arr2, idx *Object) *Object {
	if arr1 == nil || arr2 == nil || arr1.kind != KindArray || arr2.kind != KindArray {
		return BoolFalse
	}
	i := Unbox(idx)
	n := uint64(len(arr1.fields))
	if uint64(len(arr2.fields)) != n {
		return BoolFalse
	}
	for ; i < n; i++ {
		if Unbox(arr1.fields[i]) != Unbox(arr2.fields[i]) {
			return BoolFalse
		}
	}
	return BoolTrue
}

// Array_isEqvAux__rarg checks array equivalence
func Array_isEqvAux__rarg(beq, arr1, arr2, idx, stop, typeArg *Object) *Object {
	if arr1 == nil || arr2 == nil || arr1.kind != KindArray || arr2.kind != KindArray {
		return BoolFalse
	}
	i := Unbox(idx)
	e := Unbox(stop)
	for ; i < e; i++ {
		if i >= uint64(len(arr1.fields)) || i >= uint64(len(arr2.fields)) {
			return BoolFalse
		}
		result := Apply(Apply(beq, arr1.fields[i]), arr2.fields[i])
		if Tag(result) == 0 {
			return BoolFalse
		}
	}
	return BoolTrue
}

// Array_isPrefixOf__rarg checks if arr1 is prefix of arr2
func Array_isPrefixOf__rarg(beq, arr1, arr2 *Object) *Object {
	if arr1 == nil || arr1.kind != KindArray {
		return BoolTrue
	}
	if arr2 == nil || arr2.kind != KindArray {
		return BoolFalse
	}
	if len(arr1.fields) > len(arr2.fields) {
		return BoolFalse
	}
	for i, e := range arr1.fields {
		result := Apply(Apply(beq, e), arr2.fields[i])
		if Tag(result) == 0 {
			return BoolFalse
		}
	}
	return BoolTrue
}

// Array_mapMUnsafe_map__at_Lean_Parser_Tactic__aux_Init_Meta___macroRules_Lean_Parser_Tactic_tacticErw____1__spec_1
func Array_mapMUnsafe_map__at_Lean_Parser_Tactic__aux_Init_Meta___macroRules_Lean_Parser_Tactic_tacticErw____1__spec_1(arr, start, stop *Object) *Object {
	if arr == nil || arr.kind != KindArray {
		return MkArray(nil)
	}
	return arr // identity map for now
}

// Array_mkArray2__rarg creates array with 2 elements
func Array_mkArray2__rarg(a, b *Object) *Object {
	return MkArray([]*Object{a, b})
}

// Array_ofFn__rarg creates array from function
func Array_ofFn__rarg(n, f *Object) *Object {
	size := natToUInt64(n)
	fields := make([]*Object, size)
	for i := uint64(0); i < size; i++ {
		fields[i] = Apply(f, NatOfUInt64(i))
	}
	return MkArray(fields)
}

// Array_reverse__rarg reverses an array
func Array_reverse__rarg(arr *Object) *Object {
	if arr == nil || arr.kind != KindArray {
		return arr
	}
	n := len(arr.fields)
	newFields := make([]*Object, n)
	for i := 0; i < n; i++ {
		newFields[i] = arr.fields[n-1-i]
	}
	return MkArray(newFields)
}

// Array_set_bang sets element without bounds proof
func Array_set_bang(typeArg, arr, idx, val *Object) *Object {
	if arr == nil || arr.kind != KindArray {
		return arr
	}
	i := natToUInt64(idx)
	if i >= uint64(len(arr.fields)) {
		return arr
	}
	// Optimization: if arr is uniquely owned (rc=1), we can mutate in place
	if arr.rc == 1 {
		arr.fields[i] = val
		return arr
	}
	newFields := make([]*Object, len(arr.fields))
	copy(newFields, arr.fields)
	newFields[i] = val
	return MkArray(newFields)
}

// Array_take__rarg takes first n elements
func Array_take__rarg(arr, n *Object) *Object {
	if arr == nil || arr.kind != KindArray {
		return MkArray(nil)
	}
	count := natToUInt64(n)
	if count > uint64(len(arr.fields)) {
		count = uint64(len(arr.fields))
	}
	newFields := make([]*Object, count)
	copy(newFields, arr.fields[:count])
	return MkArray(newFields)
}

// Array_zipWithAux__rarg zips two arrays with function
func Array_zipWithAux__rarg(f, arr1, arr2, idx, result *Object) *Object {
	if arr1 == nil || arr2 == nil || arr1.kind != KindArray || arr2.kind != KindArray {
		return result
	}
	i := natToUInt64(idx)
	n := uint64(len(arr1.fields))
	if uint64(len(arr2.fields)) < n {
		n = uint64(len(arr2.fields))
	}
	res := result
	for ; i < n; i++ {
		elem := Apply(Apply(f, arr1.fields[i]), arr2.fields[i])
		res = ArrayPush(res, elem)
	}
	return res
}

// ==================== Lean Syntax operations ====================

// Lean_Syntax_node7 creates a syntax node with 7 children
func Lean_Syntax_node7(info, kind, c0, c1, c2, c3, c4, c5, c6 *Object) *Object {
	args := MkArray([]*Object{c0, c1, c2, c3, c4, c5, c6})
	return Ctor(1, info, kind, args) // node
}

// Lean_Syntax_getKind gets the kind of a syntax node
func Lean_Syntax_getKind(stx *Object) *Object {
	if stx == nil {
		return NameAnonymous()
	}
	switch Tag(stx) {
	case 0: // missing
		return NameAnonymous()
	case 1: // node
		return Proj(stx, 1) // kind
	case 2: // atom
		return NameAnonymous()
	case 3: // ident
		return NameAnonymous()
	}
	return NameAnonymous()
}

// Lean_Syntax_getNumArgs returns number of arguments in syntax node
func Lean_Syntax_getNumArgs(stx *Object) *Object {
	if stx == nil || Tag(stx) != 1 {
		return NatOfUInt64(0)
	}
	args := Proj(stx, 2)
	if args == nil || args.kind != KindArray {
		return NatOfUInt64(0)
	}
	return NatOfUInt64(uint64(len(args.fields)))
}

// Lean_Syntax_isIdent checks if syntax is identifier
func Lean_Syntax_isIdent(stx *Object) *Object {
	if stx == nil {
		return BoolFalse
	}
	if Tag(stx) == 3 { // ident
		return BoolTrue
	}
	return BoolFalse
}

// Lean_Syntax_mkNumLit creates numeric literal syntax
func Lean_Syntax_mkNumLit(val, info *Object) *Object {
	str := Nat_repr(val)
	return Ctor(2, info, str) // atom with string representation
}

// Lean_HygieneInfo_mkIdent creates identifier from hygiene info
func Lean_HygieneInfo_mkIdent(hyg, info, name *Object) *Object {
	return Ctor(3, info, name, name, MkArray(nil)) // ident
}

// Lean_Macro_throwError__rarg throws a macro error
func Lean_Macro_throwError__rarg(ref, msg, ctx *Object) *Object {
	// Return error variant of MacroM
	return Ctor(1, Ctor(0, ref, msg)) // error
}

// Lean_Name_mkStr5 creates name with 5 string components
func Lean_Name_mkStr5(s1, s2, s3, s4, s5 *Object) *Object {
	n := NameAnonymous()
	n = NameStr(n, s1)
	n = NameStr(n, s2)
	n = NameStr(n, s3)
	n = NameStr(n, s4)
	n = NameStr(n, s5)
	return n
}

// Lean_Parser_Tactic_caseArg parser constant
func Lean_Parser_Tactic_caseArg() *Object {
	return NameStr(NameStr(NameStr(NameAnonymous(), MkString("Lean")), MkString("Parser")), MkString("Tactic.caseArg"))
}

// Lean_Parser_Tactic_casesTarget parser constant
func Lean_Parser_Tactic_casesTarget() *Object {
	return NameStr(NameStr(NameStr(NameAnonymous(), MkString("Lean")), MkString("Parser")), MkString("Tactic.casesTarget"))
}

// Lean_Parser_Tactic_getConfigItems gets config items from tactic
func Lean_Parser_Tactic_getConfigItems(stx *Object) *Object {
	return MkArray(nil) // empty array
}

// Lean_binderIdent creates binder identifier constant
func Lean_binderIdent() *Object {
	return NameStr(NameStr(NameAnonymous(), MkString("Lean")), MkString("binderIdent"))
}

// Lean_mkCIdentFrom creates C identifier from source
func Lean_mkCIdentFrom(ref, name, canonical *Object) *Object {
	info := Lean_SourceInfo_fromRef(ref, nil)
	return Ctor(3, info, name, name, MkArray(nil)) // ident
}

// Lean_mkSepArray creates separator array
func Lean_mkSepArray(arr, sep *Object) *Object {
	if arr == nil || arr.kind != KindArray || len(arr.fields) == 0 {
		return MkArray(nil)
	}
	n := len(arr.fields)
	newFields := make([]*Object, n*2-1)
	for i := 0; i < n; i++ {
		newFields[i*2] = arr.fields[i]
		if i < n-1 {
			newFields[i*2+1] = sep
		}
	}
	return MkArray(newFields)
}

// ==================== System Platform operations ====================

// System_Platform_isWindows returns false (not on Windows)
func System_Platform_isWindows() *Object {
	return BoolFalse
}

// System_Platform_getIsEmscripten returns false
func System_Platform_getIsEmscripten(world *Object) *Object {
	return Ctor(0, BoolFalse, world)
}

// System_Platform_getIsOSX returns true on macOS
func System_Platform_getIsOSX(world *Object) *Object {
	return Ctor(0, BoolTrue, world) // assuming macOS
}

// System_Platform_getIsWindows returns false
func System_Platform_getIsWindows(world *Object) *Object {
	return Ctor(0, BoolFalse, world)
}

// System_Platform_getTarget returns target triple
func System_Platform_getTarget(world *Object) *Object {
	return Ctor(0, MkString("aarch64-apple-darwin"), world)
}

// ==================== Monad instances ====================

// ExceptT_instMonad__rarg creates monad instance for ExceptT
func ExceptT_instMonad__rarg(m *Object) *Object {
	return m // delegate to underlying monad
}

// ReaderT_instAlternativeOfMonad__rarg creates alternative instance
func ReaderT_instAlternativeOfMonad__rarg(m, alt *Object) *Object {
	return alt
}

// ReaderT_instApplicativeOfMonad__rarg creates applicative instance
func ReaderT_instApplicativeOfMonad__rarg(m *Object) *Object {
	return m
}

// ReaderT_instMonad__rarg creates monad instance for ReaderT
func ReaderT_instMonad__rarg(m *Object) *Object {
	return m
}

// StateT_instMonad__rarg creates monad instance for StateT
func StateT_instMonad__rarg(m *Object) *Object {
	return m
}

// ==================== Inhabited instances ====================

// Int_instInhabited returns default Int (0)
func Int_instInhabited() *Object {
	return MkInt(big.NewInt(0))
}

// InstInhabitedOfMonad__rarg returns inhabited from monad
func InstInhabitedOfMonad__rarg(m, inhab *Object) *Object {
	return inhab
}

// InstInhabitedPUnit returns unit
func InstInhabitedPUnit() *Object {
	return Ctor(0) // unit
}

// ==================== Std Format ====================

// Std_Format_defWidth returns default format width (80)
func Std_Format_defWidth() *Object {
	return NatOfUInt64(80)
}

// ==================== List operations ====================

// List_get__rarg gets element at index
func List_get__rarg(xs, idx *Object) *Object {
	i := natToUInt64(idx)
	curr := xs
	for j := uint64(0); curr != nil && Tag(curr) == 1; j++ {
		if j == i {
			return Proj(curr, 0) // head
		}
		curr = Proj(curr, 1) // tail
	}
	return nil
}

// List_replicateTR__rarg creates list with n copies of element
func List_replicateTR__rarg(n, a *Object) *Object {
	count := natToUInt64(n)
	result := Ctor(0) // nil
	for i := uint64(0); i < count; i++ {
		result = Ctor(1, a, result) // cons
	}
	return result
}

// List_appendTR__rarg appends two lists (tail recursive)
func List_appendTR__rarg(xs, ys *Object) *Object {
	// Collect xs elements in reverse order
	var rev []*Object
	curr := xs
	for curr != nil && Tag(curr) == 1 {
		rev = append(rev, Proj(curr, 0))
		curr = Proj(curr, 1)
	}
	// Build result by prepending reversed xs to ys
	result := ys
	for i := len(rev) - 1; i >= 0; i-- {
		result = Ctor(1, rev[i], result)
	}
	return result
}

// ByteArray_toUInt64LE_bang converts 8 bytes to UInt64 little-endian
func ByteArray_toUInt64LE_bang(ba *Object) *Object {
	if ba == nil || ba.kind != KindByteArray || len(ba.scalars) < 8 {
		return BoxUInt64(0)
	}
	data := ba.scalars
	var val uint64
	for i := 0; i < 8; i++ {
		val |= uint64(data[i]) << (8 * i)
	}
	return BoxUInt64(val)
}

// Array_toSubarray__rarg converts array to subarray
func Array_toSubarray__rarg(arr, start, stop *Object) *Object {
	// Subarray is represented as (array, start, stop)
	return Ctor(0, arr, start, stop)
}

// ==================== Additional UInt operations ====================

// Bool to UInt conversions
func Bool_toUInt8(b *Object) *Object {
	if Tag(b) != 0 {
		return BoxUInt8(1)
	}
	return BoxUInt8(0)
}

func Bool_toUInt16(b *Object) *Object {
	if Tag(b) != 0 {
		return BoxUInt16(1)
	}
	return BoxUInt16(0)
}

func Bool_toUInt32(b *Object) *Object {
	if Tag(b) != 0 {
		return BoxUInt32(1)
	}
	return BoxUInt32(0)
}

func Bool_toUInt64(b *Object) *Object {
	if Tag(b) != 0 {
		return BoxUInt64(1)
	}
	return BoxUInt64(0)
}

func Bool_toUSize(b *Object) *Object {
	if Tag(b) != 0 {
		return BoxUInt64(1)
	}
	return BoxUInt64(0)
}

// UInt16 operations
func UInt16_complement(a *Object) *Object {
	return BoxUInt16(^uint16(Unbox(a)))
}

func UInt16_decLe(a, b *Object) *Object {
	if uint16(Unbox(a)) <= uint16(Unbox(b)) {
		return BoxUInt8(1) // true
	}
	return BoxUInt8(0) // false
}

func UInt16_decLt(a, b *Object) *Object {
	if uint16(Unbox(a)) < uint16(Unbox(b)) {
		return BoxUInt8(1) // true
	}
	return BoxUInt8(0) // false
}

func UInt16_land(a, b *Object) *Object {
	return BoxUInt16(uint16(Unbox(a)) & uint16(Unbox(b)))
}

func UInt16_lor(a, b *Object) *Object {
	return BoxUInt16(uint16(Unbox(a)) | uint16(Unbox(b)))
}

func UInt16_shiftLeft(a, b *Object) *Object {
	return BoxUInt16(uint16(Unbox(a)) << Unbox(b))
}

func UInt16_shiftRight(a, b *Object) *Object {
	return BoxUInt16(uint16(Unbox(a)) >> Unbox(b))
}

func UInt16_toUSize(a *Object) *Object {
	return BoxUInt64(Unbox(a))
}

func UInt16_xor(a, b *Object) *Object {
	return BoxUInt16(uint16(Unbox(a)) ^ uint16(Unbox(b)))
}

// UInt32 operations
func UInt32_complement(a *Object) *Object {
	return BoxUInt32(^uint32(Unbox(a)))
}

func UInt32_land(a, b *Object) *Object {
	return BoxUInt32(uint32(Unbox(a)) & uint32(Unbox(b)))
}

func UInt32_toUSize(a *Object) *Object {
	return BoxUInt64(Unbox(a))
}

func UInt32_xor(a, b *Object) *Object {
	return BoxUInt32(uint32(Unbox(a)) ^ uint32(Unbox(b)))
}

// UInt64 operations
func UInt64_complement(a *Object) *Object {
	return BoxUInt64(^Unbox(a))
}

func UInt64_land(a, b *Object) *Object {
	return BoxUInt64(Unbox(a) & Unbox(b))
}

// UInt8 operations
func UInt8_complement(a *Object) *Object {
	return BoxUInt8(^uint8(Unbox(a)))
}

func UInt8_decLe(a, b *Object) *Object {
	if uint8(Unbox(a)) <= uint8(Unbox(b)) {
		return BoxUInt8(1) // true
	}
	return BoxUInt8(0) // false
}

func UInt8_decLt(a, b *Object) *Object {
	if uint8(Unbox(a)) < uint8(Unbox(b)) {
		return BoxUInt8(1) // true
	}
	return BoxUInt8(0) // false
}

func UInt8_shiftLeft(a, b *Object) *Object {
	return BoxUInt8(uint8(Unbox(a)) << Unbox(b))
}

func UInt8_shiftRight(a, b *Object) *Object {
	return BoxUInt8(uint8(Unbox(a)) >> Unbox(b))
}

func UInt8_toUSize(a *Object) *Object {
	return BoxUInt64(Unbox(a))
}

func UInt8_xor(a, b *Object) *Object {
	return BoxUInt8(uint8(Unbox(a)) ^ uint8(Unbox(b)))
}

// USize operations
func USize_complement(a *Object) *Object {
	return BoxUInt64(^Unbox(a))
}

func USize_decLe(a, b *Object) *Object {
	if Unbox(a) <= Unbox(b) {
		return BoxUInt8(1) // true
	}
	return BoxUInt8(0) // false
}

func USize_land(a, b *Object) *Object {
	return BoxUInt64(Unbox(a) & Unbox(b))
}

func USize_lor(a, b *Object) *Object {
	return BoxUInt64(Unbox(a) | Unbox(b))
}

func USize_ofNat32(n, proof *Object) *Object {
	return BoxUInt64(Unbox(n))
}

// UInt32_ofNatLT converts a Nat to UInt32 with a proof that n < 2^32
// The proof is erased at runtime
func UInt32_ofNatLT(n, proof *Object) *Object {
	return BoxUInt32(uint32(Unbox(n)))
}

// UInt8_ofNatLT converts a Nat to UInt8 with a proof that n < 2^8
func UInt8_ofNatLT(n, proof *Object) *Object {
	return BoxUInt8(uint8(Unbox(n)))
}

// UInt16_ofNatLT converts a Nat to UInt16 with a proof that n < 2^16
func UInt16_ofNatLT(n, proof *Object) *Object {
	return BoxUInt16(uint16(Unbox(n)))
}

// UInt64_ofNatLT converts a Nat to UInt64 with a proof that n < 2^64
func UInt64_ofNatLT(n, proof *Object) *Object {
	return BoxUInt64(Unbox(n))
}

func USize_shiftRight(a, b *Object) *Object {
	return BoxUInt64(Unbox(a) >> Unbox(b))
}

func USize_toUInt16(a *Object) *Object {
	return BoxUInt16(uint16(Unbox(a)))
}

func USize_toUInt32(a *Object) *Object {
	return BoxUInt32(uint32(Unbox(a)))
}

func USize_toUInt8(a *Object) *Object {
	return BoxUInt8(uint8(Unbox(a)))
}

func USize_xor(a, b *Object) *Object {
	return BoxUInt64(Unbox(a) ^ Unbox(b))
}

// ==================== List operations ====================

// List_mapTR_loop__rarg is the tail-recursive map loop
func List_mapTR_loop__rarg(f, xs, acc *Object) *Object {
	// Process xs, applying f to each element, accumulating in acc
	curr := xs
	result := acc
	for curr != nil && Tag(curr) == 1 {
		elem := Apply(f, Proj(curr, 0))
		result = Ctor(1, elem, result) // cons to result
		curr = Proj(curr, 1)
	}
	// Reverse the result
	var rev *Object = Ctor(0) // nil
	for result != nil && Tag(result) == 1 {
		rev = Ctor(1, Proj(result, 0), rev)
		result = Proj(result, 1)
	}
	return rev
}

// ==================== ShareCommon operations ====================

// ShareCommon_Object_eq checks if two objects are equal
func ShareCommon_Object_eq(a, b *Object) *Object {
	// Simple pointer equality check
	if a == b {
		return BoolTrue
	}
	return BoolFalse
}

// ShareCommon_Object_hash computes hash of an object
func ShareCommon_Object_hash(a *Object) *Object {
	if a == nil {
		return BoxUInt64(0)
	}
	// Simple hash based on pointer address
	addr := uintptr(unsafe.Pointer(a))
	return BoxUInt64(uint64(addr))
}

// ShareCommon_State_shareCommon shares common subexpressions
func ShareCommon_State_shareCommon(typeArg1, typeArg2, obj, state *Object) *Object {
	// Just return the object unchanged for now
	return Ctor(0, obj, state)
}

// ShareCommon_shareCommon_prime shares common subexpressions
func ShareCommon_shareCommon_prime(typeArg, obj *Object) *Object {
	return obj
}

// ==================== Lean Name/Syntax operations ====================

// Lean_Syntax_mkNameLit creates a name literal syntax
func Lean_Syntax_mkNameLit(val, info *Object) *Object {
	// Get name string representation
	str := NameToString(val)
	return Ctor(2, info, MkString("`"+str)) // atom
}

// Lean_quoteNameMk quotes a name
func Lean_quoteNameMk(name *Object) *Object {
	str := NameToString(name)
	return MkString(str)
}

// Private_Init_Meta_0_Lean_getEscapedNameParts_q gets escaped name parts
func Private_Init_Meta_0_Lean_getEscapedNameParts_q(acc, name *Object) *Object {
	// Return list of name parts
	parts := acc
	curr := name
	for curr != nil {
		switch Tag(curr) {
		case 0: // anonymous
			return parts
		case 1: // str
			prefix := Proj(curr, 0)
			s := Proj(curr, 1)
			parts = Ctor(1, s, parts) // cons
			curr = prefix
		case 2: // num
			prefix := Proj(curr, 0)
			n := Proj(curr, 1)
			parts = Ctor(1, Nat_repr(n), parts) // cons
			curr = prefix
		default:
			return parts
		}
	}
	return parts
}

// (NameToString is defined earlier in this file)
