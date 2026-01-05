// Package runtime provides the Lean runtime library for Go.
// This implements the object model used by compiled Lean code.
package runtime

import (
	"fmt"
	"math/big"
	"sync/atomic"
	"unsafe"
)

// ObjectKind represents the kind of Lean object
type ObjectKind uint8

const (
	// Heap-allocated objects
	KindCtor      ObjectKind = 0  // Constructor object
	KindClosure   ObjectKind = 1  // Closure object
	KindArray     ObjectKind = 2  // Array object
	KindString    ObjectKind = 3  // String object
	KindMPZ       ObjectKind = 4  // Arbitrary precision integer
	KindThunk     ObjectKind = 5  // Thunk (lazy evaluation)
	KindTask      ObjectKind = 6  // Task (concurrent)
	KindRef       ObjectKind = 7  // Mutable reference
	KindExternal  ObjectKind = 8  // External object
	KindByteArray ObjectKind = 9  // ByteArray object
	KindReserved2 ObjectKind = 10 // Reserved
	KindReserved3 ObjectKind = 11 // Reserved

	// Scalar values (unboxed, stored directly)
	ScalarOffset ObjectKind = 245
	// Scalars: 245-255 represent scalar values of size 1-11 bytes
)

// Object represents a Lean heap object.
// In Lean's C runtime, objects use reference counting.
// In Go, we use Go's GC but maintain a similar structure.
type Object struct {
	// Reference count (for compatibility, may be used for optimization)
	rc int32

	// Constructor tag or closure arity
	tag uint16

	// Kind of object
	kind ObjectKind

	// Number of object fields (pointers to other objects)
	numFields uint8

	// Object fields (pointers to other Lean objects)
	fields []*Object

	// Scalar data (bytes for unboxed values)
	scalars []byte
}

// TObject represents a tagged object pointer.
// In Lean, small values can be stored directly in the pointer (unboxed).
// The low bit indicates: 0 = pointer, 1 = scalar
// We store as uintptr to avoid go vet warnings about unsafe.Pointer misuse.
type TObject struct {
	bits uintptr // Either pointer to *Object (low bit 0) or tagged scalar (low bit 1)
}

// Scalar threshold - values below this can be unboxed
const MaxUnboxedScalar = (1 << 63) - 1

// NewTObjectPtr creates a TObject from an Object pointer
func NewTObjectPtr(o *Object) TObject {
	return TObject{bits: uintptr(unsafe.Pointer(o))}
}

// NewTObjectScalar creates a TObject from a scalar value.
// We use tagged pointers: low bit = 1 indicates an unboxed scalar.
func NewTObjectScalar(v uint64) TObject {
	// Set low bit to 1 to indicate scalar
	return TObject{bits: (uintptr(v) << 1) | 1}
}

// IsScalar returns true if this is an unboxed scalar value
func (t TObject) IsScalar() bool {
	return t.bits&1 == 1
}

// GetScalar returns the scalar value (panics if not a scalar)
func (t TObject) GetScalar() uint64 {
	if !t.IsScalar() {
		panic("TObject is not a scalar")
	}
	return uint64(t.bits >> 1)
}

// GetObject returns the Object pointer (panics if scalar)
func (t TObject) GetObject() *Object {
	if t.IsScalar() {
		panic("TObject is a scalar, not an object pointer")
	}
	return (*Object)(unsafe.Pointer(t.bits))
}

// Ctor creates a constructor object with the given tag and fields.
// This is the primary way to create algebraic data type values.
func Ctor(tag uint16, fields ...*Object) *Object {
	return &Object{
		rc:        1,
		tag:       tag,
		kind:      KindCtor,
		numFields: uint8(len(fields)),
		fields:    fields,
	}
}

// CtorScalar creates a constructor with scalar data.
// Used for types that carry unboxed data (e.g., UInt32, Float).
func CtorScalar(tag uint16, fields []*Object, scalars []byte) *Object {
	return &Object{
		rc:        1,
		tag:       tag,
		kind:      KindCtor,
		numFields: uint8(len(fields)),
		fields:    fields,
		scalars:   scalars,
	}
}

// Proj extracts the i-th field from a constructor object.
func Proj(o *Object, i int) *Object {
	if o == nil {
		panic("Proj: nil object")
	}
	if i < 0 || i >= len(o.fields) {
		panic(fmt.Sprintf("Proj: index %d out of bounds (numFields=%d)", i, len(o.fields)))
	}
	return o.fields[i]
}

// Tag returns the constructor tag of an object.
func Tag(o *Object) uint16 {
	if o == nil {
		panic("Tag: nil object")
	}
	return o.tag
}

// Closure represents a function closure.
type Closure struct {
	Object
	fn       unsafe.Pointer // Function pointer
	arity    uint16         // Expected number of arguments
	numFixed uint16         // Number of fixed (captured) arguments
}

// MkClosure creates a new closure.
func MkClosure(fn unsafe.Pointer, arity uint16, captured []*Object) *Closure {
	return &Closure{
		Object: Object{
			rc:        1,
			kind:      KindClosure,
			numFields: uint8(len(captured)),
			fields:    captured,
		},
		fn:       fn,
		arity:    arity,
		numFixed: uint16(len(captured)),
	}
}

// Apply applies arguments to a closure, returning either:
// - A new closure (if more args needed)
// - The result (if fully applied)
// This is a placeholder - actual implementation depends on calling convention.
func (c *Closure) Apply(args ...*Object) *Object {
	// Calculate total args
	totalArgs := int(c.numFixed) + len(args)

	if totalArgs < int(c.arity) {
		// Partial application - create new closure with more captured args
		newCaptured := make([]*Object, totalArgs)
		copy(newCaptured, c.fields)
		copy(newCaptured[c.numFixed:], args)
		return &MkClosure(c.fn, c.arity, newCaptured).Object
	}

	// Full application - would invoke the function
	// This requires runtime support for calling arbitrary functions
	panic("Closure.Apply: full application not yet implemented")
}

// String object operations

// MkString creates a Lean string object from a Go string.
func MkString(s string) *Object {
	return &Object{
		rc:      1,
		kind:    KindString,
		scalars: []byte(s),
	}
}

// GetString extracts the Go string from a Lean string object.
func GetString(o *Object) string {
	if o == nil || o.kind != KindString {
		panic("GetString: not a string object")
	}
	return string(o.scalars)
}

// Array operations

// MkArray creates a Lean array object.
func MkArray(elems []*Object) *Object {
	return &Object{
		rc:        1,
		kind:      KindArray,
		numFields: 0, // Arrays use fields directly
		fields:    elems,
	}
}

// ArraySize returns the size of an array.
func ArraySize(o *Object) int {
	if o == nil || o.kind != KindArray {
		panic("ArraySize: not an array object")
	}
	return len(o.fields)
}

// ArrayGet gets an element from an array.
func ArrayGet(o *Object, i int) *Object {
	if o == nil || o.kind != KindArray {
		panic("ArrayGet: not an array object")
	}
	if i < 0 || i >= len(o.fields) {
		panic(fmt.Sprintf("ArrayGet: index %d out of bounds", i))
	}
	return o.fields[i]
}

// ArraySet sets an element in an array (mutates in place if RC=1).
func ArraySet(o *Object, i int, v *Object) *Object {
	if o == nil || o.kind != KindArray {
		panic("ArraySet: not an array object")
	}
	if i < 0 || i >= len(o.fields) {
		panic(fmt.Sprintf("ArraySet: index %d out of bounds", i))
	}

	// If reference count is 1, mutate in place
	if atomic.LoadInt32(&o.rc) == 1 {
		o.fields[i] = v
		return o
	}

	// Otherwise, copy the array
	newFields := make([]*Object, len(o.fields))
	copy(newFields, o.fields)
	newFields[i] = v
	return MkArray(newFields)
}

// Nat operations (Natural numbers in Lean)

// NatZero represents Nat.zero
var NatZero = Ctor(0) // Tag 0 = zero

// natCache holds pre-allocated Nat objects for small values
// This avoids allocation overhead for frequently used small numbers
// We use 65536 to cover UInt16 range (important for GF(2^13) = 8192 elements)
const natCacheSize = 65536

var natCache [natCacheSize]*Object

func init() {
	// Pre-allocate cache entries for small natural numbers
	for i := uint64(1); i < natCacheSize; i++ {
		natCache[i] = CtorScalar(0, nil, uint64ToBytes(i))
	}
}

// NatSucc creates Nat.succ n
func NatSucc(n *Object) *Object {
	return Ctor(1, n) // Tag 1 = succ
}

// NatOfUInt64 creates a Nat from a uint64.
// Small values are represented as Nat.zero/succ chain or unboxed.
// Large values use MPZ.
func NatOfUInt64(n uint64) *Object {
	if n == 0 {
		return NatZero
	}
	// Use cached value for small numbers
	if n < natCacheSize {
		return natCache[n]
	}
	// For larger values, allocate
	return CtorScalar(0, nil, uint64ToBytes(n))
}

func uint64ToBytes(n uint64) []byte {
	b := make([]byte, 8)
	for i := 0; i < 8; i++ {
		b[i] = byte(n >> (i * 8))
	}
	return b
}

// NatOfString creates a Nat from a decimal string representation.
// Used for large integers that don't fit in uint64.
func NatOfString(s string) *Object {
	n := new(big.Int)
	n.SetString(s, 10)
	return NatToObject(n)
}

// Reference counting operations (for compatibility)

// Inc increments the reference count.
func Inc(o *Object) {
	if o != nil {
		atomic.AddInt32(&o.rc, 1)
	}
}

// Dec decrements the reference count.
// In pure Go with GC, this is mostly a no-op for correctness,
// but can be used for optimization (e.g., in-place mutation).
func Dec(o *Object) {
	if o != nil {
		atomic.AddInt32(&o.rc, -1)
		// Note: Go's GC handles actual deallocation
	}
}

// IsShared returns true if the object is shared (RC > 1).
func IsShared(o *Object) bool {
	if o == nil {
		return false
	}
	return atomic.LoadInt32(&o.rc) > 1
}

// IsClosure returns true if the object is a closure.
func IsClosure(o *Object) bool {
	if o == nil {
		return false
	}
	return o.kind == KindClosure
}

// BoolToUInt8 converts a Go bool to uint8 (false=0, true=1)
// This is used when switching on bool values in generated code
func BoolToUInt8(b bool) uint8 {
	if b {
		return 1
	}
	return 0
}

// Unit and Bool constants

// Unit represents the Lean Unit value
var Unit = Ctor(0) // Unit.unit has tag 0

// BoolFalse represents Bool.false
var BoolFalse = Ctor(0) // Tag 0 = false

// BoolTrue represents Bool.true
var BoolTrue = Ctor(1) // Tag 1 = true

// MkBool converts a Go bool to a Lean Bool
func MkBool(b bool) *Object {
	if b {
		return BoolTrue
	}
	return BoolFalse
}

// ToBool converts a Lean Bool to a Go bool
func ToBool(o *Object) bool {
	return Tag(o) == 1
}

// Option type helpers

// OptionNone creates Option.none
func OptionNone() *Object {
	return Ctor(0) // Tag 0 = none
}

// OptionSome creates Option.some a
func OptionSome(a *Object) *Object {
	return Ctor(1, a) // Tag 1 = some
}

// IsOptionSome checks if an Option is Some
func IsOptionSome(o *Object) bool {
	return Tag(o) == 1
}

// OptionGet extracts the value from Option.some (panics on none)
func OptionGet(o *Object) *Object {
	if Tag(o) != 1 {
		panic("OptionGet: called on none")
	}
	return Proj(o, 0)
}

// List type helpers

// ListNil creates List.nil
var ListNil = Ctor(0) // Tag 0 = nil

// ListCons creates List.cons head tail
func ListCons(head, tail *Object) *Object {
	return Ctor(1, head, tail) // Tag 1 = cons
}

// IsListNil checks if a List is nil
func IsListNil(o *Object) bool {
	return Tag(o) == 0
}

// ListHead gets the head of a cons cell
func ListHead(o *Object) *Object {
	if Tag(o) != 1 {
		panic("ListHead: called on nil")
	}
	return Proj(o, 0)
}

// ListTail gets the tail of a cons cell
func ListTail(o *Object) *Object {
	if Tag(o) != 1 {
		panic("ListTail: called on nil")
	}
	return Proj(o, 1)
}
