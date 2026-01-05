// Package runtime provides function application for Lean closures.
package runtime

import (
	"fmt"
	"math"
	"reflect"
	"unsafe"
)

// FuncPtr represents a function pointer with metadata
type FuncPtr struct {
	fn    interface{} // The actual Go function
	arity int         // Number of arguments expected
}

// globalFunctions maps function names to their implementations
var globalFunctions = make(map[string]FuncPtr)

// RegisterFunc registers a function with the runtime
func RegisterFunc(name string, fn interface{}, arity int) {
	globalFunctions[name] = FuncPtr{fn: fn, arity: arity}
}

// init registers external runtime functions for partial application
func init() {
	// IO/EIO functions
	RegisterFunc("EIO_toBaseIO__rarg", EIO_toBaseIO__rarg, 2)

	// Float functions
	RegisterFunc("Float_abs__boxed", Float_abs, 1)

	// EStateM functions
	RegisterFunc("EStateM_instInhabited__rarg", EStateM_instInhabited__rarg, 1)

	// Inhabited instances
	RegisterFunc("instInhabitedEST__redArg__lam_0__boxed", InstInhabitedEST__redArg__lam_0__boxed, 1)

	// String functions
	RegisterFunc("String_hash__boxed", String_hash__boxed, 1)

	// Decidable equality and hashing
	RegisterFunc("instDecidableEqString__boxed", instDecidableEqString__boxed, 2)
	RegisterFunc("instDecidableEqNat__boxed", instDecidableEqNat__boxed, 2)
	RegisterFunc("instBEqOfDecidableEq__redArg__lam_0__boxed", instBEqOfDecidableEq__redArg__lam_0__boxed, 3)
	RegisterFunc("instHashableNat__lam_0__boxed", instHashableNat__lam_0__boxed, 1)

	// Nat comparison functions (boxed for use in closures/PAp)
	RegisterFunc("Nat_decLt__boxed", Nat_decLt__boxed, 2)
	RegisterFunc("Nat_decLe__boxed", Nat_decLe__boxed, 2)
	RegisterFunc("Nat_decEq__boxed", Nat_decEq__boxed, 2)

	// Id monad lambda functions (and boxed variants)
	RegisterFunc("Id_instMonad__lam_0", Id_instMonad__lam_0, 0)
	RegisterFunc("Id_instMonad__lam_1", Id_instMonad__lam_1, 0)
	RegisterFunc("Id_instMonad__lam_2", Id_instMonad__lam_2, 0)
	RegisterFunc("Id_instMonad__lam_3", Id_instMonad__lam_3, 0)
	RegisterFunc("Id_instMonad__lam_4", Id_instMonad__lam_4, 0)
	RegisterFunc("Id_instMonad__lam_5", Id_instMonad__lam_5, 0)
	RegisterFunc("Id_instMonad__lam_6", Id_instMonad__lam_6, 0)
	RegisterFunc("Id_instMonad__lam_0__boxed", Id_instMonad__lam_0, 0)
	RegisterFunc("Id_instMonad__lam_1__boxed", Id_instMonad__lam_1, 0)
	RegisterFunc("Id_instMonad__lam_2__boxed", Id_instMonad__lam_2, 0)
	RegisterFunc("Id_instMonad__lam_3__boxed", Id_instMonad__lam_3, 0)
	RegisterFunc("Id_instMonad__lam_4__boxed", Id_instMonad__lam_4, 0)
	RegisterFunc("Id_instMonad__lam_5__boxed", Id_instMonad__lam_5, 0)
	RegisterFunc("Id_instMonad__lam_6__boxed", Id_instMonad__lam_6, 0)
}

// String_hash__boxed is the boxed version of String_hash
func String_hash__boxed(s *Object) *Object {
	return BoxUInt64(String_hash(s))
}

// instDecidableEqString__boxed returns Decidable for String equality
func instDecidableEqString__boxed(a, b *Object) *Object {
	if GetString(a) == GetString(b) {
		return Ctor(1) // isTrue
	}
	return Ctor(0) // isFalse
}

// instDecidableEqNat__boxed returns Decidable for Nat equality
func instDecidableEqNat__boxed(a, b *Object) *Object {
	if ObjectToUInt64(a) == ObjectToUInt64(b) {
		return Ctor(1) // isTrue
	}
	return Ctor(0) // isFalse
}

// instBEqOfDecidableEq__redArg__lam_0__boxed is the BEq from DecidableEq lambda
func instBEqOfDecidableEq__redArg__lam_0__boxed(inst, a, b *Object) *Object {
	// inst is the DecidableEq instance, apply it to a and b
	result := Apply(inst, a, b)
	// Convert Decidable to Bool
	if Tag(result) == 1 { // isTrue
		return BoolTrue
	}
	return BoolFalse
}

// instHashableNat__lam_0__boxed computes hash of Nat
func instHashableNat__lam_0__boxed(n *Object) *Object {
	// Use the Nat value directly as its hash (simple but effective)
	return BoxUInt64(ObjectToUInt64(n))
}

// MkPAp creates a partial application closure
func MkPAp(funcName string, args ...*Object) *Object {
	fp, ok := globalFunctions[funcName]
	if !ok {
		panic(fmt.Sprintf("MkPAp: unknown function %s", funcName))
	}

	// Create a closure with the captured arguments
	closure := &Closure{
		Object: Object{
			rc:        1,
			kind:      KindClosure,
			numFields: uint8(len(args)),
			fields:    args,
		},
		fn:       unsafe.Pointer(&fp),
		arity:    uint16(fp.arity),
		numFixed: uint16(len(args)),
	}
	return &closure.Object
}

// Apply applies arguments to a closure or function object
// If fn is nil (erased/irrelevant), returns nil (the result is also erased)
func Apply(fn *Object, args ...*Object) *Object {
	if fn == nil {
		// Erased function application yields an erased result
		return nil
	}

	switch fn.kind {
	case KindClosure:
		// Cast to Closure and apply
		closure := (*Closure)(unsafe.Pointer(fn))
		return applyToClosure(closure, args)
	default:
		panic(fmt.Sprintf("Apply: cannot apply to object of kind %d", fn.kind))
	}
}

func applyToClosure(c *Closure, args []*Object) *Object {
	totalArgs := int(c.numFixed) + len(args)

	if totalArgs < int(c.arity) {
		// Partial application - extend the closure
		newCaptured := make([]*Object, totalArgs)
		copy(newCaptured, c.fields)
		copy(newCaptured[c.numFixed:], args)
		return &MkClosure(c.fn, c.arity, newCaptured).Object
	}

	if totalArgs == int(c.arity) {
		// Full application - invoke the function
		allArgs := make([]*Object, totalArgs)
		copy(allArgs, c.fields)
		copy(allArgs[c.numFixed:], args)
		return invokeFunc(c.fn, allArgs)
	}

	// Over-application - apply some args, then apply rest to result
	argsNeeded := int(c.arity) - int(c.numFixed)
	allArgs := make([]*Object, int(c.arity))
	copy(allArgs, c.fields)
	copy(allArgs[c.numFixed:], args[:argsNeeded])

	result := invokeFunc(c.fn, allArgs)

	// Apply remaining arguments to result
	return Apply(result, args[argsNeeded:]...)
}

// Func2 is a function type for 2-argument functions (common case)
type Func2 = func(*Object, *Object) *Object

// Func1 is a function type for 1-argument functions
type Func1 = func(*Object) *Object

// Func3 is a function type for 3-argument functions
type Func3 = func(*Object, *Object, *Object) *Object

// invokeFastPathHits tracks fast path usage for debugging
var invokeFastPathHits, invokeSlowPathHits int

func invokeFunc(fnPtr unsafe.Pointer, args []*Object) *Object {
	fp := *(*FuncPtr)(fnPtr)

	// Fast path for common arities - avoid reflection
	switch len(args) {
	case 0:
		if f, ok := fp.fn.(func() *Object); ok {
			invokeFastPathHits++
			return f()
		}
	case 1:
		if f, ok := fp.fn.(Func1); ok {
			invokeFastPathHits++
			return f(args[0])
		}
	case 2:
		if f, ok := fp.fn.(Func2); ok {
			invokeFastPathHits++
			return f(args[0], args[1])
		}
	case 3:
		if f, ok := fp.fn.(Func3); ok {
			return f(args[0], args[1], args[2])
		}
	case 4:
		if f, ok := fp.fn.(func(*Object, *Object, *Object, *Object) *Object); ok {
			return f(args[0], args[1], args[2], args[3])
		}
	case 5:
		if f, ok := fp.fn.(func(*Object, *Object, *Object, *Object, *Object) *Object); ok {
			return f(args[0], args[1], args[2], args[3], args[4])
		}
	}

	// Slow path: use reflection for other cases
	invokeSlowPathHits++
	fnVal := reflect.ValueOf(fp.fn)
	argVals := make([]reflect.Value, len(args))
	for i, arg := range args {
		argVals[i] = reflect.ValueOf(arg)
	}

	results := fnVal.Call(argVals)
	if len(results) == 0 {
		return Unit
	}

	result := results[0].Interface()
	if result == nil {
		return nil
	}
	return result.(*Object)
}

// GetInvokeStats returns the fast/slow path hit counts
func GetInvokeStats() (fast, slow int) {
	return invokeFastPathHits, invokeSlowPathHits
}

// Reset resets an object for reuse (optimization for linear types)
func Reset(o *Object, numFields int) *Object {
	if o == nil || IsShared(o) {
		// Cannot reset shared objects
		return nil
	}
	// Reset the object in place
	o.tag = 0
	if len(o.fields) != numFields {
		o.fields = make([]*Object, numFields)
	} else {
		for i := range o.fields {
			o.fields[i] = nil
		}
	}
	o.scalars = nil
	return o
}

// Reuse reuses a reset object with a new constructor
func Reuse(resetObj *Object, tag uint16, args ...*Object) *Object {
	if resetObj == nil {
		// Fallback to allocation
		return Ctor(tag, args...)
	}
	resetObj.tag = tag
	if len(args) <= len(resetObj.fields) {
		copy(resetObj.fields, args)
		resetObj.fields = resetObj.fields[:len(args)]
	} else {
		resetObj.fields = args
	}
	resetObj.numFields = uint8(len(args))
	return resetObj
}

// Boxing functions for scalar types

// BoxUInt8 boxes a uint8 into an Object
func BoxUInt8(v uint8) *Object {
	return CtorScalar(0, nil, []byte{v})
}

// BoxUInt16 boxes a uint16 into an Object
func BoxUInt16(v uint16) *Object {
	return CtorScalar(0, nil, []byte{byte(v), byte(v >> 8)})
}

// BoxUInt32 boxes a uint32 into an Object
func BoxUInt32(v uint32) *Object {
	return CtorScalar(0, nil, []byte{
		byte(v), byte(v >> 8), byte(v >> 16), byte(v >> 24),
	})
}

// BoxUInt64 boxes a uint64 into an Object
func BoxUInt64(v uint64) *Object {
	return CtorScalar(0, nil, uint64ToBytes(v))
}

// BoxFloat boxes a float64 into an Object
func BoxFloat(v float64) *Object {
	bits := *(*uint64)(unsafe.Pointer(&v))
	return CtorScalar(0, nil, uint64ToBytes(bits))
}

// Unbox extracts the scalar value from a boxed object
// For enum-like types (Bool, Option, etc.) with no scalars, returns the tag
func Unbox(o *Object) uint64 {
	if o == nil {
		return 0
	}
	// If no scalars, return the tag (for enum types like Bool)
	if len(o.scalars) == 0 {
		return uint64(o.tag)
	}
	var result uint64
	for i := 0; i < len(o.scalars) && i < 8; i++ {
		result |= uint64(o.scalars[i]) << (i * 8)
	}
	return result
}

// UnboxFloat extracts a float64 from a boxed object
func UnboxFloat(o *Object) float64 {
	bits := Unbox(o)
	return *(*float64)(unsafe.Pointer(&bits))
}

// ObjectToChar extracts a rune from a Char object (UInt32)
func ObjectToChar(o *Object) rune {
	return rune(Unbox(o))
}

// natToUInt64 converts a Nat object to uint64
func natToUInt64(o *Object) uint64 {
	if o == nil {
		return 0
	}
	// Nat can be stored as a scalar in the object
	if len(o.scalars) > 0 {
		return Unbox(o)
	}
	// If it's a constructor (Nat.zero or Nat.succ), count
	var result uint64
	for o != nil && Tag(o) == 1 { // Nat.succ
		result++
		if len(o.fields) > 0 {
			o = o.fields[0]
		} else {
			break
		}
	}
	return result
}

// MkByteArray creates a ByteArray object from a byte slice
func MkByteArray(data []byte) *Object {
	return &Object{
		rc:      1,
		kind:    KindByteArray,
		scalars: data,
	}
}

// GetByteArray extracts the byte slice from a ByteArray object
func GetByteArray(o *Object) []byte {
	if o == nil || o.kind != KindByteArray {
		return nil
	}
	return o.scalars
}

// SetField sets a field in an object (for mutable update)
// Expands the fields slice if necessary for uset operations
func (o *Object) SetField(idx int, val *Object) {
	if idx < 0 {
		return
	}
	// Expand fields slice if needed
	if idx >= len(o.fields) {
		newFields := make([]*Object, idx+1)
		copy(newFields, o.fields)
		o.fields = newFields
		o.numFields = uint8(len(newFields))
	}
	o.fields[idx] = val
}

// SetTag sets the tag of an object (for mutable update)
func (o *Object) SetTag(tag uint16) {
	o.tag = tag
}

// SetScalarUInt8 sets a UInt8 scalar at a byte offset
func (o *Object) SetScalarUInt8(offset int, val uint8) {
	// Expand scalars slice if needed
	needed := offset + 1
	if len(o.scalars) < needed {
		newScalars := make([]byte, needed)
		copy(newScalars, o.scalars)
		o.scalars = newScalars
	}
	o.scalars[offset] = val
}

// SetScalarUInt16 sets a UInt16 scalar at a byte offset
func (o *Object) SetScalarUInt16(offset int, val uint16) {
	needed := offset + 2
	if len(o.scalars) < needed {
		newScalars := make([]byte, needed)
		copy(newScalars, o.scalars)
		o.scalars = newScalars
	}
	o.scalars[offset] = byte(val)
	o.scalars[offset+1] = byte(val >> 8)
}

// SetScalarUInt32 sets a UInt32 scalar at a byte offset
func (o *Object) SetScalarUInt32(offset int, val uint32) {
	needed := offset + 4
	if len(o.scalars) < needed {
		newScalars := make([]byte, needed)
		copy(newScalars, o.scalars)
		o.scalars = newScalars
	}
	o.scalars[offset] = byte(val)
	o.scalars[offset+1] = byte(val >> 8)
	o.scalars[offset+2] = byte(val >> 16)
	o.scalars[offset+3] = byte(val >> 24)
}

// SetScalarUInt64 sets a UInt64 scalar at a byte offset
func (o *Object) SetScalarUInt64(offset int, val uint64) {
	needed := offset + 8
	if len(o.scalars) < needed {
		newScalars := make([]byte, needed)
		copy(newScalars, o.scalars)
		o.scalars = newScalars
	}
	for i := 0; i < 8; i++ {
		o.scalars[offset+i] = byte(val >> (i * 8))
	}
}

// SetScalarFloat sets a Float64 scalar at a byte offset
func (o *Object) SetScalarFloat(offset int, val float64) {
	o.SetScalarUInt64(offset, math.Float64bits(val))
}

// GetScalarUInt8 gets a UInt8 scalar at a byte offset
func (o *Object) GetScalarUInt8(offset int) uint8 {
	if offset >= len(o.scalars) {
		return 0
	}
	return o.scalars[offset]
}

// GetScalarUInt16 gets a UInt16 scalar at a byte offset
func (o *Object) GetScalarUInt16(offset int) uint16 {
	if offset+1 >= len(o.scalars) {
		return 0
	}
	return uint16(o.scalars[offset]) | uint16(o.scalars[offset+1])<<8
}

// GetScalarUInt32 gets a UInt32 scalar at a byte offset
func (o *Object) GetScalarUInt32(offset int) uint32 {
	if offset+3 >= len(o.scalars) {
		return 0
	}
	return uint32(o.scalars[offset]) |
		uint32(o.scalars[offset+1])<<8 |
		uint32(o.scalars[offset+2])<<16 |
		uint32(o.scalars[offset+3])<<24
}

// GetScalarUInt64 gets a UInt64 scalar at a byte offset
func (o *Object) GetScalarUInt64(offset int) uint64 {
	if offset+7 >= len(o.scalars) {
		return 0
	}
	var result uint64
	for i := 0; i < 8; i++ {
		result |= uint64(o.scalars[offset+i]) << (i * 8)
	}
	return result
}

// GetScalarFloat gets a Float64 scalar at a byte offset
func (o *Object) GetScalarFloat(offset int) float64 {
	return math.Float64frombits(o.GetScalarUInt64(offset))
}
