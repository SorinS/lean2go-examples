//go:build olean
// +build olean

package runtime

// This file contains KernelEnvironment and related operations for the Lean kernel.

// ==================== KernelEnvironment ====================

// KernelEnvironment wraps a Lean kernel Environment object
type KernelEnvironment struct {
	Env *Object
}

// NewKernelEnvironment creates a new empty kernel environment
func NewKernelEnvironment(mainModule *Object, trustLevel uint64) *KernelEnvironment {
	// Create empty SMap for constants
	constants := MkEmptySMap()
	quotInit := BoolFalse
	diagnostics := Ctor(0) // empty
	const2ModIdx := MkEmptySMap()
	extensions := MkEmptyArray()
	irBaseExts := MkEmptyArray()

	// Create EnvHeader
	header := MkEnvHeader(mainModule, trustLevel)

	env := Ctor(0, constants, quotInit, diagnostics, const2ModIdx, extensions, irBaseExts, header)

	return &KernelEnvironment{Env: env}
}

// AddConstant adds a constant to the environment
func (ke *KernelEnvironment) AddConstant(name *Object, info *Object) {
	// Get the constants SMap from environment
	constants := Proj(ke.Env, 0)

	// Insert into the SMap
	newConstants := SMapInsert(constants, name, info)

	// Rebuild environment with new constants
	ke.Env = Ctor(0,
		newConstants,
		Proj(ke.Env, 1), // quotInit
		Proj(ke.Env, 2), // diagnostics
		Proj(ke.Env, 3), // const2ModIdx
		Proj(ke.Env, 4), // extensions
		Proj(ke.Env, 5), // irBaseExts
		Proj(ke.Env, 6), // header
	)
}

// GetConstant looks up a constant in the environment
func (ke *KernelEnvironment) GetConstant(name *Object) *Object {
	constants := Proj(ke.Env, 0)
	return SMapFind(constants, name)
}

// ==================== SMap operations ====================

// MkEmptySMap creates an empty SMap (staged map)
func MkEmptySMap() *Object {
	// SMap has stage1 (PersistentHashMap) and stage2 (HashMap)
	emptyPHM := Ctor(0) // Empty PersistentHashMap
	emptyHM := Ctor(0)  // Empty HashMap
	return Ctor(0, emptyPHM, emptyHM)
}

// SMapInsert inserts a key-value pair into an SMap
func SMapInsert(smap, key, value *Object) *Object {
	// SMap has stage1 (PersistentHashMap) and stage2 (HashMap)
	// We insert into stage2 for simplicity
	stage1 := Proj(smap, 0)
	stage2 := Proj(smap, 1)

	// Insert into stage2 HashMap
	newStage2 := HashMapInsert(stage2, key, value)

	return Ctor(0, stage1, newStage2)
}

// SMapFind finds a value in an SMap by key
func SMapFind(smap, key *Object) *Object {
	// Check stage2 first (HashMap)
	stage2 := Proj(smap, 1)
	result := HashMapFind(stage2, key)
	if result != nil {
		return result
	}

	// Check stage1 (PersistentHashMap)
	stage1 := Proj(smap, 0)
	return PHashMapFind(stage1, key)
}

// ==================== HashMap operations ====================

// HashMapInsert inserts into a HashMap
// Simple implementation that builds a linked list of key-value pairs
func HashMapInsert(hm, key, value *Object) *Object {
	// For a simple implementation, we use a list-based approach
	entry := Ctor(0, key, value)
	return Ctor(1, entry, hm) // cons entry hm
}

// HashMapFind finds a value in a HashMap
func HashMapFind(hm, key *Object) *Object {
	// Walk the list looking for matching key
	for Tag(hm) == 1 { // cons
		entry := Proj(hm, 0)
		entryKey := Proj(entry, 0)
		if NameEq(entryKey, key) {
			return Proj(entry, 1)
		}
		hm = Proj(hm, 1)
	}
	return nil
}

// PHashMapFind finds in a PersistentHashMap (stub - returns nil for now)
func PHashMapFind(phm, key *Object) *Object {
	// TODO: Implement proper PersistentHashMap lookup
	return nil
}

// ==================== Environment utilities ====================

// MkEmptyArray creates an empty Array
func MkEmptyArray() *Object {
	return MkArray(nil)
}

// MkEnvHeader creates an environment header
func MkEnvHeader(mainModule *Object, trustLevel uint64) *Object {
	// EnvHeader structure:
	// - mainModule: Name
	// - trustLevel: UInt32
	// - imports: Array Import
	return Ctor(0, mainModule, BoxUInt64(trustLevel), MkEmptyArray())
}

// LoadEnvironmentFromOlean loads an environment from .olean files
func LoadEnvironmentFromOlean(oleanPath string, mainModule *Object, trustLevel uint64) (*KernelEnvironment, error) {
	// Load the olean file
	module, err := LoadOleanModule(oleanPath)
	if err != nil {
		return nil, err
	}

	// Create empty environment
	env := NewKernelEnvironment(mainModule, trustLevel)

	// Add all constants
	for _, c := range module.Constants {
		if c == nil || c.Name == nil {
			continue
		}

		// Convert to kernel format
		kernelConst := ConvertOleanConstantToKernel(c)
		if kernelConst == nil {
			continue
		}

		// Get the name
		name := ConvertToKernelName(c.Name)

		// Add to environment
		env.AddConstant(name, kernelConst)
	}

	return env, nil
}
