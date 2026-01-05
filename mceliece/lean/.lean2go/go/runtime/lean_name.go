//go:build olean
// +build olean

package runtime

import "fmt"

// This file contains Name operations for the Lean kernel.
// Name tags: anonymous(0), str(1), num(2)

// ==================== Name equality ====================

// NameEq checks if two Name objects are equal
func NameEq(a, b *Object) bool {
	if a == b {
		return true
	}
	if a == nil || b == nil {
		return false
	}
	if Tag(a) != Tag(b) {
		return false
	}
	switch Tag(a) {
	case 0: // anonymous
		return true
	case 1: // str
		if !NameEq(Proj(a, 0), Proj(b, 0)) {
			return false
		}
		// Compare strings
		strA := Proj(a, 1)
		strB := Proj(b, 1)
		return StringEq(strA, strB)
	case 2: // num
		if !NameEq(Proj(a, 0), Proj(b, 0)) {
			return false
		}
		// Compare numbers
		numA := Unbox(Proj(a, 1))
		numB := Unbox(Proj(b, 1))
		return numA == numB
	}
	return false
}

// StringEq checks if two String objects are equal
func StringEq(a, b *Object) bool {
	if a == b {
		return true
	}
	if a == nil || b == nil {
		return false
	}
	return GetString(a) == GetString(b)
}

// Name_beq_impl checks name equality
func Name_beq_impl(a, b *Object) *Object {
	if NameEq(a, b) {
		return BoolTrue
	}
	return BoolFalse
}

// ==================== Name hash ====================

// Name_hash_override_impl computes hash of a name
func Name_hash_override_impl(name *Object) *Object {
	h := nameHash(name)
	return BoxUInt64(h)
}

func nameHash(name *Object) uint64 {
	if name == nil {
		return 0
	}
	switch Tag(name) {
	case 0: // anonymous
		return 1723
	case 1: // str
		h := nameHash(Proj(name, 0))
		s := GetString(Proj(name, 1))
		return mixHash(h, stringHash(s))
	case 2: // num
		h := nameHash(Proj(name, 0))
		n := Unbox(Proj(name, 1))
		return mixHash(h, n)
	}
	return 0
}

func mixHash(h, k uint64) uint64 {
	// Lean's MurmurHash-style mixing (from runtime/hash.h)
	m := uint64(0xc6a4a7935bd1e995)
	r := uint64(47)
	k *= m
	k ^= k >> r
	k ^= m
	h ^= k
	h *= m
	return h
}

func stringHash(s string) uint64 {
	h := uint64(0)
	for _, c := range s {
		h = mixHash(h, uint64(c))
	}
	return h
}

// ==================== Name type checking ====================

// Name_isAnonymous_impl checks if name is anonymous
func Name_isAnonymous_impl(n *Object) *Object {
	if n == nil || Tag(n) == 0 {
		return BoolTrue
	}
	return BoolFalse
}

// ==================== Name constructors ====================

// Name_str_override_impl creates a string name
func Name_str_override_impl(prefix *Object, s *Object) *Object {
	return &Object{tag: 1, fields: []*Object{prefix, s}}
}

// Name_num_override_impl creates a numeric name
func Name_num_override_impl(prefix *Object, n *Object) *Object {
	return &Object{tag: 2, fields: []*Object{prefix, n}}
}

// Name_mkStr2_impl creates Name.mkStr2 a b = Name.str (Name.str anonymous a) b
func Name_mkStr2_impl(a, b *Object) *Object {
	anon := OleanMkNameAnonymous()
	n1 := &Object{tag: 1, fields: []*Object{anon, a}}
	return &Object{tag: 1, fields: []*Object{n1, b}}
}

// Name_mkStr3_impl creates Name.mkStr3 a b c
func Name_mkStr3_impl(a, b, c *Object) *Object {
	anon := OleanMkNameAnonymous()
	n1 := &Object{tag: 1, fields: []*Object{anon, a}}
	n2 := &Object{tag: 1, fields: []*Object{n1, b}}
	return &Object{tag: 1, fields: []*Object{n2, c}}
}

// Name_mkStr4_impl creates Name.mkStr4 a b c d
func Name_mkStr4_impl(a, b, c, d *Object) *Object {
	anon := OleanMkNameAnonymous()
	n1 := &Object{tag: 1, fields: []*Object{anon, a}}
	n2 := &Object{tag: 1, fields: []*Object{n1, b}}
	n3 := &Object{tag: 1, fields: []*Object{n2, c}}
	return &Object{tag: 1, fields: []*Object{n3, d}}
}

// ==================== Name comparison ====================

// Name_cmp_impl compares two names
func Name_cmp_impl(a, b *Object) *Object {
	cmp := nameCompare(a, b)
	if cmp < 0 {
		return Ctor(0) // Ordering.lt
	} else if cmp > 0 {
		return Ctor(2) // Ordering.gt
	}
	return Ctor(1) // Ordering.eq
}

// nameCompare compares two Name objects
func nameCompare(a, b *Object) int {
	if a == b {
		return 0
	}
	if a == nil {
		return -1
	}
	if b == nil {
		return 1
	}

	tagA := Tag(a)
	tagB := Tag(b)

	// anonymous < str < num
	if tagA != tagB {
		if tagA < tagB {
			return -1
		}
		return 1
	}

	switch tagA {
	case 0: // anonymous
		return 0
	case 1: // str
		// Compare prefixes first
		prefixCmp := nameCompare(Proj(a, 0), Proj(b, 0))
		if prefixCmp != 0 {
			return prefixCmp
		}
		// Compare strings
		strA := GetString(Proj(a, 1))
		strB := GetString(Proj(b, 1))
		if strA < strB {
			return -1
		} else if strA > strB {
			return 1
		}
		return 0
	case 2: // num
		// Compare prefixes first
		prefixCmp := nameCompare(Proj(a, 0), Proj(b, 0))
		if prefixCmp != 0 {
			return prefixCmp
		}
		// Compare numbers
		numA := Unbox(Proj(a, 1))
		numB := Unbox(Proj(b, 1))
		if numA < numB {
			return -1
		} else if numA > numB {
			return 1
		}
		return 0
	}
	return 0
}

// ==================== Name prefix operations ====================

// Name_replacePrefix_impl replaces a prefix in a name
func Name_replacePrefix_impl(n, oldPrefix, newPrefix *Object) *Object {
	// Check if n starts with oldPrefix
	if namePrefixMatch(n, oldPrefix) {
		// Get the suffix parts
		suffix := nameGetSuffix(n, oldPrefix)
		// Append suffix to newPrefix
		return nameAppendSuffix(newPrefix, suffix)
	}
	return n
}

func namePrefixMatch(n, prefix *Object) bool {
	if prefix == nil || Tag(prefix) == 0 {
		return true // anonymous matches any
	}
	if n == nil || Tag(n) == 0 {
		return false
	}
	if Tag(n) != Tag(prefix) {
		return false
	}
	// Compare the last component
	if Tag(n) == 1 { // str
		s1 := GetString(Proj(n, 1))
		s2 := GetString(Proj(prefix, 1))
		if s1 != s2 {
			return false
		}
	} else if Tag(n) == 2 { // num
		n1 := Unbox(Proj(n, 1))
		n2 := Unbox(Proj(prefix, 1))
		if n1 != n2 {
			return false
		}
	}
	return namePrefixMatch(Proj(n, 0), Proj(prefix, 0))
}

func nameGetSuffix(n, prefix *Object) []*Object {
	if prefix == nil || Tag(prefix) == 0 {
		return nameToSlice(n)
	}
	if n == nil || Tag(n) == 0 {
		return nil
	}
	parentSuffix := nameGetSuffix(Proj(n, 0), Proj(prefix, 0))
	return parentSuffix
}

func nameToSlice(n *Object) []*Object {
	var parts []*Object
	for n != nil && Tag(n) != 0 {
		parts = append(parts, n)
		n = Proj(n, 0)
	}
	// Reverse
	for i, j := 0, len(parts)-1; i < j; i, j = i+1, j-1 {
		parts[i], parts[j] = parts[j], parts[i]
	}
	return parts
}

func nameAppendSuffix(base *Object, suffix []*Object) *Object {
	result := base
	for _, part := range suffix {
		if Tag(part) == 1 { // str
			result = &Object{tag: 1, fields: []*Object{result, Proj(part, 1)}}
		} else if Tag(part) == 2 { // num
			result = &Object{tag: 2, fields: []*Object{result, Proj(part, 1)}}
		}
	}
	return result
}

// ==================== Name utilities ====================

// objectNameToString converts a Name object to a string
func objectNameToString(name *Object) string {
	if name == nil {
		return ""
	}
	switch Tag(name) {
	case 0: // anonymous
		return ""
	case 1: // str
		prefix := objectNameToString(Proj(name, 0))
		s := GetString(Proj(name, 1))
		if prefix == "" {
			return s
		}
		return prefix + "." + s
	case 2: // num
		prefix := objectNameToString(Proj(name, 0))
		n := Unbox(Proj(name, 1))
		if prefix == "" {
			return fmt.Sprintf("%d", n)
		}
		return fmt.Sprintf("%s.%d", prefix, n)
	}
	return ""
}

// String_toName_impl converts a string to a Name
func String_toName_impl(s *Object) *Object {
	str := GetString(s)
	if str == "" {
		return OleanMkNameAnonymous()
	}
	// Simple implementation: just creates a single-component name
	// Full implementation would parse dotted names
	return OleanMkNameStr(OleanMkNameAnonymous(), str)
}
