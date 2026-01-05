//go:build olean
// +build olean

package runtime

// This file contains Level (universe level) operations for the Lean kernel.
// Level tags: zero(0), succ(1), max(2), imax(3), param(4), mvar(5)

// ==================== Level type checking ====================

// Level_isZero_impl checks if level is zero
func Level_isZero_impl(l *Object) *Object {
	if l != nil && Tag(l) == 0 { // zero
		return BoolTrue
	}
	return BoolFalse
}

// Level_isParam_impl checks if level is a param
func Level_isParam_impl(l *Object) *Object {
	if l != nil && Tag(l) == 4 { // param
		return BoolTrue
	}
	return BoolFalse
}

// Level_isSucc_impl checks if level is a succ
func Level_isSucc_impl(l *Object) *Object {
	if l != nil && Tag(l) == 1 { // succ
		return BoolTrue
	}
	return BoolFalse
}

// Level_isMax_impl checks if level is a max
func Level_isMax_impl(l *Object) *Object {
	if l != nil && Tag(l) == 2 { // max
		return BoolTrue
	}
	return BoolFalse
}

// Level_isIMax_impl checks if level is an imax
func Level_isIMax_impl(l *Object) *Object {
	if l != nil && Tag(l) == 3 { // imax
		return BoolTrue
	}
	return BoolFalse
}

// Level_isMVar_impl checks if level is an mvar
func Level_isMVar_impl(l *Object) *Object {
	if l != nil && Tag(l) == 5 { // mvar
		return BoolTrue
	}
	return BoolFalse
}

// ==================== Level constructors ====================

// Level_succ_override_impl creates a succ level
func Level_succ_override_impl(l *Object) *Object {
	return OleanMkLevelSucc(l)
}

// Level_param_override_impl creates a param level
func Level_param_override_impl(name *Object) *Object {
	return OleanMkLevelParam(name)
}

// Level_zero returns level zero
func Level_zero_impl() *Object {
	return OleanMkLevelZero()
}

// ==================== Level normalization ====================

// Level_normalize_impl normalizes a level (simplifies max/imax)
func Level_normalize_impl(l *Object) *Object {
	return normalizeLevel(l)
}

func normalizeLevel(l *Object) *Object {
	if l == nil {
		return OleanMkLevelZero()
	}
	switch Tag(l) {
	case 0: // zero
		return l
	case 1: // succ
		inner := normalizeLevel(Proj(l, 0))
		if inner == Proj(l, 0) {
			return l
		}
		return OleanMkLevelSucc(inner)
	case 2: // max
		left := normalizeLevel(Proj(l, 0))
		right := normalizeLevel(Proj(l, 1))
		// max(0, r) = r, max(l, 0) = l
		if Tag(left) == 0 {
			return right
		}
		if Tag(right) == 0 {
			return left
		}
		// max(succ l, succ r) = succ(max l r)
		if Tag(left) == 1 && Tag(right) == 1 {
			innerMax := OleanMkLevelMax(Proj(left, 0), Proj(right, 0))
			return OleanMkLevelSucc(normalizeLevel(innerMax))
		}
		if left == Proj(l, 0) && right == Proj(l, 1) {
			return l
		}
		return OleanMkLevelMax(left, right)
	case 3: // imax
		left := normalizeLevel(Proj(l, 0))
		right := normalizeLevel(Proj(l, 1))
		// imax(l, 0) = 0
		if Tag(right) == 0 {
			return right
		}
		// imax(l, succ r) = max(l, succ r)
		if Tag(right) == 1 {
			return normalizeLevel(OleanMkLevelMax(left, right))
		}
		if left == Proj(l, 0) && right == Proj(l, 1) {
			return l
		}
		return OleanMkLevelIMax(left, right)
	case 4, 5: // param, mvar
		return l
	}
	return l
}

// ==================== Level comparison ====================

// Level_isEquiv_prime_impl checks if two levels are equivalent
func Level_isEquiv_prime_impl(l1, l2 *Object) *Object {
	if levelsEqual(l1, l2) {
		return BoolTrue
	}
	// Normalize and compare
	n1 := normalizeLevel(l1)
	n2 := normalizeLevel(l2)
	if levelsEqual(n1, n2) {
		return BoolTrue
	}
	return BoolFalse
}

func levelsEqual(l1, l2 *Object) bool {
	if l1 == l2 {
		return true
	}
	if l1 == nil || l2 == nil {
		return false
	}
	if Tag(l1) != Tag(l2) {
		return false
	}
	switch Tag(l1) {
	case 0: // zero
		return true
	case 1: // succ
		return levelsEqual(Proj(l1, 0), Proj(l2, 0))
	case 2, 3: // max, imax
		return levelsEqual(Proj(l1, 0), Proj(l2, 0)) && levelsEqual(Proj(l1, 1), Proj(l2, 1))
	case 4, 5: // param, mvar
		return NameEq(Proj(l1, 0), Proj(l2, 0))
	}
	return false
}

// Level_geq_prime_impl checks if l1 >= l2
func Level_geq_prime_impl(l1, l2 *Object) *Object {
	if levelGeq(l1, l2, 0) {
		return BoolTrue
	}
	return BoolFalse
}

func levelGeq(l1, l2 *Object, diff int) bool {
	// l1 + diff >= l2
	if levelsEqual(l1, l2) && diff >= 0 {
		return true
	}
	if l2 == nil || Tag(l2) == 0 { // l1 + diff >= 0 is always true if diff >= 0
		return diff >= 0
	}
	if l1 == nil || Tag(l1) == 0 {
		// 0 + diff >= l2
		return levelIsZeroOrLess(l2, diff)
	}
	// succ l1 + diff >= l2  iff  l1 + (diff+1) >= l2
	if Tag(l1) == 1 {
		return levelGeq(Proj(l1, 0), l2, diff+1)
	}
	// l1 + diff >= succ l2  iff  l1 + (diff-1) >= l2
	if Tag(l2) == 1 {
		return levelGeq(l1, Proj(l2, 0), diff-1)
	}
	// For max/imax/param, conservative approximation
	return false
}

func levelIsZeroOrLess(l *Object, offset int) bool {
	if l == nil || Tag(l) == 0 {
		return true
	}
	if Tag(l) == 1 { // succ
		return levelIsZeroOrLess(Proj(l, 0), offset-1)
	}
	return offset >= getMaxDepth(l)
}

func getMaxDepth(l *Object) int {
	if l == nil || Tag(l) == 0 {
		return 0
	}
	if Tag(l) == 1 {
		return 1 + getMaxDepth(Proj(l, 0))
	}
	if Tag(l) == 2 || Tag(l) == 3 {
		d1 := getMaxDepth(Proj(l, 0))
		d2 := getMaxDepth(Proj(l, 1))
		if d1 > d2 {
			return d1
		}
		return d2
	}
	return 0
}

// ==================== Level param utilities ====================

// Level_getUndefParam_impl finds an undefined level param
func Level_getUndefParam_impl(l, definedParams *Object) *Object {
	result := findUndefParam(l, definedParams)
	if result != nil {
		return Ctor(1, result) // Option.some
	}
	return Ctor(0) // Option.none
}

func findUndefParam(l, definedParams *Object) *Object {
	if l == nil {
		return nil
	}
	switch Tag(l) {
	case 0: // zero
		return nil
	case 1: // succ
		return findUndefParam(Proj(l, 0), definedParams)
	case 2, 3: // max, imax
		result := findUndefParam(Proj(l, 0), definedParams)
		if result != nil {
			return result
		}
		return findUndefParam(Proj(l, 1), definedParams)
	case 4: // param
		name := Proj(l, 0)
		if !nameInList(name, definedParams) {
			return name
		}
		return nil
	case 5: // mvar
		return nil
	}
	return nil
}

func nameInList(name, list *Object) bool {
	for Tag(list) == 1 { // cons
		if NameEq(name, Proj(list, 0)) {
			return true
		}
		list = Proj(list, 1)
	}
	return false
}

// ==================== Level instantiation ====================

// instantiateLevel substitutes level params in a level
func instantiateLevel(level *Object, subst map[string]*Object) *Object {
	if level == nil || len(subst) == 0 {
		return level
	}

	tag := Tag(level)
	switch tag {
	case 0: // zero
		return level
	case 1: // succ
		inner := Proj(level, 0)
		newInner := instantiateLevel(inner, subst)
		if newInner == inner {
			return level
		}
		return OleanMkLevelSucc(newInner)
	case 2: // max
		l := Proj(level, 0)
		r := Proj(level, 1)
		newL := instantiateLevel(l, subst)
		newR := instantiateLevel(r, subst)
		if newL == l && newR == r {
			return level
		}
		return OleanMkLevelMax(newL, newR)
	case 3: // imax
		l := Proj(level, 0)
		r := Proj(level, 1)
		newL := instantiateLevel(l, subst)
		newR := instantiateLevel(r, subst)
		if newL == l && newR == r {
			return level
		}
		return OleanMkLevelIMax(newL, newR)
	case 4: // param
		name := Proj(level, 0)
		nameStr := objectNameToString(name)
		if replacement, ok := subst[nameStr]; ok {
			return replacement
		}
		return level
	case 5: // mvar
		return level
	}
	return level
}

// instantiateLevelList substitutes in a list of levels
func instantiateLevelList(levels *Object, subst map[string]*Object) *Object {
	if levels == nil || Tag(levels) == 0 { // nil
		return levels
	}

	head := Proj(levels, 0)
	tail := Proj(levels, 1)
	newHead := instantiateLevel(head, subst)
	newTail := instantiateLevelList(tail, subst)

	if newHead == head && newTail == tail {
		return levels
	}
	return Ctor(1, newHead, newTail)
}
