//go:build olean
// +build olean

package runtime

// This file contains ConstantInfo and RecursorVal operations for the Lean kernel.

// ConstantInfo tags (matching Lean.ConstantInfo)
const (
	ConstInfoAxiom  = 0
	ConstInfoDefn   = 1
	ConstInfoThm    = 2
	ConstInfoOpaque = 3
	ConstInfoQuot   = 4
	ConstInfoInduct = 5
	ConstInfoCtor   = 6
	ConstInfoRec    = 7
)

// ==================== ConstantVal constructors ====================

// MkConstantVal creates a Lean.ConstantVal object
// ConstantVal.mk (tag 0): name, levelParams, type
func MkConstantVal(name, levelParams, typ *Object) *Object {
	return Ctor(0, name, levelParams, typ)
}

// MkAxiomVal creates a Lean.AxiomVal object
// AxiomVal.mk (tag 0): toConstantVal, isUnsafe
func MkAxiomVal(constantVal *Object, isUnsafe bool) *Object {
	unsafeObj := BoolFalse
	if isUnsafe {
		unsafeObj = BoolTrue
	}
	return Ctor(0, constantVal, unsafeObj)
}

// MkDefinitionVal creates a Lean.DefinitionVal object
// DefinitionVal.mk (tag 0): toConstantVal, value, hints, safety, all
func MkDefinitionVal(constantVal, value, hints, safety, all *Object) *Object {
	return Ctor(0, constantVal, value, hints, safety, all)
}

// MkTheoremVal creates a Lean.TheoremVal object
// TheoremVal.mk (tag 0): toConstantVal, value
func MkTheoremVal(constantVal, value *Object) *Object {
	return Ctor(0, constantVal, value)
}

// MkOpaqueVal creates a Lean.OpaqueVal object
// OpaqueVal.mk (tag 0): toConstantVal, value, isUnsafe, all
func MkOpaqueVal(constantVal, value *Object, isUnsafe bool, all *Object) *Object {
	unsafeObj := BoolFalse
	if isUnsafe {
		unsafeObj = BoolTrue
	}
	return Ctor(0, constantVal, value, unsafeObj, all)
}

// MkInductiveVal creates a Lean.InductiveVal object
func MkInductiveVal(constantVal *Object, numParams, numIndices uint64, all, ctors *Object,
	isRec, isUnsafe, isReflexive, isNested bool) *Object {
	return Ctor(0, constantVal,
		BoxUInt64(numParams),
		BoxUInt64(numIndices),
		all,
		ctors,
		boolToObject(isRec),
		boolToObject(isUnsafe),
		boolToObject(isReflexive),
		boolToObject(isNested),
	)
}

// MkConstructorVal creates a Lean.ConstructorVal object
func MkConstructorVal(constantVal, inductName *Object, cidx, numParams, numFields uint64, isUnsafe bool) *Object {
	return Ctor(0, constantVal, inductName,
		BoxUInt64(cidx),
		BoxUInt64(numParams),
		BoxUInt64(numFields),
		boolToObject(isUnsafe),
	)
}

// MkRecursorVal creates a Lean.RecursorVal object
func MkRecursorVal(constantVal, all *Object, numParams, numIndices, numMotives, numMinors uint64,
	rules *Object, k, isUnsafe bool) *Object {
	return Ctor(0, constantVal, all,
		BoxUInt64(numParams),
		BoxUInt64(numIndices),
		BoxUInt64(numMotives),
		BoxUInt64(numMinors),
		rules,
		boolToObject(k),
		boolToObject(isUnsafe),
	)
}

// MkConstantInfo creates a ConstantInfo from a tag and value
func MkConstantInfo(tag int, val *Object) *Object {
	return Ctor(uint16(tag), val)
}

func boolToObject(b bool) *Object {
	if b {
		return BoolTrue
	}
	return BoolFalse
}

// ==================== ReducibilityHints constructors ====================

func MkReducibilityHintsOpaque() *Object {
	return Ctor(0) // opaque
}

func MkReducibilityHintsAbbrev() *Object {
	return Ctor(1) // abbrev
}

func MkReducibilityHintsRegular(height uint64) *Object {
	return Ctor(2, BoxUInt64(height)) // regular height
}

// ==================== DefinitionSafety constructors ====================

func MkDefinitionSafetySafe() *Object {
	return Ctor(0) // safe
}

func MkDefinitionSafetyUnsafe() *Object {
	return Ctor(1) // unsafe
}

func MkDefinitionSafetyPartial() *Object {
	return Ctor(2) // partial
}

// ==================== ConstantInfo accessors ====================

// ConstantInfo_axiomInfo wraps an AxiomVal in ConstantInfo
func ConstantInfo_axiomInfo_impl(v *Object) *Object {
	return Ctor(ConstInfoAxiom, v)
}

// ConstantInfo_defnInfo wraps a DefinitionVal in ConstantInfo
func ConstantInfo_defnInfo_impl(v *Object) *Object {
	return Ctor(ConstInfoDefn, v)
}

// ConstantInfo_thmInfo wraps a TheoremVal in ConstantInfo
func ConstantInfo_thmInfo_impl(v *Object) *Object {
	return Ctor(ConstInfoThm, v)
}

// ConstantInfo_opaqueInfo wraps an OpaqueVal in ConstantInfo
func ConstantInfo_opaqueInfo_impl(v *Object) *Object {
	return Ctor(ConstInfoOpaque, v)
}

// ConstantInfo_type extracts the type from a ConstantInfo
func ConstantInfo_type_impl(c *Object) *Object {
	// All ConstantInfo variants have a *Val at field 0
	// All *Val types have toConstantVal at field 0
	// ConstantVal has type at field 2
	val := Proj(c, 0)
	constantVal := Proj(val, 0)
	return Proj(constantVal, 2)
}

// ConstantInfo_levelParams extracts levelParams from a ConstantInfo
func ConstantInfo_levelParams_impl(c *Object) *Object {
	val := Proj(c, 0)
	constantVal := Proj(val, 0)
	return Proj(constantVal, 1)
}

// ConstantInfo_numLevelParams returns the number of level params
func ConstantInfo_numLevelParams_impl(c *Object) *Object {
	params := ConstantInfo_levelParams_impl(c)
	return List_length(params)
}

// ConstantInfo_isUnsafe checks if a constant is unsafe
func ConstantInfo_isUnsafe_impl(c *Object) *Object {
	tag := Tag(c)
	val := Proj(c, 0)

	switch tag {
	case ConstInfoAxiom:
		// AxiomVal.isUnsafe at field 1
		return Proj(val, 1)
	case ConstInfoDefn:
		// DefinitionVal.safety at field 3
		safety := Proj(val, 3)
		// unsafe = tag 1
		if Tag(safety) == 1 {
			return BoolTrue
		}
		return BoolFalse
	case ConstInfoOpaque:
		// OpaqueVal.isUnsafe at field 2
		return Proj(val, 2)
	case ConstInfoInduct:
		// InductiveVal.isUnsafe at field 6
		return Proj(val, 6)
	case ConstInfoCtor:
		// ConstructorVal.isUnsafe at field 5
		return Proj(val, 5)
	case ConstInfoRec:
		// RecursorVal.isUnsafe at field 8
		return Proj(val, 8)
	default:
		return BoolFalse
	}
}

// ==================== ConstantInfo instantiation ====================

// ConstantInfo_instantiateTypeLevelParams_impl instantiates level params in the type
func ConstantInfo_instantiateTypeLevelParams_impl(info, levels *Object) *Object {
	// Get the type and level params from the constant
	typ := ConstantInfo_type_impl(info)
	params := ConstantInfo_levelParams_impl(info)

	// Instantiate the type with the given levels
	return Expr_instantiateLevelParams_impl(typ, params, levels)
}

// ConstantInfo_instantiateValueLevelParams_bang_impl instantiates level params in the value
func ConstantInfo_instantiateValueLevelParams_bang_impl(info, levels *Object) *Object {
	// Get the value based on the constant type
	tag := Tag(info)
	val := Proj(info, 0)

	var value *Object
	switch tag {
	case ConstInfoDefn:
		// DefinitionVal.value at field 1
		value = Proj(val, 1)
	case ConstInfoThm:
		// TheoremVal.value at field 1
		value = Proj(val, 1)
	case ConstInfoOpaque:
		// OpaqueVal.value at field 1
		value = Proj(val, 1)
	default:
		// No value for other constant types
		return nil
	}

	if value == nil {
		return nil
	}

	// Get level params
	params := ConstantInfo_levelParams_impl(info)

	// Instantiate
	return Expr_instantiateLevelParams_impl(value, params, levels)
}

// Expr_instantiateLevelParams_impl substitutes level params with concrete levels in an expression
func Expr_instantiateLevelParams_impl(expr, params, levels *Object) *Object {
	if expr == nil {
		return nil
	}

	// Build substitution map from params to levels
	subst := make(map[string]*Object)
	p := params
	l := levels
	for Tag(p) == 1 && Tag(l) == 1 { // both are cons
		paramName := Proj(p, 0)
		levelVal := Proj(l, 0)
		nameStr := objectNameToString(paramName)
		subst[nameStr] = levelVal
		p = Proj(p, 1)
		l = Proj(l, 1)
	}

	return instantiateExprLevels(expr, subst)
}

// instantiateExprLevels recursively substitutes level params in an expression
func instantiateExprLevels(expr *Object, subst map[string]*Object) *Object {
	if expr == nil || len(subst) == 0 {
		return expr
	}

	tag := Tag(expr)
	switch tag {
	case 0: // bvar
		return expr
	case 1: // fvar
		return expr
	case 2: // mvar
		return expr
	case 3: // sort
		level := Proj(expr, 0)
		newLevel := instantiateLevel(level, subst)
		if newLevel == level {
			return expr
		}
		return OleanMkSort(newLevel)
	case 4: // const
		name := Proj(expr, 0)
		levels := Proj(expr, 1)
		newLevels := instantiateLevelList(levels, subst)
		if newLevels == levels {
			return expr
		}
		return Ctor(4, name, newLevels)
	case 5: // app
		fn := Proj(expr, 0)
		arg := Proj(expr, 1)
		newFn := instantiateExprLevels(fn, subst)
		newArg := instantiateExprLevels(arg, subst)
		if newFn == fn && newArg == arg {
			return expr
		}
		return OleanMkApp(newFn, newArg)
	case 6: // lam
		name := Proj(expr, 0)
		typ := Proj(expr, 1)
		body := Proj(expr, 2)
		binderInfo := uint8(0)
		if len(expr.scalars) > 0 {
			binderInfo = expr.scalars[0]
		}
		newTyp := instantiateExprLevels(typ, subst)
		newBody := instantiateExprLevels(body, subst)
		if newTyp == typ && newBody == body {
			return expr
		}
		return OleanMkLambda(name, newTyp, newBody, binderInfo)
	case 7: // forallE
		name := Proj(expr, 0)
		typ := Proj(expr, 1)
		body := Proj(expr, 2)
		binderInfo := uint8(0)
		if len(expr.scalars) > 0 {
			binderInfo = expr.scalars[0]
		}
		newTyp := instantiateExprLevels(typ, subst)
		newBody := instantiateExprLevels(body, subst)
		if newTyp == typ && newBody == body {
			return expr
		}
		return OleanMkForall(name, newTyp, newBody, binderInfo)
	case 8: // letE
		name := Proj(expr, 0)
		typ := Proj(expr, 1)
		val := Proj(expr, 2)
		body := Proj(expr, 3)
		newTyp := instantiateExprLevels(typ, subst)
		newVal := instantiateExprLevels(val, subst)
		newBody := instantiateExprLevels(body, subst)
		if newTyp == typ && newVal == val && newBody == body {
			return expr
		}
		return OleanMkLet(name, newTyp, newVal, newBody)
	case 9: // lit
		return expr
	case 10: // mdata
		inner := Proj(expr, 0)
		newInner := instantiateExprLevels(inner, subst)
		if newInner == inner {
			return expr
		}
		return Ctor(10, newInner)
	case 11: // proj
		typeName := Proj(expr, 0)
		idx := Proj(expr, 1)
		structExpr := Proj(expr, 2)
		newStruct := instantiateExprLevels(structExpr, subst)
		if newStruct == structExpr {
			return expr
		}
		return Ctor(11, typeName, idx, newStruct)
	}
	return expr
}

// ==================== RecursorVal accessors ====================

// RecursorVal structure:
//   0: ConstantVal
//   1: all (list of inductive names)
//   2: numParams
//   3: numIndices
//   4: numMotives
//   5: numMinors
//   6: rules
//   7: k
//   8: isUnsafe

// RecursorVal_getMajorIdx_impl returns the major premise index
// majorIdx = numParams + numMotives
func RecursorVal_getMajorIdx_impl(recVal *Object) *Object {
	numParams := Unbox(Proj(recVal, 2))
	numMotives := Unbox(Proj(recVal, 4))
	return BoxUInt64(numParams + numMotives)
}

// RecursorVal_getFirstIndexIdx_impl returns the first index position
// firstIndexIdx = numParams + numMotives + numMinors
func RecursorVal_getFirstIndexIdx_impl(recVal *Object) *Object {
	numParams := Unbox(Proj(recVal, 2))
	numMotives := Unbox(Proj(recVal, 4))
	numMinors := Unbox(Proj(recVal, 5))
	return BoxUInt64(numParams + numMotives + numMinors)
}

// RecursorVal_getMajorInduct_impl returns the major inductive type name
// This is the first name in the "all" list
func RecursorVal_getMajorInduct_impl(recVal *Object) *Object {
	all := Proj(recVal, 1)
	if all != nil && Tag(all) == 1 { // cons
		return Proj(all, 0) // head
	}
	return OleanMkNameAnonymous()
}

// ==================== List utility ====================

// List_length returns the length of a list as a Nat
func List_length(l *Object) *Object {
	count := uint64(0)
	for Tag(l) == 1 { // cons
		count++
		l = Proj(l, 1)
	}
	return NatOfUInt64(count)
}
