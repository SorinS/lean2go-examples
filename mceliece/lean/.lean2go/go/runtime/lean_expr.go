//go:build olean
// +build olean

package runtime

// This file contains Expr (expression) operations for the Lean kernel.
// Expr tags: bvar(0), fvar(1), mvar(2), sort(3), const(4), app(5), lam(6), forallE(7), letE(8), lit(9), mdata(10), proj(11)

// ==================== Expr type checking ====================

// Expr_isApp_impl checks if expression is an App
func Expr_isApp_impl(e *Object) *Object {
	if e != nil && Tag(e) == 5 {
		return BoolTrue
	}
	return BoolFalse
}

// Expr_isLambda_impl checks if expression is a Lambda
func Expr_isLambda_impl(e *Object) *Object {
	if e != nil && Tag(e) == 6 {
		return BoolTrue
	}
	return BoolFalse
}

// Expr_isForall_impl checks if expression is a Forall
func Expr_isForall_impl(e *Object) *Object {
	if e != nil && Tag(e) == 7 {
		return BoolTrue
	}
	return BoolFalse
}

// Expr_isBVar_impl checks if expression is a BVar
func Expr_isBVar_impl(e *Object) *Object {
	if e != nil && Tag(e) == 0 {
		return BoolTrue
	}
	return BoolFalse
}

// Expr_isConst_impl checks if expression is a Const
func Expr_isConst_impl(e *Object) *Object {
	if e != nil && Tag(e) == 4 {
		return BoolTrue
	}
	return BoolFalse
}

// Expr_isLet_impl checks if expression is a Let
func Expr_isLet_impl(e *Object) *Object {
	if e != nil && Tag(e) == 8 {
		return BoolTrue
	}
	return BoolFalse
}

// Expr_isProj_impl checks if expression is a Proj
func Expr_isProj_impl(e *Object) *Object {
	if e != nil && Tag(e) == 11 {
		return BoolTrue
	}
	return BoolFalse
}

// Expr_isSort_impl checks if expression is a Sort
func Expr_isSort_impl(e *Object) *Object {
	if e != nil && Tag(e) == 3 {
		return BoolTrue
	}
	return BoolFalse
}

// Expr_isFVar_impl checks if expression is a free variable
func Expr_isFVar_impl(e *Object) *Object {
	if e != nil && Tag(e) == 1 {
		return BoolTrue
	}
	return BoolFalse
}

// Expr_isMVar_impl checks if expression is a meta variable
func Expr_isMVar_impl(e *Object) *Object {
	if e != nil && Tag(e) == 2 {
		return BoolTrue
	}
	return BoolFalse
}

// Expr_isLit_impl checks if expression is a literal
func Expr_isLit_impl(e *Object) *Object {
	if e != nil && Tag(e) == 9 {
		return BoolTrue
	}
	return BoolFalse
}

// Expr_isMData_impl checks if expression is mdata
func Expr_isMData_impl(e *Object) *Object {
	if e != nil && Tag(e) == 10 {
		return BoolTrue
	}
	return BoolFalse
}

// ==================== Expr accessors ====================

// Expr_appFn_bang_impl returns the function of an App (panics if not App)
func Expr_appFn_bang_impl(e *Object) *Object {
	if e == nil || Tag(e) != 5 {
		panic("Expr_appFn!: not an App")
	}
	return Proj(e, 0)
}

// Expr_appArg_bang_impl returns the argument of an App (panics if not App)
func Expr_appArg_bang_impl(e *Object) *Object {
	if e == nil || Tag(e) != 5 {
		panic("Expr_appArg!: not an App")
	}
	return Proj(e, 1)
}

// Expr_bindingDomain_bang_impl returns the domain (type) of a binding (forall/lambda)
func Expr_bindingDomain_bang_impl(e *Object) *Object {
	if e == nil {
		panic("Expr_bindingDomain!: nil")
	}
	tag := Tag(e)
	if tag != 6 && tag != 7 { // lam or forallE
		panic("Expr_bindingDomain!: not a binding")
	}
	return Proj(e, 1) // type is field 1
}

// Expr_bindingBody_bang_impl returns the body of a binding (forall/lambda)
func Expr_bindingBody_bang_impl(e *Object) *Object {
	if e == nil {
		panic("Expr_bindingBody!: nil")
	}
	tag := Tag(e)
	if tag != 6 && tag != 7 { // lam or forallE
		panic("Expr_bindingBody!: not a binding")
	}
	return Proj(e, 2) // body is field 2
}

// Expr_bvarIdx_bang_impl returns the index of a BVar
func Expr_bvarIdx_bang_impl(e *Object) *Object {
	if e == nil || Tag(e) != 0 {
		panic("Expr_bvarIdx!: not a BVar")
	}
	return Proj(e, 0)
}

// Expr_constName_bang_impl returns the name of a Const
func Expr_constName_bang_impl(e *Object) *Object {
	if e == nil || Tag(e) != 4 {
		panic("Expr_constName!: not a Const")
	}
	return Proj(e, 0)
}

// Expr_constLevels_bang_impl returns the levels of a Const
func Expr_constLevels_bang_impl(e *Object) *Object {
	if e == nil || Tag(e) != 4 {
		panic("Expr_constLevels!: not a Const")
	}
	return Proj(e, 1)
}

// Expr_sortLevel_bang_impl extracts the level from a Sort
func Expr_sortLevel_bang_impl(e *Object) *Object {
	if e == nil || Tag(e) != 3 {
		panic("Expr_sortLevel!: not a Sort")
	}
	return Proj(e, 0)
}

// Expr_fvarId_bang_impl extracts the FVarId from an FVar expression
func Expr_fvarId_bang_impl(e *Object) *Object {
	if e == nil || Tag(e) != 1 {
		panic("Expr.fvarId!: not an fvar")
	}
	return Proj(e, 0)
}

// Expr_mvarId_bang_impl extracts the MVarId from an MVar expression
func Expr_mvarId_bang_impl(e *Object) *Object {
	if e == nil || Tag(e) != 2 {
		panic("Expr.mvarId!: not an mvar")
	}
	return Proj(e, 0)
}

// Expr_letType_bang_impl returns the type from a Let
func Expr_letType_bang_impl(e *Object) *Object {
	if e == nil || Tag(e) != 8 {
		panic("Expr_letType!: not a Let")
	}
	return Proj(e, 1)
}

// Expr_letValue_bang_impl returns the value from a Let
func Expr_letValue_bang_impl(e *Object) *Object {
	if e == nil || Tag(e) != 8 {
		panic("Expr_letValue!: not a Let")
	}
	return Proj(e, 2)
}

// Expr_letBody_bang_impl returns the body from a Let
func Expr_letBody_bang_impl(e *Object) *Object {
	if e == nil || Tag(e) != 8 {
		panic("Expr_letBody!: not a Let")
	}
	return Proj(e, 3)
}

// ==================== Expr traversal ====================

// Expr_getAppFn_impl gets the function at the head of an application chain
func Expr_getAppFn_impl(e *Object) *Object {
	for e != nil && Tag(e) == 5 { // App
		e = Proj(e, 0) // fn
	}
	return e
}

// Expr_getAppArgs_impl gets the arguments of an application expression
func Expr_getAppArgs_impl(e *Object) *Object {
	var args []*Object
	for e != nil && Tag(e) == 5 { // app
		args = append(args, Proj(e, 1)) // collect arg
		e = Proj(e, 0)                  // continue to fn
	}
	// Reverse the arguments
	for i, j := 0, len(args)-1; i < j; i, j = i+1, j-1 {
		args[i], args[j] = args[j], args[i]
	}
	return MkArray(args)
}

// Expr_getAppNumArgs_impl counts the number of arguments in an application
func Expr_getAppNumArgs_impl(e *Object) *Object {
	var count uint64
	for e != nil && Tag(e) == 5 { // app
		count++
		e = Proj(e, 0)
	}
	return BoxUInt64(count)
}

// Expr_getForallBody_impl gets the body of a forall expression if no free vars
func Expr_getForallBody_impl(e *Object) *Object {
	if e == nil || Tag(e) != 7 {
		return Ctor(0) // none
	}
	body := Proj(e, 2)
	return Ctor(1, body) // some body
}

// Expr_consumeTypeAnnotations_impl removes metadata from an expression
func Expr_consumeTypeAnnotations_impl(e *Object) *Object {
	// Strip mdata nodes
	for e != nil && Tag(e) == 10 { // mdata
		e = Proj(e, 0)
	}
	return e
}

// ==================== Expr predicates ====================

// Expr_hasLooseBVars_impl checks if expression has unbound variables
func Expr_hasLooseBVars_impl(e *Object) *Object {
	if hasLooseBVarsAux(e, 0) {
		return BoolTrue
	}
	return BoolFalse
}

func hasLooseBVarsAux(e *Object, depth uint64) bool {
	if e == nil {
		return false
	}
	switch Tag(e) {
	case 0: // bvar
		idx := Unbox(Proj(e, 0))
		return idx >= depth
	case 1, 2: // fvar, mvar
		return false
	case 3: // sort
		return false
	case 4: // const
		return false
	case 5: // app
		return hasLooseBVarsAux(Proj(e, 0), depth) || hasLooseBVarsAux(Proj(e, 1), depth)
	case 6, 7: // lam, forallE
		return hasLooseBVarsAux(Proj(e, 1), depth) || hasLooseBVarsAux(Proj(e, 2), depth+1)
	case 8: // letE
		return hasLooseBVarsAux(Proj(e, 1), depth) ||
			hasLooseBVarsAux(Proj(e, 2), depth) ||
			hasLooseBVarsAux(Proj(e, 3), depth+1)
	case 9: // lit
		return false
	case 10: // mdata
		return hasLooseBVarsAux(Proj(e, 0), depth)
	case 11: // proj
		return hasLooseBVarsAux(Proj(e, 2), depth)
	}
	return false
}

// Expr_hasFVar_impl checks if the expression contains free variables
func Expr_hasFVar_impl(e *Object) *Object {
	return hasFVar(e)
}

func hasFVar(e *Object) *Object {
	if e == nil {
		return BoolFalse
	}
	tag := Tag(e)
	switch tag {
	case 0: // bvar
		return BoolFalse
	case 1: // fvar
		return BoolTrue
	case 2: // mvar
		return BoolFalse
	case 3: // sort
		return BoolFalse
	case 4: // const
		return BoolFalse
	case 5: // app
		if Tag(hasFVar(Proj(e, 0))) == 1 {
			return BoolTrue
		}
		return hasFVar(Proj(e, 1))
	case 6: // lam
		if Tag(hasFVar(Proj(e, 1))) == 1 {
			return BoolTrue
		}
		return hasFVar(Proj(e, 2))
	case 7: // forallE
		if Tag(hasFVar(Proj(e, 1))) == 1 {
			return BoolTrue
		}
		return hasFVar(Proj(e, 2))
	case 8: // letE
		if Tag(hasFVar(Proj(e, 1))) == 1 {
			return BoolTrue
		}
		if Tag(hasFVar(Proj(e, 2))) == 1 {
			return BoolTrue
		}
		return hasFVar(Proj(e, 3))
	case 9: // lit
		return BoolFalse
	case 10: // mdata
		return hasFVar(Proj(e, 0))
	case 11: // proj
		return hasFVar(Proj(e, 2))
	}
	return BoolFalse
}

// Expr_hasMVar_impl checks if the expression contains meta variables
func Expr_hasMVar_impl(e *Object) *Object {
	return hasMVar(e)
}

func hasMVar(e *Object) *Object {
	if e == nil {
		return BoolFalse
	}
	tag := Tag(e)
	switch tag {
	case 0: // bvar
		return BoolFalse
	case 1: // fvar
		return BoolFalse
	case 2: // mvar
		return BoolTrue
	case 3: // sort - may contain level mvars
		return hasLevelMVar(Proj(e, 0))
	case 4: // const - may contain level mvars
		levels := Proj(e, 1)
		return hasLevelMVarList(levels)
	case 5: // app
		if Tag(hasMVar(Proj(e, 0))) == 1 {
			return BoolTrue
		}
		return hasMVar(Proj(e, 1))
	case 6: // lam
		if Tag(hasMVar(Proj(e, 1))) == 1 {
			return BoolTrue
		}
		return hasMVar(Proj(e, 2))
	case 7: // forallE
		if Tag(hasMVar(Proj(e, 1))) == 1 {
			return BoolTrue
		}
		return hasMVar(Proj(e, 2))
	case 8: // letE
		if Tag(hasMVar(Proj(e, 1))) == 1 {
			return BoolTrue
		}
		if Tag(hasMVar(Proj(e, 2))) == 1 {
			return BoolTrue
		}
		return hasMVar(Proj(e, 3))
	case 9: // lit
		return BoolFalse
	case 10: // mdata
		return hasMVar(Proj(e, 0))
	case 11: // proj
		return hasMVar(Proj(e, 2))
	}
	return BoolFalse
}

func hasLevelMVar(l *Object) *Object {
	if l == nil {
		return BoolFalse
	}
	tag := Tag(l)
	switch tag {
	case 0: // zero
		return BoolFalse
	case 1: // succ
		return hasLevelMVar(Proj(l, 0))
	case 2: // max
		if Tag(hasLevelMVar(Proj(l, 0))) == 1 {
			return BoolTrue
		}
		return hasLevelMVar(Proj(l, 1))
	case 3: // imax
		if Tag(hasLevelMVar(Proj(l, 0))) == 1 {
			return BoolTrue
		}
		return hasLevelMVar(Proj(l, 1))
	case 4: // param
		return BoolFalse
	case 5: // mvar
		return BoolTrue
	}
	return BoolFalse
}

func hasLevelMVarList(list *Object) *Object {
	for list != nil && Tag(list) == 1 {
		l := Proj(list, 0)
		if Tag(hasLevelMVar(l)) == 1 {
			return BoolTrue
		}
		list = Proj(list, 1)
	}
	return BoolFalse
}

// Expr_hasExprMVar_impl checks if expression contains expression-level meta variables
func Expr_hasExprMVar_impl(e *Object) *Object {
	return hasExprMVar(e)
}

func hasExprMVar(e *Object) *Object {
	if e == nil {
		return BoolFalse
	}
	tag := Tag(e)
	switch tag {
	case 0: // bvar
		return BoolFalse
	case 1: // fvar
		return BoolFalse
	case 2: // mvar
		return BoolTrue
	case 3: // sort
		return BoolFalse
	case 4: // const
		return BoolFalse
	case 5: // app
		if Tag(hasExprMVar(Proj(e, 0))) == 1 {
			return BoolTrue
		}
		return hasExprMVar(Proj(e, 1))
	case 6: // lam
		if Tag(hasExprMVar(Proj(e, 1))) == 1 {
			return BoolTrue
		}
		return hasExprMVar(Proj(e, 2))
	case 7: // forallE
		if Tag(hasExprMVar(Proj(e, 1))) == 1 {
			return BoolTrue
		}
		return hasExprMVar(Proj(e, 2))
	case 8: // letE
		if Tag(hasExprMVar(Proj(e, 1))) == 1 {
			return BoolTrue
		}
		if Tag(hasExprMVar(Proj(e, 2))) == 1 {
			return BoolTrue
		}
		return hasExprMVar(Proj(e, 3))
	case 9: // lit
		return BoolFalse
	case 10: // mdata
		return hasExprMVar(Proj(e, 0))
	case 11: // proj
		return hasExprMVar(Proj(e, 2))
	}
	return BoolFalse
}

// Expr_isConstOf_impl checks if expression is a Const with the given name
func Expr_isConstOf_impl(e, name *Object) *Object {
	if e == nil || Tag(e) != 4 {
		return BoolFalse
	}
	constName := Proj(e, 0)
	if NameEq(constName, name) {
		return BoolTrue
	}
	return BoolFalse
}

// Expr_eqv_impl checks expression structural equality
func Expr_eqv_impl(a, b *Object) *Object {
	if exprEq(a, b) {
		return BoolTrue
	}
	return BoolFalse
}

func exprEq(a, b *Object) bool {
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
	case 0: // bvar
		return Unbox(Proj(a, 0)) == Unbox(Proj(b, 0))
	case 1: // fvar
		return NameEq(Proj(a, 0), Proj(b, 0))
	case 2: // mvar
		return NameEq(Proj(a, 0), Proj(b, 0))
	case 3: // sort
		return levelsEqual(Proj(a, 0), Proj(b, 0))
	case 4: // const
		if !NameEq(Proj(a, 0), Proj(b, 0)) {
			return false
		}
		return levelListsEqual(Proj(a, 1), Proj(b, 1))
	case 5: // app
		return exprEq(Proj(a, 0), Proj(b, 0)) && exprEq(Proj(a, 1), Proj(b, 1))
	case 6, 7: // lam, forallE
		return NameEq(Proj(a, 0), Proj(b, 0)) &&
			exprEq(Proj(a, 1), Proj(b, 1)) &&
			exprEq(Proj(a, 2), Proj(b, 2))
	case 8: // letE
		return NameEq(Proj(a, 0), Proj(b, 0)) &&
			exprEq(Proj(a, 1), Proj(b, 1)) &&
			exprEq(Proj(a, 2), Proj(b, 2)) &&
			exprEq(Proj(a, 3), Proj(b, 3))
	case 9: // lit
		return literalsEqual(Proj(a, 0), Proj(b, 0))
	case 10: // mdata
		return exprEq(Proj(a, 0), Proj(b, 0))
	case 11: // proj
		return NameEq(Proj(a, 0), Proj(b, 0)) &&
			Unbox(Proj(a, 1)) == Unbox(Proj(b, 1)) &&
			exprEq(Proj(a, 2), Proj(b, 2))
	}
	return false
}

func levelListsEqual(a, b *Object) bool {
	for Tag(a) == 1 && Tag(b) == 1 {
		if !levelsEqual(Proj(a, 0), Proj(b, 0)) {
			return false
		}
		a = Proj(a, 1)
		b = Proj(b, 1)
	}
	return Tag(a) == Tag(b) // both should be nil
}

func literalsEqual(a, b *Object) bool {
	if a == nil || b == nil {
		return a == b
	}
	if Tag(a) != Tag(b) {
		return false
	}
	switch Tag(a) {
	case 0: // nat
		return Unbox(Proj(a, 0)) == Unbox(Proj(b, 0))
	case 1: // string
		return GetString(Proj(a, 0)) == GetString(Proj(b, 0))
	}
	return false
}

// ==================== Expr constructors ====================

// Expr_bvar_override_impl creates a BVar
func Expr_bvar_override_impl(idx *Object) *Object {
	return OleanMkBVar(Unbox(idx))
}

// Expr_app_override_impl creates an App
func Expr_app_override_impl(fn, arg *Object) *Object {
	return OleanMkApp(fn, arg)
}

// Expr_lam_override_impl creates a Lambda
func Expr_lam_override_impl(name, typ, body *Object, binderInfo *Object) *Object {
	bi := uint8(0)
	if binderInfo != nil {
		bi = uint8(Tag(binderInfo))
	}
	return OleanMkLambda(name, typ, body, bi)
}

// Expr_lam0_impl creates a Lambda with default binder info
func Expr_lam0_impl(name, typ, body *Object) *Object {
	return OleanMkLambda(name, typ, body, 0)
}

// Expr_forallE_override_impl creates a ForallE
func Expr_forallE_override_impl(name, typ, body *Object, binderInfo *Object) *Object {
	bi := uint8(0)
	if binderInfo != nil {
		bi = uint8(Tag(binderInfo))
	}
	return OleanMkForall(name, typ, body, bi)
}

// Expr_sort_override_impl creates a Sort
func Expr_sort_override_impl(level *Object) *Object {
	return OleanMkSort(level)
}

// Expr_const_override_impl creates a Const
func Expr_const_override_impl(name, levels *Object) *Object {
	// Convert list to array
	var levelArr []*Object
	l := levels
	for Tag(l) == 1 {
		levelArr = append(levelArr, Proj(l, 0))
		l = Proj(l, 1)
	}
	return OleanMkConst(name, levelArr)
}

// Expr_letE_override_impl creates a Let
func Expr_letE_override_impl(name, typ, val, body *Object, nonDep *Object) *Object {
	return OleanMkLet(name, typ, val, body)
}

// Expr_fvar_override_impl creates an FVar
func Expr_fvar_override_impl(name *Object) *Object {
	return Ctor(1, name) // FVar tag = 1
}

// Expr_mvar_override_impl creates an MVar
func Expr_mvar_override_impl(name *Object) *Object {
	return Ctor(2, name) // MVar tag = 2
}

// Expr_lit_override_impl creates a literal expression
func Expr_lit_override_impl(lit *Object) *Object {
	return &Object{tag: 9, fields: []*Object{lit}}
}

// Expr_mdata_override_impl creates an mdata expression
func Expr_mdata_override_impl(data, expr *Object) *Object {
	return &Object{tag: 10, fields: []*Object{data, expr}}
}

// Expr_proj_override_impl creates a projection expression
func Expr_proj_override_impl(typeName *Object, idx *Object, struct_ *Object) *Object {
	return &Object{tag: 11, fields: []*Object{typeName, idx, struct_}}
}

// Expr_arrow_impl creates a non-dependent function type
func Expr_arrow_impl(dom, cod *Object) *Object {
	// arrow a b = forall (_: a), b where b doesn't reference the bound variable
	anonName := OleanMkNameAnonymous()
	return OleanMkForall(anonName, dom, cod, 0)
}

// Expr_prop_impl creates Prop (Sort 0)
func Expr_prop_impl() *Object {
	return OleanMkSort(OleanMkLevelZero())
}

// Expr_natZero_impl creates Nat.zero as a literal
func Expr_natZero_impl() *Object {
	return OleanMkNatLit(0)
}

// ==================== Expr instantiation ====================

// Expr_instantiate1_impl substitutes a single bound variable
func Expr_instantiate1_impl(e, subst *Object) *Object {
	return instantiate1Aux(e, subst, 0)
}

func instantiate1Aux(e, subst *Object, offset uint64) *Object {
	if e == nil {
		return nil
	}
	switch Tag(e) {
	case 0: // bvar
		idx := Unbox(Proj(e, 0))
		if idx == offset {
			return subst
		} else if idx > offset {
			// Adjust index
			return OleanMkBVar(idx - 1)
		}
		return e
	case 1, 2: // fvar, mvar
		return e
	case 3: // sort
		return e
	case 4: // const
		return e
	case 5: // app
		fn := Proj(e, 0)
		arg := Proj(e, 1)
		newFn := instantiate1Aux(fn, subst, offset)
		newArg := instantiate1Aux(arg, subst, offset)
		if newFn == fn && newArg == arg {
			return e
		}
		return OleanMkApp(newFn, newArg)
	case 6: // lam
		name := Proj(e, 0)
		typ := Proj(e, 1)
		body := Proj(e, 2)
		binderInfo := uint8(0)
		if len(e.scalars) > 0 {
			binderInfo = e.scalars[0]
		}
		newTyp := instantiate1Aux(typ, subst, offset)
		newBody := instantiate1Aux(body, subst, offset+1)
		if newTyp == typ && newBody == body {
			return e
		}
		return OleanMkLambda(name, newTyp, newBody, binderInfo)
	case 7: // forallE
		name := Proj(e, 0)
		typ := Proj(e, 1)
		body := Proj(e, 2)
		binderInfo := uint8(0)
		if len(e.scalars) > 0 {
			binderInfo = e.scalars[0]
		}
		newTyp := instantiate1Aux(typ, subst, offset)
		newBody := instantiate1Aux(body, subst, offset+1)
		if newTyp == typ && newBody == body {
			return e
		}
		return OleanMkForall(name, newTyp, newBody, binderInfo)
	case 8: // letE
		name := Proj(e, 0)
		typ := Proj(e, 1)
		val := Proj(e, 2)
		body := Proj(e, 3)
		newTyp := instantiate1Aux(typ, subst, offset)
		newVal := instantiate1Aux(val, subst, offset)
		newBody := instantiate1Aux(body, subst, offset+1)
		if newTyp == typ && newVal == val && newBody == body {
			return e
		}
		return OleanMkLet(name, newTyp, newVal, newBody)
	case 9: // lit
		return e
	case 10: // mdata
		inner := Proj(e, 0)
		newInner := instantiate1Aux(inner, subst, offset)
		if newInner == inner {
			return e
		}
		return Ctor(10, newInner)
	case 11: // proj
		typeName := Proj(e, 0)
		idx := Proj(e, 1)
		structExpr := Proj(e, 2)
		newStruct := instantiate1Aux(structExpr, subst, offset)
		if newStruct == structExpr {
			return e
		}
		return Ctor(11, typeName, idx, newStruct)
	}
	return e
}

// Expr_instantiateRev_impl substitutes multiple bound variables (in reverse order)
func Expr_instantiateRev_impl(e, substs *Object) *Object {
	// substs is an Array of expressions
	// BVar 0 gets substs[n-1], BVar 1 gets substs[n-2], etc.
	size := uint64(ArraySize(substs))
	if size == 0 {
		return e
	}
	return instantiateRevAux(e, substs, 0, size)
}

func instantiateRevAux(e, substs *Object, offset, size uint64) *Object {
	if e == nil {
		return nil
	}
	switch Tag(e) {
	case 0: // bvar
		idx := Unbox(Proj(e, 0))
		if idx >= offset && idx < offset+size {
			// Replace with substs[size - 1 - (idx - offset)]
			substIdx := int(size - 1 - (idx - offset))
			return ArrayGet(substs, substIdx)
		} else if idx >= offset+size {
			// Adjust index
			return OleanMkBVar(idx - size)
		}
		return e
	case 1, 2: // fvar, mvar
		return e
	case 3: // sort
		return e
	case 4: // const
		return e
	case 5: // app
		fn := Proj(e, 0)
		arg := Proj(e, 1)
		newFn := instantiateRevAux(fn, substs, offset, size)
		newArg := instantiateRevAux(arg, substs, offset, size)
		if newFn == fn && newArg == arg {
			return e
		}
		return OleanMkApp(newFn, newArg)
	case 6: // lam
		name := Proj(e, 0)
		typ := Proj(e, 1)
		body := Proj(e, 2)
		binderInfo := uint8(0)
		if len(e.scalars) > 0 {
			binderInfo = e.scalars[0]
		}
		newTyp := instantiateRevAux(typ, substs, offset, size)
		newBody := instantiateRevAux(body, substs, offset+1, size)
		if newTyp == typ && newBody == body {
			return e
		}
		return OleanMkLambda(name, newTyp, newBody, binderInfo)
	case 7: // forallE
		name := Proj(e, 0)
		typ := Proj(e, 1)
		body := Proj(e, 2)
		binderInfo := uint8(0)
		if len(e.scalars) > 0 {
			binderInfo = e.scalars[0]
		}
		newTyp := instantiateRevAux(typ, substs, offset, size)
		newBody := instantiateRevAux(body, substs, offset+1, size)
		if newTyp == typ && newBody == body {
			return e
		}
		return OleanMkForall(name, newTyp, newBody, binderInfo)
	case 8: // letE
		name := Proj(e, 0)
		typ := Proj(e, 1)
		val := Proj(e, 2)
		body := Proj(e, 3)
		newTyp := instantiateRevAux(typ, substs, offset, size)
		newVal := instantiateRevAux(val, substs, offset, size)
		newBody := instantiateRevAux(body, substs, offset+1, size)
		if newTyp == typ && newVal == val && newBody == body {
			return e
		}
		return OleanMkLet(name, newTyp, newVal, newBody)
	case 9: // lit
		return e
	case 10: // mdata
		inner := Proj(e, 0)
		newInner := instantiateRevAux(inner, substs, offset, size)
		if newInner == inner {
			return e
		}
		return Ctor(10, newInner)
	case 11: // proj
		typeName := Proj(e, 0)
		idx := Proj(e, 1)
		structExpr := Proj(e, 2)
		newStruct := instantiateRevAux(structExpr, substs, offset, size)
		if newStruct == structExpr {
			return e
		}
		return Ctor(11, typeName, idx, newStruct)
	}
	return e
}

// Expr_instantiateRevRange_impl substitutes a range of bound variables
func Expr_instantiateRevRange_impl(e, start, stop, substs *Object) *Object {
	startIdx := Unbox(start)
	stopIdx := Unbox(stop)
	if startIdx >= stopIdx {
		return e
	}
	size := stopIdx - startIdx
	return instantiateRevRangeAux(e, substs, 0, startIdx, size)
}

func instantiateRevRangeAux(e, substs *Object, offset, start, size uint64) *Object {
	if e == nil {
		return nil
	}
	switch Tag(e) {
	case 0: // bvar
		idx := Unbox(Proj(e, 0))
		adjustedIdx := idx
		if idx >= offset {
			adjustedIdx = idx - offset
		}
		if adjustedIdx >= start && adjustedIdx < start+size {
			substIdx := int(size - 1 - (adjustedIdx - start))
			return ArrayGet(substs, substIdx)
		}
		return e
	case 1, 2: // fvar, mvar
		return e
	case 3: // sort
		return e
	case 4: // const
		return e
	case 5: // app
		fn := Proj(e, 0)
		arg := Proj(e, 1)
		newFn := instantiateRevRangeAux(fn, substs, offset, start, size)
		newArg := instantiateRevRangeAux(arg, substs, offset, start, size)
		if newFn == fn && newArg == arg {
			return e
		}
		return OleanMkApp(newFn, newArg)
	case 6: // lam
		name := Proj(e, 0)
		typ := Proj(e, 1)
		body := Proj(e, 2)
		binderInfo := uint8(0)
		if len(e.scalars) > 0 {
			binderInfo = e.scalars[0]
		}
		newTyp := instantiateRevRangeAux(typ, substs, offset, start, size)
		newBody := instantiateRevRangeAux(body, substs, offset+1, start, size)
		if newTyp == typ && newBody == body {
			return e
		}
		return OleanMkLambda(name, newTyp, newBody, binderInfo)
	case 7: // forallE
		name := Proj(e, 0)
		typ := Proj(e, 1)
		body := Proj(e, 2)
		binderInfo := uint8(0)
		if len(e.scalars) > 0 {
			binderInfo = e.scalars[0]
		}
		newTyp := instantiateRevRangeAux(typ, substs, offset, start, size)
		newBody := instantiateRevRangeAux(body, substs, offset+1, start, size)
		if newTyp == typ && newBody == body {
			return e
		}
		return OleanMkForall(name, newTyp, newBody, binderInfo)
	case 8: // letE
		name := Proj(e, 0)
		typ := Proj(e, 1)
		val := Proj(e, 2)
		body := Proj(e, 3)
		newTyp := instantiateRevRangeAux(typ, substs, offset, start, size)
		newVal := instantiateRevRangeAux(val, substs, offset, start, size)
		newBody := instantiateRevRangeAux(body, substs, offset+1, start, size)
		if newTyp == typ && newVal == val && newBody == body {
			return e
		}
		return OleanMkLet(name, newTyp, newVal, newBody)
	case 9: // lit
		return e
	case 10: // mdata
		inner := Proj(e, 0)
		newInner := instantiateRevRangeAux(inner, substs, offset, start, size)
		if newInner == inner {
			return e
		}
		return Ctor(10, newInner)
	case 11: // proj
		typeName := Proj(e, 0)
		idx := Proj(e, 1)
		structExpr := Proj(e, 2)
		newStruct := instantiateRevRangeAux(structExpr, substs, offset, start, size)
		if newStruct == structExpr {
			return e
		}
		return Ctor(11, typeName, idx, newStruct)
	}
	return e
}

// ==================== Expr abstraction ====================

// Expr_abstract_impl abstracts over free variables, converting them to bound variables
func Expr_abstract_impl(e, fvars *Object) *Object {
	size := uint64(ArraySize(fvars))
	if size == 0 {
		return e
	}
	return abstractAux(e, fvars, size, 0)
}

func abstractAux(e, fvars *Object, size, offset uint64) *Object {
	if e == nil {
		return nil
	}
	switch Tag(e) {
	case 0: // bvar
		return e
	case 1: // fvar
		// Check if this fvar is in the array
		fvarId := Proj(e, 0)
		for i := uint64(0); i < size; i++ {
			fvar := ArrayGet(fvars, int(i))
			if fvar != nil && Tag(fvar) == 1 {
				if NameEq(Proj(fvar, 0), fvarId) {
					// Replace with BVar
					return OleanMkBVar(offset + size - 1 - i)
				}
			}
		}
		return e
	case 2: // mvar
		return e
	case 3: // sort
		return e
	case 4: // const
		return e
	case 5: // app
		fn := Proj(e, 0)
		arg := Proj(e, 1)
		newFn := abstractAux(fn, fvars, size, offset)
		newArg := abstractAux(arg, fvars, size, offset)
		if newFn == fn && newArg == arg {
			return e
		}
		return OleanMkApp(newFn, newArg)
	case 6: // lam
		name := Proj(e, 0)
		typ := Proj(e, 1)
		body := Proj(e, 2)
		binderInfo := uint8(0)
		if len(e.scalars) > 0 {
			binderInfo = e.scalars[0]
		}
		newTyp := abstractAux(typ, fvars, size, offset)
		newBody := abstractAux(body, fvars, size, offset+1)
		if newTyp == typ && newBody == body {
			return e
		}
		return OleanMkLambda(name, newTyp, newBody, binderInfo)
	case 7: // forallE
		name := Proj(e, 0)
		typ := Proj(e, 1)
		body := Proj(e, 2)
		binderInfo := uint8(0)
		if len(e.scalars) > 0 {
			binderInfo = e.scalars[0]
		}
		newTyp := abstractAux(typ, fvars, size, offset)
		newBody := abstractAux(body, fvars, size, offset+1)
		if newTyp == typ && newBody == body {
			return e
		}
		return OleanMkForall(name, newTyp, newBody, binderInfo)
	case 8: // letE
		name := Proj(e, 0)
		typ := Proj(e, 1)
		val := Proj(e, 2)
		body := Proj(e, 3)
		newTyp := abstractAux(typ, fvars, size, offset)
		newVal := abstractAux(val, fvars, size, offset)
		newBody := abstractAux(body, fvars, size, offset+1)
		if newTyp == typ && newVal == val && newBody == body {
			return e
		}
		return OleanMkLet(name, newTyp, newVal, newBody)
	case 9: // lit
		return e
	case 10: // mdata
		inner := Proj(e, 0)
		newInner := abstractAux(inner, fvars, size, offset)
		if newInner == inner {
			return e
		}
		return Ctor(10, newInner)
	case 11: // proj
		typeName := Proj(e, 0)
		idx := Proj(e, 1)
		structExpr := Proj(e, 2)
		newStruct := abstractAux(structExpr, fvars, size, offset)
		if newStruct == structExpr {
			return e
		}
		return Ctor(11, typeName, idx, newStruct)
	}
	return e
}

// ==================== Expr_getUsedConstants ====================

// Expr_getUsedConstants_prime_impl collects all constant names from an expression
func Expr_getUsedConstants_prime_impl(expr *Object) *Object {
	result := NameSet_empty()
	return collectConstants(expr, result)
}

// collectConstants recursively collects constant names from an expression
func collectConstants(expr *Object, set *Object) *Object {
	if expr == nil {
		return set
	}

	tag := Tag(expr)
	switch tag {
	case 0: // bvar
		return set
	case 1: // fvar
		return set
	case 2: // mvar
		return set
	case 3: // sort
		return set
	case 4: // const
		name := Proj(expr, 0)
		return NameSet_insert_impl(set, name)
	case 5: // app
		fn := Proj(expr, 0)
		arg := Proj(expr, 1)
		set = collectConstants(fn, set)
		return collectConstants(arg, set)
	case 6: // lam
		typ := Proj(expr, 1)
		body := Proj(expr, 2)
		set = collectConstants(typ, set)
		return collectConstants(body, set)
	case 7: // forallE
		typ := Proj(expr, 1)
		body := Proj(expr, 2)
		set = collectConstants(typ, set)
		return collectConstants(body, set)
	case 8: // letE
		typ := Proj(expr, 1)
		val := Proj(expr, 2)
		body := Proj(expr, 3)
		set = collectConstants(typ, set)
		set = collectConstants(val, set)
		return collectConstants(body, set)
	case 9: // lit
		return set
	case 10: // mdata
		inner := Proj(expr, 0)
		return collectConstants(inner, set)
	case 11: // proj
		structExpr := Proj(expr, 2)
		return collectConstants(structExpr, set)
	}
	return set
}
