//go:build !olean
// +build !olean

package runtime

// This file provides stub implementations for Expr/Level/Name functions when building
// without olean support. These are used in external_registry.go but are not
// needed for running compiled Lean code.

func panicExpr(name string) *Object {
	panic("Expr function not available without olean build tag: " + name)
}

// Expr type checking stubs
func Expr_isApp_impl(e *Object) *Object    { return panicExpr("isApp") }
func Expr_isLambda_impl(e *Object) *Object { return panicExpr("isLambda") }
func Expr_isForall_impl(e *Object) *Object { return panicExpr("isForall") }
func Expr_isBVar_impl(e *Object) *Object   { return panicExpr("isBVar") }
func Expr_isConst_impl(e *Object) *Object  { return panicExpr("isConst") }
func Expr_isLet_impl(e *Object) *Object    { return panicExpr("isLet") }
func Expr_isProj_impl(e *Object) *Object   { return panicExpr("isProj") }
func Expr_isSort_impl(e *Object) *Object   { return panicExpr("isSort") }
func Expr_isFVar_impl(e *Object) *Object   { return panicExpr("isFVar") }
func Expr_isMVar_impl(e *Object) *Object   { return panicExpr("isMVar") }
func Expr_isLit_impl(e *Object) *Object    { return panicExpr("isLit") }
func Expr_isMData_impl(e *Object) *Object  { return panicExpr("isMData") }

// Expr accessor stubs
func Expr_appFn_bang_impl(e *Object) *Object             { return panicExpr("appFn!") }
func Expr_appArg_bang_impl(e *Object) *Object            { return panicExpr("appArg!") }
func Expr_bindingDomain_bang_impl(e *Object) *Object     { return panicExpr("bindingDomain!") }
func Expr_bindingBody_bang_impl(e *Object) *Object       { return panicExpr("bindingBody!") }
func Expr_bvarIdx_bang_impl(e *Object) *Object           { return panicExpr("bvarIdx!") }
func Expr_constName_bang_impl(e *Object) *Object         { return panicExpr("constName!") }
func Expr_constLevels_bang_impl(e *Object) *Object       { return panicExpr("constLevels!") }
func Expr_getAppFn_impl(e *Object) *Object               { return panicExpr("getAppFn") }
func Expr_hasLooseBVars_impl(e *Object) *Object          { return panicExpr("hasLooseBVars") }
func Expr_hasFVar_impl(e *Object) *Object                { return panicExpr("hasFVar") }
func Expr_hasMVar_impl(e *Object) *Object                { return panicExpr("hasMVar") }
func Expr_hasExprMVar_impl(e *Object) *Object            { return panicExpr("hasExprMVar") }
func Expr_sortLevel_bang_impl(e *Object) *Object         { return panicExpr("sortLevel!") }
func Expr_fvarId_bang_impl(e *Object) *Object            { return panicExpr("fvarId!") }
func Expr_mvarId_bang_impl(e *Object) *Object            { return panicExpr("mvarId!") }
func Expr_letName_bang_impl(e *Object) *Object           { return panicExpr("letName!") }
func Expr_letType_bang_impl(e *Object) *Object           { return panicExpr("letType!") }
func Expr_letValue_bang_impl(e *Object) *Object          { return panicExpr("letValue!") }
func Expr_letBody_bang_impl(e *Object) *Object           { return panicExpr("letBody!") }
func Expr_projTypeName_bang_impl(e *Object) *Object      { return panicExpr("projTypeName!") }
func Expr_projIdx_bang_impl(e *Object) *Object           { return panicExpr("projIdx!") }
func Expr_projExpr_bang_impl(e *Object) *Object          { return panicExpr("projExpr!") }
func Expr_litValue_bang_impl(e *Object) *Object          { return panicExpr("litValue!") }
func Expr_mdataData_bang_impl(e *Object) *Object         { return panicExpr("mdataData!") }
func Expr_mdataExpr_bang_impl(e *Object) *Object         { return panicExpr("mdataExpr!") }
func Expr_bindingName_bang_impl(e *Object) *Object       { return panicExpr("bindingName!") }
func Expr_bindingInfo_bang_impl(e *Object) *Object       { return panicExpr("bindingInfo!") }
func Expr_getForallBody_impl(e *Object) *Object          { return panicExpr("getForallBody") }
func Expr_getForallBinderName_impl(e *Object) *Object    { return panicExpr("getForallBinderName") }
func Expr_getLambdaBody_impl(e *Object) *Object          { return panicExpr("getLambdaBody") }
func Expr_consumeMData_impl(e *Object) *Object           { return panicExpr("consumeMData") }
func Expr_getAppArgs_impl(e *Object) *Object             { return panicExpr("getAppArgs") }
func Expr_getAppNumArgs_impl(e *Object) *Object          { return panicExpr("getAppNumArgs") }
func Expr_getUsedConstants_prime_impl(e *Object) *Object { return panicExpr("getUsedConstants'") }
func Expr_consumeTypeAnnotations_impl(e *Object) *Object { return panicExpr("consumeTypeAnnotations") }

// Expr 2-arg stubs
func Expr_instantiate1_impl(e, v *Object) *Object    { return panicExpr("instantiate1") }
func Expr_instantiateRev_impl(e, vs *Object) *Object { return panicExpr("instantiateRev") }
func Expr_abstract_impl(e, vs *Object) *Object       { return panicExpr("abstract") }
func Expr_isConstOf_impl(e, n *Object) *Object       { return panicExpr("isConstOf") }
func Expr_eqv_impl(a, b *Object) *Object             { return panicExpr("eqv") }
func Expr_arrow_impl(a, b *Object) *Object           { return panicExpr("arrow") }
func Expr_app_override_impl(a, b *Object) *Object    { return panicExpr("app__override") }
func Expr_const_override_impl(a, b *Object) *Object  { return panicExpr("const__override") }
func Expr_mdata_override_impl(a, b *Object) *Object  { return panicExpr("mdata__override") }

// Expr 3-arg stubs
func Expr_proj_override_impl(a, b, c *Object) *Object { return panicExpr("proj__override") }

// Expr 4-arg stubs
func Expr_instantiateRevRange_impl(e, s, n, vs *Object) *Object {
	return panicExpr("instantiateRevRange")
}
func Expr_lam_override_impl(a, b, c, d *Object) *Object     { return panicExpr("lam__override") }
func Expr_forallE_override_impl(a, b, c, d *Object) *Object { return panicExpr("forallE__override") }

// Expr 5-arg stubs
func Expr_letE_override_impl(a, b, c, d, e *Object) *Object { return panicExpr("letE__override") }

// Expr 0-arg stubs
func Expr_prop_impl() *Object    { return panicExpr("prop") }
func Expr_natZero_impl() *Object { return panicExpr("natZero") }

// Expr 1-arg override stubs
func Expr_bvar_override_impl(a *Object) *Object                 { return panicExpr("bvar__override") }
func Expr_sort_override_impl(a *Object) *Object                 { return panicExpr("sort__override") }
func Expr_fvar_override_impl(a *Object) *Object                 { return panicExpr("fvar__override") }
func Expr_mvar_override_impl(a *Object) *Object                 { return panicExpr("mvar__override") }
func Expr_lit_override_impl(a *Object) *Object                  { return panicExpr("lit__override") }
func Expr_loose_bvar_range_impl(e *Object) *Object              { return panicExpr("loose_bvar_range") }
func Expr_hash_impl(e *Object) *Object                          { return panicExpr("hash") }
func Expr_quickLt_impl(a, b *Object) *Object                    { return panicExpr("quickLt") }
func Expr_beq_impl(a, b *Object) *Object                        { return panicExpr("beq") }
func Expr_dbgToString_impl(e *Object) *Object                   { return panicExpr("dbgToString") }
func Expr_mk_impl(k, h, a1, a2, a3, a4, a5, a6 *Object) *Object { return panicExpr("mk") }

// Level stubs
func Level_isZero_impl(l *Object) *Object           { return panicExpr("Level.isZero") }
func Level_isParam_impl(l *Object) *Object          { return panicExpr("Level.isParam") }
func Level_isSucc_impl(l *Object) *Object           { return panicExpr("Level.isSucc") }
func Level_isMax_impl(l *Object) *Object            { return panicExpr("Level.isMax") }
func Level_isIMax_impl(l *Object) *Object           { return panicExpr("Level.isIMax") }
func Level_isMVar_impl(l *Object) *Object           { return panicExpr("Level.isMVar") }
func Level_zero_impl() *Object                      { return panicExpr("Level.zero") }
func Level_normalize_impl(l *Object) *Object        { return panicExpr("Level.normalize") }
func Level_succ_override_impl(l *Object) *Object    { return panicExpr("Level.succ__override") }
func Level_param_override_impl(n *Object) *Object   { return panicExpr("Level.param__override") }
func Level_beq_impl(a, b *Object) *Object           { return panicExpr("Level.beq") }
func Level_hash_impl(l *Object) *Object             { return panicExpr("Level.hash") }
func Level_instantiate_impl(l, vs *Object) *Object  { return panicExpr("Level.instantiate") }
func Level_mkMax_impl(a, b *Object) *Object         { return panicExpr("Level.mkMax") }
func Level_mkIMax_impl(a, b *Object) *Object        { return panicExpr("Level.mkIMax") }
func Level_mkSucc_impl(l *Object) *Object           { return panicExpr("Level.mkSucc") }
func Level_mkParam_impl(n *Object) *Object          { return panicExpr("Level.mkParam") }
func Level_normLt_impl(a, b *Object) *Object        { return panicExpr("Level.normLt") }
func Level_isEquiv_prime_impl(a, b *Object) *Object { return panicExpr("Level.isEquiv'") }
func Level_geq_prime_impl(a, b *Object) *Object     { return panicExpr("Level.geq'") }
func Level_getUndefParam_impl(a, b *Object) *Object { return panicExpr("Level.getUndefParam") }

// Name stubs
func Name_beq_impl(a, b *Object) *Object              { return panicExpr("Name.beq") }
func Name_hash_override_impl(n *Object) *Object       { return panicExpr("Name.hash__override") }
func Name_isAnonymous_impl(n *Object) *Object         { return panicExpr("Name.isAnonymous") }
func Name_str_override_impl(p, s *Object) *Object     { return panicExpr("Name.str__override") }
func Name_num_override_impl(p, n *Object) *Object     { return panicExpr("Name.num__override") }
func Name_mkStr2_impl(s1, s2 *Object) *Object         { return panicExpr("Name.mkStr2") }
func Name_mkStr3_impl(s1, s2, s3 *Object) *Object     { return panicExpr("Name.mkStr3") }
func Name_mkStr4_impl(s1, s2, s3, s4 *Object) *Object { return panicExpr("Name.mkStr4") }
func Name_cmp_impl(a, b *Object) *Object              { return panicExpr("Name.cmp") }
func Name_replacePrefix_impl(n, p, r *Object) *Object { return panicExpr("Name.replacePrefix") }

// ConstantInfo stubs
func ConstantInfo_type_impl(c *Object) *Object        { return panicExpr("ConstantInfo.type") }
func ConstantInfo_levelParams_impl(c *Object) *Object { return panicExpr("ConstantInfo.levelParams") }
func ConstantInfo_numLevelParams_impl(c *Object) *Object {
	return panicExpr("ConstantInfo.numLevelParams")
}
func ConstantInfo_isUnsafe_impl(c *Object) *Object   { return panicExpr("ConstantInfo.isUnsafe") }
func ConstantInfo_axiomInfo_impl(c *Object) *Object  { return panicExpr("ConstantInfo.axiomInfo") }
func ConstantInfo_defnInfo_impl(c *Object) *Object   { return panicExpr("ConstantInfo.defnInfo") }
func ConstantInfo_thmInfo_impl(c *Object) *Object    { return panicExpr("ConstantInfo.thmInfo") }
func ConstantInfo_opaqueInfo_impl(c *Object) *Object { return panicExpr("ConstantInfo.opaqueInfo") }
func ConstantInfo_instantiateTypeLevelParams_impl(c, ls *Object) *Object {
	return panicExpr("ConstantInfo.instantiateTypeLevelParams")
}
func ConstantInfo_instantiateValueLevelParams_bang_impl(c, ls *Object) *Object {
	return panicExpr("ConstantInfo.instantiateValueLevelParams!")
}

// RecursorVal stubs
func RecursorVal_getFirstIndexIdx_impl(r *Object) *Object {
	return panicExpr("RecursorVal.getFirstIndexIdx")
}
func RecursorVal_getMajorIdx_impl(r *Object) *Object { return panicExpr("RecursorVal.getMajorIdx") }
func RecursorVal_getMajorInduct_impl(r *Object) *Object {
	return panicExpr("RecursorVal.getMajorInduct")
}

// String stubs
func String_toName_impl(s *Object) *Object { return panicExpr("String.toName") }

// NameSet stubs
func NameSet_insert_impl(s, n *Object) *Object { return panicExpr("NameSet.insert") }
func NameSet_ofList_impl(l *Object) *Object    { return panicExpr("NameSet.ofList") }
func Std_DTreeMap_Internal_Impl_leaf_impl() *Object {
	return panicExpr("Std.DTreeMap.Internal.Impl.leaf")
}

// NameEq stub (used in external.go)
// NameEq checks if two names are equal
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
		return GetString(Proj(a, 1)) == GetString(Proj(b, 1))
	case 2: // num
		if !NameEq(Proj(a, 0), Proj(b, 0)) {
			return false
		}
		return Unbox(Proj(a, 1)) == Unbox(Proj(b, 1))
	}
	return false
}

// mixHash combines two hash values using Lean's MurmurHash-style mixing (from runtime/hash.h)
func mixHash(h, k uint64) uint64 {
	m := uint64(0xc6a4a7935bd1e995)
	r := uint64(47)
	k *= m
	k ^= k >> r
	k ^= m
	h ^= k
	h *= m
	return h
}

// Lam0
func Expr_lam0_impl(a, b, c *Object) *Object { return panicExpr("Expr.lam0") }
