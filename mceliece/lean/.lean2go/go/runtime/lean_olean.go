//go:build olean
// +build olean

package runtime

// This file contains functions to convert OleanConstantInfo to kernel format.

// ConvertOleanConstantToKernel converts an OleanConstantInfo to a kernel ConstantInfo Object
func ConvertOleanConstantToKernel(c *OleanConstantInfo) *Object {
	if c == nil {
		return nil
	}

	// Convert common fields
	name := ConvertToKernelName(c.Name)
	levelParams := convertLevelParamsToList(c.LevelParams)
	typ := ConvertToKernelExpr(c.Type)
	constantVal := MkConstantVal(name, levelParams, typ)

	switch c.Kind {
	case ConstAxiomInfo:
		axiomVal := MkAxiomVal(constantVal, c.IsUnsafe)
		return MkConstantInfo(ConstInfoAxiom, axiomVal)

	case ConstDefnInfo:
		value := ConvertToKernelExpr(c.Value)
		hints := MkReducibilityHintsRegular(0) // Default hints
		safety := MkDefinitionSafetySafe()
		if c.IsUnsafe {
			safety = MkDefinitionSafetyUnsafe()
		}
		all := convertNamesToList(c.All)
		defnVal := MkDefinitionVal(constantVal, value, hints, safety, all)
		return MkConstantInfo(ConstInfoDefn, defnVal)

	case ConstThmInfo:
		value := ConvertToKernelExpr(c.Value)
		thmVal := MkTheoremVal(constantVal, value)
		return MkConstantInfo(ConstInfoThm, thmVal)

	case ConstOpaqueInfo:
		value := ConvertToKernelExpr(c.Value)
		all := convertNamesToList(c.All)
		opaqueVal := MkOpaqueVal(constantVal, value, c.IsUnsafe, all)
		return MkConstantInfo(ConstInfoOpaque, opaqueVal)

	case ConstQuotInfo:
		// QuotVal just wraps the ConstantVal
		quotVal := Ctor(0, constantVal)
		return MkConstantInfo(ConstInfoQuot, quotVal)

	case ConstInductInfo:
		all := convertNamesToList(c.All)
		ctors := convertNamesToList(c.CtorNames)
		inductVal := MkInductiveVal(constantVal, c.NumParams, c.NumIndices, all, ctors,
			c.IsRec, c.IsUnsafe, c.IsReflexive, c.IsNested)
		return MkConstantInfo(ConstInfoInduct, inductVal)

	case ConstCtorInfo:
		inductName := ConvertToKernelName(c.InductName)
		ctorVal := MkConstructorVal(constantVal, inductName, c.CtorIdx, c.NumParams, c.NumFields, c.IsUnsafe)
		return MkConstantInfo(ConstInfoCtor, ctorVal)

	case ConstRecInfo:
		all := convertNamesToList(c.All)
		rules := Ctor(0) // Empty rules list for now
		recVal := MkRecursorVal(constantVal, all, c.NumParams, c.NumIndices, c.NumMotives, c.NumMinors,
			rules, c.K, c.IsUnsafe)
		return MkConstantInfo(ConstInfoRec, recVal)

	default:
		return nil
	}
}

func convertLevelParamsToList(params []*OleanName) *Object {
	result := Ctor(0) // nil
	for i := len(params) - 1; i >= 0; i-- {
		name := ConvertToKernelName(params[i])
		result = Ctor(1, name, result) // cons
	}
	return result
}

func convertNamesToList(names []*OleanName) *Object {
	result := Ctor(0) // nil
	for i := len(names) - 1; i >= 0; i-- {
		name := ConvertToKernelName(names[i])
		result = Ctor(1, name, result) // cons
	}
	return result
}
