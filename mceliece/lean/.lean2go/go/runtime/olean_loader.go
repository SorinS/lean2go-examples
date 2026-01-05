//go:build olean
// +build olean

package runtime

import (
	"fmt"
	"os"
	"path/filepath"
)

// LoadOleanModule loads a .olean file and returns the parsed ModuleData
func LoadOleanModule(path string) (*OleanModuleData, error) {
	file, err := ReadOleanFile(path)
	if err != nil {
		return nil, fmt.Errorf("failed to read olean file: %w", err)
	}

	reader := NewOleanCompactReader(file.RawData, file.Header.BaseAddr)
	root, err := reader.ReadRoot()
	if err != nil {
		return nil, fmt.Errorf("failed to read root object: %w", err)
	}

	moduleData, err := ParseOleanModuleData(root)
	if err != nil {
		return nil, fmt.Errorf("failed to parse module data: %w", err)
	}

	return moduleData, nil
}

// OleanEnvironment represents a loaded Lean environment from .olean files
type OleanEnvironment struct {
	Modules   map[string]*OleanModuleData
	Constants map[string]*OleanConstantInfo
}

// NewOleanEnvironment creates a new empty environment
func NewOleanEnvironment() *OleanEnvironment {
	return &OleanEnvironment{
		Modules:   make(map[string]*OleanModuleData),
		Constants: make(map[string]*OleanConstantInfo),
	}
}

// LoadModule loads a module and its dependencies
func (env *OleanEnvironment) LoadModule(path string) error {
	absPath, err := filepath.Abs(path)
	if err != nil {
		return err
	}

	if _, ok := env.Modules[absPath]; ok {
		return nil // Already loaded
	}

	module, err := LoadOleanModule(absPath)
	if err != nil {
		return err
	}

	env.Modules[absPath] = module

	// Add constants to environment
	for _, c := range module.Constants {
		if c.Name != nil {
			name := OleanNameString(c.Name)
			env.Constants[name] = c
		}
	}

	return nil
}

// LoadModulesFromDir loads all .olean files from a directory
func (env *OleanEnvironment) LoadModulesFromDir(dir string) error {
	return filepath.Walk(dir, func(path string, info os.FileInfo, err error) error {
		if err != nil {
			return err
		}
		if !info.IsDir() && filepath.Ext(path) == ".olean" {
			if loadErr := env.LoadModule(path); loadErr != nil {
				// Log but continue
				fmt.Fprintf(os.Stderr, "Warning: failed to load %s: %v\n", path, loadErr)
			}
		}
		return nil
	})
}

// GetConstant looks up a constant by name
func (env *OleanEnvironment) GetConstant(name string) *OleanConstantInfo {
	return env.Constants[name]
}

// ConvertToKernelExpr converts an OleanExpr to a kernel Expr (Object)
// This bridges the olean parser to the runtime kernel types
func ConvertToKernelExpr(e *OleanExpr) *Object {
	if e == nil {
		return nil
	}

	switch e.Kind {
	case ExprBVar:
		return OleanMkBVar(e.BVarIdx)
	case ExprSort:
		level := ConvertToKernelLevel(e.SortLevel)
		return OleanMkSort(level)
	case ExprConst:
		name := ConvertToKernelName(e.ConstName)
		levels := make([]*Object, len(e.ConstLevels))
		for i, l := range e.ConstLevels {
			levels[i] = ConvertToKernelLevel(l)
		}
		return OleanMkConst(name, levels)
	case ExprApp:
		fn := ConvertToKernelExpr(e.AppFn)
		arg := ConvertToKernelExpr(e.AppArg)
		return OleanMkApp(fn, arg)
	case ExprLam:
		name := ConvertToKernelName(e.BinderName)
		typ := ConvertToKernelExpr(e.BinderType)
		body := ConvertToKernelExpr(e.Body)
		return OleanMkLambda(name, typ, body, e.BinderInfo)
	case ExprForallE:
		name := ConvertToKernelName(e.BinderName)
		typ := ConvertToKernelExpr(e.BinderType)
		body := ConvertToKernelExpr(e.Body)
		return OleanMkForall(name, typ, body, e.BinderInfo)
	case ExprLetE:
		name := ConvertToKernelName(e.BinderName)
		typ := ConvertToKernelExpr(e.BinderType)
		val := ConvertToKernelExpr(e.LetValue)
		body := ConvertToKernelExpr(e.Body)
		return OleanMkLet(name, typ, val, body)
	case ExprLit:
		if e.LitKind == 0 {
			return OleanMkNatLit(e.LitNat)
		}
		return OleanMkStringLit(e.LitStr)
	case ExprMData:
		return ConvertToKernelExpr(e.MDataExpr)
	case ExprProj:
		typeName := ConvertToKernelName(e.ProjType)
		structExpr := ConvertToKernelExpr(e.ProjStruct)
		return OleanMkProj(typeName, e.ProjIdx, structExpr)
	default:
		return nil
	}
}

// ConvertToKernelLevel converts an OleanLevel to a kernel Level
func ConvertToKernelLevel(l *OleanLevel) *Object {
	if l == nil {
		return OleanMkLevelZero()
	}

	switch l.Kind {
	case LevelZero:
		return OleanMkLevelZero()
	case LevelSucc:
		return OleanMkLevelSucc(ConvertToKernelLevel(l.Succ))
	case LevelMax:
		return OleanMkLevelMax(ConvertToKernelLevel(l.Left), ConvertToKernelLevel(l.Right))
	case LevelIMax:
		return OleanMkLevelIMax(ConvertToKernelLevel(l.Left), ConvertToKernelLevel(l.Right))
	case LevelParam:
		return OleanMkLevelParam(ConvertToKernelName(l.Name))
	case LevelMVar:
		return OleanMkLevelMVar(ConvertToKernelName(l.Name))
	default:
		return OleanMkLevelZero()
	}
}

// ConvertToKernelName converts an OleanName to a kernel Name
func ConvertToKernelName(n *OleanName) *Object {
	if n == nil || n.Kind == 0 {
		return OleanMkNameAnonymous()
	}

	switch n.Kind {
	case 1: // str
		prefix := ConvertToKernelName(n.Prefix)
		return OleanMkNameStr(prefix, n.Str)
	case 2: // num
		prefix := ConvertToKernelName(n.Prefix)
		return OleanMkNameNum(prefix, n.Num)
	default:
		return OleanMkNameAnonymous()
	}
}

// Helper functions to create kernel objects
// Prefixed with Olean to avoid conflicts with existing functions

func OleanMkBVar(idx uint64) *Object {
	return &Object{
		tag:    0,
		fields: []*Object{BoxUInt64(idx)},
	}
}

func OleanMkSort(level *Object) *Object {
	return &Object{
		tag:    3,
		fields: []*Object{level},
	}
}

func OleanMkConst(name *Object, levels []*Object) *Object {
	levelList := OleanMkList(levels)
	return &Object{
		tag:    4,
		fields: []*Object{name, levelList},
	}
}

func OleanMkApp(fn, arg *Object) *Object {
	return &Object{
		tag:    5,
		fields: []*Object{fn, arg},
	}
}

func OleanMkLambda(name, typ, body *Object, binderInfo uint8) *Object {
	return &Object{
		tag:     6,
		fields:  []*Object{name, typ, body},
		scalars: []byte{binderInfo},
	}
}

func OleanMkForall(name, typ, body *Object, binderInfo uint8) *Object {
	return &Object{
		tag:     7,
		fields:  []*Object{name, typ, body},
		scalars: []byte{binderInfo},
	}
}

func OleanMkLet(name, typ, val, body *Object) *Object {
	return &Object{
		tag:    8,
		fields: []*Object{name, typ, val, body},
	}
}

func OleanMkNatLit(n uint64) *Object {
	natCtor := &Object{tag: 0, fields: []*Object{BoxUInt64(n)}}
	return &Object{
		tag:    9,
		fields: []*Object{natCtor},
	}
}

func OleanMkStringLit(s string) *Object {
	strObj := MkString(s)
	strCtor := &Object{tag: 1, fields: []*Object{strObj}}
	return &Object{
		tag:    9,
		fields: []*Object{strCtor},
	}
}

func OleanMkProj(typeName *Object, idx uint64, structExpr *Object) *Object {
	return &Object{
		tag:    11,
		fields: []*Object{typeName, BoxUInt64(idx), structExpr},
	}
}

func OleanMkLevelZero() *Object {
	return &Object{tag: 0}
}

func OleanMkLevelSucc(l *Object) *Object {
	return &Object{tag: 1, fields: []*Object{l}}
}

func OleanMkLevelMax(l1, l2 *Object) *Object {
	return &Object{tag: 2, fields: []*Object{l1, l2}}
}

func OleanMkLevelIMax(l1, l2 *Object) *Object {
	return &Object{tag: 3, fields: []*Object{l1, l2}}
}

func OleanMkLevelParam(name *Object) *Object {
	return &Object{tag: 4, fields: []*Object{name}}
}

func OleanMkLevelMVar(name *Object) *Object {
	return &Object{tag: 5, fields: []*Object{name}}
}

func OleanMkNameAnonymous() *Object {
	return &Object{tag: 0}
}

func OleanMkNameStr(prefix *Object, s string) *Object {
	return &Object{tag: 1, fields: []*Object{prefix, MkString(s)}}
}

func OleanMkNameNum(prefix *Object, n uint64) *Object {
	return &Object{tag: 2, fields: []*Object{prefix, BoxUInt64(n)}}
}

func OleanMkList(elems []*Object) *Object {
	result := &Object{tag: 0} // nil
	for i := len(elems) - 1; i >= 0; i-- {
		result = &Object{tag: 1, fields: []*Object{elems[i], result}}
	}
	return result
}
