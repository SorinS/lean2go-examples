//go:build olean
// +build olean

// Package runtime provides type aliases and adapters for olean2go types.
// This allows lean2go to use olean2go's olean parsing without changing all call sites.
package runtime

import (
	"olean2go/olean"
)

// Type aliases for olean2go types - allows existing code to work with minimal changes

// Core parsing types
type OleanCompactReader = olean.CompactReader
type OleanObjectHeader = olean.ObjectHeader
type OleanCtorObject = olean.CtorObject
type OleanArrayObject = olean.ArrayObject
type OleanScalarArrayObject = olean.ScalarArrayObject
type OleanStringObject = olean.StringObject
type OleanMPZObject = olean.MPZObject
type OleanThunkObject = olean.ThunkObject
type OleanRefObject = olean.RefObject
type OleanTaskObject = olean.TaskObject
type OleanPromiseObject = olean.PromiseObject
type OleanScalarValue = olean.ScalarValue
type OleanHeader = olean.Header
type OleanFile = olean.File

// Kernel types
type OleanName = olean.Name
type OleanLevel = olean.Level
type OleanExpr = olean.Expr
type OleanConstantInfo = olean.ConstantInfo
type OleanImport = olean.Import
type OleanModuleData = olean.ModuleData

// Re-export constants
const (
	// Level kinds
	LevelZero  = olean.LevelZero
	LevelSucc  = olean.LevelSucc
	LevelMax   = olean.LevelMax
	LevelIMax  = olean.LevelIMax
	LevelParam = olean.LevelParam
	LevelMVar  = olean.LevelMVar

	// Expr kinds
	ExprBVar    = olean.ExprBVar
	ExprFVar    = olean.ExprFVar
	ExprMVar    = olean.ExprMVar
	ExprSort    = olean.ExprSort
	ExprConst   = olean.ExprConst
	ExprApp     = olean.ExprApp
	ExprLam     = olean.ExprLam
	ExprForallE = olean.ExprForallE
	ExprLetE    = olean.ExprLetE
	ExprLit     = olean.ExprLit
	ExprMData   = olean.ExprMData
	ExprProj    = olean.ExprProj

	// ConstantInfo kinds
	ConstAxiomInfo  = olean.ConstAxiomInfo
	ConstDefnInfo   = olean.ConstDefnInfo
	ConstThmInfo    = olean.ConstThmInfo
	ConstOpaqueInfo = olean.ConstOpaqueInfo
	ConstQuotInfo   = olean.ConstQuotInfo
	ConstInductInfo = olean.ConstInductInfo
	ConstCtorInfo   = olean.ConstCtorInfo
	ConstRecInfo    = olean.ConstRecInfo
)

// Function wrappers for olean2go functions

// NewOleanCompactReader creates a new compact region reader
func NewOleanCompactReader(data []byte, baseAddr uint64) *OleanCompactReader {
	return olean.NewCompactReader(data, baseAddr)
}

// ReadOleanFile reads an olean file from disk
func ReadOleanFile(path string) (*OleanFile, error) {
	return olean.ReadFile(path)
}

// ReadOleanHeader reads just the header from an olean file
func ReadOleanHeader(path string) (*OleanHeader, error) {
	return olean.ReadHeader(path)
}

// ParseOleanModuleData parses module data from a root object
func ParseOleanModuleData(root interface{}) (*OleanModuleData, error) {
	return olean.ParseModuleData(root)
}

// ParseOleanExpr parses an expression
func ParseOleanExpr(obj interface{}) (*OleanExpr, error) {
	return olean.ParseExpr(obj)
}

// ParseOleanLevel parses a universe level
func ParseOleanLevel(obj interface{}) (*OleanLevel, error) {
	return olean.ParseLevel(obj)
}

// ParseOleanName parses a name
func ParseOleanName(obj interface{}) (*OleanName, error) {
	return olean.ParseName(obj)
}

// ParseOleanConstantInfo parses a constant info
func ParseOleanConstantInfo(obj interface{}) (*OleanConstantInfo, error) {
	return olean.ParseConstantInfo(obj)
}

// OleanNameString converts a Name to its string representation
func OleanNameString(n *OleanName) string {
	if n == nil {
		return ""
	}
	return n.String()
}

// OleanHeaderSize is the size of the olean file header
const OleanHeaderSize = olean.HeaderSize
