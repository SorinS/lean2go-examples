//go:build olean
// +build olean

package runtime

// This file contains NameSet and RBTree operations for the Lean kernel.
// NameSet is implemented as a red-black tree (Std.DTreeMap.Internal.Impl)
// Tag 0: leaf (empty)
// Tag 1: node (color, left, key, value, right)
// For NameSet, value is Unit ()

// RBColor: 0 = red, 1 = black
const (
	RBRed   = 0
	RBBlack = 1
)

// ==================== NameSet operations ====================

// Std_DTreeMap_Internal_Impl_leaf_impl creates an empty tree (leaf)
func Std_DTreeMap_Internal_Impl_leaf_impl() *Object {
	return Ctor(0) // leaf
}

// NameSet_empty creates an empty NameSet
func NameSet_empty() *Object {
	return Std_DTreeMap_Internal_Impl_leaf_impl()
}

// NameSet_insert_impl inserts a name into a NameSet
func NameSet_insert_impl(set, name *Object) *Object {
	// Insert and rebalance
	result := rbInsert(set, name)
	// Ensure root is black
	if Tag(result) == 1 { // node
		color := Proj(result, 0)
		if Tag(color) == RBRed {
			// Make root black
			return Ctor(1,
				Ctor(RBBlack), // black
				Proj(result, 1),
				Proj(result, 2),
				Proj(result, 3),
				Proj(result, 4),
			)
		}
	}
	return result
}

// NameSet_ofList_impl creates a NameSet from a list of names
func NameSet_ofList_impl(list *Object) *Object {
	result := NameSet_empty()
	for Tag(list) == 1 { // cons
		head := Proj(list, 0)
		result = NameSet_insert_impl(result, head)
		list = Proj(list, 1)
	}
	return result
}

// ==================== RBTree operations ====================

// rbInsert inserts into the red-black tree
func rbInsert(tree, name *Object) *Object {
	if Tag(tree) == 0 { // leaf
		// Create red node with value = Unit
		return Ctor(1,
			Ctor(RBRed), // red
			Ctor(0),     // left = leaf
			name,        // key
			Ctor(0),     // value = Unit
			Ctor(0),     // right = leaf
		)
	}

	// tree is a node
	color := Proj(tree, 0)
	left := Proj(tree, 1)
	key := Proj(tree, 2)
	value := Proj(tree, 3)
	right := Proj(tree, 4)

	cmp := nameCompare(name, key)
	if cmp < 0 {
		newLeft := rbInsert(left, name)
		return rbBalance(color, newLeft, key, value, right)
	} else if cmp > 0 {
		newRight := rbInsert(right, name)
		return rbBalance(color, left, key, value, newRight)
	}
	// Equal - already in set
	return tree
}

// rbBalance rebalances after insertion
func rbBalance(color, left, key, value, right *Object) *Object {
	// If color is black and we have red-red violation, rebalance
	if Tag(color) == RBBlack {
		// Check left-left case
		if Tag(left) == 1 && Tag(Proj(left, 0)) == RBRed {
			ll := Proj(left, 1)
			if Tag(ll) == 1 && Tag(Proj(ll, 0)) == RBRed {
				// Left-left case
				return Ctor(1,
					Ctor(RBRed),
					Ctor(1, Ctor(RBBlack), Proj(ll, 1), Proj(ll, 2), Proj(ll, 3), Proj(ll, 4)),
					Proj(left, 2), Proj(left, 3),
					Ctor(1, Ctor(RBBlack), Proj(left, 4), key, value, right),
				)
			}
			// Left-right case
			lr := Proj(left, 4)
			if Tag(lr) == 1 && Tag(Proj(lr, 0)) == RBRed {
				return Ctor(1,
					Ctor(RBRed),
					Ctor(1, Ctor(RBBlack), ll, Proj(left, 2), Proj(left, 3), Proj(lr, 1)),
					Proj(lr, 2), Proj(lr, 3),
					Ctor(1, Ctor(RBBlack), Proj(lr, 4), key, value, right),
				)
			}
		}
		// Check right-right case
		if Tag(right) == 1 && Tag(Proj(right, 0)) == RBRed {
			rr := Proj(right, 4)
			if Tag(rr) == 1 && Tag(Proj(rr, 0)) == RBRed {
				// Right-right case
				return Ctor(1,
					Ctor(RBRed),
					Ctor(1, Ctor(RBBlack), left, key, value, Proj(right, 1)),
					Proj(right, 2), Proj(right, 3),
					Ctor(1, Ctor(RBBlack), Proj(rr, 1), Proj(rr, 2), Proj(rr, 3), Proj(rr, 4)),
				)
			}
			// Right-left case
			rl := Proj(right, 1)
			if Tag(rl) == 1 && Tag(Proj(rl, 0)) == RBRed {
				return Ctor(1,
					Ctor(RBRed),
					Ctor(1, Ctor(RBBlack), left, key, value, Proj(rl, 1)),
					Proj(rl, 2), Proj(rl, 3),
					Ctor(1, Ctor(RBBlack), Proj(rl, 4), Proj(right, 2), Proj(right, 3), rr),
				)
			}
		}
	}
	// No rebalancing needed
	return Ctor(1, color, left, key, value, right)
}
