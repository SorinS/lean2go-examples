/-
  Polynomials over GF(2^12) for McEliece-348864 Goppa codes.

  This module implements polynomial arithmetic needed for the Goppa code:
  - Polynomial multiplication
  - Polynomial evaluation (Horner's method)
  - Polynomial reduction modulo the Goppa polynomial
  - Berlekamp-Massey algorithm for error locator polynomial

  The Goppa polynomial has degree sys_t = 64, so we work with
  polynomials represented as Vec (sys_t+1) GF or Vec sys_t GF.
-/

import GF
import Vec
import Mat
import Range

namespace Mceliece

/-! ## Polynomial Types -/

/-- Polynomial of degree at most sys_t-1 (64 coefficients) -/
abbrev PolyT := Vec sys_t GF

/-- Polynomial of degree at most sys_t (65 coefficients, monic) -/
abbrev PolyT1 := Vec (sys_t + 1) GF

/-- Double-size polynomial for intermediate products (127 coefficients) -/
abbrev Poly2T := Vec (2 * sys_t - 1) GF

/-! ## Polynomial Multiplication -/

/--
Full polynomial multiplication without reduction.

Given polynomials x and y of degree sys_t-1,
computes their product of degree 2*sys_t-2.
-/
def polyFullMul (x y : PolyT) : Poly2T := Id.run do
  let mut prod : Array GF := Array.mkEmpty (2 * sys_t - 1)
  -- Initialize with zeros
  for _ in [0 : 2 * sys_t - 1] do
    prod := prod.push GF.zero
  -- Schoolbook multiplication
  for i in [0 : sys_t] do
    for j in [0 : sys_t] do
      let xi := x.get! i
      let yj := y.get! j
      let idx := i + j
      prod := prod.set! idx (⟨(prod[idx]!).val ^^^ (xi * yj).val, by sorry⟩)
  ⟨prod, by sorry⟩

/-! ## Polynomial Reduction -/

/--
Reduce a polynomial of degree 2*sys_t-2 modulo the Goppa polynomial.

The Goppa polynomial for mceliece348864 is:
  g(z) = z^64 + z^3 + z + 1

Reduction uses the identity: z^64 = z^3 + z + 1 (in characteristic 2)
-/
def polyReduce (z : Poly2T) : PolyT := Id.run do
  -- Copy to mutable array for in-place reduction
  let mut arr : Array GF := Array.mkEmpty (2 * sys_t - 1)
  for i in [0 : 2 * sys_t - 1] do
    arr := arr.push (z.get! i)

  -- Reduce from degree 2*sys_t-2 down to sys_t-1
  for j in [0 : sys_t - 1] do
    let i := sys_t - 2 - j  -- i goes from sys_t-2 down to 0
    let p := arr[sys_t + i]!
    -- XOR p into positions i+3, i+1, i+0
    arr := arr.set! (i + 3) (⟨(arr[i + 3]!).val ^^^ p.val, by sorry⟩)
    arr := arr.set! (i + 1) (⟨(arr[i + 1]!).val ^^^ p.val, by sorry⟩)
    arr := arr.set! (i + 0) (⟨(arr[i + 0]!).val ^^^ ((2 : GF) * p).val, by sorry⟩)

  -- Extract lower sys_t coefficients
  Vec.generate sys_t (fun i => arr[i.val]!)

/--
Multiply two polynomials modulo the Goppa polynomial.
-/
def polyMul (x y : PolyT) : PolyT :=
  polyReduce (polyFullMul x y)

/-! ## Polynomial Evaluation -/

/--
Evaluate a polynomial at a point using Horner's method.
-/
def polyEval (f : PolyT1) (a : GF) : GF := Id.run do
  let mut r := f.get! sys_t
  for j in [0 : sys_t] do
    r := r * a
    r := r + f.get! (sys_t - 1 - j)
  r

/--
Evaluate a polynomial at a point (for degree sys_t-1 polynomials).
-/
def polyEval' (f : PolyT) (a : GF) : GF := Id.run do
  let mut r := f.get! (sys_t - 1)
  for j in [0 : sys_t - 1] do
    r := r * a
    r := r + f.get! (sys_t - 2 - j)
  r

/-! ## Goppa Polynomial Generation -/

/--
Generate the Goppa polynomial coefficients from a random seed polynomial.

Returns None if the polynomial is not suitable (singular matrix).
-/
def genPolyGen (f : PolyT) : Option PolyT := Id.run do
  dbg_trace "DEBUG: genPolyGen starting..."
  -- Build initial vector v0 = [1, 0, 0, ..., 0]
  let v0 : PolyT := Vec.generate sys_t (fun i => if i.val = 0 then (1 : GF) else (0 : GF))
  dbg_trace "DEBUG: v0 built"

  -- Build matrix by computing powers of z mod f
  dbg_trace s!"DEBUG: calling Mat.unfoldBy with sys_t={sys_t}"
  let mat : Mat (sys_t + 1) sys_t GF := Mat.unfoldBy (polyMul f) v0
  dbg_trace "DEBUG: matrix built"

  -- Gaussian elimination
  dbg_trace "DEBUG: starting Gaussian elimination"
  let mut m := mat
  for j in [0 : sys_t] do
    -- Find pivot
    let mut pivot := m.get! j j
    if pivot.val == 0 then
      for i in [j + 1 : sys_t + 1] do
        for k in [j + 1 : sys_t] do
          pivot := ⟨pivot.val ^^^ (m.get! i k).val, by sorry⟩
    if pivot.val == 0 then
      return none

    let inv := GF.inv pivot

    -- Update matrix
    for r in [0 : sys_t + 1] do
      if r > j then
        let factor := inv * m.get! r j
        for c in [0 : sys_t] do
          if c = j then
            m := m.set! r c (inv * m.get! r j)
          else
            m := m.set! r c (⟨(m.get! r c).val ^^^ (factor * m.get! j c).val, by sorry⟩)

  some (m.row! sys_t)

/-! ## Berlekamp-Massey Algorithm -/

/-- Syndrome type (2*sys_t coefficients) -/
abbrev Syndrome := Vec (2 * sys_t) GF

/--
Berlekamp-Massey algorithm for finding the error locator polynomial.

Given a syndrome sequence s of length 2*sys_t, computes the minimal
polynomial C(z) of degree at most sys_t that generates the sequence.

Reference: Berlekamp's algorithm for BCH/RS codes, adapted for Goppa codes.
-/
def berlekampMassey (s : Syndrome) : PolyT1 := Id.run do
  -- Initialize C(z) = 1 (error locator)
  let mut C : PolyT1 :=
    Vec.generate (sys_t + 1) (fun i => if i.val = 0 then (1 : GF) else (0 : GF))
  -- Initialize B(z) = 1 (auxiliary polynomial)
  let mut B : PolyT1 :=
    Vec.generate (sys_t + 1) (fun i => if i.val = 0 then (1 : GF) else (0 : GF))
  let mut L : Nat := 0
  let mut b : GF := (1 : GF)
  let mut m : Nat := 1  -- delay counter

  for N in [0 : 2 * sys_t] do
    -- Compute discrepancy: d = S_N + sum_{i=1}^L C_i * S_{N-i}
    let mut d : GF := s.get! N
    let bound := if L < sys_t then L else sys_t
    for i in [1 : bound + 1] do
      if i <= N then
        d := d + C.get! i * s.get! (N - i)

    if d.val == 0 then
      -- No update needed, just increment delay
      m := m + 1
    else
      -- Update C(z) = C(z) - (d/b) * z^m * B(z)
      let T := C
      let factor := d / b
      for i in [m : sys_t + 1] do
        let bCoeff := B.get! (i - m)
        C := C.set! i (⟨(C.get! i).val ^^^ (factor * bCoeff).val, by sorry⟩)

      if 2 * L <= N then
        -- Length increase: update B and reset m
        L := N + 1 - L
        B := T
        b := d
        m := 1
      else
        -- No length increase, just increment delay
        m := m + 1

  -- Return coefficients (C[0] = constant term = 1, C[L] = leading coeff)
  C

/-! ## Syndrome Computation -/

/--
Compute syndrome from error pattern.
S_j = sum_{i: e_i=1} L[i]^j / g(L[i])
-/
def syndrome
    (g : PolyT)
    (l : Vec codeN GF)
    (errorBitmask : Vec codeN Bool)
    : Syndrome := Id.run do
  let mut out : Syndrome := Vec.replicate (2 * sys_t) (0 : GF)
  let f : PolyT1 := g.push (1 : GF)
  for i in [0 : codeN] do
    if errorBitmask.get! i then
      let e := polyEval f (l.get! i)
      let mut t := GF.inv e  -- 1/g(L[i]), not 1/g(L[i])^2
      for j in [0 : 2 * sys_t] do
        out := out.set! j (out.get! j + t)
        t := t * l.get! i
  out

/-! ## Patterson's Algorithm -/

/--
Extended Euclidean algorithm for polynomials.
Returns (gcd, u, v) such that u*a + v*b = gcd.
-/
def polyExtGcd (a b : PolyT1) : PolyT1 × PolyT1 × PolyT1 := Id.run do
  let mut r0 := a
  let mut r1 := b
  let mut s0 : PolyT1 := Vec.generate (sys_t + 1) (fun i => if i.val = 0 then (1 : GF) else (0 : GF))
  let mut s1 : PolyT1 := Vec.generate (sys_t + 1) (fun _ => (0 : GF))

  -- Find degree of b
  let mut deg1 : Nat := 0
  for i in [0 : sys_t + 1] do
    if (r1.get! (sys_t - i)).val != 0 then
      deg1 := sys_t - i
      break

  -- Iterate until r1 becomes zero or small enough
  for _ in [0 : sys_t + 2] do
    -- Find degrees
    let mut deg0 : Nat := 0
    for i in [0 : sys_t + 1] do
      if (r0.get! (sys_t - i)).val != 0 then
        deg0 := sys_t - i
        break

    deg1 := 0
    for i in [0 : sys_t + 1] do
      if (r1.get! (sys_t - i)).val != 0 then
        deg1 := sys_t - i
        break

    if deg1 > deg0 then break

    -- q = leading(r0) / leading(r1)
    let q := r0.get! deg0 / r1.get! deg1
    let shift := deg0 - deg1

    -- r0 = r0 - q * x^shift * r1
    for i in [0 : deg1 + 1] do
      let idx := i + shift
      if idx <= sys_t then
        r0 := r0.set! idx (⟨(r0.get! idx).val ^^^ (q * r1.get! i).val, by sorry⟩)

    -- s0 = s0 - q * x^shift * s1
    for i in [0 : sys_t + 1] do
      let idx := i + shift
      if idx <= sys_t then
        s0 := s0.set! idx (⟨(s0.get! idx).val ^^^ (q * s1.get! i).val, by sorry⟩)

    -- Swap
    let tr := r0; r0 := r1; r1 := tr
    let ts := s0; s0 := s1; s1 := ts

  (r1, s1, s0)

/--
Compute polynomial GCD.
-/
def polyGcd (a b : PolyT1) : PolyT1 :=
  let (g, _, _) := polyExtGcd a b
  g

/--
Square root of a polynomial modulo g(z) in GF(2^m)[z].
For GF(2^m), sqrt(a) = a^(2^(m-1)).
For polynomials, we compute sqrt coefficient-wise and adjust.
-/
def polySqrt (a g : PolyT1) : PolyT1 := Id.run do
  -- In characteristic 2, sqrt of a polynomial has a special structure
  -- a(z) = a_0 + a_1*z + a_2*z^2 + ...
  -- sqrt(a(z)) = sqrt(a_0) + sqrt(a_2)*z + sqrt(a_4)*z^2 + ... for even coefficients
  -- Plus contribution from odd coefficients via sqrt(z) if it exists

  -- For GF(2^12), sqrt(x) = x^(2^11) = x^2048
  -- We compute element-wise sqrt using the field's square root (inverse of squaring)

  let mut result : PolyT1 := Vec.replicate (sys_t + 1) (0 : GF)

  -- sqrt(a_0 + a_2*z^2 + a_4*z^4 + ...) = sqrt(a_0) + sqrt(a_2)*z + sqrt(a_4)*z^2 + ...
  for i in [0 : (sys_t + 2) / 2] do
    let coef := a.get! (2 * i)
    -- Compute sqrt in GF(2^12): sqrt(x) = x^(2^11)
    let mut sqrtCoef := coef
    for _ in [0 : gfbits - 1] do
      sqrtCoef := GF.sq sqrtCoef
    result := result.set! i sqrtCoef

  result

/--
Patterson's decoding algorithm.
Given syndrome polynomial s(z), computes error locator polynomial.
-/
def pattersonDecode (s : PolyT) (g : PolyT) : PolyT1 := Id.run do
  -- s(z) is the syndrome polynomial of degree < t
  -- g(z) is the Goppa polynomial of degree t (monic)

  let gMonic : PolyT1 := g.push (1 : GF)

  -- Check if syndrome is zero
  let mut isZero := true
  for i in [0 : sys_t] do
    if (s.get! i).val != 0 then
      isZero := false
      break
  if isZero then
    -- No errors, return locator = 1
    return Vec.generate (sys_t + 1) (fun i => if i.val = 0 then (1 : GF) else (0 : GF))

  -- Compute τ(z) = z / s(z) mod g(z)
  -- First compute s(z)^{-1} mod g(z) using extended Euclidean algorithm
  let sPoly : PolyT1 := s.push (0 : GF)
  let (_, sInv, _) := polyExtGcd gMonic sPoly

  -- τ(z) = z * s^{-1} mod g(z)
  let mut tau : PolyT1 := Vec.replicate (sys_t + 1) (0 : GF)
  -- Multiply sInv by z (shift left)
  for i in [0 : sys_t] do
    tau := tau.set! (i + 1) (sInv.get! i)

  -- Reduce mod g(z) if needed (tau has degree at most t, g has degree t)
  if (tau.get! sys_t).val != 0 then
    let leading := tau.get! sys_t
    for i in [0 : sys_t] do
      tau := tau.set! i (⟨(tau.get! i).val ^^^ (leading * gMonic.get! i).val, by sorry⟩)
    tau := tau.set! sys_t (0 : GF)

  -- Compute T(z) = sqrt(τ(z)) mod g(z)
  let T := polySqrt tau gMonic

  -- Add z to T(z)
  let mut Tz : PolyT1 := T
  Tz := Tz.set! 1 (⟨(T.get! 1).val ^^^ 1, by sorry⟩)

  -- Compute σ(z) = gcd(T(z) + z, g(z))
  polyGcd Tz gMonic

end Mceliece
