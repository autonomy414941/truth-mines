-- SPDX-License-Identifier: Apache-2.0
/-
Copyright 2026 Truth Mines Contributors.

# Smooth del Pezzo surfaces of degree one in weighted projective space

Every smooth del Pezzo surface `X` of degree `1` over `ℚ` is realized via its anticanonical
graded ring in weighted projective space `ℙ(1, 1, 2, 3)` (in coordinates `(u, v, x, y)` of
weights `(1, 1, 2, 3)`) as a Weierstrass hypersurface
`y² = x³ + g(u, v) x + h(u, v)`,
where `g, h ∈ ℤ[U, V]` are homogeneous binary forms of degrees `4` and `6` whose weighted
sextic branch polynomial `F(u, v, x) = x³ + g(u, v) x + h(u, v)` has non-vanishing partial
derivatives `(F_u, F_v, F_x)` on `ℚ̄³ \ {0}` (equivalently, `X ⊂ ℙ(1, 1, 2, 3)` is smooth over
`ℚ̄`; see `smoothDP1_iff_weighted_jacobian`).

We represent an integral point `(u, v, x, y)` by `p : DP1Point` (`Fin 4 → ℤ`, with `p 0 = u`,
`p 1 = v`, `p 2 = x`, `p 3 = y`), establish canonical weighted-primitive reduction
`gcd(|u|, |v|, |x|) = 1` (`normalizeDP1`), and encode points on the `v > 0` affine chart via
`toSievePoint p = ![u * v, x, y, v²]` so that `proj (toSievePoint p) = ![u / v, x / v²]`
integrates directly with `TruthMines.Core.NumberTheory.SurfaceSieve`.
-/

import TruthMines.Core.NumberTheory.AdelicPlaceCharges
import TruthMines.Core.NumberTheory.SurfaceSieve.ProjectiveTangent
import Mathlib.FieldTheory.IsAlgClosed.Basic

open Real Finset Filter MvPolynomial NumberField
  TruthMines.Core.NumberTheory.AdelicPlaceCharges
  TruthMines.Core.NumberTheory.SurfaceSieve
  TruthMines.Core.NumberTheory.Arith
  TruthMines.Core.NumberTheory.Arith.Gauge
open scoped Classical
noncomputable section

namespace TruthMines.DelPezzoDegreeOne

abbrev BinaryForm := MvPolynomial (Fin 2) ℤ
abbrev SexticBranch := MvPolynomial (Fin 3) ℤ
abbrev DP1Point := Fin 4 → ℤ

/-- Inclusion of the two weight-`1` variables `(U, V)` into `(U, V, X)`. -/
def binIdx : Fin 2 → Fin 3 := ![0, 1]

lemma binIdx_injective : Function.Injective binIdx := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [binIdx] at h ⊢

lemma binIdx_ne_two (i : Fin 2) : binIdx i ≠ 2 := by
  fin_cases i <;> decide

/-- Lift a binary form `P(U, V)` to `ℤ[U, V, X]`. -/
def liftBinary (P : BinaryForm) : SexticBranch :=
  rename binIdx P

/-- The `(1, 1, 2)`-weighted sextic branch polynomial `F(U, V, X) = X³ + g(U, V) X + h(U, V)`. -/
def branchPoly (g h : BinaryForm) : SexticBranch :=
  (X 2 : SexticBranch) ^ 3 + liftBinary g * X 2 + liftBinary h

/-- Non-singularity of `y² = x³ + g(u, v) x + h(u, v)` in `ℙ(1, 1, 2, 3)` over `ℚ̄`. -/
def SmoothDP1 (g h : BinaryForm) : Prop :=
  ProjectiveSmooth (branchPoly g h)

/-- Membership on the degree-`1` del Pezzo surface `y² = x³ + g(u, v) x + h(u, v)`. -/
def OnDP1 (g h : BinaryForm) (p : DP1Point) : Prop :=
  (p 3) ^ 2 = eval ![p 0, p 1, p 2] (branchPoly g h)

/-- Anticanonical weighted height bound `|u| ≤ B`, `|v| ≤ B`, `|x| ≤ B²`
(whence `|y| ≤ C_{g,h} B³` on `OnDP1 g h p`). -/
def WeightedSmallDP1 (B : ℕ) (p : DP1Point) : Prop :=
  (p 0).natAbs ≤ B ∧ (p 1).natAbs ≤ B ∧ (p 2).natAbs ≤ B ^ 2

/-- Pairwise distinctness in weighted projective space `ℙ(1, 1, 2, 3)(ℚ)` under the
`𝔾ₘ`-action `(u, v, x, y) ↦ (c u, c v, c² x, c³ y)` (`c ∈ ℚˣ`). -/
def WeightedSeparatedDP1 (s : Finset DP1Point) : Prop :=
  ∀ p ∈ s, ∀ q ∈ s,
    (∃ c : ℚ, c ≠ 0 ∧
      (p 0 : ℚ) = c * (q 0 : ℚ) ∧
      (p 1 : ℚ) = c * (q 1 : ℚ) ∧
      (p 2 : ℚ) = c ^ 2 * (q 2 : ℚ) ∧
      (p 3 : ℚ) = c ^ 3 * (q 3 : ℚ)) → p = q

/-- Weierstrass discriminant `Δ(u, v) = 4 g(u, v)³ + 27 h(u, v)²` of the anticanonical
fibre over `[u : v] ∈ ℙ¹`. -/
def fibreDiscr (g h : BinaryForm) (u v : ℤ) : ℤ :=
  4 * (eval ![u, v] g) ^ 3 + 27 * (eval ![u, v] h) ^ 2

/-- Membership on a `ℚ`-rational exceptional `(-1)`-curve of `X`: every `ℚ`-rational
`(-1)`-curve on a smooth degree-`1` del Pezzo surface is a polynomial section
`(x, y) = (A₂(u, v), B₃(u, v))` over `ℙ¹_ℚ` with `A₂, B₃ ∈ ℚ[U, V]` homogeneous of degrees
`2` and `3` satisfying `B₃² = A₂³ + g A₂ + h`. -/
def OnRationalExceptionalDP1 (g h : BinaryForm) (p : DP1Point) : Prop :=
  ∃ A₂ B₃ : MvPolynomial (Fin 2) ℚ,
    A₂.IsHomogeneous 2 ∧ B₃.IsHomogeneous 3 ∧
    B₃ ^ 2 = A₂ ^ 3 + MvPolynomial.map (Int.castRingHom ℚ) g * A₂ +
      MvPolynomial.map (Int.castRingHom ℚ) h ∧
    (p 2 : ℚ) = eval ![(p 0 : ℚ), (p 1 : ℚ)] A₂ ∧
    (p 3 : ℚ) = eval ![(p 0 : ℚ), (p 1 : ℚ)] B₃

/-- Exclusion of the accumulating anticanonical-degree-`1` genus-`0` `ℚ`-curves on `X`:
the `≤ 240` `ℚ`-rational exceptional `(-1)`-curves and the `≤ 12` `ℚ`-rational singular
anticanonical fibres `Δ(u, v) = 0` (`(u, v) ≠ (0, 0)`). -/
def OffAccumulatingDP1 (g h : BinaryForm) (p : DP1Point) : Prop :=
  ¬ OnRationalExceptionalDP1 g h p ∧
    ((p 0 ≠ 0 ∨ p 1 ≠ 0) → fibreDiscr g h (p 0) (p 1) ≠ 0)

/-- Weighted primitivity `gcd(|u|, |v|, |x|) = 1`, automatic after dividing out the largest
`(1, 1, 2, 3)`-weighted integer factor `d ≥ 1` on the surface. -/
def IsPrimitiveDP1 (p : DP1Point) : Prop :=
  Nat.gcd (Nat.gcd (p 0).natAbs (p 1).natAbs) (p 2).natAbs = 1

/-- Encoding of a `v > 0` point `(u, v, x, y)` into `SurfaceSieve.Point` (`Fin 4 → ℤ`) so that
`proj (toSievePoint p) = ![u / v, x / v²]`. -/
def toSievePoint (p : DP1Point) : Point :=
  ![p 0 * p 1, p 2, p 3, (p 1) ^ 2]

/-- Zero out slot `2` of a `SurfaceSieve.Point` while keeping the affine base slots `(0, 1, 3)`. -/
def zeroTwoSieve (pt : Point) : Point :=
  fun i => if i = 2 then 0 else pt i

/-- Affine chart points (`v > 0`, `y ≠ 0`, primitive, off accumulating curves)
encoded in `SurfaceSieve.Point`. -/
def ChartDP1 (g h : BinaryForm) (B : ℕ) (pt : Point) : Prop :=
  ∃ p : DP1Point, pt = toSievePoint p ∧
    0 < p 1 ∧ p 3 ≠ 0 ∧
    WeightedSmallDP1 B p ∧ OnDP1 g h p ∧
    OffAccumulatingDP1 g h p ∧ IsPrimitiveDP1 p

/-! ## Derivatives, `(1, 1, 2)`-weighted homogeneity, and Weighted Euler Identity -/

lemma eval_liftBinary (P : BinaryForm) (w : Fin 3 → ℤ) :
    eval w (liftBinary P) = eval ![w 0, w 1] P := by
  have hfun : w ∘ binIdx = ![w 0, w 1] := by ext i; fin_cases i <;> rfl
  rw [liftBinary, eval_rename, hfun]

lemma polyValue_liftBinary {R : Type} [CommRing R] (P : BinaryForm) (w : Fin 3 → R) :
    polyValue (liftBinary P) w = polyValue P ![w 0, w 1] := by
  have hfun : w ∘ binIdx = ![w 0, w 1] := by ext i; fin_cases i <;> rfl
  rw [polyValue, liftBinary, map_rename, eval_rename, hfun, polyValue]

lemma onDP1_iff (g h : BinaryForm) (p : DP1Point) :
    OnDP1 g h p ↔
      (p 3) ^ 2 = (p 2) ^ 3 + eval ![p 0, p 1] g * (p 2) + eval ![p 0, p 1] h := by
  simp [OnDP1, branchPoly, eval_liftBinary]

lemma polyValue_branchPoly {R : Type} [CommRing R] (g h : BinaryForm) (w : Fin 3 → R) :
    polyValue (branchPoly g h) w =
      (w 2) ^ 3 + polyValue g ![w 0, w 1] * (w 2) + polyValue h ![w 0, w 1] := by
  have hg_eq := polyValue_liftBinary g w
  have hh_eq := polyValue_liftBinary h w
  unfold polyValue at hg_eq hh_eq ⊢
  rw [branchPoly, map_add, eval_add, map_add, eval_add,
    map_pow, eval_pow, map_mul, eval_mul, map_X, eval_X, hg_eq, hh_eq]

private lemma pderiv_two_liftBinary (P : BinaryForm) :
    pderiv 2 (liftBinary P) = 0 := by
  unfold liftBinary
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p j hp =>
    rw [map_mul, rename_X, pderiv_mul, hp, zero_mul, zero_add]
    have hne : (2 : Fin 3) ≠ binIdx j := (binIdx_ne_two j).symm
    simp [pderiv_X, hne]

lemma pderiv_branchPoly_zero (g h : BinaryForm) :
    pderiv 0 (branchPoly g h) = liftBinary (pderiv 0 g) * X 2 + liftBinary (pderiv 0 h) := by
  have h0 : (0 : Fin 3) = binIdx 0 := rfl
  have hx2 : pderiv (0 : Fin 3) ((X 2 : SexticBranch) ^ 3) = 0 := by
    rw [show (X 2 : SexticBranch) ^ 3 = X 2 * (X 2 * X 2) by ring, pderiv_mul, pderiv_mul]
    simp [pderiv_X]
  rw [branchPoly, map_add, map_add, hx2, zero_add, pderiv_mul]
  have hx2' : pderiv (0 : Fin 3) (X 2 : SexticBranch) = 0 := by simp [pderiv_X]
  rw [hx2', mul_zero, add_zero]
  unfold liftBinary
  rw [h0, pderiv_rename binIdx_injective, pderiv_rename binIdx_injective]

lemma pderiv_branchPoly_one (g h : BinaryForm) :
    pderiv 1 (branchPoly g h) = liftBinary (pderiv 1 g) * X 2 + liftBinary (pderiv 1 h) := by
  have h1 : (1 : Fin 3) = binIdx 1 := rfl
  have hx2 : pderiv (1 : Fin 3) ((X 2 : SexticBranch) ^ 3) = 0 := by
    rw [show (X 2 : SexticBranch) ^ 3 = X 2 * (X 2 * X 2) by ring, pderiv_mul, pderiv_mul]
    simp [pderiv_X]
  rw [branchPoly, map_add, map_add, hx2, zero_add, pderiv_mul]
  have hx2' : pderiv (1 : Fin 3) (X 2 : SexticBranch) = 0 := by simp [pderiv_X]
  rw [hx2', mul_zero, add_zero]
  unfold liftBinary
  rw [h1, pderiv_rename binIdx_injective, pderiv_rename binIdx_injective]

lemma pderiv_branchPoly_two (g h : BinaryForm) :
    pderiv 2 (branchPoly g h) = 3 * (X 2 : SexticBranch) ^ 2 + liftBinary g := by
  have hx2 : pderiv (2 : Fin 3) ((X 2 : SexticBranch) ^ 3) = 3 * (X 2 : SexticBranch) ^ 2 := by
    rw [show (X 2 : SexticBranch) ^ 3 = X 2 * (X 2 * X 2) by ring, pderiv_mul, pderiv_mul]
    simp [pderiv_X]
    ring
  rw [branchPoly, map_add, map_add, hx2, pderiv_mul, pderiv_two_liftBinary,
    pderiv_two_liftBinary, zero_mul, zero_add, add_zero]
  simp [pderiv_X]

lemma polyValue_pderiv_branchPoly_zero {R : Type} [CommRing R] (g h : BinaryForm) (w : Fin 3 → R) :
    polyValue (pderiv 0 (branchPoly g h)) w =
      polyValue (pderiv 0 g) ![w 0, w 1] * (w 2) + polyValue (pderiv 0 h) ![w 0, w 1] := by
  have hg_eq := polyValue_liftBinary (pderiv 0 g) w
  have hh_eq := polyValue_liftBinary (pderiv 0 h) w
  unfold polyValue at hg_eq hh_eq ⊢
  rw [pderiv_branchPoly_zero, map_add, map_mul, map_X, eval_add, eval_mul, eval_X, hg_eq, hh_eq]

lemma polyValue_pderiv_branchPoly_one {R : Type} [CommRing R] (g h : BinaryForm) (w : Fin 3 → R) :
    polyValue (pderiv 1 (branchPoly g h)) w =
      polyValue (pderiv 1 g) ![w 0, w 1] * (w 2) + polyValue (pderiv 1 h) ![w 0, w 1] := by
  have hg_eq := polyValue_liftBinary (pderiv 1 g) w
  have hh_eq := polyValue_liftBinary (pderiv 1 h) w
  unfold polyValue at hg_eq hh_eq ⊢
  rw [pderiv_branchPoly_one, map_add, map_mul, map_X, eval_add, eval_mul, eval_X, hg_eq, hh_eq]

lemma polyValue_pderiv_branchPoly_two {R : Type} [CommRing R] (g h : BinaryForm) (w : Fin 3 → R) :
    polyValue (pderiv 2 (branchPoly g h)) w =
      3 * (w 2) ^ 2 + polyValue g ![w 0, w 1] := by
  have hg_eq := polyValue_liftBinary g w
  unfold polyValue at hg_eq ⊢
  rw [pderiv_branchPoly_two, map_add, map_mul, map_pow, map_ofNat, map_X,
    eval_add, eval_mul, eval_pow, eval_ofNat, eval_X, hg_eq]

lemma polyValue_binary_scale {R : Type} [CommRing R] {P : BinaryForm} {n : ℕ}
    (hP : P.IsHomogeneous n) (u v t : R) :
    polyValue P ![t * u, t * v] = t ^ n * polyValue P ![u, v] := by
  have hs := scale_eval (hP.map (Int.castRingHom R)) ![u, v] t
  have hvec : (fun i : Fin 2 => t * (![u, v] i)) = ![t * u, t * v] := by
    ext i; fin_cases i <;> rfl
  rwa [hvec] at hs

lemma branchPoly_weighted_scale {R : Type} [CommRing R] {g h : BinaryForm}
    (hg : g.IsHomogeneous 4) (hh : h.IsHomogeneous 6) (u v x t : R) :
    polyValue (branchPoly g h) ![t * u, t * v, t ^ 2 * x] =
      t ^ 6 * polyValue (branchPoly g h) ![u, v, x] := by
  simp only [polyValue_branchPoly, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, polyValue_binary_scale hg, polyValue_binary_scale hh]
  ring

lemma pderiv_branchPoly_weighted_scale {R : Type} [CommRing R] {g h : BinaryForm}
    (hg : g.IsHomogeneous 4) (hh : h.IsHomogeneous 6) (u v x t : R) (k : Fin 3) :
    polyValue (pderiv k (branchPoly g h)) ![t * u, t * v, t ^ 2 * x] =
      t ^ (![5, 5, 4] k) * polyValue (pderiv k (branchPoly g h)) ![u, v, x] := by
  fin_cases k
  · change polyValue (pderiv 0 (branchPoly g h)) ![t * u, t * v, t ^ 2 * x] =
      t ^ 5 * polyValue (pderiv 0 (branchPoly g h)) ![u, v, x]
    rw [polyValue_pderiv_branchPoly_zero, polyValue_pderiv_branchPoly_zero]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons,
      polyValue_binary_scale (hg.pderiv (i := 0)), polyValue_binary_scale (hh.pderiv (i := 0))]
    ring
  · change polyValue (pderiv 1 (branchPoly g h)) ![t * u, t * v, t ^ 2 * x] =
      t ^ 5 * polyValue (pderiv 1 (branchPoly g h)) ![u, v, x]
    rw [polyValue_pderiv_branchPoly_one, polyValue_pderiv_branchPoly_one]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons,
      polyValue_binary_scale (hg.pderiv (i := 1)), polyValue_binary_scale (hh.pderiv (i := 1))]
    ring
  · change polyValue (pderiv 2 (branchPoly g h)) ![t * u, t * v, t ^ 2 * x] =
      t ^ 4 * polyValue (pderiv 2 (branchPoly g h)) ![u, v, x]
    rw [polyValue_pderiv_branchPoly_two, polyValue_pderiv_branchPoly_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, polyValue_binary_scale hg]
    ring

lemma weighted_euler_branchPoly {R : Type} [CommRing R] {g h : BinaryForm}
    (hg : g.IsHomogeneous 4) (hh : h.IsHomogeneous 6) (u v x : R) :
    u * polyValue (pderiv 0 (branchPoly g h)) ![u, v, x] +
      v * polyValue (pderiv 1 (branchPoly g h)) ![u, v, x] +
      2 * x * polyValue (pderiv 2 (branchPoly g h)) ![u, v, x] =
      6 * polyValue (branchPoly g h) ![u, v, x] := by
  have heg : u * polyValue (pderiv 0 g) ![u, v] + v * polyValue (pderiv 1 g) ![u, v] =
      4 * polyValue g ![u, v] := by
    have he := congrArg (fun P => polyValue P ![u, v]) hg.sum_X_mul_pderiv
    simpa [polyValue, Fin.sum_univ_two, map_add, map_mul, map_X, eval_X, map_nsmul,
      nsmul_eq_mul] using he
  have heh : u * polyValue (pderiv 0 h) ![u, v] + v * polyValue (pderiv 1 h) ![u, v] =
      6 * polyValue h ![u, v] := by
    have he := congrArg (fun P => polyValue P ![u, v]) hh.sum_X_mul_pderiv
    simpa [polyValue, Fin.sum_univ_two, map_add, map_mul, map_X, eval_X, map_nsmul,
      nsmul_eq_mul] using he
  rw [polyValue_pderiv_branchPoly_zero, polyValue_pderiv_branchPoly_one,
    polyValue_pderiv_branchPoly_two, polyValue_branchPoly]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons]
  linear_combination x * heg + heh

/-- Equivalence between `SmoothDP1 g h` and the full `4`-variable weighted-projective Jacobian
criterion on `y² = x³ + g(u, v) x + h(u, v) ⊂ ℙ(1, 1, 2, 3)` over `ℚ̄`. -/
lemma smoothDP1_iff_weighted_jacobian {g h : BinaryForm}
    (hg : g.IsHomogeneous 4) (hh : h.IsHomogeneous 6) :
    SmoothDP1 g h ↔
      ∀ (u v x y : AlgebraicClosure ℚ),
        y ^ 2 = polyValue (branchPoly g h) ![u, v, x] →
        2 * y = 0 →
        (∀ j : Fin 3, polyValue (pderiv j (branchPoly g h)) ![u, v, x] = 0) →
        u = 0 ∧ v = 0 ∧ x = 0 ∧ y = 0 := by
  constructor
  · intro hs u v x y _ hy2 hj
    have hy0 : y = 0 := (mul_eq_zero.mp hy2).resolve_left two_ne_zero
    have hw0 : (![u, v, x] : Fin 3 → AlgebraicClosure ℚ) = 0 := hs ![u, v, x] hj
    exact ⟨congrFun hw0 0, congrFun hw0 1, congrFun hw0 2, hy0⟩
  · intro hjac w hj
    have he := weighted_euler_branchPoly hg hh (w 0) (w 1) (w 2)
    have hw_eta : ![w 0, w 1, w 2] = w := by ext i; fin_cases i <;> rfl
    rw [hw_eta, hj 0, hj 1, hj 2, mul_zero, mul_zero, mul_zero, add_zero, add_zero] at he
    have hF0 : polyValue (branchPoly g h) w = 0 :=
      (mul_eq_zero.mp he.symm).resolve_left (by norm_num)
    have h0 := hjac (w 0) (w 1) (w 2) 0 (by rw [hw_eta, hF0]; ring) (by ring)
      (by rwa [hw_eta])
    ext i; fin_cases i
    · exact h0.1
    · exact h0.2.1
    · exact h0.2.2.1

/-! ## Weighted Nullstellensatz loss with archimedean radius `1 / 4` -/

lemma smoothDP1_loss {g h : BinaryForm} (hs : SmoothDP1 g h) :
    ∃ e : Place ℚ → ℝ, Light e ∧ (∀ v, 0 ≤ e v) ∧
      ∀ (v : Place ℚ) (u : Fin 3 → ℚ), UnitBox v u →
        (∃ r : Fin 3, exp (-arch v (log 4)) ≤ v.abv (u r)) →
        ∃ j : Fin 3, exp (-e v) ≤ v.abv (polyValue (pderiv j (branchPoly g h)) u) := by
  choose k hk using hs.coordinate
  choose C hC hc using fun r => ideal_bound _ (hk r)
  let e (v : Place ℚ) : ℝ :=
    (∑ r : Fin 3, |C r v|) + arch v (∑ r : Fin 3, (k r : ℝ) * log 4)
  have hl : Light e :=
    (light_sum (f := fun r v => |C r v|) (fun r _ => (hC r).abs)).add (light_arch _)
  have hnn (v : Place ℚ) : 0 ≤ e v := by
    refine add_nonneg (sum_nonneg fun _ _ => abs_nonneg _) ?_
    have hk_nn : 0 ≤ ∑ r : Fin 3, (k r : ℝ) * log 4 :=
      sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (log_nonneg (by norm_num))
    cases v with
    | inf _ => rw [arch_eq (by simp [Place.IsInf])]; exact hk_nn
    | fin _ => rw [arch_eq_zero (by simp [Place.IsInf])]
  refine ⟨e, hl, hnn, ?_⟩
  rintro v u hu ⟨r, hr⟩
  have hne : (univ : Finset (Fin 3)).Nonempty := ⟨r, mem_univ r⟩
  obtain ⟨j, _, hj⟩ := exists_max_image univ
    (fun i => v.abv (polyValue (pderiv i (branchPoly g h)) u)) hne
  refine ⟨j, ?_⟩
  by_contra! hlt
  let a := (v.abv (polyValue (pderiv j (branchPoly g h)) u) + exp (-e v)) / 2
  have hp : 0 < a := by
    have := v.abv.nonneg (polyValue (pderiv j (branchPoly g h)) u)
    unfold a; positivity
  have ha : a < exp (-e v) := by unfold a; linarith
  have hh := hc r v u hu (log a) (fun i => by
    rw [exp_log hp]
    exact (hj i (mem_univ _)).trans (by unfold a; linarith))
  rw [map_pow, eval_X, map_pow] at hh
  have hr_pow : exp (-(k r : ℝ) * arch v (log 4)) ≤ v.abv (u r) ^ k r := by
    have h1 : exp (-arch v (log 4)) ^ k r ≤ v.abv (u r) ^ k r :=
      pow_le_pow_left₀ (exp_pos _).le hr (k r)
    rwa [← exp_nat_mul, show (k r : ℝ) * -arch v (log 4) = -(k r : ℝ) * arch v (log 4) by ring]
      at h1
  have hle_exp : -(k r : ℝ) * arch v (log 4) ≤ C r v + log a :=
    exp_le_exp.mp (hr_pow.trans hh)
  have hCr : C r v ≤ ∑ i : Fin 3, |C i v| :=
    (le_abs_self _).trans (single_le_sum (f := fun i => |C i v|) (fun _ _ => abs_nonneg _)
      (mem_univ r))
  have hkr : (k r : ℝ) * arch v (log 4) ≤ arch v (∑ i : Fin 3, (k i : ℝ) * log 4) := by
    cases v with
    | inf _ =>
      rw [arch_eq (by simp [Place.IsInf]), arch_eq (by simp [Place.IsInf])]
      exact single_le_sum (f := fun i : Fin 3 => (k i : ℝ) * log 4)
        (fun _ _ => mul_nonneg (Nat.cast_nonneg _) (log_nonneg (by norm_num))) (mem_univ r)
    | fin _ =>
      rw [arch_eq_zero (by simp [Place.IsInf]), arch_eq_zero (by simp [Place.IsInf]), mul_zero]
  have hlog_lt : log a < -e v := (log_lt_iff_lt_exp hp).mpr ha
  dsimp [e] at hlog_lt
  linarith

/-! ## Coefficient envelope and `y`-coordinate height growth -/

def dp1SumCoeff (g h : BinaryForm) : ℕ :=
  2 + (∑ m ∈ g.support, (g.coeff m).natAbs) + (∑ m ∈ h.support, (h.coeff m).natAbs)

lemma dp1SumCoeff_pos (g h : BinaryForm) : 1 ≤ dp1SumCoeff g h := by
  unfold dp1SumCoeff; omega

lemma eval_binary_natAbs_le {P : BinaryForm} {n M : ℕ} (hP : P.IsHomogeneous n)
    {u v : ℤ} (hu : u.natAbs ≤ M) (hv : v.natAbs ≤ M) :
    (eval ![u, v] P).natAbs ≤ (∑ m ∈ P.support, (P.coeff m).natAbs) * M ^ n := by
  conv_lhs => rw [P.as_sum, map_sum]
  refine (Int.natAbs_sum_le _ _).trans ?_
  rw [sum_mul]
  refine sum_le_sum fun m hm => ?_
  rw [eval_monomial, Int.natAbs_mul]
  refine Nat.mul_le_mul_left _ ?_
  have hdeg : m 0 + m 1 = n := by
    have hd := hP.degree_eq_sum_deg_support hm
    rw [sum_subset (subset_univ m.support) (fun i _ hi => Finsupp.notMem_support_iff.mp hi),
      Fin.sum_univ_two] at hd
    exact hd.symm
  rw [Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two,
    Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow]
  calc
    u.natAbs ^ m 0 * v.natAbs ^ m 1 ≤ M ^ m 0 * M ^ m 1 := by gcongr
    _ = M ^ n := by rw [← pow_add, hdeg]

lemma eval_branchPoly_natAbs_le {g h : BinaryForm}
    (hg : g.IsHomogeneous 4) (hh : h.IsHomogeneous 6)
    {M : ℕ} {p : DP1Point} (hb : WeightedSmallDP1 M p) :
    (eval ![p 0, p 1, p 2] (branchPoly g h)).natAbs ≤ dp1SumCoeff g h * M ^ 6 := by
  rw [show eval ![p 0, p 1, p 2] (branchPoly g h) =
      (p 2) ^ 3 + eval ![p 0, p 1] g * (p 2) + eval ![p 0, p 1] h by
    simp [branchPoly, eval_liftBinary]]
  refine (Int.natAbs_add_le _ _).trans ((Nat.add_le_add_right (Int.natAbs_add_le _ _) _).trans ?_)
  rw [Int.natAbs_pow, Int.natAbs_mul]
  have hx3 : (p 2).natAbs ^ 3 ≤ M ^ 6 := by
    calc (p 2).natAbs ^ 3 ≤ (M ^ 2) ^ 3 := Nat.pow_le_pow_left hb.2.2 3
      _ = M ^ 6 := by ring
  have hgx : (eval ![p 0, p 1] g).natAbs * (p 2).natAbs ≤
      (∑ m ∈ g.support, (g.coeff m).natAbs) * M ^ 6 := by
    calc (eval ![p 0, p 1] g).natAbs * (p 2).natAbs
        ≤ ((∑ m ∈ g.support, (g.coeff m).natAbs) * M ^ 4) * M ^ 2 :=
          Nat.mul_le_mul (eval_binary_natAbs_le hg hb.1 hb.2.1) hb.2.2
      _ = (∑ m ∈ g.support, (g.coeff m).natAbs) * M ^ 6 := by ring
  have hh6 := eval_binary_natAbs_le hh hb.1 hb.2.1
  unfold dp1SumCoeff
  calc
    (p 2).natAbs ^ 3 + (eval ![p 0, p 1] g).natAbs * (p 2).natAbs + (eval ![p 0, p 1] h).natAbs
        ≤ M ^ 6 + (∑ m ∈ g.support, (g.coeff m).natAbs) * M ^ 6 +
            (∑ m ∈ h.support, (h.coeff m).natAbs) * M ^ 6 :=
          Nat.add_le_add (Nat.add_le_add hx3 hgx) hh6
    _ ≤ (2 + (∑ m ∈ g.support, (g.coeff m).natAbs) +
          (∑ m ∈ h.support, (h.coeff m).natAbs)) * M ^ 6 := by ring_nf; omega

lemma y_dp1_natAbs_le {g h : BinaryForm}
    (hg : g.IsHomogeneous 4) (hh : h.IsHomogeneous 6)
    {M : ℕ} {p : DP1Point} (hb : WeightedSmallDP1 M p) (hs : OnDP1 g h p) :
    (p 3).natAbs ≤ dp1SumCoeff g h * M ^ 3 := by
  suffices ((p 3).natAbs) ^ 2 ≤ (dp1SumCoeff g h * M ^ 3) ^ 2 from
    (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp this
  rw [← Int.natAbs_pow, hs]
  refine (eval_branchPoly_natAbs_le hg hh hb).trans ?_
  have hc : 1 ≤ dp1SumCoeff g h := dp1SumCoeff_pos g h
  calc
    dp1SumCoeff g h * M ^ 6 ≤ dp1SumCoeff g h * dp1SumCoeff g h * M ^ 6 := by
      refine Nat.mul_le_mul_right _ ?_
      simpa using Nat.mul_le_mul_left (dp1SumCoeff g h) hc
    _ = (dp1SumCoeff g h * M ^ 3) ^ 2 := by ring

lemma branchPoly_unitBox_inf_le (g h : BinaryForm)
    (hg : g.IsHomogeneous 4) (hh : h.IsHomogeneous 6)
    (w : InfinitePlace ℚ) {u : Fin 3 → ℚ} (hu : UnitBox (.inf w) u) :
    (Place.inf w).abv (polyValue (branchPoly g h) u) ≤ (dp1SumCoeff g h : ℝ) := by
  have habv (i : Fin 3) : |(u i : ℝ)| ≤ 1 := by
    rw [← at_infinity w (u i)]
    exact hu i
  have hbin : ∀ (P : BinaryForm) (n : ℕ), P.IsHomogeneous n →
      |((polyValue P ![u 0, u 1] : ℚ) : ℝ)| ≤ ∑ m ∈ P.support, ((P.coeff m).natAbs : ℝ) := by
    intro P n _
    have hsum : polyValue P ![u 0, u 1] =
        ∑ m ∈ P.support, ((MvPolynomial.coeff m P : ℤ) : ℚ) * ((u 0) ^ m 0 * (u 1) ^ m 1) := by
      unfold polyValue
      conv_lhs => arg 2; arg 2; rw [P.as_sum]
      simp only [map_sum, map_monomial, eval_monomial]
      refine sum_congr rfl fun m _ => ?_
      rw [Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
      rfl
    rw [hsum, Rat.cast_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m _ => ?_)
    simp only [Rat.cast_mul, Rat.cast_intCast, Rat.cast_pow, abs_mul, abs_pow]
    have hcoeff : |((MvPolynomial.coeff m P : ℤ) : ℝ)| = ((P.coeff m).natAbs : ℝ) := by
      rw [← Int.cast_abs, ← Nat.cast_natAbs]
    rw [hcoeff]
    have hp0 : |(u 0 : ℝ)| ^ m 0 ≤ 1 := pow_le_one₀ (abs_nonneg _) (habv 0)
    have hp1 : |(u 1 : ℝ)| ^ m 1 ≤ 1 := pow_le_one₀ (abs_nonneg _) (habv 1)
    calc ((P.coeff m).natAbs : ℝ) * (|(u 0 : ℝ)| ^ m 0 * |(u 1 : ℝ)| ^ m 1)
        ≤ ((P.coeff m).natAbs : ℝ) * (1 * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hp0 hp1 (by positivity) zero_le_one)
            (Nat.cast_nonneg _)
      _ = ((P.coeff m).natAbs : ℝ) := by ring
  rw [at_infinity, polyValue_branchPoly]
  let G : ℝ := ((polyValue g ![u 0, u 1] : ℚ) : ℝ)
  let H : ℝ := ((polyValue h ![u 0, u 1] : ℚ) : ℝ)
  have hcast_eq :
      ((u 2 ^ 3 + polyValue g ![u 0, u 1] * u 2 + polyValue h ![u 0, u 1] : ℚ) : ℝ) =
        (u 2 : ℝ) ^ 3 + G * (u 2 : ℝ) + H := by
    dsimp [G, H]; push_cast; rfl
  rw [hcast_eq]
  have h1 : |(u 2 : ℝ) ^ 3| ≤ 1 := by
    rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (habv 2)
  have h2 : |G * (u 2 : ℝ)| ≤
      ∑ m ∈ g.support, ((g.coeff m).natAbs : ℝ) := by
    rw [abs_mul]
    calc |G| * |(u 2 : ℝ)|
        ≤ (∑ m ∈ g.support, ((g.coeff m).natAbs : ℝ)) * 1 :=
          mul_le_mul (hbin g 4 hg) (habv 2) (abs_nonneg _)
            (sum_nonneg fun _ _ => Nat.cast_nonneg _)
      _ = ∑ m ∈ g.support, ((g.coeff m).natAbs : ℝ) := mul_one _
  have h3 : |H| ≤ ∑ m ∈ h.support, ((h.coeff m).natAbs : ℝ) := hbin h 6 hh
  calc |(u 2 : ℝ) ^ 3 + G * (u 2 : ℝ) + H|
      ≤ |(u 2 : ℝ) ^ 3 + G * (u 2 : ℝ)| + |H| := abs_add_le _ _
    _ ≤ (|(u 2 : ℝ) ^ 3| + |G * (u 2 : ℝ)|) + |H| :=
          add_le_add (abs_add_le _ _) le_rfl
    _ ≤ 1 + (∑ m ∈ g.support, ((g.coeff m).natAbs : ℝ)) +
          (∑ m ∈ h.support, ((h.coeff m).natAbs : ℝ)) := add_le_add (add_le_add h1 h2) h3
    _ ≤ (dp1SumCoeff g h : ℝ) := by unfold dp1SumCoeff; push_cast; linarith

/-! ## Weighted-primitive normalization (`gcd(|u|, |v|, |x|) = 1`) and `u ↔ v` symmetry -/

def WeightedEquivDP1 (p q : DP1Point) : Prop :=
  ∃ c : ℚ, c ≠ 0 ∧
    (p 0 : ℚ) = c * (q 0 : ℚ) ∧
    (p 1 : ℚ) = c * (q 1 : ℚ) ∧
    (p 2 : ℚ) = c ^ 2 * (q 2 : ℚ) ∧
    (p 3 : ℚ) = c ^ 3 * (q 3 : ℚ)

lemma WeightedEquivDP1.refl (p : DP1Point) : WeightedEquivDP1 p p :=
  ⟨1, one_ne_zero, by simp, by simp, by simp, by simp⟩

lemma WeightedEquivDP1.symm {p q : DP1Point} (h : WeightedEquivDP1 p q) :
    WeightedEquivDP1 q p := by
  obtain ⟨c, hc, h0, h1, h2, h3⟩ := h
  refine ⟨c⁻¹, inv_ne_zero hc, ?_, ?_, ?_, ?_⟩
  · rw [h0, inv_mul_cancel_left₀ hc]
  · rw [h1, inv_mul_cancel_left₀ hc]
  · rw [h2, inv_pow, inv_mul_cancel_left₀ (pow_ne_zero 2 hc)]
  · rw [h3, inv_pow, inv_mul_cancel_left₀ (pow_ne_zero 3 hc)]

lemma WeightedEquivDP1.trans {p q r : DP1Point}
    (h1 : WeightedEquivDP1 p q) (h2 : WeightedEquivDP1 q r) :
    WeightedEquivDP1 p r := by
  obtain ⟨c₁, hc₁, a0, a1, a2, a3⟩ := h1
  obtain ⟨c₂, hc₂, b0, b1, b2, b3⟩ := h2
  refine ⟨c₁ * c₂, mul_ne_zero hc₁ hc₂, ?_, ?_, ?_, ?_⟩
  · rw [a0, b0]; ring
  · rw [a1, b1]; ring
  · rw [a2, b2]; ring
  · rw [a3, b3]; ring

private lemma eval_int_eq_polyValue_rat {σ : Type} (P : MvPolynomial σ ℤ) (w : σ → ℤ) :
    (eval w P : ℚ) = polyValue P (fun i => (w i : ℚ)) := by
  unfold polyValue
  have hfn : (Int.castRingHom ℚ ∘ w) = fun i => (w i : ℚ) := by ext i; rfl
  rw [← hfn]
  exact map_eval (Int.castRingHom ℚ) w P

lemma WeightedEquivDP1.onDP1_iff {g h : BinaryForm}
    (hg : g.IsHomogeneous 4) (hh : h.IsHomogeneous 6)
    {p q : DP1Point} (heq : WeightedEquivDP1 p q) :
    OnDP1 g h p ↔ OnDP1 g h q := by
  suffices ∀ {a b : DP1Point}, WeightedEquivDP1 a b → OnDP1 g h b → OnDP1 g h a from
    ⟨this heq.symm, this heq⟩
  intro a b ⟨c, _, h0, h1, h2, h3⟩ hb
  rw [OnDP1] at hb ⊢
  suffices ((a 3 : ℚ) ^ 2) = (eval ![a 0, a 1, a 2] (branchPoly g h) : ℚ) by
    exact_mod_cast this
  rw [eval_int_eq_polyValue_rat,
    show (fun i : Fin 3 => (![a 0, a 1, a 2] i : ℚ)) =
      ![c * (b 0 : ℚ), c * (b 1 : ℚ), c ^ 2 * (b 2 : ℚ)] by
        ext i; fin_cases i <;> simp [h0, h1, h2],
    branchPoly_weighted_scale hg hh,
    show ![(b 0 : ℚ), (b 1 : ℚ), (b 2 : ℚ)] =
      (fun i : Fin 3 => (![b 0, b 1, b 2] i : ℚ)) by ext i; fin_cases i <;> rfl,
    ← eval_int_eq_polyValue_rat, ← hb, h3]
  push_cast; ring

lemma WeightedEquivDP1.offAccumulating_iff {g h : BinaryForm}
    (hg : g.IsHomogeneous 4) (hh : h.IsHomogeneous 6)
    {p q : DP1Point} (heq : WeightedEquivDP1 p q) :
    OffAccumulatingDP1 g h p ↔ OffAccumulatingDP1 g h q := by
  suffices ∀ {a b : DP1Point}, WeightedEquivDP1 a b →
      OffAccumulatingDP1 g h a → OffAccumulatingDP1 g h b from
    ⟨this heq, this heq.symm⟩
  intro a b ⟨c, hc, h0, h1, h2, h3⟩ ⟨hno_exc, hno_sing⟩
  refine ⟨fun ⟨A₂, B₃, hA₂, hB₃, hid, hx_b, hy_b⟩ => hno_exc ⟨A₂, B₃, hA₂, hB₃, hid, ?_, ?_⟩,
    fun huv hdiscr => ?_⟩
  · rw [h0, h1, h2, show ![c * (b 0 : ℚ), c * (b 1 : ℚ)] =
        fun i : Fin 2 => c * (![(b 0 : ℚ), (b 1 : ℚ)] i) by ext i; fin_cases i <;> rfl,
      scale_eval hA₂, hx_b]
  · rw [h0, h1, h3, show ![c * (b 0 : ℚ), c * (b 1 : ℚ)] =
        fun i : Fin 2 => c * (![(b 0 : ℚ), (b 1 : ℚ)] i) by ext i; fin_cases i <;> rfl,
      scale_eval hB₃, hy_b]
  · have ha_uv : a 0 ≠ 0 ∨ a 1 ≠ 0 := by
      rcases huv with hb0 | hb1
      · left; intro ha0; rw [ha0, Int.cast_zero] at h0
        exact hb0 (by exact_mod_cast (mul_eq_zero.mp h0.symm).resolve_left hc)
      · right; intro ha1; rw [ha1, Int.cast_zero] at h1
        exact hb1 (by exact_mod_cast (mul_eq_zero.mp h1.symm).resolve_left hc)
    apply hno_sing ha_uv
    suffices (fibreDiscr g h (a 0) (a 1) : ℚ) = 0 by exact_mod_cast this
    have hbin_q : ∀ (P : BinaryForm) (n : ℕ), P.IsHomogeneous n →
        (eval ![a 0, a 1] P : ℚ) = c ^ n * (eval ![b 0, b 1] P : ℚ) := by
      intro P n hP
      have hc1 : ∀ u v : ℤ, (eval ![u, v] P : ℚ) = polyValue P ![(u : ℚ), (v : ℚ)] := by
        intro u v
        rw [eval_int_eq_polyValue_rat]
        congr 1; ext i; fin_cases i <;> rfl
      rw [hc1, hc1, h0, h1, polyValue_binary_scale hP]
    simp only [fibreDiscr, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat,
      hbin_q g 4 hg, hbin_q h 6 hh]
    have hd_q : (fibreDiscr g h (b 0) (b 1) : ℚ) = 0 := by exact_mod_cast hdiscr
    simp only [fibreDiscr, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat] at hd_q
    linear_combination c ^ 12 * hd_q

private lemma eval_zero_binary {P : BinaryForm} {n : ℕ} (hn : 0 < n) (hP : P.IsHomogeneous n) :
    eval ![(0 : ℤ), 0] P = 0 := by
  have hs := scale_eval hP ![(0 : ℤ), 0] 0
  have hv : (fun i : Fin 2 => (0 : ℤ) * (![(0 : ℤ), 0] i)) = ![(0 : ℤ), 0] := by
    ext i; fin_cases i <;> simp
  rwa [hv, zero_pow hn.ne', zero_mul] at hs

private def maxBaseCoord (p : DP1Point) : ℕ :=
  max (max (p 0).natAbs (p 1).natAbs) (p 2).natAbs

private lemma maxBaseCoord_pos_of_onDP1 {g h : BinaryForm}
    (hg : g.IsHomogeneous 4) (hh : h.IsHomogeneous 6)
    {p : DP1Point} (hp : p ≠ 0) (hs : OnDP1 g h p) :
    1 ≤ maxBaseCoord p := by
  by_contra! h0
  have hp0 : p 0 = 0 := Int.natAbs_eq_zero.mp (by unfold maxBaseCoord at h0; omega)
  have hp1 : p 1 = 0 := Int.natAbs_eq_zero.mp (by unfold maxBaseCoord at h0; omega)
  have hp2 : p 2 = 0 := Int.natAbs_eq_zero.mp (by unfold maxBaseCoord at h0; omega)
  have hg0 : eval ![(0 : ℤ), 0] g = 0 := eval_zero_binary (by decide) hg
  have hh0 : eval ![(0 : ℤ), 0] h = 0 := eval_zero_binary (by decide) hh
  have hy2 : (p 3) ^ 2 = 0 := by
    rw [(onDP1_iff g h p).mp hs, hp0, hp1, hp2, hg0, hh0]
    ring
  have hp3 : p 3 = 0 := sq_eq_zero_iff.mp hy2
  apply hp
  ext i; fin_cases i <;> assumption

private def weightedDivSet (p : DP1Point) : Finset ℕ :=
  (Finset.Icc 1 (max 1 (maxBaseCoord p))).filter fun d =>
    (d : ℤ) ∣ p 0 ∧ (d : ℤ) ∣ p 1 ∧ ((d : ℤ) ^ 2) ∣ p 2 ∧ ((d : ℤ) ^ 3) ∣ p 3

private lemma one_mem_weightedDivSet (p : DP1Point) : 1 ∈ weightedDivSet p := by
  simp [weightedDivSet]

private def maxWeightedDiv (p : DP1Point) : ℕ :=
  (weightedDivSet p).max' ⟨1, one_mem_weightedDivSet p⟩

private def primDP1 (p : DP1Point) : DP1Point :=
  let d : ℤ := (maxWeightedDiv p : ℤ)
  ![p 0 / d, p 1 / d, p 2 / (d ^ 2), p 3 / (d ^ 3)]

private def signNormDP1 (q : DP1Point) : DP1Point :=
  if q 1 < 0 then ![-q 0, -q 1, q 2, -q 3]
  else if q 1 = 0 ∧ q 0 < 0 then ![-q 0, -q 1, q 2, -q 3]
  else if q 1 = 0 ∧ q 0 = 0 ∧ q 3 < 0 then ![q 0, q 1, q 2, -q 3]
  else q

/-- Canonical weighted-primitive sign-normalized representative in `ℙ(1, 1, 2, 3)(ℚ)`. -/
def normalizeDP1 (p : DP1Point) : DP1Point :=
  signNormDP1 (primDP1 p)

private lemma int_prime_sq_dvd_of_cube_dvd_sq {q : ℕ} (hq : q.Prime) {y : ℤ}
    (h : (q : ℤ) ^ 3 ∣ y ^ 2) : (q : ℤ) ^ 2 ∣ y := by
  have hqp : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
  have hq_y2 : (q : ℤ) ∣ y ^ 2 := dvd_trans ⟨(q : ℤ) ^ 2, by ring⟩ h
  obtain ⟨z, rfl⟩ := hqp.dvd_of_dvd_pow hq_y2
  obtain ⟨w, hw⟩ := h
  have hq_z2 : (q : ℤ) ∣ z ^ 2 := ⟨w, by
    apply mul_left_cancel₀ (pow_ne_zero 2 hqp.ne_zero)
    linear_combination hw⟩
  obtain ⟨t, rfl⟩ := hqp.dvd_of_dvd_pow hq_z2
  exact ⟨t, by ring⟩

private lemma int_prime_sq_dvd_of_fourth_dvd_cube {q : ℕ} (hq : q.Prime) {x : ℤ}
    (h : (q : ℤ) ^ 4 ∣ x ^ 3) : (q : ℤ) ^ 2 ∣ x := by
  have hqp : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
  have hq_x3 : (q : ℤ) ∣ x ^ 3 := dvd_trans ⟨(q : ℤ) ^ 3, by ring⟩ h
  obtain ⟨z, rfl⟩ := hqp.dvd_of_dvd_pow hq_x3
  obtain ⟨w, hw⟩ := h
  have hq_z3 : (q : ℤ) ∣ z ^ 3 := ⟨w, by
    apply mul_left_cancel₀ (pow_ne_zero 3 hqp.ne_zero)
    linear_combination hw⟩
  obtain ⟨t, rfl⟩ := hqp.dvd_of_dvd_pow hq_z3
  exact ⟨t, by ring⟩

private lemma int_prime_cube_dvd_of_sixth_dvd_sq {q : ℕ} (hq : q.Prime) {y : ℤ}
    (h : (q : ℤ) ^ 6 ∣ y ^ 2) : (q : ℤ) ^ 3 ∣ y := by
  have hqp : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
  obtain ⟨z, rfl⟩ := int_prime_sq_dvd_of_cube_dvd_sq hq (dvd_trans ⟨(q : ℤ) ^ 3, by ring⟩ h)
  obtain ⟨w, hw⟩ := h
  have hq2_z2 : (q : ℤ) ∣ z ^ 2 := ⟨(q : ℤ) * w, by
    apply mul_left_cancel₀ (pow_ne_zero 4 hqp.ne_zero)
    linear_combination hw⟩
  obtain ⟨t, rfl⟩ := hqp.dvd_of_dvd_pow hq2_z2
  exact ⟨t, by ring⟩

private lemma binary_dvd_of_dvd {P : BinaryForm} {n : ℕ} (hP : P.IsHomogeneous n)
    {d u v : ℤ} (hu : d ∣ u) (hv : d ∣ v) : d ^ n ∣ eval ![u, v] P := by
  obtain ⟨u', rfl⟩ := hu
  obtain ⟨v', rfl⟩ := hv
  have hvec : ![d * u', d * v'] = fun i : Fin 2 => d * (![u', v'] i) := by
    ext i; fin_cases i <;> rfl
  rw [hvec, scale_eval hP]
  exact dvd_mul_right _ _

lemma normalizeDP1_spec {g h : BinaryForm}
    (hg : g.IsHomogeneous 4) (hh : h.IsHomogeneous 6)
    {p : DP1Point} (hp : p ≠ 0) (hs : OnDP1 g h p) :
    WeightedEquivDP1 (normalizeDP1 p) p ∧
      OnDP1 g h (normalizeDP1 p) ∧
      (∀ B : ℕ, WeightedSmallDP1 B p → WeightedSmallDP1 B (normalizeDP1 p)) ∧
      (OffAccumulatingDP1 g h p → OffAccumulatingDP1 g h (normalizeDP1 p)) ∧
      IsPrimitiveDP1 (normalizeDP1 p) ∧
      normalizeDP1 p ≠ 0 ∧
      (normalizeDP1 p 1 ≠ 0 → 0 < normalizeDP1 p 1) ∧
      (normalizeDP1 p 1 = 0 → normalizeDP1 p 0 ≠ 0 → 0 < normalizeDP1 p 0) := by
  let d : ℕ := maxWeightedDiv p
  have hd_mem : d ∈ weightedDivSet p := max'_mem (weightedDivSet p) ⟨1, one_mem_weightedDivSet p⟩
  obtain ⟨hd_range, hd0, hd1, hd2, hd3⟩ := mem_filter.mp hd_mem
  have hd_pos : 1 ≤ d := (mem_Icc.mp hd_range).1
  have hdZ_ne : (d : ℤ) ≠ 0 := by positivity
  have hdQ_ne : (d : ℚ) ≠ 0 := by positivity
  obtain ⟨u₁, hu₁⟩ := hd0
  obtain ⟨v₁, hv₁⟩ := hd1
  obtain ⟨x₁, hx₁⟩ := hd2
  obtain ⟨y₁, hy₁⟩ := hd3
  have hprim_eq : primDP1 p = ![u₁, v₁, x₁, y₁] := by
    ext i; fin_cases i
    · change p 0 / (d : ℤ) = u₁; rw [hu₁, Int.mul_ediv_cancel_left _ hdZ_ne]
    · change p 1 / (d : ℤ) = v₁; rw [hv₁, Int.mul_ediv_cancel_left _ hdZ_ne]
    · change p 2 / ((d : ℤ) ^ 2) = x₁; rw [hx₁, Int.mul_ediv_cancel_left _ (pow_ne_zero 2 hdZ_ne)]
    · change p 3 / ((d : ℤ) ^ 3) = y₁; rw [hy₁, Int.mul_ediv_cancel_left _ (pow_ne_zero 3 hdZ_ne)]
  have hprim_equiv : WeightedEquivDP1 (primDP1 p) p := by
    rw [hprim_eq]
    refine ⟨(d : ℚ)⁻¹, inv_ne_zero hdQ_ne, ?_, ?_, ?_, ?_⟩
    · rw [hu₁]; push_cast; field_simp
    · rw [hv₁]; push_cast; field_simp
    · rw [hx₁]; push_cast; field_simp
    · rw [hy₁]; push_cast; field_simp
  have hsign_equiv (q : DP1Point) : WeightedEquivDP1 (signNormDP1 q) q := by
    unfold signNormDP1
    split_ifs with h1 h2 h3
    · refine ⟨-1, by norm_num, by simp, by simp, by simp, by simp; ring⟩
    · refine ⟨-1, by norm_num, by simp, by simp, by simp, by simp; ring⟩
    · refine ⟨-1, by norm_num, by simp [h3.2.1], by simp [h3.1], by simp, by simp; ring⟩
    · exact WeightedEquivDP1.refl q
  have hequiv : WeightedEquivDP1 (normalizeDP1 p) p :=
    (hsign_equiv (primDP1 p)).trans hprim_equiv
  have hon : OnDP1 g h (normalizeDP1 p) := (hequiv.onDP1_iff hg hh).mpr hs
  have hon_prim : OnDP1 g h (primDP1 p) := (hprim_equiv.onDP1_iff hg hh).mpr hs
  have hsmall_imp (B : ℕ) : WeightedSmallDP1 B p → WeightedSmallDP1 B (normalizeDP1 p) := by
    intro hsm
    have habs0 (q : DP1Point) : (signNormDP1 q 0).natAbs = (q 0).natAbs := by
      unfold signNormDP1; split_ifs <;> simp
    have habs1 (q : DP1Point) : (signNormDP1 q 1).natAbs = (q 1).natAbs := by
      unfold signNormDP1; split_ifs <;> simp
    have habs2 (q : DP1Point) : (signNormDP1 q 2).natAbs = (q 2).natAbs := by
      unfold signNormDP1; split_ifs <;> simp
    refine ⟨?_, ?_, ?_⟩
    · rw [normalizeDP1, habs0, hprim_eq]
      have : (p 0).natAbs = d * u₁.natAbs := by rw [hu₁, Int.natAbs_mul, Int.natAbs_natCast]
      exact (Nat.le_mul_of_pos_left _ hd_pos).trans (this ▸ hsm.1)
    · rw [normalizeDP1, habs1, hprim_eq]
      have : (p 1).natAbs = d * v₁.natAbs := by rw [hv₁, Int.natAbs_mul, Int.natAbs_natCast]
      exact (Nat.le_mul_of_pos_left _ hd_pos).trans (this ▸ hsm.2.1)
    · rw [normalizeDP1, habs2, hprim_eq]
      have : (p 2).natAbs = d ^ 2 * x₁.natAbs := by
        rw [hx₁, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
      exact (Nat.le_mul_of_pos_left _ (by positivity : 0 < d ^ 2)).trans (this ▸ hsm.2.2)
  have hprim_cop : IsPrimitiveDP1 (primDP1 p) := by
    rw [IsPrimitiveDP1, hprim_eq]
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    by_contra hne1
    obtain ⟨q, hq_pr, hq_dvd⟩ := Nat.exists_prime_and_dvd hne1
    have hq_uv : q ∣ Nat.gcd u₁.natAbs v₁.natAbs := dvd_trans hq_dvd (Nat.gcd_dvd_left _ _)
    have hq_x : (q : ℤ) ∣ x₁ := Int.natCast_dvd.mpr (dvd_trans hq_dvd (Nat.gcd_dvd_right _ _))
    have hq_u : (q : ℤ) ∣ u₁ := Int.natCast_dvd.mpr (dvd_trans hq_uv (Nat.gcd_dvd_left _ _))
    have hq_v : (q : ℤ) ∣ v₁ := Int.natCast_dvd.mpr (dvd_trans hq_uv (Nat.gcd_dvd_right _ _))
    have hsurf : y₁ ^ 2 = x₁ ^ 3 + eval ![u₁, v₁] g * x₁ + eval ![u₁, v₁] h := by
      have h1 := (onDP1_iff g h (primDP1 p)).mp hon_prim
      simpa [hprim_eq] using h1
    have hqg4 : (q : ℤ) ^ 4 ∣ eval ![u₁, v₁] g := binary_dvd_of_dvd hg hq_u hq_v
    have hqh6 : (q : ℤ) ^ 6 ∣ eval ![u₁, v₁] h := binary_dvd_of_dvd hh hq_u hq_v
    have hq3_y2 : (q : ℤ) ^ 3 ∣ y₁ ^ 2 := by
      rw [hsurf]
      refine dvd_add (dvd_add (pow_dvd_pow_of_dvd hq_x 3) ?_)
        (dvd_trans ⟨(q : ℤ) ^ 3, by ring⟩ hqh6)
      exact dvd_trans ⟨(q : ℤ) ^ 2, by ring⟩ (mul_dvd_mul hqg4 hq_x)
    have hq2_y : (q : ℤ) ^ 2 ∣ y₁ := int_prime_sq_dvd_of_cube_dvd_sq hq_pr hq3_y2
    have hq4_x3 : (q : ℤ) ^ 4 ∣ x₁ ^ 3 := by
      have hx3_eq : x₁ ^ 3 = y₁ ^ 2 - eval ![u₁, v₁] g * x₁ - eval ![u₁, v₁] h := by
        linear_combination -hsurf
      rw [hx3_eq]
      refine dvd_sub (dvd_sub ?_ ?_) (dvd_trans ⟨(q : ℤ) ^ 2, by ring⟩ hqh6)
      · obtain ⟨t, rfl⟩ := hq2_y; exact ⟨t ^ 2, by ring⟩
      · exact dvd_trans ⟨(q : ℤ), by ring⟩ (mul_dvd_mul hqg4 hq_x)
    have hq2_x : (q : ℤ) ^ 2 ∣ x₁ := int_prime_sq_dvd_of_fourth_dvd_cube hq_pr hq4_x3
    have hq6_y2 : (q : ℤ) ^ 6 ∣ y₁ ^ 2 := by
      rw [hsurf]
      have hmid : (q : ℤ) ^ 6 ∣ eval ![u₁, v₁] g * x₁ := by
        rw [show (q : ℤ) ^ 6 = (q : ℤ) ^ 4 * (q : ℤ) ^ 2 by ring]
        exact mul_dvd_mul hqg4 hq2_x
      refine dvd_add (dvd_add ?_ hmid) hqh6
      obtain ⟨t, rfl⟩ := hq2_x; exact ⟨t ^ 3, by ring⟩
    have hq3_y : (q : ℤ) ^ 3 ∣ y₁ := int_prime_cube_dvd_of_sixth_dvd_sq hq_pr hq6_y2
    have hd'_mem : d * q ∈ weightedDivSet p := by
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hd_pos hq_pr.pos, ?_⟩, ?_, ?_, ?_, ?_⟩
      · refine le_trans ?_ (le_max_right 1 (maxBaseCoord p))
        have hmc : 1 ≤ maxBaseCoord p := maxBaseCoord_pos_of_onDP1 hg hh hp hs
        by_cases hu0 : p 0 ≠ 0
        · obtain ⟨k, hk⟩ := hq_u
          have hp0_eq : (p 0).natAbs = (d * q) * k.natAbs := by
            rw [hu₁, hk, show (d : ℤ) * ((q : ℤ) * k) = ((d * q : ℕ) : ℤ) * k by push_cast; ring,
              Int.natAbs_mul, Int.natAbs_natCast]
          have hk_pos : 0 < k.natAbs := Int.natAbs_pos.mpr fun hk0 => hu0 (by
            rw [hu₁, hk, hk0]; ring)
          exact (Nat.le_mul_of_pos_right _ hk_pos).trans
            (hp0_eq ▸ (le_max_left _ _ |>.trans (le_max_left _ _)))
        · push Not at hu0
          by_cases hv0 : p 1 ≠ 0
          · obtain ⟨k, hk⟩ := hq_v
            have hp1_eq : (p 1).natAbs = (d * q) * k.natAbs := by
              rw [hv₁, hk, show (d : ℤ) * ((q : ℤ) * k) = ((d * q : ℕ) : ℤ) * k by push_cast; ring,
                Int.natAbs_mul, Int.natAbs_natCast]
            have hk_pos : 0 < k.natAbs := Int.natAbs_pos.mpr fun hk0 => hv0 (by
              rw [hv₁, hk, hk0]; ring)
            exact (Nat.le_mul_of_pos_right _ hk_pos).trans
              (hp1_eq ▸ (le_max_right _ _ |>.trans (le_max_left _ _)))
          · push Not at hv0
            have hx0 : p 2 ≠ 0 := by
              intro hx0
              unfold maxBaseCoord at hmc
              rw [hu0, hv0, hx0] at hmc
              simp at hmc
            obtain ⟨k, hk⟩ := hq2_x
            have hp2_eq : (p 2).natAbs = (d * q) ^ 2 * k.natAbs := by
              rw [hx₁, hk,
                show (d : ℤ) ^ 2 * ((q : ℤ) ^ 2 * k) = ((d * q : ℕ) : ℤ) ^ 2 * k by push_cast; ring,
                Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
            have hk_pos : 0 < k.natAbs := Int.natAbs_pos.mpr fun hk0 => hx0 (by
              rw [hx₁, hk, hk0]; ring)
            have hd'_le_sq : d * q ≤ (d * q) ^ 2 := Nat.le_self_pow (by decide) (d * q)
            exact hd'_le_sq.trans ((Nat.le_mul_of_pos_right _ hk_pos).trans
              (hp2_eq ▸ le_max_right _ _))
      · obtain ⟨k, hk⟩ := hq_u
        exact ⟨k, by rw [hu₁, hk]; push_cast; ring⟩
      · obtain ⟨k, hk⟩ := hq_v
        exact ⟨k, by rw [hv₁, hk]; push_cast; ring⟩
      · obtain ⟨k, hk⟩ := hq2_x
        exact ⟨k, by rw [hx₁, hk]; push_cast; ring⟩
      · obtain ⟨k, hk⟩ := hq3_y
        exact ⟨k, by rw [hy₁, hk]; push_cast; ring⟩
    have hle : d * q ≤ d := le_max' (weightedDivSet p) (d * q) hd'_mem
    have hlt : d < d * q := lt_mul_of_one_lt_right hd_pos hq_pr.one_lt
    omega
  have hnorm_cop : IsPrimitiveDP1 (normalizeDP1 p) := by
    unfold normalizeDP1 signNormDP1 IsPrimitiveDP1
    split_ifs <;> simpa [IsPrimitiveDP1] using hprim_cop
  have hnorm_ne : normalizeDP1 p ≠ 0 := by
    intro hz
    obtain ⟨c, _, h0, h1, h2, h3⟩ := hequiv.symm
    have hp0 : p 0 = 0 := by rw [hz] at h0; simp at h0; exact h0
    have hp1 : p 1 = 0 := by rw [hz] at h1; simp at h1; exact h1
    have hp2 : p 2 = 0 := by rw [hz] at h2; simp at h2; exact h2
    have hp3 : p 3 = 0 := by rw [hz] at h3; simp at h3; exact h3
    apply hp
    ext i; fin_cases i <;> assumption
  have hv_pos : normalizeDP1 p 1 ≠ 0 → 0 < normalizeDP1 p 1 := by
    unfold normalizeDP1 signNormDP1
    split_ifs with h1 h2 h3 <;> intro hne <;> simp at hne ⊢ <;> omega
  have hu_pos : normalizeDP1 p 1 = 0 → normalizeDP1 p 0 ≠ 0 → 0 < normalizeDP1 p 0 := by
    unfold normalizeDP1 signNormDP1
    split_ifs with h1 h2 h3 <;> intro hv0 hu0 <;> simp at hv0 hu0 ⊢ <;> omega
  exact ⟨hequiv, hon, hsmall_imp, (hequiv.offAccumulating_iff hg hh).mpr,
    hnorm_cop, hnorm_ne, hv_pos, hu_pos⟩

lemma normalizeDP1_injOn {g h : BinaryForm}
    (hg : g.IsHomogeneous 4) (hh : h.IsHomogeneous 6)
    {s : Finset DP1Point} (hsep : WeightedSeparatedDP1 s)
    (hnz : ∀ p ∈ s, p ≠ 0) (hon : ∀ p ∈ s, OnDP1 g h p) :
    Set.InjOn normalizeDP1 s := by
  intro p hp q hq heq
  have Ep := (normalizeDP1_spec hg hh (hnz p hp) (hon p hp)).1
  have Eq := (normalizeDP1_spec hg hh (hnz q hq) (hon q hq)).1
  exact hsep p hp q hq (Ep.symm.trans (heq ▸ Eq))

/-- Base point `[0 : 0 : 1 : 1]` uniqueness under `WeightedSeparatedDP1`. -/
lemma card_uv_zero_le_one {g h : BinaryForm}
    (hg : g.IsHomogeneous 4) (hh : h.IsHomogeneous 6)
    {s : Finset DP1Point} (hsep : WeightedSeparatedDP1 s)
    (hnz : ∀ p ∈ s, p ≠ 0) (hon : ∀ p ∈ s, OnDP1 g h p)
    (huv : ∀ p ∈ s, p 0 = 0 ∧ p 1 = 0) :
    #s ≤ 1 := by
  refine Finset.card_le_one.mpr fun p hp q hq => ?_
  have hg0 : eval ![(0 : ℤ), 0] g = 0 := eval_zero_binary (by decide) hg
  have hh0 : eval ![(0 : ℤ), 0] h = 0 := eval_zero_binary (by decide) hh
  have hbase : ∀ r ∈ s, ∃ c : ℚ, c ≠ 0 ∧
      (r 0 : ℚ) = 0 ∧ (r 1 : ℚ) = 0 ∧ (r 2 : ℚ) = c ^ 2 ∧ (r 3 : ℚ) = c ^ 3 := by
    intro r hr
    obtain ⟨hr0, hr1⟩ := huv r hr
    have hrs := (onDP1_iff g h r).mp (hon r hr)
    rw [hr0, hr1, hg0, hh0, zero_mul, add_zero, add_zero] at hrs
    have hx_ne : r 2 ≠ 0 := by
      intro hx0
      have hy0 : r 3 = 0 := sq_eq_zero_iff.mp (hrs.trans (by simp [hx0]))
      apply hnz r hr
      ext i; fin_cases i <;> assumption
    have hy_ne : r 3 ≠ 0 := by
      intro hy0
      apply hx_ne
      exact (pow_eq_zero_iff (by decide : 3 ≠ 0)).mp (hrs.symm.trans (by simp [hy0]))
    let c : ℚ := (r 3 : ℚ) / (r 2 : ℚ)
    have hr2Q : (r 2 : ℚ) ≠ 0 := by exact_mod_cast hx_ne
    have hr3Q : (r 3 : ℚ) ≠ 0 := by exact_mod_cast hy_ne
    have hrsQ : (r 3 : ℚ) ^ 2 = (r 2 : ℚ) ^ 3 := by exact_mod_cast hrs
    have hc2 : c ^ 2 = (r 2 : ℚ) := by
      dsimp [c]; rw [div_pow, hrsQ]; field_simp
    refine ⟨c, div_ne_zero hr3Q hr2Q, by simp [hr0], by simp [hr1], hc2.symm, ?_⟩
    calc (r 3 : ℚ) = c * (r 2 : ℚ) := by dsimp [c]; exact (div_mul_cancel₀ _ hr2Q).symm
      _ = c * c ^ 2 := by rw [← hc2]
      _ = c ^ 3 := by ring
  obtain ⟨cp, hcp, hp0, hp1, hp2, hp3⟩ := hbase p hp
  obtain ⟨cq, hcq, hq0, hq1, hq2, hq3⟩ := hbase q hq
  refine hsep p hp q hq ⟨cp / cq, div_ne_zero hcp hcq, ?_, ?_, ?_, ?_⟩
  · rw [hp0, hq0, mul_zero]
  · rw [hp1, hq1, mul_zero]
  · rw [hp2, hq2]; field_simp
  · rw [hp3, hq3]; field_simp

/-! ## Coordinate swap `(u, v) ↔ (v, u)` and `toSievePoint` chart properties -/

def swapUV (p : DP1Point) : DP1Point :=
  ![p 1, p 0, p 2, p 3]

lemma swapUV_involutive : Function.Involutive swapUV := by
  intro p; ext i; fin_cases i <;> rfl

lemma swapUV_injective : Function.Injective swapUV :=
  swapUV_involutive.injective

def swapBinary (P : BinaryForm) : BinaryForm :=
  rename (Equiv.swap (0 : Fin 2) 1) P

private lemma isHomogeneous_rename_fin2 {R : Type} [CommRing R]
    {P : MvPolynomial (Fin 2) R} {n : ℕ} (hP : P.IsHomogeneous n)
    (e : Equiv.Perm (Fin 2)) :
    (rename e P).IsHomogeneous n := by
  conv_lhs => arg 2; rw [P.as_sum]
  rw [map_sum]
  refine IsHomogeneous.sum _ _ _ fun m hm => ?_
  have hdeg : m 0 + m 1 = n := by
    have hd := hP.degree_eq_sum_deg_support hm
    rw [sum_subset (subset_univ m.support) (fun i _ hi => Finsupp.notMem_support_iff.mp hi),
      Fin.sum_univ_two] at hd
    exact hd.symm
  have hmon : monomial m (P.coeff m) = C (P.coeff m) * (X 0 ^ m 0 * X 1 ^ m 1) := by
    rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  rw [hmon, map_mul, rename_C, map_mul, map_pow, map_pow, rename_X, rename_X]
  have h01 := ((isHomogeneous_X R (e 0)).pow (m 0)).mul ((isHomogeneous_X R (e 1)).pow (m 1))
  rw [one_mul, one_mul, hdeg] at h01
  exact h01.C_mul _

lemma swapBinary_homogeneous {P : BinaryForm} {n : ℕ} (hP : P.IsHomogeneous n) :
    (swapBinary P).IsHomogeneous n :=
  isHomogeneous_rename_fin2 hP _

lemma smoothDP1_swap {g h : BinaryForm} (hs : SmoothDP1 g h) :
    SmoothDP1 (swapBinary g) (swapBinary h) := by
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  have hcomp : (binIdx ∘ ⇑(Equiv.swap (0 : Fin 2) 1)) = (⇑σ ∘ binIdx) := by
    ext j; fin_cases j <;> decide
  have hlift (P : BinaryForm) : liftBinary (swapBinary P) = rename σ (liftBinary P) := by
    unfold liftBinary swapBinary
    rw [rename_rename, rename_rename, hcomp]
  have hX2 : rename σ (X 2 : SexticBranch) = X 2 := by
    rw [rename_X]
    have hσ2 : σ 2 = 2 := by decide
    rw [hσ2]
  have hbranch : branchPoly (swapBinary g) (swapBinary h) = rename σ (branchPoly g h) := by
    simp [branchPoly, map_add, map_mul, map_pow, hlift, hX2]
  rw [SmoothDP1, hbranch]
  exact ProjectiveSmooth.perm hs σ

lemma onDP1_swap {g h : BinaryForm} {p : DP1Point} (hs : OnDP1 g h p) :
    OnDP1 (swapBinary g) (swapBinary h) (swapUV p) := by
  rw [onDP1_iff] at hs ⊢
  have hev (P : BinaryForm) : eval ![(swapUV p) 0, (swapUV p) 1] (swapBinary P) =
      eval ![p 0, p 1] P := by
    have hfun : ![(swapUV p) 0, (swapUV p) 1] ∘ Equiv.swap (0 : Fin 2) 1 = ![p 0, p 1] := by
      ext i; fin_cases i <;> rfl
    rw [swapBinary, eval_rename, hfun]
  rw [hev g, hev h]
  simpa [swapUV] using hs

lemma weightedSmallDP1_swap {B : ℕ} {p : DP1Point} (h : WeightedSmallDP1 B p) :
    WeightedSmallDP1 B (swapUV p) :=
  ⟨h.2.1, h.1, h.2.2⟩

lemma isPrimitiveDP1_swap {p : DP1Point} (h : IsPrimitiveDP1 p) :
    IsPrimitiveDP1 (swapUV p) := by
  change Nat.gcd (Nat.gcd (p 1).natAbs (p 0).natAbs) (p 2).natAbs = 1
  rwa [Nat.gcd_comm (p 1).natAbs (p 0).natAbs]

lemma offAccumulatingDP1_swap {g h : BinaryForm} {p : DP1Point}
    (ho : OffAccumulatingDP1 g h p) :
    OffAccumulatingDP1 (swapBinary g) (swapBinary h) (swapUV p) := by
  obtain ⟨hno_exc, hno_sing⟩ := ho
  refine ⟨fun ⟨A₂, B₃, hA₂, hB₃, hid, hx, hy⟩ => hno_exc ?_, fun huv hdiscr => ?_⟩
  · let τ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
    refine ⟨rename τ A₂, rename τ B₃, isHomogeneous_rename_fin2 hA₂ τ,
      isHomogeneous_rename_fin2 hB₃ τ, ?_, ?_, ?_⟩
    · have hmap_swap (P : BinaryForm) :
          rename τ (MvPolynomial.map (Int.castRingHom ℚ) (swapBinary P)) =
            MvPolynomial.map (Int.castRingHom ℚ) P := by
        unfold swapBinary
        rw [← map_rename, rename_rename]
        have hτ : (⇑τ ∘ ⇑τ) = id := by ext i; fin_cases i <;> decide
        rw [hτ, rename_id]
        rfl
      have h1 := congrArg (rename τ) hid
      simpa only [map_pow, map_add, map_mul, hmap_swap] using h1
    · rw [eval_rename]
      have hvec : ![(p 0 : ℚ), (p 1 : ℚ)] ∘ τ = ![((swapUV p) 0 : ℚ), ((swapUV p) 1 : ℚ)] := by
        ext i; fin_cases i <;> rfl
      rw [hvec]; exact hx
    · rw [eval_rename]
      have hvec : ![(p 0 : ℚ), (p 1 : ℚ)] ∘ τ = ![((swapUV p) 0 : ℚ), ((swapUV p) 1 : ℚ)] := by
        ext i; fin_cases i <;> rfl
      rw [hvec]; exact hy
  · have hp_uv : p 0 ≠ 0 ∨ p 1 ≠ 0 := by
      rcases huv with h0 | h1
      · exact Or.inr h0
      · exact Or.inl h1
    apply hno_sing hp_uv
    have hev (P : BinaryForm) : eval ![(swapUV p) 0, (swapUV p) 1] (swapBinary P) =
        eval ![p 0, p 1] P := by
      have hfun : ![(swapUV p) 0, (swapUV p) 1] ∘ Equiv.swap (0 : Fin 2) 1 = ![p 0, p 1] := by
        ext i; fin_cases i <;> rfl
      rw [swapBinary, eval_rename, hfun]
    simpa [fibreDiscr, hev] using hdiscr

lemma toSievePoint_injOn_pos_v :
    Set.InjOn toSievePoint {p : DP1Point | 0 < p 1} := by
  intro p hp q hq heq
  have hp1 : 0 < p 1 := hp
  have hq1 : 0 < q 1 := hq
  have h3 : (p 1) ^ 2 = (q 1) ^ 2 := congrFun heq 3
  have hv_eq : p 1 = q 1 := by nlinarith
  have h0 : p 0 * p 1 = q 0 * q 1 := congrFun heq 0
  rw [hv_eq] at h0
  have hu_eq : p 0 = q 0 := mul_right_cancel₀ (by omega) h0
  ext i; fin_cases i
  · exact hu_eq
  · exact hv_eq
  · exact congrFun heq 1
  · exact congrFun heq 2

lemma proj_toSievePoint {p : DP1Point} (hv : p 1 ≠ 0) :
    proj (toSievePoint p) =
      ![(p 0 : ℚ) / (p 1 : ℚ), (p 2 : ℚ) / ((p 1 : ℚ) ^ 2)] := by
  have hvQ : (p 1 : ℚ) ≠ 0 := by exact_mod_cast hv
  ext i; fin_cases i
  · simp [proj, frame, toSievePoint]
    field_simp
  · simp [proj, frame, toSievePoint]

lemma zeroTwoSieve_proj (pt : Point) : proj (zeroTwoSieve pt) = proj pt := by
  ext i; fin_cases i <;> simp [proj, frame, zeroTwoSieve]

lemma zeroTwoSieve_small {B : ℕ} {p : DP1Point} (h : WeightedSmallDP1 B p) :
    Small (B ^ 2) (zeroTwoSieve (toSievePoint p)) := by
  intro j
  fin_cases j
  · change (p 0 * p 1).natAbs ≤ B ^ 2
    rw [Int.natAbs_mul, sq]
    exact Nat.mul_le_mul h.1 h.2.1
  · exact h.2.2
  · simp [zeroTwoSieve]
  · change ((p 1) ^ 2).natAbs ≤ B ^ 2
    rw [Int.natAbs_pow]
    exact Nat.pow_le_pow_left h.2.1 2

lemma ChartDP1.mono {g h : BinaryForm} {B₁ B₂ : ℕ} (hle : B₁ ≤ B₂) {pt : Point}
    (hc : ChartDP1 g h B₁ pt) : ChartDP1 g h B₂ pt := by
  obtain ⟨p, rfl, hv, hy, hsm, hon, hoff, hprim⟩ := hc
  exact ⟨p, rfl, hv, hy,
    ⟨hsm.1.trans hle, hsm.2.1.trans hle, hsm.2.2.trans (Nat.pow_le_pow_left hle 2)⟩,
    hon, hoff, hprim⟩

/-- Two primitive `v > 0` points on `X` with the same affine `(u / v, x / v²)` projection agree
in `(u, v, x)` and differ at most in the sign of `y`. -/
lemma primitive_pos_v_eq_base_of_proj_eq {p q : DP1Point}
    (hpv : 0 < p 1) (hqv : 0 < q 1)
    (hpp : IsPrimitiveDP1 p) (hqp : IsPrimitiveDP1 q)
    (hproj : proj (toSievePoint p) = proj (toSievePoint q)) :
    p 0 = q 0 ∧ p 1 = q 1 ∧ p 2 = q 2 := by
  rw [proj_toSievePoint (by omega), proj_toSievePoint (by omega)] at hproj
  have hp1Q : (p 1 : ℚ) ≠ 0 := by exact_mod_cast (by omega : p 1 ≠ 0)
  have hq1Q : (q 1 : ℚ) ≠ 0 := by exact_mod_cast (by omega : q 1 ≠ 0)
  have h0Q : (p 0 : ℚ) / (p 1 : ℚ) = (q 0 : ℚ) / (q 1 : ℚ) := congrFun hproj 0
  have h2Q : (p 2 : ℚ) / ((p 1 : ℚ) ^ 2) = (q 2 : ℚ) / ((q 1 : ℚ) ^ 2) := congrFun hproj 1
  have h0Z : p 0 * q 1 = q 0 * p 1 := by
    exact_mod_cast (div_eq_div_iff hp1Q hq1Q).mp h0Q
  have h2Z : p 2 * (q 1) ^ 2 = q 2 * (p 1) ^ 2 := by
    exact_mod_cast (div_eq_div_iff (pow_ne_zero 2 hp1Q) (pow_ne_zero 2 hq1Q)).mp h2Q
  let gv : ℕ := Nat.gcd (p 1).natAbs (q 1).natAbs
  have hgv_pos : 0 < gv := Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr (by omega))
  let a : ℕ := (p 1).natAbs / gv
  let b : ℕ := (q 1).natAbs / gv
  have ha_eq : (p 1 : ℤ) = (gv : ℤ) * (a : ℤ) := by
    have hn : (p 1).natAbs = gv * a := (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
    have hp1_cast : ((p 1).natAbs : ℤ) = p 1 := Int.natAbs_of_nonneg (by omega)
    rw [← hp1_cast, hn, Nat.cast_mul]
  have hb_eq : (q 1 : ℤ) = (gv : ℤ) * (b : ℤ) := by
    have hn : (q 1).natAbs = gv * b := (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm
    have hq1_cast : ((q 1).natAbs : ℤ) = q 1 := Int.natAbs_of_nonneg (by omega)
    rw [← hq1_cast, hn, Nat.cast_mul]
  have hcop : Nat.Coprime a b := Nat.coprime_div_gcd_div_gcd hgv_pos
  have hcopZ : IsCoprime (a : ℤ) (b : ℤ) := hcop.isCoprime
  have hgvZ_ne : (gv : ℤ) ≠ 0 := by positivity
  have h0_ab : p 0 * (b : ℤ) = q 0 * (a : ℤ) := by
    apply mul_left_cancel₀ hgvZ_ne
    rw [ha_eq, hb_eq] at h0Z
    linear_combination h0Z
  have h2_ab : p 2 * (b : ℤ) ^ 2 = q 2 * (a : ℤ) ^ 2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hgvZ_ne)
    rw [ha_eq, hb_eq] at h2Z
    linear_combination h2Z
  have ha_one : a = 1 := by
    have ha_u : a ∣ (p 0).natAbs := Int.natCast_dvd.mp
      (hcopZ.dvd_of_dvd_mul_right ⟨q 0, by linear_combination h0_ab⟩)
    have ha_v : a ∣ (p 1).natAbs := ⟨gv, by
      have hn : (p 1).natAbs = gv * a := (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
      rw [hn, mul_comm]⟩
    have ha2_x : (a : ℤ) ^ 2 ∣ p 2 :=
      (hcopZ.pow (m := 2) (n := 2)).dvd_of_dvd_mul_right ⟨q 2, by linear_combination h2_ab⟩
    have ha_x : a ∣ (p 2).natAbs := Int.natCast_dvd.mp (dvd_trans ⟨(a : ℤ), by ring⟩ ha2_x)
    have ha_gcd : a ∣ Nat.gcd (Nat.gcd (p 0).natAbs (p 1).natAbs) (p 2).natAbs :=
      Nat.dvd_gcd (Nat.dvd_gcd ha_u ha_v) ha_x
    rw [hpp] at ha_gcd
    exact Nat.dvd_one.mp ha_gcd
  have hb_one : b = 1 := by
    have hb_u : b ∣ (q 0).natAbs := Int.natCast_dvd.mp
      (hcopZ.symm.dvd_of_dvd_mul_right ⟨p 0, by linear_combination -h0_ab⟩)
    have hb_v : b ∣ (q 1).natAbs := ⟨gv, by
      have hn : (q 1).natAbs = gv * b := (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm
      rw [hn, mul_comm]⟩
    have hb2_x : (b : ℤ) ^ 2 ∣ q 2 :=
      (hcopZ.symm.pow (m := 2) (n := 2)).dvd_of_dvd_mul_right ⟨p 2, by linear_combination -h2_ab⟩
    have hb_x : b ∣ (q 2).natAbs := Int.natCast_dvd.mp (dvd_trans ⟨(b : ℤ), by ring⟩ hb2_x)
    have hb_gcd : b ∣ Nat.gcd (Nat.gcd (q 0).natAbs (q 1).natAbs) (q 2).natAbs :=
      Nat.dvd_gcd (Nat.dvd_gcd hb_u hb_v) hb_x
    rw [hqp] at hb_gcd
    exact Nat.dvd_one.mp hb_gcd
  have hv_eq : p 1 = q 1 := by rw [ha_eq, hb_eq, ha_one, hb_one]
  have hu_eq : p 0 = q 0 := by rw [ha_one, hb_one] at h0_ab; simpa using h0_ab
  have hx_eq : p 2 = q 2 := by rw [ha_one, hb_one] at h2_ab; simpa using h2_ab
  exact ⟨hu_eq, hv_eq, hx_eq⟩

/-- From a finite set of primitive `v > 0` points on `X`, selects one `±y` lift per affine
`(u / v, x / v²)` base image, losing at most a factor of `2`. -/
lemma choose_lifts_dp1 {g h : BinaryForm} {s : Finset DP1Point}
    (hv : ∀ p ∈ s, 0 < p 1)
    (hon : ∀ p ∈ s, OnDP1 g h p)
    (hprim : ∀ p ∈ s, IsPrimitiveDP1 p) :
    ∃ s' ⊆ s, Set.InjOn (fun p => proj (toSievePoint p)) (s' : Set DP1Point) ∧
      #s ≤ 2 * #(s'.image toSievePoint) := by
  let π₀ (p : DP1Point) : Plane := proj (toSievePoint p)
  let im := s.image π₀
  have hmem (w : im) : ∃ p, p ∈ s ∧ π₀ p = w.val := by
    obtain ⟨p, hp, heq⟩ := mem_image.mp w.property
    exact ⟨p, hp, heq⟩
  choose f hf using hmem
  let s' : Finset DP1Point := univ.image f
  have hs'_sub : s' ⊆ s := by
    intro p hp
    obtain ⟨w, _, rfl⟩ := mem_image.mp hp
    exact (hf w).1
  have hinj_f : Function.Injective f := by
    intro w₁ w₂ he
    exact Subtype.ext ((hf w₁).2.symm.trans ((congrArg π₀ he).trans (hf w₂).2))
  have hinj_π : Set.InjOn π₀ (s' : Set DP1Point) := by
    intro p₁ hp₁ p₂ hp₂ he
    obtain ⟨w₁, _, rfl⟩ := mem_image.mp hp₁
    obtain ⟨w₂, _, rfl⟩ := mem_image.mp hp₂
    exact congrArg f (Subtype.ext ((hf w₁).2.symm.trans (he.trans (hf w₂).2)))
  have hinj_sieve : Set.InjOn toSievePoint (s' : Set DP1Point) :=
    toSievePoint_injOn_pos_v.mono fun p hp => hv p (hs'_sub hp)
  have hcard_eq : #(s'.image toSievePoint) = #im := by
    rw [card_image_of_injOn hinj_sieve,
      show #s' = #(univ : Finset im) from card_image_of_injective univ hinj_f,
      card_univ, Fintype.card_coe]
  refine ⟨s', hs'_sub, hinj_π, ?_⟩
  rw [hcard_eq]
  apply card_le_mul_card_image
  intro w hw
  obtain ⟨p₀, hp₀_s, rfl⟩ := mem_image.mp hw
  let fib := s.filter fun q => π₀ q = π₀ p₀
  let negP₀ : DP1Point := ![p₀ 0, p₀ 1, p₀ 2, -p₀ 3]
  have hfib_sub : fib ⊆ {p₀, negP₀} := by
    intro q hq
    obtain ⟨hq_s, hq_eq⟩ := mem_filter.mp hq
    obtain ⟨h0, h1, h2⟩ := primitive_pos_v_eq_base_of_proj_eq
      (hv q hq_s) (hv p₀ hp₀_s) (hprim q hq_s) (hprim p₀ hp₀_s) hq_eq
    have hy_sq : (q 3) ^ 2 = (p₀ 3) ^ 2 := by
      rw [hon q hq_s, hon p₀ hp₀_s, h0, h1, h2]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy_sq with hy | hy
    · refine mem_insert.mpr (Or.inl ?_)
      ext i; fin_cases i <;> assumption
    · refine mem_insert.mpr (Or.inr (mem_singleton.mpr ?_))
      ext i; fin_cases i <;> simp [negP₀, h0, h1, h2, hy]
  exact (card_le_card hfib_sub).trans ((card_insert_le _ _).trans (by simp))

end TruthMines.DelPezzoDegreeOne

end
