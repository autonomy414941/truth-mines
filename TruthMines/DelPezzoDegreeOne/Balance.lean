-- SPDX-License-Identifier: Apache-2.0
/-
Copyright 2026 Truth Mines Contributors.

# Multi-prime weight-`1` relative-Jacobian balance and Manin's upper exponent for degree-one del Pezzo surfaces

We combine the uniform `(1, 2)`-weighted plane-curve and vertical-fibre determinant bounds from
`CurveDeterminant` with the multi-prime sheared block-Jacobian balance framework
(`TruthMines.Core.NumberTheory.SurfaceSieve.ShearedJacobian`) on the quadratic function-field
extension `c_i² = b_i³ + g(a_i, 1) b_i + h(a_i, 1)` (`a_i = u_i / v_i`, `b_i = x_i / v_i²`,
`c_i = y_i / v_i³`):

* Relative to the invariant 2-form `(da_i ∧ db_i) / c_i`, the three ordinary logarithmic
  coordinate charts
  `![b_i, c_i]`, `![a_i³ / c_i, b_i³ / c_i²]`, and `![a_i, c_i]`
  have relative Jacobians `-F₀ / (2 b_i c_i)`, `3 F₁ / (2 a_i b_i c_i)`, and
  `F₂ / (2 a_i c_i)` via the `(1, 1, 2)`-weighted Euler identity
  `a_i F₀ + F₁ + 2 b_i F₂ = 6 c_i²` (`weighted_euler_branchPoly`).
* Under `(1, 1, 2, 3)`-weighted placewise rescaling `(A, D, B₂, C₃) = (t a_i, t, t² b_i, t³ c_i)`,
  every one of the three relative Jacobians factors with **weight-`1` numerator scaling `t^1`**
  against a unit-polydisc denominator (`2 B₂ C₃ D`, `2 A B₂ C₃`, `2 A C₃ D`) whose nonarchimedean
  unit condition forces both chart coordinates to be `v`-adic units.
* Even though the underlying `(1, 2)`-weighted base sieve operates at squared height `X ^ (2 K)`
  (`w.parameter = X ^ (4 K + 1)`), the weight-`1` numerator scaling `log |t|_∞ ≥ log |v_i|_∞ - K log X - log 2`
  costs only `m K log X` across `m` samples instead of `2 m K log X`. At `m = 6 (r + 1)` and
  `n = r + 1` primes of width `l`, the congruence gain `(m - 2) n l = (6 r² + 10 r + 4) l`
  strictly exceeds the total cost `m K + (4 K + 1) + 1 = (6 r² + 10 r) l + 2`, contradicting
  the product formula for `X` large and proving `N_U(B) ≤ C B^{1 + ε}` unconditionally for every
  smooth del Pezzo surface of degree `1` over `ℚ`.
-/

import TruthMines.DelPezzoDegreeOne.CurveDeterminant

open Real Finset Filter MvPolynomial IntermediateField NumberField
  Module KaehlerDifferential
  TruthMines.Core.NumberTheory.AdelicPlaceCharges
  TruthMines.Core.NumberTheory.SurfaceSieve
  TruthMines.Core.NumberTheory.Vojta.Geometry
  TruthMines.Core.NumberTheory.Vojta.Geometry.ArithmeticJacobian
  TruthMines.Core.NumberTheory.Arith
  TruthMines.Core.NumberTheory.Arith.Gauge
open scoped Classical BigOperators
noncomputable section

namespace TruthMines.DelPezzoDegreeOne

/-! ## Quadratic transcendence extension and three `(1, 2, 3)`-weighted logarithmic charts -/

private abbrev BatchDP1 (g h : BinaryForm) (m K l n : ℕ) :=
  SieveBatch (ChartDP1Sq g h) (fun z => z 2) m (2 * K) l n

private def ptDP1 {g h : BinaryForm} {m K l n : ℕ}
    (w : BatchDP1 g h m K l n) (i : Fin m) : DP1Point :=
  ((chartDP1Sq_pow_two_mul g h w.size K (w.pts i)).mp (w.chart i)).choose

private lemma ptDP1_spec {g h : BinaryForm} {m K l n : ℕ}
    (w : BatchDP1 g h m K l n) (i : Fin m) :
    w.pts i = toSievePoint (ptDP1 w i) ∧
      0 < ptDP1 w i 1 ∧
      ptDP1 w i 3 ≠ 0 ∧
      WeightedSmallDP1 (w.size ^ K) (ptDP1 w i) ∧
      OnDP1 g h (ptDP1 w i) ∧
      OffAccumulatingDP1 g h (ptDP1 w i) ∧
      IsPrimitiveDP1 (ptDP1 w i) :=
  ((chartDP1Sq_pow_two_mul g h w.size K (w.pts i)).mp (w.chart i)).choose_spec

private lemma pts_three_ne {g h : BinaryForm} {m K l n : ℕ}
    (w : BatchDP1 g h m K l n) (i : Fin m) : w.pts i 3 ≠ 0 := by
  obtain ⟨heq, hv, _⟩ := ptDP1_spec w i
  rw [heq]
  exact pow_ne_zero 2 hv.ne'

private lemma coord_dp1_eq {g h : BinaryForm} {m K l n : ℕ}
    (w : BatchDP1 g h m K l n) (i : Fin m) :
    w.coord (some (i, 0)) = (ptDP1 w i 0 : ℚ) / (ptDP1 w i 1 : ℚ) ∧
      w.coord (some (i, 1)) = (ptDP1 w i 2 : ℚ) / ((ptDP1 w i 1 : ℚ) ^ 2) := by
  obtain ⟨heq, hv, _⟩ := ptDP1_spec w i
  have hpr : proj (w.pts i) =
      ![(ptDP1 w i 0 : ℚ) / (ptDP1 w i 1 : ℚ),
        (ptDP1 w i 2 : ℚ) / ((ptDP1 w i 1 : ℚ) ^ 2)] := by
    rw [heq]
    exact proj_toSievePoint hv.ne'
  exact ⟨(show w.coord (some (i, 0)) = proj (w.pts i) 0 from rfl).trans (congrFun hpr 0),
    (show w.coord (some (i, 1)) = proj (w.pts i) 1 from rfl).trans (congrFun hpr 1)⟩

private def lastDP1 {g h : BinaryForm} {m K l n : ℕ}
    (w : BatchDP1 g h m K l n) (i : Fin m) : ℚ :=
  (ptDP1 w i 3 : ℚ) / ((ptDP1 w i 1 : ℚ) ^ 3)

private lemma lastDP1_ne {g h : BinaryForm} {m K l n : ℕ}
    (w : BatchDP1 g h m K l n) (i : Fin m) : lastDP1 w i ≠ 0 := by
  obtain ⟨_, hv, hy, _⟩ := ptDP1_spec w i
  have hyQ : (ptDP1 w i 3 : ℚ) ≠ 0 := by exact_mod_cast hy
  have hvQ : (ptDP1 w i 1 : ℚ) ≠ 0 := by exact_mod_cast hv.ne'
  exact div_ne_zero hyQ (pow_ne_zero 3 hvQ)

private lemma ptDP1_v_unit {g h : BinaryForm} {m K l n : ℕ}
    (w : BatchDP1 g h m K l n) (v : FinPlace ℚ) (hv : v.abv w.modulus ≠ 1) (i : Fin m) :
    v.abv (ptDP1 w i 1 : ℚ) = 1 := by
  obtain ⟨h3, _⟩ := w.units v hv i
  obtain ⟨heq, _⟩ := ptDP1_spec w i
  rw [heq] at h3
  change v.abv (((ptDP1 w i 1) ^ 2 : ℤ) : ℚ) = 1 at h3
  rw [Int.cast_pow, map_pow] at h3
  have hnn : 0 ≤ v.abv (ptDP1 w i 1 : ℚ) := v.abv.nonneg _
  nlinarith

private lemma lastDP1_unit {g h : BinaryForm} {m K l n : ℕ}
    (w : BatchDP1 g h m K l n) (v : FinPlace ℚ) (hv : v.abv w.modulus ≠ 1) (i : Fin m) :
    v.abv (lastDP1 w i) = 1 := by
  have hv1 := ptDP1_v_unit w v hv i
  obtain ⟨_, h2⟩ := w.units v hv i
  obtain ⟨heq, _⟩ := ptDP1_spec w i
  rw [heq] at h2
  change v.abv (ptDP1 w i 3 : ℚ) = 1 at h2
  dsimp [lastDP1]
  rw [map_div₀, map_pow, h2, hv1, one_pow, div_one]

/-- Lift `(a_i, b_i)` to the `(U, V, X) = (a_i, 1, b_i)` evaluation tuple of `branchPoly g h`. -/
private def baseLiftDP1 {L : Type} [Field L] {m : ℕ} (z : Slot m → L) (i : Fin m) : Fin 3 → L :=
  ![z (some (i, 0)), 1, z (some (i, 1))]

private def gradDP1 {L : Type} [Field L] {m : ℕ} (g h : BinaryForm) (z : Slot m → L)
    (i : Fin m) (k : Fin 3) : L :=
  polyValue (pderiv k (branchPoly g h)) (baseLiftDP1 z i)

private lemma map_baseLiftDP1 {L E : Type} [Field L] [Field E] {m : ℕ}
    (z : Slot m → L) (i : Fin m) (φ : L →+* E) (k : Fin 3) :
    φ (baseLiftDP1 z i k) = baseLiftDP1 (φ ∘ z) i k := by
  fin_cases k <;> simp [baseLiftDP1]

private lemma map_polyValue3 {L E : Type} [Field L] [Field E] (G : SexticBranch)
    (u : Fin 3 → L) (φ : L →+* E) :
    φ (polyValue G u) = polyValue G (φ ∘ u) := by
  unfold polyValue
  induction G using MvPolynomial.induction_on with
  | C a => simp
  | add p r hp hr => simp only [map_add, hp, hr]
  | mul_X p j hp => simp only [map_mul, map_X, eval_X, hp, Function.comp_apply]

private lemma map_gradDP1 {L E : Type} [Field L] [Field E] {m : ℕ} (g h : BinaryForm)
    (z : Slot m → L) (i : Fin m) (k : Fin 3) (φ : L →+* E) :
    φ (gradDP1 g h z i k) = gradDP1 g h (φ ∘ z) i k := by
  unfold gradDP1
  rw [map_polyValue3,
    show φ ∘ baseLiftDP1 z i = baseLiftDP1 (φ ∘ z) i from funext (map_baseLiftDP1 z i φ)]

private lemma up_polyValue3 {g h : BinaryForm} {m K l n : ℕ} {ι : Type}
    (u : Ultrafilter ι) (w : ι → BatchDP1 g h m K l n) (j : Fin m) (G : SexticBranch) :
    up u (fun i => polyValue G (baseLiftDP1 (w i).coord j)) =
      polyValue G (baseLiftDP1 (batchCoordinates u w) j) := by
  unfold polyValue
  induction G using MvPolynomial.induction_on with
  | C a =>
    simp only [map_C, eval_C, Int.coe_castRingHom]
    exact map_intCast (up u) a
  | add p r hp hr =>
    simp only [map_add, ← hp, ← hr]
    exact map_add (up u) _ _
  | mul_X p k hp =>
    simp only [map_mul, map_X, eval_X, ← hp]
    change up u ((fun i => eval (baseLiftDP1 (w i).coord j) (MvPolynomial.map (Int.castRingHom ℚ) p)) *
      (fun i => baseLiftDP1 (w i).coord j k)) = _
    rw [map_mul (up u)]
    congr 1
    fin_cases k
    · rfl
    · exact map_one (up u)
    · rfl

private lemma onDP1_baseLift {g h : BinaryForm}
    (hg : g.IsHomogeneous 4) (hh : h.IsHomogeneous 6)
    {m K l n : ℕ} (w : BatchDP1 g h m K l n) (j : Fin m) :
    (lastDP1 w j) ^ 2 = polyValue (branchPoly g h) (baseLiftDP1 w.coord j) := by
  obtain ⟨_, hv, _, _, hon, _, _⟩ := ptDP1_spec w j
  obtain ⟨hc0, hc1⟩ := coord_dp1_eq w j
  have hvQ : (ptDP1 w j 1 : ℚ) ≠ 0 := by exact_mod_cast hv.ne'
  have hsurf : ((ptDP1 w j 3 : ℚ)) ^ 2 =
      polyValue (branchPoly g h) ![(ptDP1 w j 0 : ℚ), (ptDP1 w j 1 : ℚ), (ptDP1 w j 2 : ℚ)] := by
    have h1 := congrArg (Int.castRingHom ℚ) hon
    rw [map_pow, Int.coe_castRingHom] at h1
    rw [h1]
    unfold polyValue
    have hfn : (Int.castRingHom ℚ ∘ ![ptDP1 w j 0, ptDP1 w j 1, ptDP1 w j 2]) =
        ![(ptDP1 w j 0 : ℚ), (ptDP1 w j 1 : ℚ), (ptDP1 w j 2 : ℚ)] := by
      ext k; fin_cases k <;> rfl
    rw [← hfn]
    exact map_eval (Int.castRingHom ℚ) _ (branchPoly g h)
  have hvec : ![(ptDP1 w j 0 : ℚ), (ptDP1 w j 1 : ℚ), (ptDP1 w j 2 : ℚ)] =
      ![(ptDP1 w j 1 : ℚ) * (w.coord (some (j, 0))),
        (ptDP1 w j 1 : ℚ) * 1,
        (ptDP1 w j 1 : ℚ) ^ 2 * (w.coord (some (j, 1)))] := by
    ext k; fin_cases k
    · simp [hc0, mul_div_cancel₀ _ hvQ]
    · simp
    · simp [hc1, mul_div_cancel₀ _ (pow_ne_zero 2 hvQ)]
  rw [hvec, branchPoly_weighted_scale hg hh] at hsurf
  dsimp [lastDP1, baseLiftDP1]
  rw [div_pow, hsurf, ← pow_mul]
  exact mul_div_cancel_left₀ _ (pow_ne_zero 6 hvQ)

private structure ModelDP1 {L : Type} [Field L] [CharZero L] {m : ℕ}
    (g h : BinaryForm) (z : Slot m → L) (c : Fin m → L) : Prop where
  basis : IsTranscendenceBasis ℚ z
  equation : ∀ i : Fin m, (c i) ^ 2 = polyValue (branchPoly g h) (baseLiftDP1 z i)
  nz : ∀ i : Fin m, c i ≠ 0

private lemma basis_property_dp1 {L : Type} [Field L] [CharZero L] {m : ℕ}
    {z : Slot m → L} {c : Fin m → L} {g h : BinaryForm}
    (hi : AlgebraicIndependent ℚ z) (hg_gen : generated z c = ⊤)
    (he : ∀ i : Fin m, (c i) ^ 2 = polyValue (branchPoly g h) (baseLiftDP1 z i)) :
    IsTranscendenceBasis ℚ z := by
  refine IntermediateField.tb_iff.mpr ⟨hi, top_unique ?_⟩
  rw [← hg_gen]
  let S := adjoin ℚ (Set.range z)
  refine IntermediateField.adjoin_le_iff.mpr (Set.union_subset
    ((subset_adjoin ℚ _).trans (show (S : Set L) ⊆ S.acl from S.le_acl)) ?_)
  rintro _ ⟨i, rfl⟩
  apply mem_acl.mpr
  have hzS (j : Slot m) : z j ∈ S := subset_adjoin ℚ _ (Set.mem_range_self j)
  let uS : Fin 3 → S := ![⟨z (some (i, 0)), hzS _⟩, 1, ⟨z (some (i, 1)), hzS _⟩]
  let valS : S := polyValue (branchPoly g h) uS
  have hvalS : (algebraMap S L) valS = polyValue (branchPoly g h) (baseLiftDP1 z i) := by
    change S.val.toRingHom (polyValue (branchPoly g h) uS) =
      polyValue (branchPoly g h) (baseLiftDP1 z i)
    rw [map_polyValue3]
    congr 1; ext k; fin_cases k <;> rfl
  let P : Polynomial S := Polynomial.X ^ 2 - Polynomial.C valS
  have hP_deg : P.natDegree = 2 := Polynomial.natDegree_X_pow_sub_C
  have hP_ne : P ≠ 0 := by intro h0; rw [h0, Polynomial.natDegree_zero] at hP_deg; omega
  refine ⟨P, hP_ne, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_sub, Polynomial.eval₂_pow,
    Polynomial.eval₂_X, Polynomial.eval₂_C, hvalS, he i, sub_self]

private lemma model_dp1 {g h : BinaryForm}
    (hg : g.IsHomogeneous 4) (hh : h.IsHomogeneous 6)
    {m K l n : ℕ} {ι : Type} {u : Ultrafilter ι} {w : ι → BatchDP1 g h m K l n}
    (hi : AlgebraicIndependent ℚ (batchCoordinates u w)) :
    ModelDP1 g h
      (basePoints (batchCoordinates u w) (fun j => up u fun i => lastDP1 (w i) j))
      (otherPoints (batchCoordinates u w) (fun j => up u fun i => lastDP1 (w i) j)) := by
  let z := batchCoordinates u w
  let c : Fin m → Limit u := fun j => up u fun i => lastDP1 (w i) j
  let E := generated z c
  let φ : E →+* Limit u := E.val.toRingHom
  have he (j : Fin m) :
      (otherPoints z c j) ^ 2 = polyValue (branchPoly g h) (baseLiftDP1 (basePoints z c) j) := by
    apply φ.injective
    rw [map_pow, map_polyValue3,
      show φ ∘ baseLiftDP1 (basePoints z c) j = baseLiftDP1 z j from
        funext (map_baseLiftDP1 (basePoints z c) j φ),
      ← up_polyValue3 u w j (branchPoly g h)]
    change (c j) ^ 2 = _
    dsimp [c]
    rw [← map_pow]
    exact congrArg (up u) (funext fun i => onDP1_baseLift hg hh (w i) j)
  have hnz (j : Fin m) : otherPoints z c j ≠ 0 := by
    intro hz
    have hcz : c j = 0 := (congrArg φ hz).trans (map_zero φ)
    exact Ultrafield.mk_ne_zero.mpr (.of_forall fun i => lastDP1_ne (w i) j) hcz
  exact ⟨basis_property_dp1 (AlgebraicIndependent.of_comp E.val hi) (generate z c) he, he, hnz⟩

private lemma differentiate_polyValue3 {L : Type} [Field L] [CharZero L]
    (δ : Derivation ℚ L L) (u : Fin 3 → L) (F : SexticBranch) :
    δ (polyValue F u) = ∑ j : Fin 3, δ (u j) * polyValue (pderiv j F) u := by
  unfold polyValue
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p r hp hr =>
    simp only [map_add, hp, hr, mul_add, sum_add_distrib]
  | mul_X p k hp =>
    rw [map_mul, map_mul, Derivation.leibniz, hp, map_X, eval_X]
    simp only [pderiv_mul, map_add, map_mul, mul_add, sum_add_distrib, map_X, eval_X,
      smul_eq_mul, mul_sum]
    conv_lhs => rw [add_comm]
    refine congrArg₂ (· + ·) ?_ ?_
    · exact sum_congr rfl fun j _ => by ring
    · rw [sum_eq_single k]
      · simp [mul_comm]
      · intro j _ hj
        simp [pderiv_X, Ne.symm hj]
      · simp

private lemma ModelDP1.implicit {L : Type} [Field L] [CharZero L] {m : ℕ}
    {g h : BinaryForm} {z : Slot m → L} {c : Fin m → L}
    (s : ModelDP1 g h z c) (δ : Derivation ℚ L L) (i : Fin m) :
    δ (c i) = (δ (z (some (i, 0))) * gradDP1 g h z i 0 +
      δ (z (some (i, 1))) * gradDP1 g h z i 2) / (2 * c i) := by
  have hdiff := differentiate_polyValue3 δ (baseLiftDP1 z i) (branchPoly g h)
  rw [← s.equation i, Derivation.leibniz_pow, smul_eq_mul, Fin.sum_univ_three] at hdiff
  have hd1 : δ (baseLiftDP1 z i 1) = 0 := by change δ 1 = 0; exact δ.map_one_eq_zero
  rw [hd1, zero_mul, add_zero] at hdiff
  dsimp [baseLiftDP1, gradDP1] at hdiff ⊢
  rw [two_nsmul, pow_one] at hdiff
  have h2c : (2 : L) * c i ≠ 0 := mul_ne_zero two_ne_zero (s.nz i)
  rw [eq_div_iff h2c]
  linear_combination hdiff

/-- Three `(1, 2, 3)`-weighted ordinary logarithmic coordinate pairs on
`c² = b³ + g(a, 1) b + h(a, 1)`. -/
private def ordinaryDP1 {L : Type} [Field L] (k : Fin 3) (a b c : L) : Fin 2 → L :=
  ![![b, c], ![a ^ 3 / c, b ^ 3 / c ^ 2], ![a, c]] k

/-- Relative logarithmic Jacobian against `(da ∧ db) / c`. -/
private def ratioDP1 {L : Type} [Field L] (k : Fin 3) (a b c : L) (G : Fin 3 → L) : L :=
  ![-G 0 / (2 * b * c), 3 * G 1 / (2 * a * b * c), G 2 / (2 * a * c)] k

private lemma ordinaryDP1_ne {L : Type} [Field L] {a b c : L}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (k : Fin 3) (j : Fin 2) :
    ordinaryDP1 k a b c j ≠ 0 := by
  fin_cases k <;> fin_cases j <;> simp [ordinaryDP1, ha, hb, hc]

private lemma ratioDP1_ne {L : Type} [Field L] [CharZero L] {a b c : L} {G : Fin 3 → L}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) {k : Fin 3} (hG : G k ≠ 0) :
    ratioDP1 k a b c G ≠ 0 := by
  have h3 : (3 : L) ≠ 0 := by norm_num
  rcases k with ⟨_ | _ | _ | k, hk⟩
  · exact div_ne_zero (neg_ne_zero.mpr hG) (mul_ne_zero (mul_ne_zero two_ne_zero hb) hc)
  · exact div_ne_zero (mul_ne_zero h3 hG)
      (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ha) hb) hc)
  · exact div_ne_zero hG (mul_ne_zero (mul_ne_zero two_ne_zero ha) hc)
  · omega

private lemma ordinaryDP1_const {L : Type} [Field L] [CharZero L] {a b c : L}
    (δ : Derivation ℚ L L) (ha : δ a = 0) (hb : δ b = 0) (hc : δ c = 0)
    (k : Fin 3) (j : Fin 2) :
    logDer δ (ordinaryDP1 k a b c j) = 0 := by
  fin_cases k <;> fin_cases j <;>
    simp [logDer, ordinaryDP1, Derivation.leibniz_div, Derivation.leibniz_pow, ha, hb, hc]

private lemma ordinaryDP1_det {L : Type} [Field L] [CharZero L] {a b c : L} {G : Fin 3 → L}
    (D₀ D₁ : Derivation ℚ L L)
    (a₀ : D₀ a = 1) (a₁ : D₁ a = 0)
    (b₀ : D₀ b = 0) (b₁ : D₁ b = 1)
    (c₀ : D₀ c = G 0 / (2 * c)) (c₁ : D₁ c = G 2 / (2 * c))
    (he : a * G 0 + G 1 + 2 * b * G 2 = 6 * c ^ 2)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (k : Fin 3) :
    area D₀ D₁ (ordinaryDP1 k a b c) = ratioDP1 k a b c G / c := by
  have h2 : (2 : L) ≠ 0 := two_ne_zero
  fin_cases k
  · simp [area, logDer, ordinaryDP1, ratioDP1, b₀, b₁, c₀, c₁]
    field_simp
  · simp [area, logDer, ordinaryDP1, ratioDP1, Derivation.leibniz_div,
      Derivation.leibniz_pow, smul_eq_mul, a₀, a₁, b₀, b₁, c₀, c₁]
    field_simp
    linear_combination -3 * c ^ 2 * he
  · simp [area, logDer, ordinaryDP1, ratioDP1, a₀, a₁, c₀, c₁]
    field_simp

/-! ## Weighted placewise unit-box scaling, denominator cancellation, and weight-`1` balance -/

private lemma polyValue_unitBox_fin_le {σ : Type} (F : MvPolynomial σ ℤ)
    (w : FinPlace ℚ) {u : σ → ℚ} (hu : UnitBox (.fin w) u) :
    w.abv (polyValue F u) ≤ 1 := by
  unfold polyValue
  induction F using MvPolynomial.induction_on with
  | C a =>
    simp only [map_C, eval_C, Int.coe_castRingHom]
    exact int_le w a
  | add p q hp hq =>
    simp only [map_add]
    exact (FinPlace.isNonarchimedean w _ _).trans (max_le hp hq)
  | mul_X p j hp =>
    simp only [map_mul, map_X, eval_X]
    exact (mul_le_of_le_one_right (w.abv.nonneg _) (hu j)).trans hp

private lemma primitive_fin_unit {p : DP1Point} (hprim : IsPrimitiveDP1 p) (w : FinPlace ℚ) :
    ∃ r : Fin 3, w.abv (![(p 0 : ℚ), (p 1 : ℚ), (p 2 : ℚ)] r) = 1 := by
  let g₀₁ : ℕ := Int.gcd (p 0) (p 1)
  have hg₀₁_eq : (g₀₁ : ℤ) = p 0 * Int.gcdA (p 0) (p 1) + p 1 * Int.gcdB (p 0) (p 1) :=
    Int.gcd_eq_gcd_ab (p 0) (p 1)
  have hg₁₂ : Int.gcd (g₀₁ : ℤ) (p 2) = 1 := hprim
  have hbez : (1 : ℤ) =
      (g₀₁ : ℤ) * Int.gcdA (g₀₁ : ℤ) (p 2) + p 2 * Int.gcdB (g₀₁ : ℤ) (p 2) := by
    simpa [hg₁₂] using Int.gcd_eq_gcd_ab (g₀₁ : ℤ) (p 2)
  let c₀ : ℤ := Int.gcdA (p 0) (p 1) * Int.gcdA (g₀₁ : ℤ) (p 2)
  let c₁ : ℤ := Int.gcdB (p 0) (p 1) * Int.gcdA (g₀₁ : ℤ) (p 2)
  let c₂ : ℤ := Int.gcdB (g₀₁ : ℤ) (p 2)
  have h1Z : (1 : ℤ) = p 0 * c₀ + p 1 * c₁ + p 2 * c₂ := by
    calc (1 : ℤ)
        = (g₀₁ : ℤ) * Int.gcdA (g₀₁ : ℤ) (p 2) + p 2 * Int.gcdB (g₀₁ : ℤ) (p 2) := hbez
      _ = (p 0 * Int.gcdA (p 0) (p 1) + p 1 * Int.gcdB (p 0) (p 1)) *
            Int.gcdA (g₀₁ : ℤ) (p 2) + p 2 * Int.gcdB (g₀₁ : ℤ) (p 2) := by
          conv_lhs => arg 1; arg 1; rw [hg₀₁_eq]
      _ = p 0 * c₀ + p 1 * c₁ + p 2 * c₂ := by dsimp only [c₀, c₁, c₂]; ring
  have h1Q : (1 : ℚ) = (p 0 : ℚ) * c₀ + (p 1 : ℚ) * c₁ + (p 2 : ℚ) * c₂ := by
    exact_mod_cast h1Z
  by_contra! hnot
  have hlt (r : Fin 3) : w.abv (![(p 0 : ℚ), (p 1 : ℚ), (p 2 : ℚ)] r) < 1 := by
    fin_cases r
    · exact (int_le w (p 0)).lt_of_ne (hnot 0)
    · exact (int_le w (p 1)).lt_of_ne (hnot 1)
    · exact (int_le w (p 2)).lt_of_ne (hnot 2)
  have ht0 : w.abv ((p 0 : ℚ) * c₀) < 1 := by
    rw [map_mul]
    exact (mul_le_of_le_one_right (w.abv.nonneg _) (int_le w c₀)).trans_lt (hlt 0)
  have ht1 : w.abv ((p 1 : ℚ) * c₁) < 1 := by
    rw [map_mul]
    exact (mul_le_of_le_one_right (w.abv.nonneg _) (int_le w c₁)).trans_lt (hlt 1)
  have ht2 : w.abv ((p 2 : ℚ) * c₂) < 1 := by
    rw [map_mul]
    exact (mul_le_of_le_one_right (w.abv.nonneg _) (int_le w c₂)).trans_lt (hlt 2)
  have hle1 : w.abv (1 : ℚ) ≤
      max (max (w.abv ((p 0 : ℚ) * c₀)) (w.abv ((p 1 : ℚ) * c₁)))
        (w.abv ((p 2 : ℚ) * c₂)) := by
    conv_lhs => rw [h1Q]
    exact (w.isNonarchimedean _ _).trans (max_le_max_right _ (w.isNonarchimedean _ _))
  rw [map_one] at hle1
  exact hle1.not_gt (max_lt (max_lt ht0 ht1) ht2)

/-- `(1, 1, 2)`-weighted placewise rescaling `t ∈ ℚˣ` putting `![t * a, t, t ^ 2 * b]` into
`UnitBox v` with at least one coordinate ≥ `exp (-arch v (log 4))` and weight-`1` height cost
`log |v₀|_v - arch v (K * log X + log 2) ≤ log |t|_v`. -/
private lemma normalize_weighted_dp1 {X K : ℕ} (hX : 1 ≤ X) (v : Place ℚ)
    {p : DP1Point} (hv_pos : 0 < p 1) (hsm : WeightedSmallDP1 (X ^ K) p)
    (hprim : IsPrimitiveDP1 p) :
    let a : ℚ := (p 0 : ℚ) / (p 1 : ℚ)
    let b : ℚ := (p 2 : ℚ) / ((p 1 : ℚ) ^ 2)
    ∃ t : ℚ, t ≠ 0 ∧
      log (v.abv (p 1 : ℚ)) - arch v (K * log X + log 2) ≤ log (v.abv t) ∧
      UnitBox v ![t * a, t, t ^ 2 * b] ∧
      ∃ r : Fin 3, exp (-arch v (log 4)) ≤ v.abv (![t * a, t, t ^ 2 * b] r) := by
  intro a b
  have hvQ : (p 1 : ℚ) ≠ 0 := by exact_mod_cast hv_pos.ne'
  cases v with
  | fin w =>
    refine ⟨(p 1 : ℚ), hvQ, ?_, ?_, ?_⟩
    · rw [arch_eq_zero (by simp [Place.IsInf]), sub_zero]
    · have hvec : ![(p 1 : ℚ) * a, (p 1 : ℚ), (p 1 : ℚ) ^ 2 * b] =
          ![(p 0 : ℚ), (p 1 : ℚ), (p 2 : ℚ)] := by
        ext j; fin_cases j
        · simp [a, mul_div_cancel₀ _ hvQ]
        · rfl
        · simp [b, mul_div_cancel₀ _ (pow_ne_zero 2 hvQ)]
      rw [hvec]
      intro j; fin_cases j <;> exact int_le w _
    · obtain ⟨r, hr⟩ := primitive_fin_unit hprim w
      refine ⟨r, ?_⟩
      rw [arch_eq_zero (by simp [Place.IsInf]), neg_zero, exp_zero]
      have hvec : ![(p 1 : ℚ) * a, (p 1 : ℚ), (p 1 : ℚ) ^ 2 * b] =
          ![(p 0 : ℚ), (p 1 : ℚ), (p 2 : ℚ)] := by
        ext j; fin_cases j
        · simp [a, mul_div_cancel₀ _ hvQ]
        · rfl
        · simp [b, mul_div_cancel₀ _ (pow_ne_zero 2 hvQ)]
      rw [hvec]
      change w.abv (![(p 0 : ℚ), (p 1 : ℚ), (p 2 : ℚ)] r) ≥ 1
      linarith
  | inf w =>
    let s : ℕ := Nat.sqrt (p 2).natAbs
    let M : ℕ := max (max (p 0).natAbs (p 1).natAbs) (s + 1)
    have hM_pos : 0 < M := Nat.lt_of_lt_of_le (Nat.succ_pos s) (le_max_right _ _)
    have hMQ : (M : ℚ) ≠ 0 := by positivity
    have hMR_pos : (0 : ℝ) < (M : ℝ) := by positivity
    have hXK_pos : 1 ≤ X ^ K := Nat.one_le_pow K X hX
    have hs_le : s ≤ X ^ K := by
      have h1 := Nat.sqrt_le_sqrt hsm.2.2
      rwa [sq, Nat.sqrt_eq] at h1
    have hM_le : M ≤ 2 * X ^ K := by
      dsimp [M]
      refine max_le (max_le ?_ ?_) ?_
      · exact hsm.1.trans (by omega)
      · exact hsm.2.1.trans (by omega)
      · omega
    let t : ℚ := (p 1 : ℚ) / (M : ℚ)
    have ht_ne : t ≠ 0 := div_ne_zero hvQ hMQ
    have hvec : ![t * a, t, t ^ 2 * b] =
        ![(p 0 : ℚ) / (M : ℚ), (p 1 : ℚ) / (M : ℚ), (p 2 : ℚ) / ((M : ℚ) ^ 2)] := by
      ext j; fin_cases j
      · dsimp [t, a]; field_simp [hvQ, hMQ]
      · rfl
      · dsimp [t, b]; field_simp [hvQ, hMQ]
    have habv_int (z : ℤ) (D : ℕ) :
        (Place.inf w).abv ((z : ℚ) / (D : ℚ)) = (z.natAbs : ℝ) / (D : ℝ) := by
      rw [at_infinity, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast, abs_div,
        ← Int.cast_abs, ← Nat.cast_natAbs, abs_of_nonneg (Nat.cast_nonneg D)]
    refine ⟨t, ht_ne, ?_, ?_, ?_⟩
    · rw [arch_eq (by simp [Place.IsInf])]
      dsimp only [t]
      rw [map_div₀,
        log_div ((Place.inf w).abv.pos hvQ).ne' ((Place.inf w).abv.pos hMQ).ne']
      have hM_abv : (Place.inf w).abv (M : ℚ) = (M : ℝ) := by
        rw [at_infinity, Rat.cast_natCast, abs_of_nonneg (Nat.cast_nonneg M)]
      rw [hM_abv]
      have hX_pos : (0 : ℝ) < (X : ℝ) := by positivity
      have hlogM : log (M : ℝ) ≤ K * log (X : ℝ) + log 2 := by
        have hMR_le : (M : ℝ) ≤ 2 * (X : ℝ) ^ K := by exact_mod_cast hM_le
        calc log (M : ℝ) ≤ log (2 * (X : ℝ) ^ K) := log_le_log hMR_pos hMR_le
          _ = log 2 + log ((X : ℝ) ^ K) := log_mul (by norm_num) (pow_ne_zero K hX_pos.ne')
          _ = K * log (X : ℝ) + log 2 := by rw [log_pow]; ring
      linarith
    · rw [hvec]
      intro j; fin_cases j
      · change (Place.inf w).abv ((p 0 : ℚ) / (M : ℚ)) ≤ 1
        rw [habv_int, div_le_one hMR_pos]
        exact_mod_cast ((le_max_left _ _).trans (le_max_left _ _))
      · change (Place.inf w).abv ((p 1 : ℚ) / (M : ℚ)) ≤ 1
        rw [habv_int, div_le_one hMR_pos]
        exact_mod_cast ((le_max_right _ _).trans (le_max_left _ _))
      · change (Place.inf w).abv ((p 2 : ℚ) / ((M : ℚ) ^ 2)) ≤ 1
        rw [show ((M : ℚ) ^ 2) = ((M ^ 2 : ℕ) : ℚ) by push_cast; rfl, habv_int,
          div_le_one (by positivity)]
        have hx_lt : (p 2).natAbs ≤ M ^ 2 := by
          have h1 : (p 2).natAbs < (s + 1) ^ 2 := by
            simpa [sq] using Nat.lt_succ_sqrt (p 2).natAbs
          exact h1.le.trans (Nat.pow_le_pow_left (le_max_right _ _) 2)
        exact_mod_cast hx_lt
    · rw [hvec, arch_eq (by simp [Place.IsInf]), exp_neg, exp_log (by norm_num : (0 : ℝ) < 4)]
      by_cases htop : s + 1 ≤ max (p 0).natAbs (p 1).natAbs
      · have hM_eq : M = max (p 0).natAbs (p 1).natAbs := max_eq_left htop
        by_cases h01 : (p 1).natAbs ≤ (p 0).natAbs
        · refine ⟨0, ?_⟩
          change (4 : ℝ)⁻¹ ≤ (Place.inf w).abv ((p 0 : ℚ) / (M : ℚ))
          have h0_eq : M = (p 0).natAbs := hM_eq.trans (max_eq_left h01)
          have h0pos : (0 : ℝ) < ((p 0).natAbs : ℝ) := by rw [← h0_eq]; exact hMR_pos
          rw [habv_int, h0_eq, div_self h0pos.ne']
          norm_num
        · refine ⟨1, ?_⟩
          push Not at h01
          change (4 : ℝ)⁻¹ ≤ (Place.inf w).abv ((p 1 : ℚ) / (M : ℚ))
          have h1_eq : M = (p 1).natAbs := hM_eq.trans (max_eq_right h01.le)
          have h1pos : (0 : ℝ) < ((p 1).natAbs : ℝ) := by rw [← h1_eq]; exact hMR_pos
          rw [habv_int, h1_eq, div_self h1pos.ne']
          norm_num
      · push Not at htop
        have hM_eq : M = s + 1 := max_eq_right htop.le
        have hv1 : 1 ≤ (p 1).natAbs := Int.natAbs_pos.mpr hv_pos.ne'
        have hs1 : 1 ≤ s := by
          have : (p 1).natAbs < s + 1 := (le_max_right _ _).trans_lt htop
          omega
        have hM2_le : M ^ 2 ≤ 4 * (p 2).natAbs := by
          have hs_sq : s ^ 2 ≤ (p 2).natAbs := by simpa [sq] using Nat.sqrt_le' (p 2).natAbs
          rw [hM_eq]
          nlinarith
        refine ⟨2, ?_⟩
        change (4 : ℝ)⁻¹ ≤ (Place.inf w).abv ((p 2 : ℚ) / ((M : ℚ) ^ 2))
        rw [show ((M : ℚ) ^ 2) = ((M ^ 2 : ℕ) : ℚ) by push_cast; rfl, habv_int]
        have hM2R : ((M ^ 2 : ℕ) : ℝ) ≤ 4 * ((p 2).natAbs : ℝ) := by exact_mod_cast hM2_le
        have hM2_pos : (0 : ℝ) < ((M ^ 2 : ℕ) : ℝ) := by positivity
        rw [show (4 : ℝ)⁻¹ = 1 / 4 by norm_num, div_le_div_iff₀ (by norm_num) hM2_pos]
        linarith

private def archDenomLossDP1 (g h : BinaryForm) : ℝ :=
  log (2 * (dp1SumCoeff g h : ℝ))

private def archLossDP1 (g h : BinaryForm) : ℝ :=
  log 2 + archDenomLossDP1 g h

private lemma denom_penalty_dp1 (g h : BinaryForm)
    (hg : g.IsHomogeneous 4) (hh : h.IsHomogeneous 6) (v : Place ℚ)
    {a b c t : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (ht : t ≠ 0)
    (hu : UnitBox v ![t * a, t, t ^ 2 * b])
    (hC_sq : (t ^ 3 * c) ^ 2 = polyValue (branchPoly g h) ![t * a, t, t ^ 2 * b]) (k : Fin 3) :
    let A := t * a
    let D := t
    let B₂ := t ^ 2 * b
    let C₃ := t ^ 3 * c
    let denom : ℚ := ![2 * B₂ * C₃ * D, 2 * A * B₂ * C₃, 2 * A * C₃ * D] k
    let numFactor : ℚ := ![-1, 3, 1] k
    let wt : ℕ := ![5, 5, 4] k
    denom ≠ 0 ∧
      v.abv (ratioDP1 k a b c (fun j => polyValue (pderiv j (branchPoly g h)) ![a, 1, b])) =
        v.abv (numFactor * t * (t ^ wt * polyValue (pderiv k (branchPoly g h)) ![a, 1, b]) / denom) ∧
      penalty v (ordinaryDP1 k a b c) + log (v.abv denom) ≤ arch v (archDenomLossDP1 g h) := by
  intro A D B₂ C₃ denom numFactor wt
  have hA : A ≠ 0 := mul_ne_zero ht ha
  have hD : D ≠ 0 := ht
  have hB₂ : B₂ ≠ 0 := mul_ne_zero (pow_ne_zero 2 ht) hb
  have hC₃ : C₃ ≠ 0 := mul_ne_zero (pow_ne_zero 3 ht) hc
  have hdenom_ne : denom ≠ 0 := by fin_cases k <;> simp [denom, hA, hD, hB₂, hC₃]
  have hratio_eq :
      v.abv (ratioDP1 k a b c (fun j => polyValue (pderiv j (branchPoly g h)) ![a, 1, b])) =
        v.abv (numFactor * t * (t ^ wt * polyValue (pderiv k (branchPoly g h)) ![a, 1, b]) / denom) := by
    fin_cases k
    · dsimp [ratioDP1, denom, numFactor, wt, A, D, B₂, C₃]
      congr 1; field_simp [ht, hb, hc]
    · dsimp [ratioDP1, denom, numFactor, wt, A, D, B₂, C₃]
      congr 1; field_simp [ht, ha, hb, hc]
    · dsimp [ratioDP1, denom, numFactor, wt, A, D, B₂, C₃]
      congr 1; field_simp [ht, ha, hc]
  refine ⟨hdenom_ne, hratio_eq,
    penalty_add_log_denom_le v (ordinaryDP1 k a b c) hdenom_ne ?_ ?_ ?_⟩
  · intro w rfl
    have hq_pos : (1 : ℝ) ≤ dp1SumCoeff g h := by exact_mod_cast dp1SumCoeff_pos g h
    rw [archDenomLossDP1, exp_log (by linarith)]
    have hA_le : (Place.inf w).abv A ≤ 1 := hu 0
    have hD_le : (Place.inf w).abv D ≤ 1 := hu 1
    have hB_le : (Place.inf w).abv B₂ ≤ 1 := hu 2
    have hC_le : (Place.inf w).abv C₃ ≤ (dp1SumCoeff g h : ℝ) := by
      have hsq := branchPoly_unitBox_inf_le g h hg hh w hu
      rw [← hC_sq, map_pow] at hsq
      nlinarith [(Place.inf w).abv.nonneg C₃]
    have h2_abv : (Place.inf w).abv (2 : ℚ) = 2 := by rw [at_infinity]; norm_num
    fin_cases k
    · change (Place.inf w).abv (2 * B₂ * C₃ * D) ≤ 2 * (dp1SumCoeff g h : ℝ)
      rw [map_mul, map_mul, map_mul, h2_abv]
      calc 2 * (Place.inf w).abv B₂ * (Place.inf w).abv C₃ * (Place.inf w).abv D
          ≤ 2 * 1 * (dp1SumCoeff g h : ℝ) * 1 := by gcongr
        _ = 2 * (dp1SumCoeff g h : ℝ) := by ring
    · change (Place.inf w).abv (2 * A * B₂ * C₃) ≤ 2 * (dp1SumCoeff g h : ℝ)
      rw [map_mul, map_mul, map_mul, h2_abv]
      calc 2 * (Place.inf w).abv A * (Place.inf w).abv B₂ * (Place.inf w).abv C₃
          ≤ 2 * 1 * 1 * (dp1SumCoeff g h : ℝ) := by gcongr
        _ = 2 * (dp1SumCoeff g h : ℝ) := by ring
    · change (Place.inf w).abv (2 * A * C₃ * D) ≤ 2 * (dp1SumCoeff g h : ℝ)
      rw [map_mul, map_mul, map_mul, h2_abv]
      calc 2 * (Place.inf w).abv A * (Place.inf w).abv C₃ * (Place.inf w).abv D
          ≤ 2 * 1 * (dp1SumCoeff g h : ℝ) * 1 := by gcongr
        _ = 2 * (dp1SumCoeff g h : ℝ) := by ring
  · intro w rfl
    have hA_le : w.abv A ≤ 1 := hu 0
    have hD_le : w.abv D ≤ 1 := hu 1
    have hB_le : w.abv B₂ ≤ 1 := hu 2
    have h2_le : w.abv (2 : ℚ) ≤ 1 := int_le w 2
    have hC_le : w.abv C₃ ≤ 1 := by
      have hsq := polyValue_unitBox_fin_le (branchPoly g h) w hu
      rw [← hC_sq, map_pow] at hsq
      nlinarith [w.abv.nonneg C₃]
    fin_cases k
    · dsimp [denom]; rw [map_mul, map_mul, map_mul]
      exact (mul_le_of_le_one_right (by positivity) hD_le).trans
        ((mul_le_of_le_one_right (by positivity) hC_le).trans
          ((mul_le_of_le_one_right (by positivity) hB_le).trans h2_le))
    · dsimp [denom]; rw [map_mul, map_mul, map_mul]
      exact (mul_le_of_le_one_right (by positivity) hC_le).trans
        ((mul_le_of_le_one_right (by positivity) hB_le).trans
          ((mul_le_of_le_one_right (by positivity) hA_le).trans h2_le))
    · dsimp [denom]; rw [map_mul, map_mul, map_mul]
      exact (mul_le_of_le_one_right (by positivity) hD_le).trans
        ((mul_le_of_le_one_right (by positivity) hC_le).trans
          ((mul_le_of_le_one_right (by positivity) hA_le).trans h2_le))
  · intro w rfl hdenom_eq1 j
    have hA_le : w.abv A ≤ 1 := hu 0
    have hD_le : w.abv D ≤ 1 := hu 1
    have hB_le : w.abv B₂ ≤ 1 := hu 2
    have h2_le : w.abv (2 : ℚ) ≤ 1 := int_le w 2
    have hC_le : w.abv C₃ ≤ 1 := by
      have hsq := polyValue_unitBox_fin_le (branchPoly g h) w hu
      rw [← hC_sq, map_pow] at hsq
      nlinarith [w.abv.nonneg C₃]
    fin_cases k
    · have heq : w.abv (2 * B₂ * C₃ * D) = 1 := hdenom_eq1
      rw [map_mul, map_mul, map_mul] at heq
      have ⟨h123, hD1⟩ := mul_eq_one_of_le_one (by positivity) (w.abv.nonneg _)
        ((mul_le_of_le_one_right (by positivity) hC_le).trans
          ((mul_le_of_le_one_right (by positivity) hB_le).trans h2_le)) hD_le heq
      have ⟨h12, hC1⟩ := mul_eq_one_of_le_one (by positivity) (w.abv.nonneg _)
        ((mul_le_of_le_one_right (by positivity) hB_le).trans h2_le) hC_le h123
      have ⟨_, hB1⟩ := mul_eq_one_of_le_one (w.abv.nonneg _) (w.abv.nonneg _) h2_le hB_le h12
      fin_cases j
      · change w.abv b = 1
        rw [show b = B₂ / D ^ 2 by dsimp [B₂, D]; field_simp [ht], map_div₀, map_pow,
          hB1, hD1, one_pow, div_one]
      · change w.abv c = 1
        rw [show c = C₃ / D ^ 3 by dsimp [C₃, D]; field_simp [ht], map_div₀, map_pow,
          hC1, hD1, one_pow, div_one]
    · have heq : w.abv (2 * A * B₂ * C₃) = 1 := hdenom_eq1
      rw [map_mul, map_mul, map_mul] at heq
      have ⟨h123, hC1⟩ := mul_eq_one_of_le_one (by positivity) (w.abv.nonneg _)
        ((mul_le_of_le_one_right (by positivity) hB_le).trans
          ((mul_le_of_le_one_right (by positivity) hA_le).trans h2_le)) hC_le heq
      have ⟨h12, hB1⟩ := mul_eq_one_of_le_one (by positivity) (w.abv.nonneg _)
        ((mul_le_of_le_one_right (by positivity) hA_le).trans h2_le) hB_le h123
      have ⟨_, hA1⟩ := mul_eq_one_of_le_one (w.abv.nonneg _) (w.abv.nonneg _) h2_le hA_le h12
      fin_cases j
      · change w.abv (a ^ 3 / c) = 1
        rw [show a ^ 3 / c = A ^ 3 / C₃ by dsimp [A, C₃]; field_simp [ht],
          map_div₀, map_pow, hA1, hC1, one_pow, div_one]
      · change w.abv (b ^ 3 / c ^ 2) = 1
        rw [show b ^ 3 / c ^ 2 = B₂ ^ 3 / C₃ ^ 2 by dsimp [B₂, C₃]; field_simp [ht],
          map_div₀, map_pow, map_pow, hB1, hC1, one_pow, one_pow, div_one]
    · have heq : w.abv (2 * A * C₃ * D) = 1 := hdenom_eq1
      rw [map_mul, map_mul, map_mul] at heq
      have ⟨h123, hD1⟩ := mul_eq_one_of_le_one (by positivity) (w.abv.nonneg _)
        ((mul_le_of_le_one_right (by positivity) hC_le).trans
          ((mul_le_of_le_one_right (by positivity) hA_le).trans h2_le)) hD_le heq
      have ⟨h12, hC1⟩ := mul_eq_one_of_le_one (by positivity) (w.abv.nonneg _)
        ((mul_le_of_le_one_right (by positivity) hA_le).trans h2_le) hC_le h123
      have ⟨_, hA1⟩ := mul_eq_one_of_le_one (w.abv.nonneg _) (w.abv.nonneg _) h2_le hA_le h12
      fin_cases j
      · change w.abv a = 1
        rw [show a = A / D by dsimp [A, D]; field_simp [ht], map_div₀, hA1, hD1, div_one]
      · change w.abv c = 1
        rw [show c = C₃ / D ^ 3 by dsimp [C₃, D]; field_simp [ht], map_div₀, map_pow,
          hC1, hD1, one_pow, div_one]

private lemma ordinary_bound_dp1 {g h : BinaryForm} {m K l n : ℕ}
    (w : BatchDP1 g h m K l n) (hbase_ne : ∀ j : Slot m, w.coord j ≠ 0)
    (hg : g.IsHomogeneous 4) (hh : h.IsHomogeneous 6)
    (e_null : Place ℚ → ℝ)
    (hbound_null : ∀ (v : Place ℚ) (u : Fin 3 → ℚ), UnitBox v u →
      (∃ r : Fin 3, exp (-arch v (log 4)) ≤ v.abv (u r)) →
      ∃ j : Fin 3, exp (-e_null v) ≤ v.abv (polyValue (pderiv j (branchPoly g h)) u))
    (v : Place ℚ) (i : Fin m) :
    let e_tot := fun v' : Place ℚ => e_null v' + |log (v'.abv (3 : ℚ))|
    ∃ k : Fin 3, gradDP1 g h w.coord i k ≠ 0 ∧
      sieveBaseline e_tot (archLossDP1 g h) w.size K (ptDP1 w i 1) v +
        penalty v (ordinaryDP1 k (w.coord (some (i, 0))) (w.coord (some (i, 1))) (lastDP1 w i)) ≤
          log (v.abv (ratioDP1 k (w.coord (some (i, 0))) (w.coord (some (i, 1)))
            (lastDP1 w i) (gradDP1 g h w.coord i))) := by
  intro e_tot
  let a := w.coord (some (i, 0))
  let b := w.coord (some (i, 1))
  let c := lastDP1 w i
  obtain ⟨_, hv_pos, _, hsm, _, _, hprim⟩ := ptDP1_spec w i
  obtain ⟨hc0, hc1⟩ := coord_dp1_eq w i
  have hX1 : 1 ≤ w.size := le_trans (by decide) w.pos
  obtain ⟨t, ht, ht_log, hu, r, hr4⟩ :=
    normalize_weighted_dp1 hX1 v hv_pos hsm hprim
  have ha_eq : (ptDP1 w i 0 : ℚ) / (ptDP1 w i 1 : ℚ) = a := hc0.symm
  have hb_eq : (ptDP1 w i 2 : ℚ) / ((ptDP1 w i 1 : ℚ) ^ 2) = b := hc1.symm
  rw [ha_eq, hb_eq] at hu hr4
  obtain ⟨k, hk⟩ := hbound_null v ![t * a, t, t ^ 2 * b] hu ⟨r, hr4⟩
  have hscale_g : polyValue (pderiv k (branchPoly g h)) ![t * a, t, t ^ 2 * b] =
      t ^ (![5, 5, 4] k) * gradDP1 g h w.coord i k := by
    have h1 := pderiv_branchPoly_weighted_scale hg hh a 1 b t k
    rw [mul_one] at h1
    exact h1
  rw [hscale_g] at hk
  have hp_pos : 0 < v.abv (t ^ (![5, 5, 4] k) * gradDP1 g h w.coord i k) :=
    (exp_pos _).trans_le hk
  have hgk_ne : gradDP1 g h w.coord i k ≠ 0 :=
    fun hz => hp_pos.ne' (by rw [hz, mul_zero, map_zero])
  have hC_sq : (t ^ 3 * c) ^ 2 = polyValue (branchPoly g h) ![t * a, t, t ^ 2 * b] := by
    have h1 := branchPoly_weighted_scale hg hh a 1 b t
    rw [mul_one] at h1
    have h2 : polyValue (branchPoly g h) ![a, 1, b] = c ^ 2 := (onDP1_baseLift hg hh w i).symm
    rw [h1, h2]; ring
  obtain ⟨hdenom_ne, hratio_eq, hpen_le⟩ :=
    denom_penalty_dp1 g h hg hh v (hbase_ne (some (i, 0))) (hbase_ne (some (i, 1)))
      (lastDP1_ne w i) ht hu hC_sq k
  change v.abv (ratioDP1 k a b c (gradDP1 g h w.coord i)) =
    v.abv ((![-1, 3, 1] k : ℚ) * t * (t ^ (![5, 5, 4] k) * gradDP1 g h w.coord i k) / _) at hratio_eq
  have hnf_ne : (![-1, 3, 1] k : ℚ) ≠ 0 := by fin_cases k <;> norm_num
  have hlog_nf : - |log (v.abv (3 : ℚ))| ≤ log (v.abv (![-1, 3, 1] k : ℚ)) := by
    fin_cases k
    · change - |log (v.abv (3 : ℚ))| ≤ log (v.abv (-1 : ℚ))
      rw [v.abv.map_neg, map_one, log_one]
      linarith [abs_nonneg (log (v.abv (3 : ℚ)))]
    · change - |log (v.abv (3 : ℚ))| ≤ log (v.abv (3 : ℚ))
      exact neg_abs_le _
    · change - |log (v.abv (3 : ℚ))| ≤ log (v.abv (1 : ℚ))
      rw [map_one, log_one]
      linarith [abs_nonneg (log (v.abv (3 : ℚ)))]
  refine ⟨k, hgk_ne, ?_⟩
  rw [hratio_eq, map_div₀,
    log_div (v.abv.pos (mul_ne_zero (mul_ne_zero hnf_ne ht)
      (mul_ne_zero (pow_ne_zero _ ht) hgk_ne))).ne' (v.abv.pos hdenom_ne).ne',
    map_mul, map_mul,
    log_mul (mul_ne_zero (v.abv.pos hnf_ne).ne' (v.abv.pos ht).ne') hp_pos.ne',
    log_mul (v.abv.pos hnf_ne).ne' (v.abv.pos ht).ne']
  have hlog_gk : -e_null v ≤ log (v.abv (t ^ (![5, 5, 4] k) * gradDP1 g h w.coord i k)) :=
    (le_log_iff_exp_le hp_pos).mpr hk
  have harch_add : arch v (K * log w.size + log 2) =
      arch v (K * log w.size) + arch v (log 2) := by
    cases v <;> simp [arch, Place.IsInf]
  have harch_loss : arch v (archLossDP1 g h) =
      arch v (log 2) + arch v (archDenomLossDP1 g h) := by
    cases v <;> simp [arch, Place.IsInf, archLossDP1]
  dsimp [sieveBaseline, e_tot]
  linarith

/-! ## Weight-`1` placewise chart selection and product-formula balance -/

private lemma select_batch_dp1 {g h : BinaryForm} {m K l n : ℕ} [NeZero m]
    (w : BatchDP1 g h m K l n)
    (hcoord_ne : ∀ j : Slot m, w.coord j ≠ 0)
    (hshear_ne : ∀ i : Fin m, shear w.coord i ≠ 0)
    (ordPair : Fin m → Fin 3 → Fin 2 → ℚ) (ordJac : Fin m → Fin 3 → ℚ)
    (resDenom : Fin m → ℚ) (ordValid : Fin m → Fin 3 → Prop)
    (e : Place ℚ → ℝ) (he_nn : ∀ v, 0 ≤ e v) (archExtra : ℝ)
    (hres_unit : ∀ (v : FinPlace ℚ), v.abv w.modulus ≠ 1 → ∀ i : Fin m, v.abv (resDenom i) = 1)
    (hord_bound : ∀ (v : Place ℚ) (i : Fin m), ∃ k : Fin 3, ordValid i k ∧
      sieveBaseline e archExtra w.size K (ptDP1 w i 1) v + penalty v (ordPair i k) ≤
        log (v.abv (ordJac i k)))
    (v : Place ℚ) :
    ∃ a : ShearedMode (Fin 3) m, modeValid ordValid a ∧
      ((m : ℝ) - 2) * contribution w.modulus v - contribution w.parameter v +
        (∑ i : Fin m, sieveBaseline e archExtra w.size K (ptDP1 w i 1) v) +
          penalty v (modeFunctions ordPair w.coord a) ≤
            ∑ i : Fin m, log (v.abv (modeLocalJac ordJac resDenom w.coord i a)) := by
  by_cases hc : contribution w.modulus v = 0
  · rw [hc, mul_zero, zero_sub]
    choose k hk hl using hord_bound v
    refine ⟨some k, hk, ?_⟩
    have hb : ∑ i : Fin m, (sieveBaseline e archExtra w.size K (ptDP1 w i 1) v +
        penalty v (modePair ordPair w.coord i (some k))) ≤
          ∑ i : Fin m, log (v.abv (modeLocalJac ordJac resDenom w.coord i (some k))) :=
      sum_le_sum fun i _ => hl i
    rw [sum_add_distrib] at hb
    linarith only [hb, w.function_cost ordPair v (some k)]
  cases v with
  | inf v => exact (hc (contribution_inf v _)).elim
  | fin v =>
    have hv : v.abv w.modulus ≠ 1 := by
      intro he
      apply hc
      rw [show Place.fin v = v.place from rfl, contribution_fin, ord,
        show v.place.abv = v.abv from rfl, he, log_one, neg_zero]
    refine ⟨none, trivial, ?_⟩
    have hu : ∑ i : Fin m, sieveBaseline e archExtra w.size K (ptDP1 w i 1) v.place ≤ 0 := by
      refine sum_nonpos fun i _ => ?_
      rw [sieveBaseline, arch_eq_zero (by simp [Place.IsInf, FinPlace.place]),
        arch_eq_zero (by simp [Place.IsInf, FinPlace.place]),
        show v.place.abv = v.abv from rfl, ptDP1_v_unit w v hv i, log_one, sub_zero, sub_zero]
      exact sub_nonpos.mpr (he_nn _)
    rw [show Place.fin v = v.place from rfl, contribution_fin]
    refine le_trans ?_ (w.special_sum (pts_three_ne w) hcoord_ne hshear_ne
      ordPair ordJac resDenom v hv (hres_unit v hv))
    exact add_le_add_left ((add_le_of_nonpos_right hu).trans
      (sub_le_self _ (w.parameter_cost v.place).1)) _

private lemma balance_bound_dp1 {g h : BinaryForm} {m K l n : ℕ} [NeZero m]
    (w : BatchDP1 g h m K l n)
    (hcoord_ne : ∀ j : Slot m, w.coord j ≠ 0)
    (hshear_ne : ∀ i : Fin m, shear w.coord i ≠ 0)
    (ordPair : Fin m → Fin 3 → Fin 2 → ℚ) (ordJac : Fin m → Fin 3 → ℚ)
    (resDenom : Fin m → ℚ) (ordValid : Fin m → Fin 3 → Prop)
    (hres : ∀ i : Fin m, resDenom i ≠ 0)
    (hord_ne : ∀ (i : Fin m) (k : Fin 3) (j : Fin 2), ordPair i k j ≠ 0)
    (hjac_ne : ∀ (i : Fin m) (k : Fin 3), ordValid i k → ordJac i k ≠ 0)
    (e : Place ℚ → ℝ) (he_light : Light e) (he_nn : ∀ v, 0 ≤ e v) (archExtra : ℝ)
    (hres_unit : ∀ (v : FinPlace ℚ), v.abv w.modulus ≠ 1 → ∀ i : Fin m, v.abv (resDenom i) = 1)
    (hord_bound : ∀ (v : Place ℚ) (i : Fin m), ∃ k : Fin 3, ordValid i k ∧
      sieveBaseline e archExtra w.size K (ptDP1 w i 1) v + penalty v (ordPair i k) ≤
        log (v.abv (ordJac i k)))
    (hest : ∀ sel : Place ℚ → ShearedMode (Fin 3) m, (∀ v, modeValid ordValid (sel v)) →
      (∑ᶠ v, v.weight * (log (v.abv (modeJac ordJac resDenom w.coord (sel v))) -
        penalty v (modeFunctions ordPair w.coord (sel v)))) ≤ log w.size) :
    ((m : ℝ) - 2) * log w.modulus - log w.parameter +
      m * (0 - K * log w.size - mean e - archExtra) ≤ log w.size := by
  choose sel ha hl using select_batch_dp1 w hcoord_ne hshear_ne
    ordPair ordJac resDenom ordValid e he_nn archExtra hres_unit hord_bound
  let bal (v : Place ℚ) : ℝ :=
    ((m : ℝ) - 2) * contribution w.modulus v - contribution w.parameter v +
      (∑ i : Fin m, sieveBaseline e archExtra w.size K (ptDP1 w i 1) v) -
        log (v.abv (w.coord none)) - ∑ i : Fin m, log (v.abv (resDenom i))
  have hb_i (i : Fin m) : HasMean (sieveBaseline e archExtra w.size K (ptDP1 w i 1))
      (0 - K * log w.size - mean e - archExtra) := by
    have hv_ne : (ptDP1 w i 1 : ℚ) ≠ 0 := by exact_mod_cast (ptDP1_spec w i).2.1.ne'
    exact (((hasMean_log (P := Place ℚ) (ptDP1 w i 1 : ℚ)).sub (hasMean_arch _)).sub
      he_light.hasMean).sub (hasMean_arch _)
  have hbal_mean : HasMean bal (((m : ℝ) - 2) * log w.modulus - log w.parameter +
      m * (0 - K * log w.size - mean e - archExtra)) := by
    have hh := (((((contribution_mean w.modulus).const_mul ((m : ℝ) - 2)).sub
      (contribution_mean w.parameter)).add (hasMean_sum (s := univ)
        (f := fun i v => sieveBaseline e archExtra w.size K (ptDP1 w i 1) v)
        (m := fun _ => 0 - (K : ℝ) * log w.size - mean e - archExtra)
        (fun i _ => hb_i i))).sub (hasMean_log (w.coord none))).sub
          (hasMean_sum (s := univ)
            (f := fun i v => log (v.abv (resDenom i)))
            (m := fun _ => 0)
            (fun i _ => hasMean_log _))
    dsimp [bal]
    simpa only [abv_place, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_zero, sub_zero] using hh
  let g_fn (v : Place ℚ) := log (v.abv (modeJac ordJac resDenom w.coord (sel v))) -
    penalty v (modeFunctions ordPair w.coord (sel v))
  have hg_mean : HasMean g_fn (mean g_fn) := by
    refine ⟨(light_place _).mpr ?_, rfl⟩
    exact (finiteSupport_log (modeJac ordJac resDenom w.coord) sel).sub
      (finiteSupport_penalty (modeFunctions_ne hcoord_ne hshear_ne hord_ne) sel)
  refine (hbal_mean.le hg_mean ?_).trans (hest sel ha)
  intro v
  dsimp [g_fn, bal]
  rw [log_modeJac hcoord_ne hshear_ne hres hjac_ne v (ha v)]
  linarith only [hl v]

private lemma contradict_batch_balance_dp1 {g h : BinaryForm} {m K l n : ℕ}
    (w : BatchDP1 g h m K l n) (hm : 2 ≤ m)
    (gain : (m : ℝ) * K + 4 * K + 3 ≤ (m - 2 : ℝ) * n * l)
    {lossConst : ℝ} (hbig : (m : ℝ) * lossConst < log w.size)
    (hbal : ((m : ℝ) - 2) * log w.modulus - log w.parameter +
      m * (0 - K * log w.size - lossConst) ≤ log w.size) :
    False := by
  rw [SieveBatch.parameter, Nat.cast_pow, log_pow] at hbal
  push_cast at hbal
  have hy : 0 ≤ log w.size := log_nonneg (by
    exact_mod_cast (show 1 ≤ w.size from le_trans (by decide) w.pos))
  have hz : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have h1 := mul_le_mul_of_nonneg_right gain hy
  have h2 := mul_le_mul_of_nonneg_left w.log_modulus (sub_nonneg.mpr hz)
  ring_nf at hbal h1 h2
  linarith

def FewDP1 (g h : BinaryForm) (K l n : ℕ) : Prop :=
  ∀ᶠ X : ℕ in atTop, ∀ s : Finset Point, Set.InjOn proj (s : Set Point) →
    (∀ pt ∈ s, ChartDP1 g h (X ^ K) pt) → #s < 1 * X ^ stock l n

private lemma chart_few_dp1 {g h : BinaryForm} {m K l n : ℕ} [NeZero m]
    (hg : g.IsHomogeneous 4) (hh : h.IsHomogeneous 6) (hs : SmoothDP1 g h)
    (hl : budget n ≤ l) (hk : budget n + (K + 4) ≤ stock l n)
    (hm : 2 ≤ m)
    (gain : (m : ℝ) * K + 4 * K + 3 ≤ (m - 2 : ℝ) * n * l) :
    FewDP1 g h K l n := by
  obtain ⟨e_null, he_light, he_nn, hbound_null⟩ := smoothDP1_loss hs
  let e_tot (v : Place ℚ) : ℝ := e_null v + |log (v.abv (3 : ℚ))|
  have he_tot_light : Light e_tot :=
    he_light.add (light_log (P := Place ℚ) (3 : ℚ)).abs
  have he_tot_nn (v : Place ℚ) : 0 ≤ e_tot v :=
    add_nonneg (he_nn v) (abs_nonneg _)
  have ht_log : Tendsto (fun X : ℕ => log X) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨X₀, h₀⟩ := eventually_atTop.1
    (ht_log.eventually (eventually_gt_atTop ((m : ℝ) * (mean e_tot + archLossDP1 g h))))
  apply few_of_batch_limits (m := m) (K := 2 * K) (l := l) (n := n)
    (chartPred := ChartDP1Sq g h) (guardPart := fun z => z 2)
  · intro d hn
    refine ((not_eventually.mp hn).and_eventually (extract_dp1 hg hh hl hk d)).mono ?_
    rintro X ⟨hh_not, hex⟩
    push Not at hh_not
    obtain ⟨s, hinj, hcs, hcard⟩ := hh_not
    rw [one_mul] at hcard
    exact hex s hinj hcs hcard
  intro ι u w ht hi
  let z0 := batchCoordinates u w
  let c0 : Fin m → Limit u := fun j => up u fun i => lastDP1 (w i) j
  let L := generated z0 c0
  let φ : L →+* Limit u := L.val.toRingHom
  let z := basePoints z0 c0
  let c := otherPoints z0 c0
  have sM : ModelDP1 g h z c := model_dp1 hg hh hi
  have hcheap := cheap_batch ht
    (fun i j => by
      obtain ⟨heq, _, _, hsm, _, _, _⟩ := ptDP1_spec (w i) j
      rw [heq]
      refine ⟨?_, ?_, ?_⟩
      · change (ptDP1 (w i) j 0 * ptDP1 (w i) j 1).natAbs ≤ (w i).size ^ (2 * K)
        rw [Int.natAbs_mul]
        exact (Nat.mul_le_mul hsm.1 hsm.2.1).trans_eq (by rw [← pow_add, ← two_mul])
      · change (ptDP1 (w i) j 2).natAbs ≤ (w i).size ^ (2 * K)
        exact hsm.2.2.trans_eq (by rw [← pow_mul]; congr 1; ring)
      · change ((ptDP1 (w i) j 1) ^ 2).natAbs ≤ (w i).size ^ (2 * K)
        rw [Int.natAbs_pow]
        exact (Nat.pow_le_pow_left hsm.2.1 2).trans_eq (by rw [← pow_mul]; congr 1; ring))
    (extCoord := fun i j => lastDP1 (w i) j)
    (dExt := 4 * K + dp1SumCoeff g h) (extDenPow := 2)
    (fun i j => by
      obtain ⟨heq, hv, _, hsm, hon, _, _⟩ := ptDP1_spec (w i) j
      have hvQ : (ptDP1 (w i) j 1 : ℚ) ≠ 0 := by exact_mod_cast hv.ne'
      refine ⟨ptDP1 (w i) j 3 * ptDP1 (w i) j 1, ?_, ?_⟩
      · rw [heq]; dsimp [lastDP1, toSievePoint]
        push_cast; field_simp [hvQ]
      · rw [Int.natAbs_mul]
        have hy := y_dp1_natAbs_le hg hh hsm hon
        have hX2 : 2 ≤ (w i).size := le_trans (by decide) (w i).pos
        have hq : dp1SumCoeff g h ≤ (w i).size ^ dp1SumCoeff g h :=
          Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hX2 _)
        calc (ptDP1 (w i) j 3).natAbs * (ptDP1 (w i) j 1).natAbs
            ≤ (dp1SumCoeff g h * ((w i).size ^ K) ^ 3) * (w i).size ^ K :=
              Nat.mul_le_mul hy hsm.2.1
          _ ≤ ((w i).size ^ dp1SumCoeff g h * ((w i).size ^ K) ^ 3) * (w i).size ^ K :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hq)
          _ = (w i).size ^ (4 * K + dp1SumCoeff g h) := by
              rw [← pow_mul, mul_assoc, ← pow_add, ← pow_add]
              congr 1; ring)
  let ordPairE (j : Fin m) (k : Fin 3) : Fin 2 → L :=
    ordinaryDP1 k (z (some (j, 0))) (z (some (j, 1))) (c j)
  let ordJacE (j : Fin m) (k : Fin 3) : L :=
    ratioDP1 k (z (some (j, 0))) (z (some (j, 1))) (c j) (gradDP1 g h z j)
  let ordValidE (j : Fin m) (k : Fin 3) : Prop := gradDP1 g h z j k ≠ 0
  let ordPairQ (i : ι) (j : Fin m) (k : Fin 3) : Fin 2 → ℚ :=
    ordinaryDP1 k ((w i).coord (some (j, 0))) ((w i).coord (some (j, 1))) (lastDP1 (w i) j)
  let ordJacQ (i : ι) (j : Fin m) (k : Fin 3) : ℚ :=
    ratioDP1 k ((w i).coord (some (j, 0))) ((w i).coord (some (j, 1)))
      (lastDP1 (w i) j) (gradDP1 g h (w i).coord j)
  let ordValidQ (i : ι) (j : Fin m) (k : Fin 3) : Prop := gradDP1 g h (w i).coord j k ≠ 0
  have hn_z := sM.basis.1.ne_zero
  have hgval (j : Fin m) (k : Fin 3) :
      up u (fun i => gradDP1 g h (w i).coord j k) = φ (gradDP1 g h z j k) := by
    rw [map_gradDP1]
    exact up_polyValue3 u w j (pderiv k (branchPoly g h))
  have hsup := supply_batch ht hi (fun i j => lastDP1 (w i) j) hcheap sM.basis
    ordPairE ordJacE c ordValidE sM.nz
    (fun j k r => ordinaryDP1_ne (hn_z _) (hn_z _) (sM.nz j) k r)
    (fun j _ hk => ratioDP1_ne (hn_z _) (hn_z _) (sM.nz j) hk)
    (fun j k => ordinaryDP1_det _ _
      (by rw [pd_entry]; simp) (by rw [pd_entry]; simp)
      (by rw [pd_entry]; simp) (by rw [pd_entry]; simp)
      (by rw [sM.implicit, pd_entry, pd_entry]; simp)
      (by rw [sM.implicit, pd_entry, pd_entry]; simp)
      (by have he := weighted_euler_branchPoly hg hh (z (some (j, 0))) 1 (z (some (j, 1)))
          have heq_j := sM.equation j
          dsimp only [baseLiftDP1] at heq_j
          rw [one_mul, ← heq_j] at he
          exact he)
      (hn_z _) (hn_z _) (sM.nz j) k)
    (fun j k hlt r s l => by
      have hk_ne := hlt.ne
      exact ordinaryDP1_const _
        (by rw [pd_entry]; simp [hk_ne])
        (by rw [pd_entry]; simp [hk_ne])
        (by rw [sM.implicit, pd_entry, pd_entry]; simp [hk_ne]) l s)
    ordPairQ ordJacQ (fun i j => lastDP1 (w i) j) ordValidQ
    (fun j k r => by
      fin_cases k <;> fin_cases r <;>
        simp [ordPairQ, ordPairE, ordinaryDP1, pow_succ, pow_zero, div_eq_mul_inv,
          through_mul, through_inv]; all_goals rfl)
    (fun j k => by
      have h2_up : up u (fun _ : ι => (2 : ℚ)) = φ 2 :=
        (map_ofNat (up u) 2).trans (map_ofNat φ 2).symm
      have h3_up : up u (fun _ : ι => (3 : ℚ)) = φ 3 :=
        (map_ofNat (up u) 3).trans (map_ofNat φ 3).symm
      fin_cases k <;>
        simp [ordJacQ, ordJacE, ratioDP1, div_eq_mul_inv, through_mul, through_inv,
          through_neg, hgval, h2_up, h3_up] <;> rfl)
    (fun _ => rfl)
    (by
      have he : ∀ᶠ i in u, ∀ j k, gradDP1 g h z j k = 0 → gradDP1 g h (w i).coord j k = 0 := by
        refine eventually_all.mpr fun j => eventually_all.mpr fun k => ?_
        by_cases hg0 : gradDP1 g h z j k = 0
        · exact (Ultrafield.mk_eq_zero.mp ((hgval j k).trans (by rw [hg0, map_zero]))).mono
            fun _ e _ => e
        · exact .of_forall fun _ h' => (hg0 h').elim
      filter_upwards [he] with i hi_g j k hk hg0
      exact hk (hi_g j k hg0))
  obtain ⟨i, hXi, hc_ne, hs_ne, hest⟩ :=
    ((ht.eventually (eventually_ge_atTop X₀)).and hsup).exists
  have hbal := balance_bound_dp1 (w i) hc_ne hs_ne
    (ordPairQ i) (ordJacQ i) (lastDP1 (w i)) (ordValidQ i)
    (lastDP1_ne (w i))
    (fun j k r => ordinaryDP1_ne (hc_ne _) (hc_ne _) (lastDP1_ne (w i) j) k r)
    (fun j _ hk => ratioDP1_ne (hc_ne _) (hc_ne _) (lastDP1_ne (w i) j) hk)
    e_tot he_tot_light he_tot_nn (archLossDP1 g h)
    (fun v hv j => lastDP1_unit (w i) v hv j)
    (fun v j => ordinary_bound_dp1 (w i) hc_ne hg hh e_null hbound_null v j)
    hest
  have hbal' : ((m : ℝ) - 2) * log (w i).modulus - log (w i).parameter +
      m * (0 - K * log (w i).size - (mean e_tot + archLossDP1 g h)) ≤ log (w i).size := by
    linarith only [hbal]
  exact contradict_batch_balance_dp1 (w i) hm gain (h₀ (w i).size hXi) hbal'

/-! ## Parameter scales, chart bound, and global weighted-projective theorem -/

def widthDP1 (r : ℕ) : ℕ := budget (r + 1) + r + 9

private lemma scales_dp1 {g h : BinaryForm}
    (hg : g.IsHomogeneous 4) (hh : h.IsHomogeneous 6)
    (hs : SmoothDP1 g h) (r : ℕ) :
    FewDP1 g h (r * widthDP1 r) (widthDP1 r) (r + 1) := by
  have hl : budget (r + 1) ≤ widthDP1 r := by unfold widthDP1; omega
  have hw : 1 ≤ widthDP1 r := by unfold widthDP1; omega
  have hm : 2 ≤ 6 * (r + 1) := by omega
  let _ : NeZero (6 * (r + 1)) := ⟨by omega⟩
  refine chart_few_dp1 (m := 6 * (r + 1)) hg hh hs hl ?_ hm ?_
  · unfold stock widthDP1
    nlinarith
  · push_cast
    have hh_w : (1 : ℝ) ≤ widthDP1 r := by exact_mod_cast hw
    nlinarith [show 0 ≤ (r : ℝ) * widthDP1 r by positivity]

def ChartBoundDP1 (g h : BinaryForm) (ε C : ℝ) : Prop :=
  ∀ B : ℕ, 0 < B → ∀ s : Finset Point, Set.InjOn proj (s : Set Point) →
    (∀ pt ∈ s, ChartDP1 g h B pt) → (#s : ℝ) ≤ C * (B : ℝ) ^ (1 + ε)

theorem chart_bound_dp1 {g h : BinaryForm}
    (hg : g.IsHomogeneous 4) (hh : h.IsHomogeneous 6)
    (hs : SmoothDP1 g h) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ChartBoundDP1 g h ε C := by
  obtain ⟨r, hk, he⟩ := choose_sieve_scale (pad := 9) (by decide) hε
  change 0 < r * widthDP1 r at hk
  change (↑(stock (widthDP1 r) (r + 1)) : ℝ) ≤ (1 + ε) * ↑(r * widthDP1 r) at he
  let P (B : ℕ) (s : Finset Point) : Prop :=
    Set.InjOn proj (s : Set Point) ∧ ∀ pt ∈ s, ChartDP1 g h B pt
  have hf : ∀ᶠ X : ℕ in atTop, ∀ s : Finset Point,
      P (X ^ (r * widthDP1 r)) s → #s < 1 * X ^ stock (widthDP1 r) (r + 1) :=
    (scales_dp1 hg hh hs r).mono fun _ hX s ⟨hinj, hcs⟩ => hX s hinj hcs
  obtain ⟨C, hC, hb⟩ := dyadic_chart_bound (by decide : 0 < 1) P
    (fun {_ _} hle {_} hp => ⟨hp.1, fun pt hpt => (hp.2 pt hpt).mono hle⟩)
    hf hk he
  exact ⟨C, hC, fun B hB s hinj hcs => hb B hB s ⟨hinj, hcs⟩⟩

private lemma bound_pos_v_dp1 {g h : BinaryForm}
    (hg : g.IsHomogeneous 4) (hh : h.IsHomogeneous 6)
    (hs : SmoothDP1 g h) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℕ, 0 < B → ∀ s : Finset DP1Point,
      (∀ p ∈ s, 0 < p 1 ∧ WeightedSmallDP1 B p ∧
        OnDP1 g h p ∧ OffAccumulatingDP1 g h p ∧ IsPrimitiveDP1 p) →
      (#s : ℝ) ≤ C * (B : ℝ) ^ (1 + ε) := by
  obtain ⟨C_br, hC_br, hbr⟩ := branch_locus_dp1_bound hg hh hε
  obtain ⟨C_ch, hC_ch, hch⟩ := chart_bound_dp1 hg hh hs hε
  refine ⟨C_br + 2 * C_ch, by linarith, fun B hB s hpts => ?_⟩
  let s_y0 := s.filter fun p => p 3 = 0
  let s_ynz := s.filter fun p => ¬(p 3 = 0)
  have hsplit : #s = #s_y0 + #s_ynz := (s.card_filter_add_card_filter_not _).symm
  have hb_y0 : (#s_y0 : ℝ) ≤ C_br * (B : ℝ) ^ (1 + ε) := by
    refine hbr B hB s_y0 fun p hp => ?_
    obtain ⟨hps, hy0⟩ := mem_filter.mp hp
    obtain ⟨hv, hsm, hon, hoff, hprim⟩ := hpts p hps
    exact ⟨hv, hy0, hsm, hon, hoff, hprim⟩
  obtain ⟨s', hs'_sub, hinj_π, hcard2⟩ := choose_lifts_dp1 (g := g) (h := h) (s := s_ynz)
    (fun p hp => (hpts p (mem_filter.mp hp).1).1)
    (fun p hp => (hpts p (mem_filter.mp hp).1).2.2.1)
    (fun p hp => (hpts p (mem_filter.mp hp).1).2.2.2.2)
  let im := s'.image toSievePoint
  have hinj_im : Set.InjOn proj (im : Set Point) := by
    intro pt₁ h₁ pt₂ h₂ he
    obtain ⟨p₁, hp₁, rfl⟩ := mem_image.mp h₁
    obtain ⟨p₂, hp₂, rfl⟩ := mem_image.mp h₂
    exact congrArg toSievePoint (hinj_π hp₁ hp₂ he)
  have hchart_im : ∀ pt ∈ im, ChartDP1 g h B pt := by
    intro pt hpt
    obtain ⟨p, hp', rfl⟩ := mem_image.mp hpt
    obtain ⟨hps, hynz⟩ := mem_filter.mp (hs'_sub hp')
    obtain ⟨hv, hsm, hon, hoff, hprim⟩ := hpts p hps
    exact ⟨p, rfl, hv, hynz, hsm, hon, hoff, hprim⟩
  have hb_im : (#im : ℝ) ≤ C_ch * (B : ℝ) ^ (1 + ε) := hch B hB im hinj_im hchart_im
  have hb_ynz : (#s_ynz : ℝ) ≤ (2 * C_ch) * (B : ℝ) ^ (1 + ε) := by
    have h2 : (#s_ynz : ℝ) ≤ 2 * (#im : ℝ) := by exact_mod_cast hcard2
    linarith
  rw [hsplit, Nat.cast_add, add_mul]
  exact add_le_add hb_y0 hb_ynz

/-- **Manin's Conjecture (upper exponent) for every smooth del Pezzo surface of degree `1`
over `ℚ`**.

For every pair of homogeneous binary forms `g, h ∈ ℤ[U, V]` of degrees `4` and `6` whose
Weierstrass hypersurface `X : y² = x³ + g(u, v) x + h(u, v) ⊂ ℙ(1, 1, 2, 3)` is smooth
over `ℚ̄` (`SmoothDP1 g h`) and every `ε > 0`, there exists `C > 0` such that any finite
set `s` of pairwise `ℙ(1, 1, 2, 3)(ℚ)`-inequivalent (`WeightedSeparatedDP1 s`) nonzero
integral points `p = (u, v, x, y)` on `X` (`OnDP1 g h p`), away from the accumulating
genus-`0` curves of anticanonical degree `1` (`OffAccumulatingDP1 g h p`: the `≤ 240`
`ℚ`-rational `(-1)`-curves and the `≤ 12` `ℚ`-rational singular anticanonical fibres),
and of anticanonical base height `max(|u|, |v|, |x|^{1/2}) ≤ B` (`WeightedSmallDP1 B p`)
satisfies `#s ≤ C B^{1 + ε}` unconditionally. -/
theorem manin_degree_one_upper {g h : BinaryForm}
    (hg : g.IsHomogeneous 4) (hh : h.IsHomogeneous 6)
    (hs : SmoothDP1 g h) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℕ, 0 < B → ∀ s : Finset DP1Point, WeightedSeparatedDP1 s →
      (∀ p ∈ s, p ≠ 0 ∧ WeightedSmallDP1 B p ∧ OnDP1 g h p ∧ OffAccumulatingDP1 g h p) →
        (#s : ℝ) ≤ C * (B : ℝ) ^ (1 + ε) := by
  obtain ⟨C₁, hC₁, hb₁⟩ := bound_pos_v_dp1 hg hh hs hε
  obtain ⟨C₂, hC₂, hb₂⟩ := bound_pos_v_dp1
    (swapBinary_homogeneous hg) (swapBinary_homogeneous hh) (smoothDP1_swap hs) hε
  refine ⟨1 + C₁ + C₂, by linarith, fun B hB s hsep hpts => ?_⟩
  let s_norm := s.image normalizeDP1
  have hinj_norm : Set.InjOn normalizeDP1 (s : Set DP1Point) :=
    normalizeDP1_injOn hg hh hsep (fun p hp => (hpts p hp).1) (fun p hp => (hpts p hp).2.2.1)
  have hcard_norm : #s = #s_norm := (card_image_of_injOn hinj_norm).symm
  have hnorm_props : ∀ q ∈ s_norm,
      q ≠ 0 ∧ WeightedSmallDP1 B q ∧ OnDP1 g h q ∧ OffAccumulatingDP1 g h q ∧
        IsPrimitiveDP1 q ∧ (q 1 ≠ 0 → 0 < q 1) ∧ (q 1 = 0 → q 0 ≠ 0 → 0 < q 0) := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
    obtain ⟨hp_nz, hp_sm, hp_on, hp_off⟩ := hpts p hp
    obtain ⟨_, h_on, h_sm, h_off, h_prim, h_nz, hv_pos, hu_pos⟩ :=
      normalizeDP1_spec hg hh hp_nz hp_on
    exact ⟨h_nz, h_sm B hp_sm, h_on, h_off hp_off, h_prim, hv_pos, hu_pos⟩
  have hsep_norm : WeightedSeparatedDP1 s_norm := by
    intro q₁ hq₁ q₂ hq₂ heqv
    obtain ⟨p₁, hp₁, rfl⟩ := mem_image.mp hq₁
    obtain ⟨p₂, hp₂, rfl⟩ := mem_image.mp hq₂
    have e₁ := (normalizeDP1_spec hg hh (hpts p₁ hp₁).1 (hpts p₁ hp₁).2.2.1).1
    have e₂ := (normalizeDP1_spec hg hh (hpts p₂ hp₂).1 (hpts p₂ hp₂).2.2.1).1
    have ep : WeightedEquivDP1 p₁ p₂ := e₁.symm.trans (WeightedEquivDP1.trans heqv e₂)
    exact congrArg normalizeDP1 (hsep p₁ hp₁ p₂ hp₂ ep)
  let s_00 := s_norm.filter fun q => q 0 = 0 ∧ q 1 = 0
  let s_v := s_norm.filter fun q => 0 < q 1
  let s_u := s_norm.filter fun q => q 1 = 0 ∧ 0 < q 0
  have hcov : s_norm ⊆ s_00 ∪ s_v ∪ s_u := by
    intro q hq
    obtain ⟨_, _, _, _, _, hv_pos, hu_pos⟩ := hnorm_props q hq
    by_cases hv0 : q 1 = 0
    · by_cases hu0 : q 0 = 0
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hq, hu0, hv0⟩))
      · exact mem_union_right _ (mem_filter.mpr ⟨hq, hv0, hu_pos hv0 hu0⟩)
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hq, hv_pos hv0⟩))
  have hcard_le : #s_norm ≤ #s_00 + #s_v + #s_u :=
    (card_le_card hcov).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
  have hB1 : (1 : ℝ) ≤ (B : ℝ) ^ (1 + ε) :=
    Real.one_le_rpow (by exact_mod_cast hB) (by linarith)
  have hb_00 : (#s_00 : ℝ) ≤ 1 * (B : ℝ) ^ (1 + ε) := by
    have hc1 : #s_00 ≤ 1 := card_uv_zero_le_one hg hh
      (fun p hp q hq => hsep_norm p (mem_filter.mp hp).1 q (mem_filter.mp hq).1)
      (fun q hq => (hnorm_props q (mem_filter.mp hq).1).1)
      (fun q hq => (hnorm_props q (mem_filter.mp hq).1).2.2.1)
      (fun q hq => (mem_filter.mp hq).2)
    have hc1R : (#s_00 : ℝ) ≤ 1 := by exact_mod_cast hc1
    linarith
  have hb_v : (#s_v : ℝ) ≤ C₁ * (B : ℝ) ^ (1 + ε) := by
    refine hb₁ B hB s_v fun q hq => ?_
    obtain ⟨hqn, hv⟩ := mem_filter.mp hq
    obtain ⟨_, hsm, hon, hoff, hprim, _, _⟩ := hnorm_props q hqn
    exact ⟨hv, hsm, hon, hoff, hprim⟩
  have hb_u : (#s_u : ℝ) ≤ C₂ * (B : ℝ) ^ (1 + ε) := by
    let t_u := s_u.image swapUV
    have hcard_tu : #t_u = #s_u := card_image_of_injective _ swapUV_injective
    rw [← hcard_tu]
    refine hb₂ B hB t_u fun r hr => ?_
    obtain ⟨q, hqu, rfl⟩ := mem_image.mp hr
    obtain ⟨hqn, _, hu_pos⟩ := mem_filter.mp hqu
    obtain ⟨_, hsm, hon, hoff, hprim, _, _⟩ := hnorm_props q hqn
    exact ⟨hu_pos, weightedSmallDP1_swap hsm, onDP1_swap hon,
      offAccumulatingDP1_swap hoff, isPrimitiveDP1_swap hprim⟩
  have hcast_le : (#s : ℝ) ≤ (#s_00 : ℝ) + (#s_v : ℝ) + (#s_u : ℝ) := by
    rw [hcard_norm]
    exact_mod_cast hcard_le
  linarith

end TruthMines.DelPezzoDegreeOne

end
