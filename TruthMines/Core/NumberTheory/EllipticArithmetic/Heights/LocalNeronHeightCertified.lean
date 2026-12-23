module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Heights.LocalNeronFiniteFormula

/-!
# Certified Tate–Silverman evaluation over number fields

The exact finite-place coordinate formula and a signed geometric
archimedean error bound enclose the existing degree-normalized global
Néron–Tate height. The three pieces are an explicit finite support,
a partial sum of the genuine homogeneous Tate correction, and an
explicit bound in terms of its homogeneous reconstruction coefficients.

The height and weights are those of the all-place decomposition in
Müller–Stoll, §3 and Remark 3.1, with Silverman's discriminant normalization.
The error estimate uses Tate's series as in Silverman, *Computing Heights
on Elliptic Curves*, and the signed bound of Cremona–Prickett–Siksek,
Proposition 7. We use coefficient-sum envelopes, not optimal extrema.
This is an exact-real error guarantee, not a claim about bit complexity.
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.EllipticArithmetic

open WeierstrassCurve IsLocalRing IsDedekindDomain.HeightOneSpectrum
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Local
open LocalReduction
open scoped Classical

set_option autoImplicit false

variable {A : Type*} [Field A] [NumberField A] {p : ℕ} [Fact p.Prime] (v : PPlace A p)
local notation "K" => v.place.Completion
local notation "O" => integers K

private theorem valuation_eq_one_of_norm_one (x : K) (hx : ‖x‖ = 1) :
    (IsDiscreteValuationRing.maximalIdeal O).valuation K x = 1 := by
  let I := IsDiscreteValuationRing.maximalIdeal O
  let X : O := ⟨x, mem_integers.mpr hx.le⟩
  have hle : I.valuation K x ≤ 1 := valuation_le_one I X
  refine le_antisymm hle (le_of_not_gt fun hlt ↦ ?_)
  have hmem := (valuation_lt_one_iff_mem I X).mp hlt
  exact hx.not_lt ((mem_maximalIdeal_iff_norm (x := X)).mp hmem)

private theorem minimal_of_integral_unit_disc (W : WeierstrassCurve K) [W.IsIntegral O]
    (hD : ‖W.Δ‖ = 1) : W.IsMinimal O := by
  let I := IsDiscreteValuationRing.maximalIdeal O
  have hD' : I.valuation K W.Δ = 1 := valuation_eq_one_of_norm_one v W.Δ hD
  refine ⟨⟨by simpa only [one_smul] using (inferInstance : W.IsIntegral O), ?_⟩⟩
  intro C hC _
  change (valuation_Δ_aux O (C • W)).val ≤ (valuation_Δ_aux O ((1 : VariableChange K) • W)).val
  rw [one_smul, valuation_Δ_aux_eq_of_isIntegral O (C • W),
    valuation_Δ_aux_eq_of_isIntegral O W, hD', ← integralModel_Δ_eq O (C • W)]
  exact valuation_le_one I _

private theorem placeHeight_zero_of_unit_disc_and_integral_x
    (W : WeierstrassCurve K) [W.IsElliptic] [W.IsIntegral O] {x y : K}
    (hP : W.toAffine.Nonsingular x y) (hD : ‖W.Δ‖ = 1) (hx : ‖x‖ ≤ 1) :
    localNeronHeight (NormedField.toAbsoluteValue K) W ⟨Affine.Point.some x y hP, by simp⟩ = 0 := by
  let : W.IsMinimal O := minimal_of_integral_unit_disc v W hD
  have hG : W.HasGoodReduction O := { goodReduction := valuation_eq_one_of_norm_one v W.Δ hD }
  have hs := some_mem_placeNativeSmoothReductionSubgroup_of_goodReduction v W hG hP
  rw [finitePlace_localNeronHeight_eq_of_smooth v W hP hs, max_eq_left hx, hD, Real.log_one]
  norm_num

private theorem numberFieldHeight_zero_of_small_coeffs
    (W : WeierstrassCurve A) [W.IsElliptic] {x y : A} (hP : W.toAffine.Nonsingular x y)
    (h₁ : v.place.abv W.a₁ ≤ 1) (h₂ : v.place.abv W.a₂ ≤ 1) (h₃ : v.place.abv W.a₃ ≤ 1)
    (h₄ : v.place.abv W.a₄ ≤ 1) (h₆ : v.place.abv W.a₆ ≤ 1)
    (hD : v.place.abv W.Δ = 1) (hx : v.place.abv x ≤ 1) :
    localNeronHeight v.place.abv W ⟨Affine.Point.some x y hP, by simp⟩ = 0 := by
  let V := W.baseChange K
  let f := algebraMap A K
  have hNorm (a : A) : ‖f a‖ = v.place.abv a := v.place.norm_algebraMap a
  have lift (a : A) (ha : v.place.abv a ≤ 1) : ∃ z : O, algebraMap O K z = f a :=
    ⟨⟨f a, mem_integers.mpr ((hNorm a).le.trans ha)⟩, rfl⟩
  let : V.IsIntegral O := isIntegral_of_exists_lift O
    (lift W.a₁ h₁) (lift W.a₂ h₂) (lift W.a₃ h₃) (lift W.a₄ h₄) (lift W.a₆ h₆)
  have hVD : ‖V.Δ‖ = 1 := by
    change ‖(W.map f).Δ‖ = 1
    rw [W.map_Δ]
    exact (hNorm W.Δ).trans hD
  let P : {Q : W.toAffine.Point // Q ≠ 0} := ⟨Affine.Point.some x y hP, by simp⟩
  let Q := baseChangePointHom K W P.val
  have hQ0 : Q ≠ 0 := fun h ↦
    P.2 (baseChangePointHom_injective K W (h.trans (map_zero _).symm))
  obtain ⟨hQ, hcoords⟩ := baseChangePointHom_some K W hP
  have hQeq : (⟨Q,hQ0⟩ : {R : V.toAffine.Point // R ≠ 0}) =
      ⟨Affine.Point.some (f x) (f y) hQ, by simp⟩ := Subtype.ext hcoords
  have H := localNeronHeight_baseChange_eq v.place.abv (NormedField.toAbsoluteValue K) hNorm W P
  change localNeronHeight (NormedField.toAbsoluteValue K) V ⟨Q,hQ0⟩ = _ at H
  exact H.symm.trans ((congrArg (localNeronHeight (NormedField.toAbsoluteValue K) V) hQeq).trans
    (placeHeight_zero_of_unit_disc_and_integral_x v V hQ hVD ((hNorm x).le.trans hx)))

/-- The curve coefficients, discriminant, and x-coordinate used for local support. -/
noncomputable def heightCertificationScalars (W : WeierstrassCurve A) (x : A) : Finset A :=
  {W.a₁,W.a₂,W.a₃,W.a₄,W.a₆,W.Δ,x}

/-- A finite superset of the places contributing to the local height of `(x,y)`. -/
noncomputable def heightCertificationPlaces (W : WeierstrassCurve A) (x : A) :
    Finset (Place A) :=
  (Finset.univ.image Place.inf) ∪ (heightCertificationScalars W x).biUnion
    (fun a ↦ (Place.hasFiniteSupport_log a).toFinset)

private theorem localNeronHeight_eq_zero_off_relevant_places
    (W : WeierstrassCurve A) [W.IsElliptic] {x y : A} (hP : W.toAffine.Nonsingular x y)
    (u : Place A) (hu : u ∉ heightCertificationPlaces W x) :
    localNeronHeight u.abv W ⟨Affine.Point.some x y hP, by simp⟩ = 0 := by
  have hlog (a : A) (ha : a ∈ heightCertificationScalars W x) : Real.log (u.abv a) = 0 := by
    by_contra hn
    apply hu
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨a,ha,(Place.hasFiniteSupport_log a).mem_toFinset.mpr hn⟩)
  have hle (a : A) (ha : a ∈ heightCertificationScalars W x) : u.abv a ≤ 1 := by
    by_contra hn
    have h := Real.log_pos (lt_of_not_ge hn)
    rw [hlog a ha] at h
    exact (lt_irrefl 0) h
  have hDlog := hlog W.Δ (by simp [heightCertificationScalars])
  have hDle := hle W.Δ (by simp [heightCertificationScalars])
  have hΔne : W.Δ ≠ 0 := isUnit_iff_ne_zero.mp (W.isElliptic_iff.mp ‹W.IsElliptic›)
  have hD : u.abv W.Δ = 1 := by
    by_contra hn
    have h := Real.log_lt_log (u.abv.pos hΔne) (lt_of_le_of_ne hDle hn)
    rw [hDlog, Real.log_one] at h
    exact (lt_irrefl 0) h
  cases u with
  | inf z =>
    exact (hu (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨z,Finset.mem_univ _,rfl⟩))).elim
  | fin z =>
    let v : PPlace A z.resPrime.val := ⟨z,rfl⟩
    let : Fact z.resPrime.val.Prime := ⟨z.resPrime.property⟩
    exact numberFieldHeight_zero_of_small_coeffs v W hP
      (hle W.a₁ (by simp [heightCertificationScalars])) (hle W.a₂ (by simp [heightCertificationScalars]))
      (hle W.a₃ (by simp [heightCertificationScalars])) (hle W.a₄ (by simp [heightCertificationScalars]))
      (hle W.a₆ (by simp [heightCertificationScalars])) hD (hle x (by simp [heightCertificationScalars]))


open NumberField
open scoped BigOperators

section AnalyticTail

private theorem geometric_quarter_tail (q : ℝ) (N : ℕ) :
    (∑' n : ℕ, (1 / 4 : ℝ) ^ (n + N + 1) * q) =
      (1 / 4 : ℝ) ^ N * q / 3 := by
  have hrewrite : (fun n : ℕ ↦ (1 / 4 : ℝ) ^ (n + N + 1) * q) =
      (fun n : ℕ ↦ (1 / 4 : ℝ) ^ n * ((1 / 4 : ℝ) ^ (N + 1) * q)) := by
    funext n
    rw [Nat.add_assoc, pow_add, mul_assoc]
  rw [hrewrite, tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num), pow_succ]
  ring

private theorem geometric_quarter_tail_summable (q : ℝ) (N : ℕ) :
    Summable (fun n : ℕ ↦ (1 / 4 : ℝ) ^ (n + N + 1) * q) := by
  simp_rw [Nat.add_assoc, pow_add, mul_assoc]
  exact (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
    (by norm_num : (1 / 4 : ℝ) < 1)).mul_right _

variable {B : Type*} [Field B] [DecidableEq B]

/-- Candidate signed tail bound with the actual duplication-ratio bounds;
next prove the two input bounds from the existing homogeneous certificate. -/
private theorem localTateSeries_tail_interval (v : AbsoluteValue B ℝ)
    (W : WeierstrassCurve B) [W.IsElliptic] (P : W.toAffine.Point)
    (N : ℕ) (L U : ℝ)
    (hL : ∀ Q : W.toAffine.Point, L ≤ logDuplicationRatio v W Q)
    (hU : ∀ Q : W.toAffine.Point, logDuplicationRatio v W Q ≤ U) :
    let error := (∑' n, localTateSeriesTerm v W P n) -
      ∑ n ∈ Finset.range N, localTateSeriesTerm v W P n
    (1 / 4 : ℝ) ^ N * L / 3 ≤ error ∧ error ≤ (1 / 4 : ℝ) ^ N * U / 3 := by
  let f := localTateSeriesTerm v W P
  have hf : Summable f := summable_localTateSeriesTerm v W P
  have hTail : Summable (fun n : ℕ ↦ f (n + N)) :=
    hf.comp_injective (fun _ _ h ↦ Nat.add_right_cancel h)
  change _ ≤ (∑' n, f n) - ∑ n ∈ Finset.range N, f n ∧
    (∑' n, f n) - ∑ n ∈ Finset.range N, f n ≤ _
  rw [← hf.sum_add_tsum_nat_add N, add_sub_cancel_left, ← geometric_quarter_tail L N,
    ← geometric_quarter_tail U N]
  refine ⟨Summable.tsum_le_tsum (fun n ↦ ?_) (geometric_quarter_tail_summable L N) hTail,
    Summable.tsum_le_tsum (fun n ↦ ?_) hTail (geometric_quarter_tail_summable U N)⟩
  · exact mul_le_mul_of_nonneg_left (hL _) (by positivity)
  · exact mul_le_mul_of_nonneg_left (hU _) (by positivity)

/-- The discriminant-normalized local height with only the first `N` Tate terms. -/
noncomputable def truncatedLocalNeronHeight (v : AbsoluteValue B ℝ)
    (W : WeierstrassCurve B) [W.IsElliptic] (P : {P : W.toAffine.Point // P ≠ 0})
    (N : ℕ) : ℝ :=
  (1 / 2 : ℝ) * (Real.log (⨆ j, v (P.val.xRep j)) +
    ∑ n ∈ Finset.range N, localTateSeriesTerm v W P.val n) - Real.log (v W.Δ) / 12

/-- The signed geometric tail for the actual discriminant-normalized local
height, before installing the explicit homogeneous coefficient constants. -/
private theorem localNeronHeight_trunc_interval (v : AbsoluteValue B ℝ)
    (W : WeierstrassCurve B) [W.IsElliptic] (P : {P : W.toAffine.Point // P ≠ 0})
    (N : ℕ) (L U : ℝ)
    (hL : ∀ Q : W.toAffine.Point, L ≤ logDuplicationRatio v W Q)
    (hU : ∀ Q : W.toAffine.Point, logDuplicationRatio v W Q ≤ U) :
    let e := localNeronHeight v W P - truncatedLocalNeronHeight v W P N
    (1 / 4 : ℝ) ^ N * L / 6 ≤ e ∧ e ≤ (1 / 4 : ℝ) ^ N * U / 6 := by
  dsimp only
  have he : localNeronHeight v W P - truncatedLocalNeronHeight v W P N =
      (1 / 2 : ℝ) * ((∑' n, localTateSeriesTerm v W P.val n) -
        ∑ n ∈ Finset.range N, localTateSeriesTerm v W P.val n) := by
    unfold localNeronHeight localNumberFieldNeronTateHeight truncatedLocalNeronHeight
    ring
  rw [he]
  obtain ⟨hl, hu⟩ := localTateSeries_tail_interval v W P.val N L U hL hU
  exact ⟨by linarith [hl], by linarith [hu]⟩


end AnalyticTail

/-- Evaluate on a minimal local equation selected by the DVR minimal-model
existence theorem, using the actual transported point. -/
noncomputable def minCoordinatesAtPlace (W : WeierstrassCurve A) [W.IsElliptic]
    (P : {P : W.toAffine.Point // P ≠ 0}) : ℝ := by
  let E : WeierstrassCurve K := W.baseChange K
  let T : {C : VariableChange K // (C • E).IsMinimal O} :=
    ⟨(E.exists_isMinimal O).choose, (E.exists_isMinimal O).choose_spec⟩
  let : (T.val • E).IsMinimal O := T.property
  exact finitePlaceHeightCoordinateFormula v (T.val • E)
    ((variableChangePointEquiv T.val E).symm (baseChangePointHom K W P.val))

private theorem minCoordinatesAtPlace_eq (W : WeierstrassCurve A) [W.IsElliptic]
    (P : {P : W.toAffine.Point // P ≠ 0}) :
    minCoordinatesAtPlace v W P = localNeronHeight v.place.abv W P := by
  let E : WeierstrassCurve K := W.baseChange K
  let T : {C : VariableChange K // (C • E).IsMinimal O} :=
    ⟨(E.exists_isMinimal O).choose, (E.exists_isMinimal O).choose_spec⟩
  let : (T.val • E).IsMinimal O := T.property
  exact (numberField_localNeronHeight_finitePlace_eq_coordinates v W T.val P.2).symm

/-- Exact finite coordinate evaluation and truncated archimedean evaluation. -/
noncomputable def certifiedHeightPlaceApprox (u : Place A) (W : WeierstrassCurve A)
    [W.IsElliptic] (P : {P : W.toAffine.Point // P ≠ 0}) (N : ℕ) : ℝ :=
  match u with
  | .inf z => truncatedLocalNeronHeight (Place.inf z).abv W P N
  | .fin z =>
    letI : Fact z.resPrime.val.Prime := ⟨z.resPrime.property⟩
    minCoordinatesAtPlace (⟨z,rfl⟩ : PPlace A z.resPrime.val) W P

private noncomputable def weightedArchError (u : Place A) (N : ℕ)
    (B : InfinitePlace A → ℝ) : ℝ :=
  match u with
  | .inf z => (Place.inf z).weight * ((1 / 4 : ℝ) ^ N * B z / 6)
  | .fin _ => 0

private theorem globalNeronHeight_trunc_interval
    (W : WeierstrassCurve A) [W.IsElliptic] {x y : A} (hP : W.toAffine.Nonsingular x y)
    (N : ℕ) (L U : InfinitePlace A → ℝ)
    (hL : ∀ z : InfinitePlace A, ∀ P : W.toAffine.Point,
      L z ≤ logDuplicationRatio (Place.inf z).abv W P)
    (hU : ∀ z : InfinitePlace A, ∀ P : W.toAffine.Point,
      logDuplicationRatio (Place.inf z).abv W P ≤ U z) :
    let P : {P : W.toAffine.Point // P ≠ 0} := ⟨Affine.Point.some x y hP, by simp⟩
    let S := heightCertificationPlaces W x
    let e := numberFieldNeronTateHeight W P.val / (Module.finrank ℚ A : ℝ) -
      ∑ u ∈ S, u.weight * certifiedHeightPlaceApprox u W P N
    (∑ u ∈ S, weightedArchError u N L) ≤ e ∧ e ≤ ∑ u ∈ S, weightedArchError u N U := by
  dsimp only
  let P : {P : W.toAffine.Point // P ≠ 0} := ⟨Affine.Point.some x y hP, by simp⟩
  let S := heightCertificationPlaces W x
  have he :
      numberFieldNeronTateHeight W P.val / (Module.finrank ℚ A : ℝ) =
        ∑ u ∈ S, u.weight * localNeronHeight u.abv W P := by
    rw [numberFieldNeronTateHeight_eq_sum_localNeronHeight W P]
    exact finsum_eq_sum_of_support_subset _ fun u hu ↦ by
      by_contra hn
      exact hu (by simp [P, localNeronHeight_eq_zero_off_relevant_places W hP u hn])
  change _ ≤ numberFieldNeronTateHeight W P.val / (Module.finrank ℚ A : ℝ) -
      ∑ u ∈ S, u.weight * certifiedHeightPlaceApprox u W P N ∧
    numberFieldNeronTateHeight W P.val / (Module.finrank ℚ A : ℝ) -
      ∑ u ∈ S, u.weight * certifiedHeightPlaceApprox u W P N ≤ _
  rw [he, ← Finset.sum_sub_distrib]
  constructor
  · apply Finset.sum_le_sum
    intro u _
    cases u with
    | inf z =>
      have hh := (localNeronHeight_trunc_interval (Place.inf z).abv W P N
        (L z) (U z) (hL z) (hU z)).1
      simpa only [weightedArchError, certifiedHeightPlaceApprox, mul_sub] using
        mul_le_mul_of_nonneg_left hh (Place.inf z).weight_pos.le
    | fin z => simp [weightedArchError, certifiedHeightPlaceApprox, minCoordinatesAtPlace_eq]
  · apply Finset.sum_le_sum
    intro u _
    cases u with
    | inf z =>
      have hh := (localNeronHeight_trunc_interval (Place.inf z).abv W P N
        (L z) (U z) (hL z) (hU z)).2
      simpa only [weightedArchError, certifiedHeightPlaceApprox, mul_sub] using
        mul_le_mul_of_nonneg_left hh (Place.inf z).weight_pos.le
    | fin z => simp [weightedArchError, certifiedHeightPlaceApprox, minCoordinatesAtPlace_eq]

private theorem weightedArchError_sum (W : WeierstrassCurve A) (x : A) (N : ℕ)
    (B : InfinitePlace A → ℝ) :
    (∑ u ∈ heightCertificationPlaces W x, weightedArchError u N B) =
      ∑ z : InfinitePlace A, (Place.inf z).weight * ((1 / 4 : ℝ) ^ N * B z / 6) := by
  let I := Finset.univ.image (Place.inf : InfinitePlace A → Place A)
  have hIS : I ⊆ heightCertificationPlaces W x := Finset.subset_union_left
  have hz u (_ : u ∈ heightCertificationPlaces W x) (hu : u ∉ I) :
      weightedArchError u N B = 0 := by
    cases u with
    | fin z => rfl
    | inf z => exact (hu (Finset.mem_image.mpr ⟨z,Finset.mem_univ _,rfl⟩)).elim
  rw [← Finset.sum_subset hIS hz]
  change (∑ u ∈ Finset.univ.image (Place.inf : InfinitePlace A → Place A),
    weightedArchError u N B) = _
  rw [Finset.sum_image (fun a _ b _ h ↦ Place.inf.inj h)]
  rfl

/-- Certified all-place evaluation of the degree-normalized Néron–Tate
height. The finite terms are exact Silverman coordinates on Mathlib's
minimal local equations, and the remaining point-independent error
envelope uses only real and complex coefficient bounds. -/
theorem numberFieldNeronTateHeight_certified_coordinate_enclosure
    (W : WeierstrassCurve A) [W.IsElliptic] {x y : A} (hP : W.toAffine.Nonsingular x y)
    (N : ℕ) :
    let P : {P : W.toAffine.Point // P ≠ 0} := ⟨Affine.Point.some x y hP, by simp⟩
    let S := heightCertificationPlaces W x
    let L := fun z : InfinitePlace A ↦ -Real.log (3 * addSubInverseCeiling (Place.inf z).abv W)
    let U := fun z : InfinitePlace A ↦ Real.log (4 * addSubUpperCeiling (Place.inf z).abv W)
    let e := numberFieldNeronTateHeight W P.val / (Module.finrank ℚ A : ℝ) -
      ∑ u ∈ S, u.weight * certifiedHeightPlaceApprox u W P N
    (∑ z : InfinitePlace A, (Place.inf z).weight * ((1 / 4 : ℝ) ^ N * L z / 6)) ≤ e ∧
      e ≤ ∑ z : InfinitePlace A, (Place.inf z).weight * ((1 / 4 : ℝ) ^ N * U z / 6) := by
  dsimp only
  simpa only [weightedArchError_sum] using
    (globalNeronHeight_trunc_interval W hP N
      (fun z ↦ -Real.log (3 * addSubInverseCeiling (Place.inf z).abv W))
      (fun z ↦ Real.log (4 * addSubUpperCeiling (Place.inf z).abv W))
      (fun z Q ↦ (logDuplicationRatio_explicit_bounds (Place.inf z).abv W Q).1)
      (fun z Q ↦ (logDuplicationRatio_explicit_bounds (Place.inf z).abv W Q).2))

end TruthMines.Core.NumberTheory.EllipticArithmetic
