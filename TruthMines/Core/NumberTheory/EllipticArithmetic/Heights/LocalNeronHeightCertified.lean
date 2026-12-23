module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Heights.LocalNeronFiniteFormula
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Heights.LocalTateModelBounds

/-!
# Certified Tate–Silverman evaluation over number fields

The exact finite-place coordinate formula and a signed geometric
archimedean error bound enclose the existing degree-normalized global
Néron–Tate height. The three pieces are an explicit finite support,
a partial sum of the genuine homogeneous Tate correction, and a signed
envelope in the quantities of the given Weierstrass model.

The place weights are those in Müller–Stoll, §3 and Remark 3.1.
The result uses their canonical x-height divided by two, and uses
Silverman's discriminant-normalized local summands. The tail uses
the signed geometric estimate in Tate's series; compare
Cremona–Prickett–Siksek, Proposition 7, for the untruncated correction
and optimal extrema. Here the bounds are explicit and model-dependent,
not those optimal extrema. The caller can supply the finite support
cover and its minimalizing changes. This is an exact-real enclosure,
not an executable evaluator or a complexity bound.
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.EllipticArithmetic

open WeierstrassCurve IsLocalRing IsDedekindDomain.HeightOneSpectrum
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Local
open LocalReduction
open scoped Classical

set_option autoImplicit false

variable {A : Type*} [Field A] [NumberField A]
variable {p : ℕ} [Fact p.Prime] (v : PPlace A p)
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

variable [DecidableEq A]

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

/-- The valuation conditions that guarantee good reduction and an integral
x-coordinate on the given Weierstrass equation. -/
def heightCertificationIntegralGood (W : WeierstrassCurve A) (x : A) (u : Place A) : Prop :=
  u.abv W.a₁ ≤ 1 ∧ u.abv W.a₂ ≤ 1 ∧ u.abv W.a₃ ≤ 1 ∧ u.abv W.a₄ ≤ 1 ∧
    u.abv W.a₆ ≤ 1 ∧ u.abv W.Δ = 1 ∧ u.abv x ≤ 1

/-- All infinite places and the finite places where the equation or
x-coordinate is not integral, or where the discriminant is not a unit. -/
noncomputable def heightCertificationPlaces (W : WeierstrassCurve A) (x : A) :
    Finset (Place A) :=
  (Finset.univ.image Place.inf) ∪
    ((heightCertificationScalars W x).biUnion
      (fun a ↦ (Place.hasFiniteSupport_log a).toFinset)).filter
      (fun u ↦ ¬ heightCertificationIntegralGood W x u)

private theorem heightCertificationIntegralGood_of_off_log_support
    (W : WeierstrassCurve A) [W.IsElliptic] (x : A) (u : Place A)
    (hu : u ∉ (heightCertificationScalars W x).biUnion
      (fun a ↦ (Place.hasFiniteSupport_log a).toFinset)) :
    heightCertificationIntegralGood W x u := by
  have hlog (a : A) (ha : a ∈ heightCertificationScalars W x) : Real.log (u.abv a) = 0 := by
    by_contra hn
    apply hu
    exact Finset.mem_biUnion.mpr ⟨a, ha, (Place.hasFiniteSupport_log a).mem_toFinset.mpr hn⟩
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
  exact ⟨hle W.a₁ (by simp [heightCertificationScalars]),
    hle W.a₂ (by simp [heightCertificationScalars]),
    hle W.a₃ (by simp [heightCertificationScalars]),
    hle W.a₄ (by simp [heightCertificationScalars]),
    hle W.a₆ (by simp [heightCertificationScalars]), hD,
    hle x (by simp [heightCertificationScalars])⟩

/-- Numerator primes do not need to be in the cover unless some other
coefficient, the discriminant or the x-coordinate forces their inclusion. -/
theorem fin_mem_heightCertificationPlaces_iff (W : WeierstrassCurve A) [W.IsElliptic]
    (x : A) (z : FinPlace A) :
    Place.fin z ∈ heightCertificationPlaces W x ↔ ¬ heightCertificationIntegralGood W x (Place.fin z) := by
  have hn : Place.fin z ∉ Finset.univ.image (Place.inf : NumberField.InfinitePlace A → Place A) := by
    simp
  rw [heightCertificationPlaces, Finset.mem_union, or_iff_right hn, Finset.mem_filter]
  refine ⟨And.right, fun h ↦ ⟨?_,h⟩⟩
  by_contra hu
  exact h (heightCertificationIntegralGood_of_off_log_support W x _ hu)

/-- Outside the displayed support the discriminant-normalized local height vanishes. -/
theorem localNeronHeight_eq_zero_off_heightCertificationPlaces
    (W : WeierstrassCurve A) [W.IsElliptic] {x y : A} (hP : W.toAffine.Nonsingular x y)
    (u : Place A) (hu : u ∉ heightCertificationPlaces W x) :
    localNeronHeight u.abv W ⟨Affine.Point.some x y hP, by simp⟩ = 0 := by
  cases u with
  | inf z =>
    exact (hu (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨z,Finset.mem_univ _,rfl⟩))).elim
  | fin z =>
    have hgood : heightCertificationIntegralGood W x (Place.fin z) := by
      by_contra hn
      exact hu ((fin_mem_heightCertificationPlaces_iff W x z).mpr hn)
    obtain ⟨h₁,h₂,h₃,h₄,h₆,hD,hx⟩ := hgood
    let v : PPlace A z.resPrime.val := ⟨z,rfl⟩
    let : Fact z.resPrime.val.Prime := ⟨z.resPrime.property⟩
    exact numberFieldHeight_zero_of_small_coeffs v W hP h₁ h₂ h₃ h₄ h₆ hD hx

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

/-- Uniform signed duplication bounds give a signed interval for the tail
of Tate's series after any number of doublings. -/
theorem localTateSeries_tail_interval (v : AbsoluteValue B ℝ)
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

-- The factor 1/2 in the local height changes the geometric factor 1/3 to 1/6.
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

/-- Truncate the actual orbit at any length, with a signed error bound
that is independent of the point but depends on the Weierstrass equation. -/
theorem localNeronHeight_trunc_model_bounds (v : AbsoluteValue B ℝ)
    (W : WeierstrassCurve B) [W.IsElliptic] (P : {P : W.toAffine.Point // P ≠ 0}) (N : ℕ) :
    let e := localNeronHeight v W P - truncatedLocalNeronHeight v W P N
    (1 / 4 : ℝ) ^ N * tateDuplicationLowerBound v W / 6 ≤ e ∧
      e ≤ (1 / 4 : ℝ) ^ N * tateDuplicationUpperBound v W / 6 :=
  localNeronHeight_trunc_interval v W P N _ _
    (fun Q ↦ (logDuplicationRatio_model_bounds v W Q).1)
    (fun Q ↦ (logDuplicationRatio_model_bounds v W Q).2)

end AnalyticTail

/-- The actual local change and its minimality proof at a finite place with
specified residue characteristic. -/
abbrev MinimalizingHeightChangeAtPPlace (W : WeierstrassCurve A) :=
  {C : VariableChange K // (C • W.baseChange K).IsMinimal O}

/-- A minimalizing change selected by Mathlib's DVR minimal-model theorem. -/
noncomputable def chooseMinimalizingHeightChangeAtPPlace (W : WeierstrassCurve A) :
    MinimalizingHeightChangeAtPPlace v W := by
  let E : WeierstrassCurve K := W.baseChange K
  let T : {C : VariableChange K // (C • E).IsMinimal O} :=
    ⟨(E.exists_isMinimal O).choose, (E.exists_isMinimal O).choose_spec⟩
  exact T

/-- Evaluate the exact coordinates on the supplied local equation. -/
noncomputable def finiteHeightFromMinimalizingChangeAtPPlace (W : WeierstrassCurve A)
    [W.IsElliptic] (P : {P : W.toAffine.Point // P ≠ 0}) (C : MinimalizingHeightChangeAtPPlace v W) : ℝ := by
  let E : WeierstrassCurve K := W.baseChange K
  let T : {D : VariableChange K // (D • E).IsMinimal O} := C
  let : (T.val • E).IsMinimal O := T.property
  exact finitePlaceHeightCoordinateFormula v (T.val • E)
    ((variableChangePointEquiv T.val E).symm (baseChangePointHom K W P.val))

/-- Silverman's finite-place formula identifies the exact coordinate value
for any admissible choice of minimal equation. -/
theorem finiteHeightFromMinimalizingChangeAtPPlace_eq (W : WeierstrassCurve A) [W.IsElliptic]
    (P : {P : W.toAffine.Point // P ≠ 0}) (C : MinimalizingHeightChangeAtPPlace v W) :
    finiteHeightFromMinimalizingChangeAtPPlace v W P C = localNeronHeight v.place.abv W P := by
  let E : WeierstrassCurve K := W.baseChange K
  let T : {D : VariableChange K // (D • E).IsMinimal O} := C
  let : (T.val • E).IsMinimal O := T.property
  calc
    finiteHeightFromMinimalizingChangeAtPPlace v W P C =
        @localNeronHeight A _ v.place.abv W _ (fun a b ↦ Classical.propDecidable (a = b)) P :=
      (numberField_localNeronHeight_finitePlace_eq_coordinates v W T.val P.2).symm
    _ = _ := congrArg (fun d ↦ @localNeronHeight A _ v.place.abv W _ d P) (Subsingleton.elim _ _)

/-- The change at a finite place with the residue characteristic inferred. -/
abbrev MinimalizingHeightChange (W : WeierstrassCurve A) (z : FinPlace A) :=
  letI : Fact z.resPrime.val.Prime := ⟨z.resPrime.property⟩
  MinimalizingHeightChangeAtPPlace (⟨z,rfl⟩ : PPlace A z.resPrime.val) W

/-- The canonical support cover can always be paired with minimal local models. -/
noncomputable def chooseMinimalizingHeightChange (W : WeierstrassCurve A) (z : FinPlace A) :
    MinimalizingHeightChange W z :=
  letI : Fact z.resPrime.val.Prime := ⟨z.resPrime.property⟩
  chooseMinimalizingHeightChangeAtPPlace (⟨z,rfl⟩ : PPlace A z.resPrime.val) W

/-- The exact coordinate term on a supplied minimal model. -/
noncomputable def finiteHeightFromMinimalizingChange (W : WeierstrassCurve A) [W.IsElliptic]
    (P : {P : W.toAffine.Point // P ≠ 0}) (z : FinPlace A) (C : MinimalizingHeightChange W z) : ℝ :=
  letI : Fact z.resPrime.val.Prime := ⟨z.resPrime.property⟩
  finiteHeightFromMinimalizingChangeAtPPlace (⟨z,rfl⟩ : PPlace A z.resPrime.val) W P C

/-- The intrinsic finite term is unaffected by the supplied choice of model. -/
theorem finiteHeightFromMinimalizingChange_eq (W : WeierstrassCurve A) [W.IsElliptic]
    (P : {P : W.toAffine.Point // P ≠ 0}) (z : FinPlace A) (C : MinimalizingHeightChange W z) :
    finiteHeightFromMinimalizingChange W P z C = localNeronHeight (Place.fin z).abv W P :=
  letI : Fact z.resPrime.val.Prime := ⟨z.resPrime.property⟩
  finiteHeightFromMinimalizingChangeAtPPlace_eq (⟨z,rfl⟩ : PPlace A z.resPrime.val) W P C

/-- The exact finite term on the specified cover and a separately truncated
Tate series at each real or complex place. -/
noncomputable def certifiedHeightPlaceApprox (W : WeierstrassCurve A) [W.IsElliptic]
    (P : {P : W.toAffine.Point // P ≠ 0}) (S : Finset (Place A))
    (C : ∀ z, Place.fin z ∈ S → MinimalizingHeightChange W z)
    (N : InfinitePlace A → ℕ) (u : Place A) : ℝ :=
  match u with
  | .inf z => truncatedLocalNeronHeight (Place.inf z).abv W P (N z)
  | .fin z =>
    if h : Place.fin z ∈ S then finiteHeightFromMinimalizingChange W P z (C z h) else 0

private noncomputable def weightedArchError (u : Place A) (B : InfinitePlace A → ℝ) : ℝ :=
  match u with
  | .inf z => (Place.inf z).weight * B z
  | .fin _ => 0

private theorem weightedArchError_sum (W : WeierstrassCurve A) (x : A) (S : Finset (Place A))
    (hS : heightCertificationPlaces W x ⊆ S) (B : InfinitePlace A → ℝ) :
    (∑ u ∈ S, weightedArchError u B) =
      ∑ z : InfinitePlace A, (Place.inf z).weight * B z := by
  let I := Finset.univ.image (Place.inf : InfinitePlace A → Place A)
  have hIS : I ⊆ S := Finset.subset_union_left.trans hS
  have hz u (_ : u ∈ S) (hu : u ∉ I) : weightedArchError u B = 0 := by
    cases u with
    | fin z => rfl
    | inf z => exact (hu (Finset.mem_image.mpr ⟨z,Finset.mem_univ _,rfl⟩)).elim
  rw [← Finset.sum_subset hIS hz]
  change (∑ u ∈ Finset.univ.image (Place.inf : InfinitePlace A → Place A),
    weightedArchError u B) = _
  rw [Finset.sum_image (fun a _ b _ h ↦ Place.inf.inj h)]
  rfl

/-- The degree-normalized canonical height is enclosed by the all-place
coordinate approximation with any finite support cover and any choice of
minimalizing changes on it. Separate archimedean truncation lengths are
allowed. The finite terms and the original model are not approximated. -/
theorem numberFieldNeronTateHeight_certified_coordinate_enclosure_of_models
    (W : WeierstrassCurve A) [W.IsElliptic] {x y : A} (hP : W.toAffine.Nonsingular x y)
    (S : Finset (Place A)) (hS : heightCertificationPlaces W x ⊆ S)
    (C : ∀ z, Place.fin z ∈ S → MinimalizingHeightChange W z)
    (N : InfinitePlace A → ℕ) :
    let P : {P : W.toAffine.Point // P ≠ 0} := ⟨Affine.Point.some x y hP, by simp⟩
    let L := fun z : InfinitePlace A ↦
      (1 / 4 : ℝ) ^ (N z) * tateDuplicationLowerBound (Place.inf z).abv W / 6
    let U := fun z : InfinitePlace A ↦
      (1 / 4 : ℝ) ^ (N z) * tateDuplicationUpperBound (Place.inf z).abv W / 6
    let e := numberFieldNeronTateHeight W P.val / (Module.finrank ℚ A : ℝ) -
      ∑ u ∈ S, u.weight * certifiedHeightPlaceApprox W P S C N u
    (∑ z, (Place.inf z).weight * L z) ≤ e ∧ e ≤ ∑ z, (Place.inf z).weight * U z := by
  dsimp only
  let P : {P : W.toAffine.Point // P ≠ 0} := ⟨Affine.Point.some x y hP, by simp⟩
  let L := fun z : InfinitePlace A ↦
    (1 / 4 : ℝ) ^ (N z) * tateDuplicationLowerBound (Place.inf z).abv W / 6
  let U := fun z : InfinitePlace A ↦
    (1 / 4 : ℝ) ^ (N z) * tateDuplicationUpperBound (Place.inf z).abv W / 6
  have he : numberFieldNeronTateHeight W P.val / (Module.finrank ℚ A : ℝ) =
      ∑ u ∈ S, u.weight * localNeronHeight u.abv W P := by
    rw [numberFieldNeronTateHeight_eq_sum_localNeronHeight W P]
    exact finsum_eq_sum_of_support_subset _ fun u hu ↦ by
      by_contra hn
      exact hu (by simp [P, localNeronHeight_eq_zero_off_heightCertificationPlaces W hP u
        (fun h ↦ hn (hS h))])
  change (∑ z, (Place.inf z).weight * L z) ≤ numberFieldNeronTateHeight W P.val /
        (Module.finrank ℚ A : ℝ) - ∑ u ∈ S, u.weight * certifiedHeightPlaceApprox W P S C N u ∧
    numberFieldNeronTateHeight W P.val / (Module.finrank ℚ A : ℝ) -
        ∑ u ∈ S, u.weight * certifiedHeightPlaceApprox W P S C N u ≤ ∑ z, (Place.inf z).weight * U z
  have hb (u : Place A) (hu : u ∈ S) :
      let ε := u.weight * localNeronHeight u.abv W P -
        u.weight * certifiedHeightPlaceApprox W P S C N u
      weightedArchError u L ≤ ε ∧ ε ≤ weightedArchError u U := by
    cases u with
    | inf z =>
      obtain ⟨hl, hr⟩ := localNeronHeight_trunc_model_bounds (Place.inf z).abv W P (N z)
      exact ⟨by
        simpa only [L, weightedArchError, certifiedHeightPlaceApprox, mul_sub] using
          mul_le_mul_of_nonneg_left hl (Place.inf z).weight_pos.le, by
        simpa only [U, weightedArchError, certifiedHeightPlaceApprox, mul_sub] using
          mul_le_mul_of_nonneg_left hr (Place.inf z).weight_pos.le⟩
    | fin z =>
      simp [certifiedHeightPlaceApprox, hu, finiteHeightFromMinimalizingChange_eq, weightedArchError]
  rw [he, ← Finset.sum_sub_distrib, ← weightedArchError_sum W x S hS L,
    ← weightedArchError_sum W x S hS U]
  exact ⟨Finset.sum_le_sum (fun u hu ↦ (hb u hu).1),
    Finset.sum_le_sum (fun u hu ↦ (hb u hu).2)⟩

/-- The enclosure without supplied local models: use the canonical finite
support cover and any fixed truncation length at every archimedean place. -/
theorem numberFieldNeronTateHeight_certified_coordinate_enclosure
    (W : WeierstrassCurve A) [W.IsElliptic] {x y : A} (hP : W.toAffine.Nonsingular x y) (N : ℕ) :
    let P : {P : W.toAffine.Point // P ≠ 0} := ⟨Affine.Point.some x y hP, by simp⟩
    let S := heightCertificationPlaces W x
    let C := fun (z : FinPlace A) (_ : Place.fin z ∈ S) ↦ chooseMinimalizingHeightChange W z
    let L := fun z : InfinitePlace A ↦
      (1 / 4 : ℝ) ^ N * tateDuplicationLowerBound (Place.inf z).abv W / 6
    let U := fun z : InfinitePlace A ↦
      (1 / 4 : ℝ) ^ N * tateDuplicationUpperBound (Place.inf z).abv W / 6
    let e := numberFieldNeronTateHeight W P.val / (Module.finrank ℚ A : ℝ) -
      ∑ u ∈ S, u.weight * certifiedHeightPlaceApprox W P S C (fun _ ↦ N) u
    (∑ z, (Place.inf z).weight * L z) ≤ e ∧ e ≤ ∑ z, (Place.inf z).weight * U z :=
  numberFieldNeronTateHeight_certified_coordinate_enclosure_of_models W hP _
    (Finset.Subset.refl _) (fun z _ ↦ chooseMinimalizingHeightChange W z) (fun _ ↦ N)

/-- The degree-normalized global center, including the exact value zero
at the identity. It is defined on the existing affine point group. -/
noncomputable def certifiedNumberFieldHeightApprox (W : WeierstrassCurve A) [W.IsElliptic]
    (P : W.toAffine.Point) (N : ℕ) : ℝ :=
  match P with
  | 0 => 0
  | .some x y h =>
    let S := heightCertificationPlaces W x
    let C := fun (z : FinPlace A) (_ : Place.fin z ∈ S) ↦ chooseMinimalizingHeightChange W z
    ∑ u ∈ S, u.weight * certifiedHeightPlaceApprox W ⟨.some x y h, by simp⟩ S C (fun _ ↦ N) u

/-- The global sum of the lower archimedean error bounds, with the existing
place weights. -/
noncomputable def certifiedHeightErrorLower (W : WeierstrassCurve A) (N : ℕ) : ℝ :=
  ∑ z : InfinitePlace A, (Place.inf z).weight *
    ((1 / 4 : ℝ) ^ N * tateDuplicationLowerBound (Place.inf z).abv W / 6)

/-- The global sum of the upper archimedean error bounds, with the existing
place weights. -/
noncomputable def certifiedHeightErrorUpper (W : WeierstrassCurve A) (N : ℕ) : ℝ :=
  ∑ z : InfinitePlace A, (Place.inf z).weight *
    ((1 / 4 : ℝ) ^ N * tateDuplicationUpperBound (Place.inf z).abv W / 6)

/-- The enclosure on the point group, including the identity. -/
theorem certifiedNumberFieldHeightApprox_spec (W : WeierstrassCurve A) [W.IsElliptic]
    (P : W.toAffine.Point) (N : ℕ) :
    let e := numberFieldNeronTateHeight W P / (Module.finrank ℚ A : ℝ) -
      certifiedNumberFieldHeightApprox W P N
    certifiedHeightErrorLower W N ≤ e ∧ e ≤ certifiedHeightErrorUpper W N := by
  cases P with
  | zero =>
    have h0 := numberFieldNeronTateHeight_zero W
    change numberFieldNeronTateHeight W .zero = 0 at h0
    simp only [h0, zero_div, certifiedNumberFieldHeightApprox, sub_self]
    constructor
    · unfold certifiedHeightErrorLower
      apply Finset.sum_nonpos
      intro z _
      have h := (logDuplicationRatio_model_bounds (Place.inf z).abv W 0).1
      rw [logDuplicationRatio_zero] at h
      exact mul_nonpos_of_nonneg_of_nonpos (Place.inf z).weight_pos.le
        (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) h) (by norm_num))
    · unfold certifiedHeightErrorUpper
      apply Finset.sum_nonneg
      intro z _
      have h := (logDuplicationRatio_model_bounds (Place.inf z).abv W 0).2
      rw [logDuplicationRatio_zero] at h
      exact mul_nonneg (Place.inf z).weight_pos.le
        (div_nonneg (mul_nonneg (by positivity) h) (by norm_num))
  | some x y h => exact numberFieldNeronTateHeight_certified_coordinate_enclosure W h N

/-- Enclose each actual BSD height-matrix entry, divided by the number-field
degree. The three canonical evaluations are polarized in Core's convention.
No assumption on independence or generation is needed for this entrywise
bound. The signed bounds also apply when either input or their sum is zero. -/
theorem numberFieldBsdHeightMatrix_certified_coordinate_enclosure (W : WeierstrassCurve A)
    [W.IsElliptic] {r : ℕ} (P : Fin r → W.toAffine.Point) (i j : Fin r) (N : ℕ) :
    let F := fun Q ↦ certifiedNumberFieldHeightApprox W Q N
    let e := numberFieldBsdHeightMatrix W P i j / (Module.finrank ℚ A : ℝ) -
      (F (P i + P j) - F (P i) - F (P j))
    let L := certifiedHeightErrorLower W N
    let U := certifiedHeightErrorUpper W N
    L - 2 * U ≤ e ∧ e ≤ U - 2 * L := by
  obtain ⟨hiL, hiU⟩ := certifiedNumberFieldHeightApprox_spec W (P i) N
  obtain ⟨hjL, hjU⟩ := certifiedNumberFieldHeightApprox_spec W (P j) N
  obtain ⟨hsL, hsU⟩ := certifiedNumberFieldHeightApprox_spec W (P i + P j) N
  simp only [numberFieldBsdHeightMatrix, Matrix.of_apply, numberFieldNeronTatePairing, sub_div]
  constructor <;> linarith only [hiL, hiU, hjL, hjU, hsL, hsU]

end TruthMines.Core.NumberTheory.EllipticArithmetic
