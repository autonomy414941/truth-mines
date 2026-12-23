module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction.NumberFieldSmoothReduction
public import TruthMines.Core.NumberTheory.Arith.Place.Value

/-!
# Good integral Weierstrass models over finite completions

Both the support of the local height correction and the support of the
Euler-normalized differential gauge use these same minimal-model facts.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open Filter WeierstrassCurve NumberField
open IsDedekindDomain.HeightOneSpectrum
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Local
open scoped Classical

namespace TruthMines.Core.NumberTheory.EllipticArithmetic

variable {K : Type*} [Field K] [NumberField K]
variable {p : ℕ} [Fact p.Prime] (v : PPlace K p)
local notation "L" => v.place.Completion
local notation "O" => integers L

private theorem valuation_eq_one_of_completion_norm_one (x : L) (hx : ‖x‖ = 1) :
    (IsDiscreteValuationRing.maximalIdeal O).valuation L x = 1 := by
  let I := IsDiscreteValuationRing.maximalIdeal O
  let X : O := ⟨x, mem_integers.mpr hx.le⟩
  have hle : I.valuation L x ≤ 1 := valuation_le_one I X
  exact le_antisymm hle (le_of_not_gt fun hh ↦
    hx.not_lt ((mem_maximalIdeal_iff_norm (x := X)).mp ((valuation_lt_one_iff_mem I X).mp hh)))

/-- A local integral equation with unit discriminant is minimal and has
good reduction in the ordinary DVR definition. -/
theorem completionGoodReduction_of_integral_norm_one (V : WeierstrassCurve L) [V.IsIntegral O]
    (hΔ : ‖V.Δ‖ = 1) : V.HasGoodReduction O := by
  let I := IsDiscreteValuationRing.maximalIdeal O
  have hv := valuation_eq_one_of_completion_norm_one v V.Δ hΔ
  let : V.IsMinimal O := by
    refine ⟨⟨by simpa only [one_smul] using (inferInstance : V.IsIntegral O), ?_⟩⟩
    intro C hC _
    change (valuation_Δ_aux O (C • V)).val ≤ (valuation_Δ_aux O ((1 : VariableChange L) • V)).val
    rw [one_smul, valuation_Δ_aux_eq_of_isIntegral O (C • V),
      valuation_Δ_aux_eq_of_isIntegral O V, hv, ← integralModel_Δ_eq O (C • V)]
    exact valuation_le_one I _
  exact { goodReduction := hv }

/-- Integral coefficients and unit discriminant for the given global
equation, viewed at a place. -/
def integralGoodModelAt (W : WeierstrassCurve K) (u : Place K) : Prop :=
  u.abv W.a₁ ≤ 1 ∧ u.abv W.a₂ ≤ 1 ∧ u.abv W.a₃ ≤ 1 ∧
    u.abv W.a₄ ≤ 1 ∧ u.abv W.a₆ ≤ 1 ∧ u.abv W.Δ = 1

/-- The direct base-changed model has good reduction under the integral
coefficient and unit-discriminant conditions, not just some model. -/
theorem completionGoodReduction_of_smallCoeffs (W : WeierstrassCurve K)
    (h : integralGoodModelAt W v.place) : (W.baseChange L).HasGoodReduction O := by
  let V := W.baseChange L
  let f := algebraMap K L
  obtain ⟨h₁,h₂,h₃,h₄,h₆,hΔ⟩ := h
  have lift (a : K) (ha : v.place.abv a ≤ 1) :
      ∃ x : O, algebraMap O L x = f a :=
    ⟨⟨f a, mem_integers.mpr ((v.place.norm_algebraMap a).le.trans ha)⟩, rfl⟩
  let : V.IsIntegral O := isIntegral_of_exists_lift O
    (lift W.a₁ h₁) (lift W.a₂ h₂) (lift W.a₃ h₃) (lift W.a₄ h₄) (lift W.a₆ h₆)
  have hδ : ‖V.Δ‖ = 1 := by
    change ‖(W.map f).Δ‖ = 1
    rw [W.map_Δ]
    exact (v.place.norm_algebraMap W.Δ).trans hΔ
  exact completionGoodReduction_of_integral_norm_one v V hδ

/-- Every smooth global Weierstrass model is already good integral at
all but finitely many finite places. -/
theorem integralGoodModelAt_eventually (W : WeierstrassCurve K) [W.IsElliptic] :
    ∀ᶠ z : FinPlace K in cofinite, integralGoodModelAt W (Place.fin z) := by
  apply Place.eventually_iff_fin.mp
  filter_upwards [Place.eventually_le_one W.a₁, Place.eventually_le_one W.a₂,
    Place.eventually_le_one W.a₃, Place.eventually_le_one W.a₄, Place.eventually_le_one W.a₆,
    Place.eventually_one W.Δ'.ne_zero] with v h₁ h₂ h₃ h₄ h₆ hΔ
  exact ⟨h₁,h₂,h₃,h₄,h₆,hΔ⟩

/-- The actual local change and its minimality proof at a finite place with
specified residue characteristic. -/
abbrev MinimalizingHeightChangeAtPPlace (W : WeierstrassCurve K) :=
  {C : VariableChange L // (C • W.baseChange L).IsMinimal O}

/-- A minimalizing change selected by Mathlib's DVR minimal-model theorem. -/
noncomputable def chooseMinimalizingHeightChangeAtPPlace (W : WeierstrassCurve K) :
    MinimalizingHeightChangeAtPPlace v W := by
  let E : WeierstrassCurve L := W.baseChange L
  let T : {C : VariableChange L // (C • E).IsMinimal O} :=
    ⟨(E.exists_isMinimal O).choose, (E.exists_isMinimal O).choose_spec⟩
  exact T

end TruthMines.Core.NumberTheory.EllipticArithmetic
