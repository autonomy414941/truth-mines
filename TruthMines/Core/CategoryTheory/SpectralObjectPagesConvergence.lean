/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.CategoryTheory.SpectralObjectConvergence

/-! Strong convergence of the native cohomological spectral sequence
attached to a stationary spectral object, including its stabilized
differentials and actual graded abutment. Verdier, II Theorem 4.4.3. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows
open CategoryTheory.Abelian.SpectralObject

namespace TruthMines.Core.CategoryTheory

universe u v w

variable {C : Type u} [Category.{v, u} C] [Abelian C] (Y : Abelian.SpectralObject C EInt)

set_option backward.isDefEq.respectTransparency false

section

variable (n : ℤ) {a₀ a₁ a₂ a₃ a₄ a₅ : EInt}
    (h₁ : a₀ ≤ a₁) (h₂ : a₁ ≤ a₂) (h₃ : a₂ ≤ a₃)
    (h₄ : a₃ ≤ a₄) (h₅ : a₄ ≤ a₅)

/-- The actual spectral differential vanishes if the interval through
which it factors in the next degree is zero. -/
theorem spectralDifferential_zero_of_left_interval
    (hz : IsZero (spectralInterval Y (n+1) a₀ a₂ (h₁.trans h₂))) :
    Y.d (homOfLE h₁) (homOfLE h₂) (homOfLE h₃) (homOfLE h₄) (homOfLE h₅)
      (n-1) n (n+1) (n+2) = 0 := by
  let f₁ := homOfLE h₁
  let f₂ := homOfLE h₂
  let f₃ := homOfLE h₃
  let f₄ := homOfLE h₄
  let f₅ := homOfLE h₅
  change Y.d f₁ f₂ f₃ f₄ f₅ (n-1) n (n+1) (n+2) = 0
  apply (cancel_epi (Y.toCycles f₃ f₄ (f₃ ≫ f₄) rfl n ≫ Y.πE f₃ f₄ f₅ (n-1) n (n+1))).1
  rw [comp_zero, Category.assoc, Y.toCycles_πE_d f₁ f₂ f₃ f₄ f₅ _ rfl _ rfl (n-1) n (n+1) (n+2)]
  have hδ : Y.δ (f₁ ≫ f₂) (f₃ ≫ f₄) n (n+1) = 0 := hz.eq_of_tgt _ _
  simp only [hδ, zero_comp]

/-- The dual factorization detects the vanishing of the incoming
differential when the right interval is zero in the previous degree. -/
theorem spectralDifferential_zero_of_right_interval
    (hz : IsZero (spectralInterval Y n a₃ a₅ (h₄.trans h₅))) :
    Y.d (homOfLE h₁) (homOfLE h₂) (homOfLE h₃) (homOfLE h₄) (homOfLE h₅)
      (n-1) n (n+1) (n+2) = 0 := by
  let f₁ := homOfLE h₁
  let f₂ := homOfLE h₂
  let f₃ := homOfLE h₃
  let f₄ := homOfLE h₄
  let f₅ := homOfLE h₅
  change Y.d f₁ f₂ f₃ f₄ f₅ (n-1) n (n+1) (n+2) = 0
  apply (cancel_mono (Y.ιE f₁ f₂ f₃ n (n+1) (n+2) ≫
    Y.fromOpcycles f₂ f₃ (f₂ ≫ f₃) rfl (n+1))).1
  rw [zero_comp, Y.d_ιE_fromOpcycles f₁ f₂ f₃ f₄ f₅ _ rfl _ rfl _ rfl (n-1) n (n+1) (n+2)]
  have hδ : Y.δ (f₂ ≫ f₃) (f₄ ≫ f₅) n (n+1) = 0 := hz.eq_of_src _ _
  simp only [hδ, comp_zero]

end

section

variable [SpectralStationary Y]
variable {κ : Type w} {c : ℤ → ComplexShape κ} {r₀ : ℤ}
    (data : SpectralSequenceDataCore EInt c r₀) [Y.HasSpectralSequence data]

/-- Verdier 4.4.3(b) on the native spectral sequence: the differential
vanishes when its source left endpoint or target right endpoint has
entered the applicable stationary vanishing region. -/
theorem spectralStationarySequence_d_zero (r : ℤ) (hr : r₀ ≤ r) (pq pq' : κ)
    (h : data.i₀ r pq hr ≤ (spectralStationaryLower Y (data.deg pq + 1) : EInt) ∨
      (spectralStationaryUpper Y (data.deg pq' - 1) : EInt) ≤ data.i₃ r pq' hr) :
    ((Y.spectralSequence data).page r).d pq pq' = 0 := by
  by_cases hpq : (c r).Rel pq pq'
  · let a₀ := data.i₀ r pq' hr
    let a₁ := data.i₁ pq'
    let a₂ := data.i₀ r pq hr
    let a₃ := data.i₁ pq
    let a₄ := data.i₂ pq
    let a₅ := data.i₃ r pq hr
    let h₁ : a₀ ≤ a₁ := data.le₀₁ r pq' hr
    let h₂ : a₁ ≤ a₂ := by
      change data.i₁ pq' ≤ data.i₀ r pq hr
      rw [data.hc₀₂ r pq pq' hpq hr]
      exact data.le₁₂ pq'
    let h₃ : a₂ ≤ a₃ := data.le₀₁ r pq hr
    let h₄ : a₃ ≤ a₄ := data.le₁₂ pq
    let h₅ : a₄ ≤ a₅ := data.le₂₃ r pq hr
    let n := data.deg pq
    rw [Y.spectralSequence_page_d_eq data r hr pq pq' hpq (homOfLE h₁) (homOfLE h₂)
      (homOfLE h₃) (homOfLE h₄) (homOfLE h₅) rfl rfl rfl rfl rfl rfl
      (n-1) n (n+1) (n+2) rfl]
    rcases h with hl | hu
    · have hz := spectralStationaryLower_zero Y (n+1) (h₁.trans h₂) hl
      rw [spectralDifferential_zero_of_left_interval Y n h₁ h₂ h₃ h₄ h₅ hz,
        zero_comp, comp_zero]
    · have hu' : (spectralStationaryUpper Y n : EInt) ≤ a₃ := by
        have hn : data.deg pq' - 1 = n := by
          have := data.hc r pq pq' hpq hr
          dsimp [n]
          omega
        rw [hn, ← data.hc₁₃ r pq pq' hpq hr] at hu
        exact hu
      have hz := spectralStationaryUpper_zero Y n (h₄.trans h₅) hu'
      rw [spectralDifferential_zero_of_right_interval Y n h₁ h₂ h₃ h₄ h₅ hz,
        zero_comp, comp_zero]
  · exact ((Y.spectralSequence data).page r).shape pq pq' hpq

/-- Every sufficiently late actual page term is canonically the
corresponding graded piece of the abutment filtration. -/
def spectralStationarySequencePageGradedIso (r : ℤ) (hr : r₀ ≤ r) (pq : κ)
    (ha : data.i₀ r pq hr ≤ (spectralStationaryLower Y (data.deg pq+1) : EInt))
    (hd : (spectralStationaryUpper Y (data.deg pq-1) : EInt) ≤ data.i₃ r pq hr) :
    ((Y.spectralSequence data).page r).X pq ≅
      cokernel (spectralFiltrationInclusion Y (data.deg pq) (data.le₁₂ pq)) :=
  Y.spectralSequencePageXIso data r hr pq _ _ _ _ rfl rfl rfl rfl
    (data.deg pq-1) (data.deg pq) (data.deg pq+1) rfl ≪≫
      spectralStationaryPageGradedIso Y (data.deg pq) (data.le₀₁ r pq hr)
        (data.le₁₂ pq) (data.le₂₃ r pq hr) ha hd

end

variable [SpectralStationary Y]

/-- Strong convergence at every bidegree of Mathlib's native integer
E₂ cohomological spectral sequence. All sufficiently late terms
identify to the graded quotient of the actual finite filtration on
H^(p+q)(-∞,+∞), and both incoming and outgoing differentials vanish. -/
theorem spectralStationaryE₂Converges (p q : ℤ) :
    ∃ R : ℤ, ∃ hR : 2 ≤ R, ∀ (r : ℤ) (hr : R ≤ r),
      Nonempty ((Y.E₂SpectralSequence.page r (hR.trans hr)).X (p,q) ≅
        cokernel (spectralFiltrationInclusion Y (p+q)
          (show (q : EInt) ≤ ((q+1 : ℤ) : EInt) from WithBotTop.coe_le_coe.mpr (by omega)))) ∧
      (∀ x, (Y.E₂SpectralSequence.page r (hR.trans hr)).d (p,q) x = 0) ∧
      (∀ x, (Y.E₂SpectralSequence.page r (hR.trans hr)).d x (p,q) = 0) := by
  let l := spectralStationaryLower Y (p+q+1)
  let u := spectralStationaryUpper Y (p+q-1)
  let R := max 2 (max (q-l+2) (u-q+1))
  refine ⟨R, le_max_left _ _, ?_⟩
  intro r hr
  have hr₂ : 2 ≤ r := (le_max_left _ _ : 2 ≤ R).trans hr
  have hl : q-r+2 ≤ l := by
    have : q-l+2 ≤ R := (le_max_left _ _ : q-l+2 ≤ max (q-l+2) (u-q+1)).trans
      (le_max_right _ _)
    omega
  have hu : u ≤ q+r-1 := by
    have : u-q+1 ≤ R := (le_max_right _ _ : u-q+1 ≤ max (q-l+2) (u-q+1)).trans
      (le_max_right _ _)
    omega
  have hl' : coreE₂Cohomological.i₀ r (p,q) hr₂ ≤
      (spectralStationaryLower Y (p+q+1) : EInt) := WithBotTop.coe_le_coe.mpr hl
  have hu' : (spectralStationaryUpper Y (p+q-1) : EInt) ≤
      coreE₂Cohomological.i₃ r (p,q) hr₂ := WithBotTop.coe_le_coe.mpr hu
  refine ⟨⟨spectralStationarySequencePageGradedIso Y coreE₂Cohomological r hr₂
    (p,q) hl' hu'⟩, ?_, ?_⟩
  · intro x
    exact spectralStationarySequence_d_zero Y coreE₂Cohomological r hr₂ (p,q) x (Or.inl hl')
  · intro x
    exact spectralStationarySequence_d_zero Y coreE₂Cohomological r hr₂ x (p,q) (Or.inr hu')

section FirstQuadrant

variable [Y.IsFirstQuadrant]

omit [SpectralStationary Y] in
/-- The first-quadrant sequence on natural-number bidegrees identifies
with the actual graded abutment as soon as r exceeds p+1 and q+1. -/
def spectralFirstQuadrantPageGradedIso (p q : ℕ) (r : ℤ) (hr : 2 ≤ r)
    (hl : (q : ℤ) + 2 ≤ r) (hu : (p : ℤ) + 2 ≤ r) :
    (Y.E₂SpectralSequenceNat.page r hr).X (p,q) ≅
      cokernel (spectralFiltrationInclusion Y ((p : ℤ)+(q : ℤ))
        (coreE₂CohomologicalNat.le₁₂ (p,q))) := by
  let data := coreE₂CohomologicalNat
  let n := (p : ℤ)+(q : ℤ)
  exact Y.spectralSequencePageXIso data r hr (p,q) _ _ _ _ rfl rfl rfl rfl
    (n-1) n (n+1) rfl ≪≫
    spectralPageLimitIso Y n (data.le₀₁ r (p,q) hr) (data.le₁₂ (p,q))
      (data.le₂₃ r (p,q) hr)
      (Y.isZero₁_of_isFirstQuadrant _ _ _ (WithBotTop.coe_le_coe.mpr (by
        change (q : ℤ)-r+2 ≤ 0
        omega)) (n+1))
      (Y.isZero₂_of_isFirstQuadrant _ _ _ (n-1) (WithBotTop.coe_lt_coe.mpr (by
        change n-1 < (q : ℤ)+r-1
        dsimp [n]
        omega))) ≪≫
    spectralFiltrationGradedIso Y n (data.le₁₂ (p,q))

omit [SpectralStationary Y] in
theorem spectralFirstQuadrantFiltration_bounds (n : ℤ) :
    spectralAbutmentFiltration Y n ((0 : ℤ) : EInt) = ⊥ ∧
    spectralAbutmentFiltration Y n ((n+1 : ℤ) : EInt) = ⊤ :=
  ⟨spectralAbutmentFiltration_eq_bot Y n _
      (Y.isZero₁_of_isFirstQuadrant _ _ _ le_rfl n),
    spectralAbutmentFiltration_eq_top Y n _
      (Y.isZero₂_of_isFirstQuadrant _ _ _ n (WithBotTop.coe_lt_coe.mpr (by omega)))⟩

omit [SpectralStationary Y] in
theorem spectralFirstQuadrantPage_d_out_zero (p q : ℕ) (r : ℤ) (hr : 2 ≤ r)
    (h : (q : ℤ)+2 ≤ r) (x : ℕ × ℕ) :
    (Y.E₂SpectralSequenceNat.page r hr).d (p,q) x = 0 := by
  apply (Y.E₂SpectralSequenceNat.page r hr).shape
  intro hrel
  have h' := (ComplexShape.spectralSequenceNat_rel_iff (r,1-r) (p,q) x).mp hrel
  have := (h'.2)
  omega

omit [SpectralStationary Y] in
theorem spectralFirstQuadrantPage_d_in_zero (p q : ℕ) (r : ℤ) (hr : 2 ≤ r)
    (h : (p : ℤ)+2 ≤ r) (x : ℕ × ℕ) :
    (Y.E₂SpectralSequenceNat.page r hr).d x (p,q) = 0 := by
  apply (Y.E₂SpectralSequenceNat.page r hr).shape
  intro hrel
  have h' := (ComplexShape.spectralSequenceNat_rel_iff (r,1-r) x (p,q)).mp hrel
  have := (h'.1)
  omega

end FirstQuadrant

end TruthMines.Core.CategoryTheory
