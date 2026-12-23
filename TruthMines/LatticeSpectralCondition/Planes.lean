module

public import TruthMines.LatticeSpectralCondition.Comparison
public import TruthMines.LatticeSpectralCondition.Coordinates
public import TruthMines.LatticeSpectralCondition.Split

/-!
# Comparing the ordinary and tilted time directions
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.LatticeSpectralCondition

open TruthMines.Core.OperatorTheory.OsterwalderSchrader.SpacetimeSpectrum

/-- Matching sets of spectral points on the ordinary and the ith diagonal slice.
The square in the reverse direction is forced by their common sublattice. -/
structure SlicePair (i : Fin 3) (K D : Set SpectralBox) : Prop where
  ordinary : IsCompact K
  diagonal : IsCompact D
  forward : ∀ p ∈ K, 0 < p.1.val → ComparedAt D (mask i) (step i) lambda (phase i) p
  backward : ∀ p ∈ D, 0 < p.1.val → ComparedAt K (mask i) (step i) (lambda^2) (phase i ^ 2) p

variable {K D : Set SpectralBox} {p : SpectralBox} {i : Fin 3}

private theorem max_on_fiber (hK : IsCompact K) (i : Fin 3) (p : SpectralBox)
    (hn : ∃ q ∈ K, mask i q = mask i p) :
    ∃ y ∈ K, mask i y = mask i p ∧ ∀ q ∈ K, mask i q = mask i p → q.1.val ≤ y.1.val := by
  have hs := hK.inter_right (isClosed_eq (mask i).continuous (continuous_const (y := mask i p)))
  obtain ⟨y, ⟨hy, he⟩, hmax⟩ := hs.exists_isMaxOn hn
    (continuous_subtype_val.comp (continuous_fst : Continuous (Prod.fst : SpectralBox → _))).continuousOn
  exact ⟨y, hy, he, fun q hq h => hmax ⟨hq, h⟩⟩

private theorem SlicePair.normal_test (h : SlicePair i K D) (hp : p ∈ K) (h0 : 0 < p.1.val)
    {γ : ℝ} (hγ : ∀ y ∈ D, mask i y = mask i p → y.1.val ≤ γ) :
    PolynomialTest (step i p) γ := by
  exact (h.forward p hp h0).test
    (fun y hy he => ⟨y.1.val, ⟨y.1.property.1, hγ y hy he⟩, rfl⟩)
    (fun y _ => (norm_phase i y).le)

private theorem SlicePair.diagonal_test (h : SlicePair i K D) (hp : p ∈ D) (h0 : 0 < p.1.val)
    {ρ : ℝ} (hρ : ∀ y ∈ K, mask i y = mask i p → y.1.val ≤ ρ) :
    PolynomialTest (step i p) (ρ^2) := by
  apply (h.backward p hp h0).test
  · intro y hy he
    refine ⟨y.1.val^2, ⟨sq_nonneg _, pow_le_pow_left₀ y.1.property.1 (hρ y hy he) 2⟩, ?_⟩
    rw [ContinuousMap.pow_apply, Complex.ofReal_pow]
    rfl
  · intro y _
    rw [ContinuousMap.pow_apply, norm_pow, norm_phase, one_pow]

/-- The single-component lattice inequality holds at all energies. -/
theorem SlicePair.component (h : SlicePair i K D) (hp : p ∈ K) :
    p.1.val * ‖1 - (p.2 i : ℂ)‖ ^ 2 ≤ (1 - p.1.val)^2 := by
  rcases p.1.property.1.eq_or_lt with he | h0
  · rw [← he, zero_mul]
    exact sq_nonneg _
  have ht : PolynomialTest (step i p) := h.normal_test hp h0 (fun y _ _ => y.1.property.2)
  have hc := ht.cone ((norm_step i p).trans_le p.1.property.2)
  rw [norm_step, step_re] at hc
  rw [← halfChord_eq]
  linarith

/-- Drop one momentum, keep all the others, and pay the missing component in
the energy budget. Everything is evaluated on actual supports. -/
theorem SlicePair.drop (h : SlicePair i K D) (hp : p ∈ K)
    (hsmall : halfEnergy p.1.val ≤ 1 / 8) :
    ∃ x ∈ K, mask i x = mask i p ∧ halfEnergy x.1.val ≤ halfEnergy p.1.val ∧
      (1 - 5 * halfEnergy p.1.val^2) * (halfChord i p + halfEnergy x.1.val^2) ≤
        halfEnergy p.1.val ^ 2 := by
  obtain ⟨x, hx, hmx, hρ⟩ := max_on_fiber h.ordinary i p ⟨p, hp, rfl⟩
  have h0 : 0 < p.1.val := by
    refine lt_of_le_of_ne p.1.property.1 ?_
    intro h0
    rw [← h0] at hsmall
    norm_num [halfEnergy] at hsmall
  obtain ⟨d, hd, hmd, _⟩ := h.forward p hp h0 1
  obtain ⟨y, hy, hmy, hγ⟩ := max_on_fiber h.diagonal i p ⟨d, hd, hmd⟩
  have hb := halfEnergy_antitone p.1.property.1 (hρ p hp rfl)
  refine ⟨x, hx, hmx, hb, ?_⟩
  have hf := (h.normal_test hp h0 hγ).split y.1.property.1 y.1.property.2 p.1.property.2
    (norm_step i p) (halfChord_nonneg i p) (step_re i p) (by linarith)
  apply two_planes hsmall (halfEnergy_nonneg x.1.property.1 x.1.property.2) hb
    (halfChord_nonneg i p) hf
  intro ha
  have hy0 : 0 < y.1.val := by
    refine lt_of_le_of_ne y.1.property.1 ?_
    intro hy0
    rw [← hy0] at ha
    norm_num [halfEnergy] at ha
  have ht := h.diagonal_test hy hy0 (ρ := x.1.val)
    (fun q hq he => hρ q hq (he.trans hmy))
  have hr := ht.split (sq_nonneg _) (pow_le_one₀ x.1.property.1 x.1.property.2)
    y.1.property.2 (norm_step i y) (halfChord_nonneg i y) (step_re i y) ha
  rw [halfEnergy_sq x.1.property.1] at hr
  have hc : 0 ≤ 1 - 5 * halfEnergy y.1.val ^ 2 := by
    nlinarith [halfEnergy_nonneg y.1.property.1 y.1.property.2]
  exact (le_add_of_nonneg_right (mul_nonneg hc (halfChord_nonneg i y))).trans hr

end TruthMines.LatticeSpectralCondition
