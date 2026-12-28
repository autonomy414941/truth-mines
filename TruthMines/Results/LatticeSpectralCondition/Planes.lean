module

public import TruthMines.Results.LatticeSpectralCondition.Comparison
public import TruthMines.Results.LatticeSpectralCondition.Coordinates
public import TruthMines.Results.LatticeSpectralCondition.Energy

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
  have hc := ht.cone
  rw [norm_step, step_re] at hc
  rw [← halfChord_eq]
  linarith

/-- Drop a momentum and keep every spectator fixed. The new point actually
belongs to the original support and the loss is quadratic in the residual
squared energy, with no small-energy cutoff. -/
theorem SlicePair.drop (h : SlicePair i K D) (hp : p ∈ K) (h0 : 0 < p.1.val) :
    ∃ x ∈ K, mask i x = mask i p ∧ p.1.val ≤ x.1.val ∧
      latticeEnergySq x.1.val ≤
        (latticeEnergySq p.1.val - 4*halfChord i p) *
        (1 + (latticeEnergySq p.1.val - 4*halfChord i p) / 8) := by
  obtain ⟨x, hx, hmx, hρ⟩ := max_on_fiber h.ordinary i p ⟨p, hp, rfl⟩
  obtain ⟨d, hd, hmd, _⟩ := h.forward p hp h0 1
  obtain ⟨y, hy, hmy, hγ⟩ := max_on_fiber h.diagonal i p ⟨d, hd, hmd⟩
  have hf := h.normal_test hp h0 hγ
  have hy0 := hf.pos (h0.trans_eq (norm_step i p).symm)
  have hx0 := h0.trans_le (hρ p hp rfl)
  have ht := h.diagonal_test hy hy0 (ρ := x.1.val)
    (fun q hq he => hρ q hq (he.trans hmy))
  let t := Real.sqrt y.1.val
  have ht0 : 0 < t := Real.sqrt_pos.mpr hy0
  have ht1 : t ≤ 1 := Real.sqrt_le_one.mpr y.1.property.2
  have he : t^2 = y.1.val := Real.sq_sqrt hy0.le
  have hf' : PolynomialTest (step i p) (t^2) := he.symm ▸ hf
  have hr := ht.residual hx0 x.1.property.2 hy0 (norm_step i y) (step_re i y)
  rw [← he, energy_double ht0] at hr
  refine ⟨x, hx, hmx, hρ p hp rfl, two_planes (energy_nonneg ht0)
    (hf'.residual ht0 ht1 h0 (norm_step i p) (step_re i p)) ?_⟩
  linarith [halfChord_nonneg i y]

end TruthMines.LatticeSpectralCondition
