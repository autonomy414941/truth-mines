module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.SpacetimeCharacters

/-!
# Momentum components and the spectator projection
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.LatticeSpectralCondition

open TruthMines.Core.OperatorTheory.OsterwalderSchrader.SpacetimeSpectrum

/-- A unit spatial displacement. -/
def axis (i : Fin 3) : Fin 3 → ℤ := Pi.single i 1

/-- Component i of the momentum character. -/
def phase (i : Fin 3) : C(SpectralBox, ℂ) := character (axis i)

theorem phase_apply (i : Fin 3) (p : SpectralBox) :
    phase i p = (p.2 i : ℂ) := character_basis i p

theorem norm_phase (i : Fin 3) (p : SpectralBox) : ‖phase i p‖ = 1 := by
  rw [phase_apply]
  exact Circle.norm_coe _

/-- The combined time and space shift. -/
def step (i : Fin 3) : C(SpectralBox, ℂ) := lambda * phase i

theorem norm_step (i : Fin 3) (p : SpectralBox) : ‖step i p‖ = p.1.val := by
  rw [step, ContinuousMap.mul_apply, norm_mul, norm_phase, mul_one]
  exact Complex.norm_of_nonneg p.1.property.1

/-- sin² of the half-angle, with no branch choice for the argument. -/
def halfChord (i : Fin 3) (p : SpectralBox) : ℝ := (1 - (phase i p).re) / 2

theorem halfChord_nonneg (i : Fin 3) (p : SpectralBox) : 0 ≤ halfChord i p := by
  unfold halfChord
  exact div_nonneg (sub_nonneg.mpr ((Complex.re_le_norm _).trans_eq (norm_phase i p))) (by norm_num)

theorem halfChord_eq (i : Fin 3) (p : SpectralBox) :
    4 * halfChord i p = ‖1 - (p.2 i : ℂ)‖ ^ 2 := by
  rw [halfChord, ← phase_apply, Complex.sq_norm, Complex.normSq_sub, Complex.normSq_one,
    one_mul, Complex.conj_re, Complex.normSq_eq_norm_sq, norm_phase]
  ring

theorem step_re (i : Fin 3) (p : SpectralBox) :
    (step i p).re = p.1.val * (1 - 2 * halfChord i p) := by
  change ((p.1.val : ℂ) * phase i p).re = _
  rw [Complex.re_ofReal_mul, halfChord]
  ring

/-- Retain only the inactive spatial characters. -/
def mask (i : Fin 3) : C(SpectralBox, SpectralBox) :=
  ⟨fun p => (1, fun j => if j = i then 1 else p.2 j), by
    refine continuous_const.prodMk (continuous_pi fun j => ?_)
    by_cases h : j = i
    · simp only [ite_eq_left h]
      exact continuous_const
    · simp only [ite_eq_right h]
      exact (continuous_apply j).comp continuous_snd⟩

theorem halfChord_eq_of_mask {i j : Fin 3} (hne : j ≠ i) {p q : SpectralBox}
    (h : mask i p = mask i q) : halfChord j p = halfChord j q := by
  have he := congrArg (fun x : SpectralBox => x.2 j) h
  simp [mask, hne] at he
  rw [halfChord, halfChord, phase_apply, phase_apply, he]

end TruthMines.LatticeSpectralCondition
