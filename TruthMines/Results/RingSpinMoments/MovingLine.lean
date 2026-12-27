module

public import TruthMines.Results.RingSpinMoments.RadialSection
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Abel

/-! Differentiate the line condition along a ray away from the inversion point. -/
@[expose] public noncomputable section
open Filter Matrix
open scoped ContDiff Topology
namespace TruthMines.Results.RingSpinMoments


namespace Kelvin


lemma straight {ψ : Point → Vec} {x : Point} {s : ℝ}
    (h : DifferentiableAt ℝ ψ (s • x)) :
    HasDerivAt (fun t : ℝ => ψ (t • x)) (fderiv ℝ ψ (s • x) x) s := by
  have e : HasDerivAt (fun t : ℝ => t • x) x s := by
    simpa using (hasDerivAt_id' s).smul_const x
  exact h.hasFDerivAt.comp_hasDerivAt s e

lemma derivative_line {ψ : Point → Vec} {M : MatFn} {x : Point} {s : ℝ}
    (hψ : DifferentiableAt ℝ ψ (s • x)) (hne : ψ (s • x) ≠ 0)
    (hM : ∀ᶠ t : ℝ in 𝓝 s, atPoint (t • x) M ∈ stab (ψ (t • x))) :
    ∃ a b : ℂ, action M ψ (s • x) = a • ψ (s • x) ∧
      fderiv ℝ (action M ψ) (s • x) x =
        a • fderiv ℝ ψ (s • x) x + b • ψ (s • x) := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hne
  change ψ (s • x) j ≠ 0 at hj
  let c : Point → ℂ := fun p => action M ψ p j / ψ p j
  have hc : DifferentiableAt ℝ c (s • x) := by
    simp only [c, div_eq_mul_inv]
    exact (differentiableAt_pi.mp (action_diff hψ M) j).mul
      ((differentiableAt_pi.mp hψ j).inv hj)
  have hn : ∀ᶠ t : ℝ in 𝓝 s, ψ (t • x) j ≠ 0 :=
    by
      have hv : ContinuousAt (fun t : ℝ => ψ (t • x) j) s :=
        (continuousAt_apply j _).comp (straight hψ).continuousAt
      exact hv.eventually_ne hj
  have eq : (fun t : ℝ => action M ψ (t • x)) =ᶠ[𝓝 s]
      fun t : ℝ => c (t • x) • ψ (t • x) := by
    filter_upwards [hn,hM] with t ht h
    obtain ⟨a,ha⟩ := h
    change action M ψ (t • x) = a • ψ (t • x) at ha
    simp only [c,ha,Pi.smul_apply,smul_eq_mul,mul_div_cancel_right₀ _ ht]
  have hu : DifferentiableAt ℝ (fun p => c p • ψ p) (s • x) := hc.smul hψ
  refine ⟨c (s • x), fderiv ℝ c (s • x) x, eq.eq_of_nhds, ?_⟩
  have e := (straight (action_diff hψ M)).unique
    ((straight hu).congr_of_eventuallyEq eq)
  rw [e, fderiv_fun_smul hc hψ, _root_.add_apply, _root_.smul_apply,
    ContinuousLinearMap.smulRight_apply]

lemma dir_vector (x : Point) : dir (vector x) = pd x := by
  ext1 f
  apply value_ext
  intro p
  have hr : realPart (vector x) = x := rfl
  have hi : imagPart (vector x) = 0 := rfl
  change value p (pd (realPart (vector x)) f + Complex.I • pd (imagPart (vector x)) f) = _
  simp only [hr,hi,map_add,map_smul,value_pd,map_zero,smul_zero,add_zero]

lemma Equation.ray_mem {A : Potential} {ψ : Point → Vec} {α : Axis → Point → ℂ}
    {M : MatFn} {x : Point} {s : ℝ} (hp : s • x ≠ 0) (h : Equation A ψ α (s • x))
    (hM : ∀ᶠ t : ℝ in 𝓝 s, atPoint (t • x) M ∈ stab (ψ (t • x))) :
    atPoint (s • x) (ray A (vector x) M) ∈ stab (ψ (s • x)) := by
  have hψ := h.2.1.differentiableAt (by simp)
  obtain ⟨c,hc⟩ := h.radial hp
  obtain ⟨a,b,ha,hb⟩ := derivative_line hψ h.1 hM
  unfold action at ha hc
  rw [action_deriv hψ, hc, mulVec_add, mulVec_smul, ha, smul_add, smul_comm a c] at hb
  refine ⟨b, ?_⟩
  change atPoint _ ((dir (vector x)).toLinearMap.mapMatrix M +
    M * along A (vector x) - along A (vector x) * M) *ᵥ _ = _
  rw [dir_vector, map_sub, map_add, map_mul, map_mul, sub_mulVec, add_mulVec,
    ← mulVec_mulVec, ← mulVec_mulVec, ha, mulVec_smul]
  rw [← add_assoc, add_right_comm (a • _), add_left_inj] at hb
  rw [sub_eq_iff_eq_add, add_comm (b • _)]
  exact hb

end Kelvin

end TruthMines.Results.RingSpinMoments
