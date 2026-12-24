module

public import TruthMines.Core.Geometry.Lorentzian.CausalRelations.LocalTimelike
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! # A single uniformly future-timelike family of straight chart chords

A sufficiently steep positive-axis chord between any two points in a
small convex chart ball lifts to a genuine future timelike piece. This
uses openness of the native strict cone, not a separate flat metric. -/

@[expose] public noncomputable section
open Set Filter Bundle
open scoped Topology Manifold ContDiff
namespace TruthMines.Core.Geometry.Lorentzian.CausalRelations
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I₀" => 𝓘(ℝ,E)

/-- A neighborhood with a single uniform strictly future cone of chord
directions. Both endpoints are actual inverse-chart points. -/
theorem FutureChartControl.exists_steep_chord {G : LorentzianMetric I₀ M} {T : TimeOrientation G}
    {e : OpenPartialHomeomorph M E} {y : E} (C : FutureChartControl T e y) :
    ∃ ρ : ℝ, 0 < ρ ∧ Metric.ball y ρ ⊆ e.target ∧
      ∀ x ∈ Metric.ball y ρ, ∀ z ∈ Metric.ball y ρ, ∀ τ > 0,
        ‖z-x-τ • C.axis‖ < τ*ρ → T.TimelikePiece (e.symm x) (e.symm z) := by
  have yc : y ∈ Metric.ball y C.radius := Metric.mem_ball_self C.radius_pos
  obtain ⟨sq,pair⟩ := C.neg_pair_of_future yc (C.axis_future y yc).1 (C.axis_future y yc).2
  obtain ⟨ρ,ρp,good⟩ := C.timelike_neighborhood yc sq pair
  have sub : Metric.ball y ρ ⊆ Metric.ball y C.radius :=
    fun x hx => (good x hx C.axis (Metric.mem_ball_self ρp)).1
  refine ⟨ρ,ρp,sub.trans C.ball_target,?_⟩
  intro x hx z hz τ τp hτ
  let v : E := τ⁻¹ • (z-x)
  have eqv : v-C.axis = τ⁻¹ • ((z-x)-τ • C.axis) := by
    simp [v,smul_sub,smul_smul,inv_mul_cancel₀ τp.ne']
  have vb : v ∈ Metric.ball C.axis ρ := by
    rw [Metric.mem_ball,dist_eq_norm,eqv,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr τp)]
    calc
      τ⁻¹*‖z-x-τ • C.axis‖ < τ⁻¹*(τ*ρ) := mul_lt_mul_of_pos_left hτ (inv_pos.mpr τp)
      _ = ρ := by field_simp
  have ve : τ • v = z-x := by simp [v,smul_smul,mul_inv_cancel₀ τp.ne']
  let γ : ℝ → E := fun t => x+t • (z-x)
  have g0 : γ 0 = x := by simp [γ]
  have g1 : γ 1 = z := by simp [γ,add_sub_cancel]
  have gb (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : γ t ∈ Metric.ball y ρ := by
    have eq : γ t = (1-t) • x+t • z := by
      simp [γ,sub_smul,smul_sub]
      abel
    rw [eq]
    exact (convex_ball y ρ) hx hz (by linarith [ht.2]) ht.1 (by ring)
  have gs (t : ℝ) : ContDiffAt ℝ ∞ γ t :=
    contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)
  have gd (t : ℝ) : deriv γ t = z-x := by
    have h := ((hasDerivAt_const t x).add ((hasDerivAt_id t).smul_const (z-x))).deriv
    have fe : (fun _ : ℝ => x)+(fun t => t • (z-x)) = γ := by
      funext t
      simp [γ,Pi.add_apply]
    simp only [id_eq] at h
    rw [fe] at h
    simpa using h
  have h := C.lift_piece (a := 0) (b := 1) (by norm_num) γ
    (fun t _ => gs t) (fun t ht => sub (gb t ht)) (fun t ht => by
      obtain ⟨_,hs,hp⟩ := good (γ t) (gb t ht) v vb
      rw [gd t,←ve]
      constructor
      · simp only [map_smul,smul_apply,smul_eq_mul]
        exact mul_neg_of_pos_of_neg τp (mul_neg_of_pos_of_neg τp hs)
      · simp only [map_smul,smul_eq_mul]
        exact mul_neg_of_pos_of_neg τp hp)
  rw [g0,g1] at h
  exact h

end TruthMines.Core.Geometry.Lorentzian.CausalRelations
