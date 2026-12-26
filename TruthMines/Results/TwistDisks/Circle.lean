module

public import TruthMines.Results.TwistDisks.Mollify
public import TruthMines.Results.TwistClusters.Control

@[expose] public noncomputable section

namespace TruthMines.Results.TwistDisks

open HybridDensity Complex Finset MeasureTheory
open scoped Classical

/-! # Uniform second moment on a microscopic circle -/

open HybridDensity.LogFree TwistClusters Filter Metric

variable {F : Family 3} {A κ τ Q t C D : ℝ} {g : Twist → ℂ → ℂ} {S : Finset Twist}

theorem circle (hQ : 1 ≤ Q) (hL : 4 ≤ Real.log Q)
    (hS : (S.card:ℝ) ≤ Q^2) (h : Envelope g S t (Real.log Q) (C*Q) κ D)
    (z : ℂ) (hz : z ∈ sphere (center t) (1/Real.log Q)) :
    ‖vec S (fun i => g i z)‖ ≤ (C*Real.exp D+1)*Q := by
  let R := 1 / Real.log Q
  have hp : 0 < Q := by linarith
  have hl : 0 < Real.log Q := by linarith
  have hr : 0 < R := by unfold R; positivity
  have hu : R ≤ 1/4 := one_div_le_one_div_of_le (by norm_num) hL
  have he : ‖z - center t‖ = R := by rw [← dist_eq_norm]; exact mem_sphere.mp hz
  have hre := (abs_re_le_norm _).trans he.le
  have him := (abs_im_le_norm _).trans he.le
  rw [sub_re,re_center,abs_le] at hre
  rw [sub_im,im_center] at him
  have hx := h.near (σ := 1/2) le_rfl (z := z) (by linarith) (by linarith)
    (by linarith) hr.le (by linarith)
  rw [sub_self,mul_zero,zero_mul,zero_add,mul_assoc D,show R = 1/Real.log Q from rfl,one_div,inv_mul_cancel₀ hl.ne',
    mul_one,size,vec_sub] at hx
  have hconst : ‖vec S (fun _ => (1:ℂ))‖ ≤ Q := by
    simpa using vec_const_le (f := fun _ => (1:ℂ)) zero_le_one hp.le hS (fun _ _ => by simp)
  refine (norm_le_norm_sub_add _ _).trans ((add_le_add hx hconst).trans (le_of_eq ?_))
  ring

theorem upper (hf : F.Admissible) (ha : ∀ x, x ∈ F.twists)
    (ha' : 1 ≤ A) (hA : PrimeBound F A) (p : Lengths 3 τ κ) (hτ : 0 ≤ τ) (hκ : 0 < κ) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ Q : ℝ in atTop, ∀ t : ℝ, |t| ≤ Q^τ →
      ∀ z ∈ sphere (center t) (1/Real.log Q),
        ‖vec (family Q) (fun i => G F p.P Q 0 i z)‖ ≤ M*Q := by
  obtain ⟨C,D,hC,_,h⟩ := control_product hf ha' hA p hτ hκ
  refine ⟨C*Real.exp D+1,by positivity,?_⟩
  filter_upwards [h,eventually_ge_atTop (1:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (4:ℝ))] with Q hh hQ hL
  intro t ht
  have hp : 0 ≤ Q := by linarith
  have hb := budget (F := F) ha hp
  exact circle hQ hL (hb.card hp) (hh _ ht _ hb).2

end TruthMines.Results.TwistDisks
