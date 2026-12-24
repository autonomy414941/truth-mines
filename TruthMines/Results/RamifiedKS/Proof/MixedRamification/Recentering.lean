module

public import TruthMines.Results.RamifiedKS.Proof.MixedRamification.ThetaSections

/-!
# Translation of holomorphic lifts and a shrinking-scale Schwarz estimate
-/

@[expose] public section

namespace TruthMines.MixedRamification

noncomputable section

namespace Theta

open TruthMines.Core.Geometry.Hodge
open Finset Filter Complex
open scoped Topology ComplexConjugate Real

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable {L : Submodule ℤ V}
variable (H : HermitianPolarization L)

open Metric

def recenter (n : ℕ) (a : V) (f : V → ℂ) (w : V) :=
  gauge H n w * factor H n w a * f (a+w)

theorem recenter_eq (n : ℕ) (a : V) (f : V → ℂ) (w : V) :
    recenter H n a f w = Complex.exp ((n:ℂ)*(-size H a - 2*herm H a w)) *
      (gauge H n (a+w) * f (a+w)) := by
  rw [recenter,← mul_assoc,gauge,factor,gauge,← exp_add,← exp_add,phase,
    ← herm_self,← herm_self,← herm_self,herm_add_left,herm_add_right,herm_add_right]
  congr 2
  ring

@[simp] theorem recenter_zero (n : ℕ) (a : V) (f : V → ℂ) :
    recenter H n a f 0 = f a := by simp [recenter,gauge,factor]

theorem recenter_norm (n : ℕ) (a : V) (f : V → ℂ) (w : V) :
    ‖recenter H n a f w‖ = Real.exp ((n:ℝ)*size H w) * ‖f (a+w)‖ := by
  rw [recenter,norm_mul,norm_mul,gauge_norm,factor_norm,mul_one]

variable {H}

theorem diff_recenter {n : ℕ} {f : V → ℂ} (hf : f ∈ sections H n) (a w : V) :
    Differentiable ℂ (fun t : ℂ => recenter H n a f (t • w)) := by
  simp only [recenter_eq,herm_smul_right]
  have hd : Differentiable ℂ (fun z => gauge H n z * f z) :=
    fun x => (hf.1 x).differentiableAt
  refine Differentiable.mul ?_ (hd.comp (show Differentiable ℂ (fun t : ℂ => a+t • w)
    by fun_prop))
  fun_prop

theorem schwarz_limit {g : ℕ → ℂ → ℂ} {u : ℕ → ℝ}
    (hd : ∀ i, Differentiable ℂ (g i)) (hz : ∀ i, g i 0 = 1)
    (hb : ∀ i t, ‖g i t‖ ≤ Real.exp (u i * ‖t‖^2))
    (hu : Tendsto u atTop (𝓝 0)) : Tendsto (fun i => g i 1) atTop (𝓝 1) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let R := max 2 (6/ε)
  have ht : 1 < R := lt_of_lt_of_le (by norm_num : (1:ℝ) < 2) (le_max_left _ _)
  have hr : 0 < R := one_pos.trans ht
  have hc : Tendsto (fun i => Real.exp (|u i| * R^2)) atTop (𝓝 1) := by
    simpa using (hu.abs.mul_const (R^2)).rexp
  filter_upwards [hc.eventually (gt_mem_nhds (by norm_num : (1:ℝ) < 2))] with i hi
  have h : Set.MapsTo (g i) (ball 0 R) (closedBall (g i 0) 3) := by
    intro t h
    rw [mem_ball,dist_zero_right] at h
    rw [mem_closedBall,hz,dist_eq_norm]
    apply (norm_sub_le _ _).trans
    have h' : u i * ‖t‖^2 ≤ |u i| * R^2 := mul_le_mul (le_abs_self _)
      (pow_le_pow_left₀ (norm_nonneg _) h.le 2) (sq_nonneg _) (abs_nonneg _)
    rw [norm_one]
    linarith [(hb i t).trans (Real.exp_monotone h')]
  have e := Complex.dist_le_div_mul_dist_of_mapsTo_ball (hd i).differentiableOn h
    (show (1:ℂ) ∈ ball 0 R by simpa [mem_ball] using ht)
  rw [hz,dist_zero_right,norm_one,mul_one] at e
  refine e.trans_lt ((div_lt_iff₀ hr).mpr ?_)
  linarith [(div_le_iff₀ he).mp (show 6/ε ≤ R from le_max_right _ _)]

theorem recenter_limit {n : ℕ → ℕ} {a w : ℕ → V} {f : ℕ → V → ℂ}
    (hf : ∀ i, f i ∈ sections H (n i)) (hz : ∀ i, f i (a i) = 1)
    (hb : ∀ i x, ‖f i x‖ ≤ 1)
    (hu : Tendsto (fun i => (n i : ℝ) * size H (w i)) atTop (𝓝 0)) :
    Tendsto (fun i => recenter H (n i) (a i) (f i) (w i)) atTop (𝓝 1) := by
  have e := schwarz_limit (g := fun i t => recenter H (n i) (a i) (f i) (t • w i))
    (fun i => diff_recenter (hf i) _ _) (fun i => by simp [hz]) (fun i t => by
      rw [recenter_norm,size_smul,mul_comm (‖t‖^2),← mul_assoc]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (hb _ _)) hu
  simpa using e

end Theta

end

end TruthMines.MixedRamification
