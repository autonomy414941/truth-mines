module

public import TruthMines.Results.HybridDensity.Jensen
public import TruthMines.Results.HybridDensity.Product
import Mathlib.Analysis.Analytic.Order

/-! # Jensen on moving discs with all multiplicities -/

@[expose] public noncomputable section

namespace TruthMines.Results.HybridDensity.LogFree

open HybridDensity Complex Finset Metric MeromorphicOn
open TruthMines.Core.NumberTheory.Analytic
open scoped Classical

theorem product_order {d : ℕ} {F : Family d} (hf : F.Admissible) {x : Twist}
    (hx : x ∈ F.twists) {a : ℝ} (ha : 0 < a) {T : ℝ} {c : ℂ}
    (hne : product F ha T x c ≠ 0) (z : ℂ) :
    analyticOrderNatAt (F.L x) z ≤ analyticOrderNatAt (product F ha T x) z := by
  have finite {g : ℂ → ℂ} (hg : Differentiable ℂ g) (h : g c ≠ 0) :
      analyticOrderAt g z ≠ ⊤ := by
    have hh : AnalyticOnNhd ℂ g Set.univ := fun w _ => hg.analyticAt w
    refine hh.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ
      (Set.mem_univ c) (Set.mem_univ z) ?_
    rw [(hg.analyticAt c).analyticOrderAt_eq_zero.mpr h]
    simp
  rw [product, Pi.mul_apply] at hne
  have hL := hf.differentiable_L hx
  have hm := differentiable_moll (windowed F.b ha (Real.log T)) x (T^(2*a))
  rw [product,analyticOrderNatAt_mul (hL.analyticAt z) (hm.analyticAt z)
    (finite hL (left_ne_zero_of_mul hne)) (finite hm (right_ne_zero_of_mul hne))]
  exact Nat.le_add_right _ _

theorem local_jensen {S : Finset Mark} {x : Twist} {c : ℂ} {r M : ℝ} (hr : 0 < r)
    (hM : 1 ≤ M) {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hlo : 1/4 ≤ ‖f c‖) (hhi : ∀ z : ℂ, ‖z-c‖ ≤ 4*r → ‖f z‖ ≤ M)
    (hdisc : ∀ j ∈ S, ‖j.2.1 - c‖ ≤ 2*r)
    (hx : ∀ j ∈ S, j.1 = x) (hm : ∀ j ∈ S, j.2.2 < analyticOrderNatAt f j.2.1) :
    (S.card:ℝ) ≤ Real.log (M*4) / Real.log 2 := by
  have hp : 0 < ‖f c‖ := by linarith
  have hn := norm_pos_iff.mp hp
  have ha : AnalyticOnNhd ℂ f (closedBall c |4*r|) := fun z _ => hf.analyticAt z
  have hj := ha.sum_divisor_le (r := 2*r) (R := 4*r)
    (by positivity) (by rw [abs_of_pos (by positivity : 0 < 2*r),
      abs_of_pos (by positivity : 0 < 4*r)];linarith) hM hn (fun w hw => hhi w (by
      simpa only [mem_closedBall_iff_norm,abs_of_pos (by positivity : 0 < 4*r)]
        using sphere_subset_closedBall hw))
  rw [abs_of_pos (by positivity : 0 < 2*r),show 4*r/(2*r) = 2 by field_simp; norm_num] at hj
  have hd := sum_analyticOrderNat_le_disc hf c (2*r) (S.image (fun p => p.2.1))
    (by intro z hz; obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
        exact mem_closedBall_iff_norm.mpr (hdisc _ hp))
  have hc : (S.card : ℤ) ≤ ∑ᶠ z, divisor f (closedBall c (2*r)) z := by
    refine le_trans ?_ hd
    exact_mod_cast card_marks_le S x f hx hm
  have hb : M / ‖f c‖ ≤ M*4 := by
    rw [div_le_iff₀ hp,mul_assoc]
    exact le_mul_of_one_le_right (by linarith) (by linarith)
  refine le_trans (by exact_mod_cast hc) (hj.trans ?_)
  exact div_le_div_of_nonneg_right (Real.log_le_log (div_pos (by linarith) hp) hb)
    (Real.log_nonneg (by norm_num))

end TruthMines.Results.HybridDensity.LogFree
