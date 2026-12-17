module

public import TruthMines.StrongCancellation.Primitive

/-!
# A tangent to the entropy with the tie penalty subtracted

For every alphabet size m≥2, the tangent at 1/m bounds the
corrected summand from above on the entire interval [0,1].
Beyond one half the derivative never exceeds −1.
-/

@[expose] public section

noncomputable section

namespace TruthMines.StrongCancellation

open Finset Real
open scoped Classical
open TruthMines.Core.InformationTheory

def corrected (x : ℝ) := negMulLog x - area x

private def slope (x : ℝ) := (1-x)*(log (1-x)-log x)-1

private theorem deriv {x : ℝ} (hx : 0 < x) (hu : x < 1) :
    HasDerivAt corrected (slope x) x := by
  convert (hasDerivAt_negMulLog hx.ne').sub (area_deriv hx hu) using 1
  · rfl
  simp only [slope,binEntropy_eq_negMulLog_add_negMulLog_one_sub,negMulLog_def]
  ring

private theorem compare {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 1)
    (hu : a ≤ 1/2) : slope b ≤ slope a := by
  unfold slope
  refine sub_le_sub ?_ le_rfl
  have hh : log (1-b) - log b ≤ log (1-a) - log a :=
    sub_le_sub (log_le_log (sub_pos.mpr hb) (by linarith)) (log_le_log ha hab)
  exact (mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hb.le)).trans
    (mul_le_mul_of_nonneg_right (by linarith)
      (sub_nonneg.mpr (log_le_log ha (by linarith))))

private theorem tangent {x y : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hy : 0 < y) (hy' : y ≤ 1/2) :
    corrected x ≤ corrected y + slope y * (x-y) := by
  let f (z : ℝ) := corrected z - slope y*z
  have hc : Continuous f := (continuous_negMulLog.sub area_cont).sub (by fun_prop)
  have he (z : ℝ) (hz : 0 < z) (hu : z < 1) : HasDerivAt f (slope z-slope y) z := by
    convert (deriv hz hu).sub ((hasDerivAt_id' z).const_mul (slope y)) using 1
    ring
  suffices f x ≤ f y by
    unfold f at this
    linarith only [this]
  rcases le_total x y with h|h
  · have hm : MonotoneOn f (Set.Icc 0 y) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t ↦ slope t-slope y)
        (convex_Icc ..) hc.continuousOn
      · rw [interior_Icc]
        exact fun t ht ↦ (he t ht.1 (by linarith [ht.2])).hasDerivWithinAt
      rw [interior_Icc]
      exact fun _ ht ↦ sub_nonneg.mpr (compare ht.1 ht.2.le (by linarith)
        (ht.2.le.trans hy'))
    exact hm ⟨hx,h⟩ ⟨hy.le,le_rfl⟩ h
  have hm : AntitoneOn f (Set.Icc y 1) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun t ↦ slope t-slope y)
      (convex_Icc ..) hc.continuousOn
    · rw [interior_Icc]
      exact fun t ht ↦ (he t (hy.trans ht.1) ht.2).hasDerivWithinAt
    rw [interior_Icc]
    exact fun _ ht ↦ sub_nonpos.mpr (compare hy ht.1.le ht.2 hy')
  exact hm ⟨le_rfl,by linarith⟩ ⟨h,hx'⟩ h

theorem corrected_sum {m : ℕ} (hm : 2 ≤ m) (p : Law (Fin m)) :
    ∑ i, corrected (p.w i) ≤ (m:ℝ)*corrected (1/(m:ℝ)) := by
  have h : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hh : 1/(m:ℝ) ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) h
  have hp : (0:ℝ) < m := by linarith
  have hw (i : Fin m) : p.w i ≤ 1 := (single_le_sum (s := univ)
    (f := p.w) (fun j _ ↦ p.nonneg j) (mem_univ i)).trans_eq p.total
  refine (sum_le_sum (s := univ) (fun i _ ↦ tangent (p.nonneg i) (hw i)
    (by positivity) hh)).trans_eq ?_
  rw [sum_add_distrib,← mul_sum,sum_sub_distrib,p.total,sum_const,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul,nsmul_eq_mul,mul_div_cancel₀ _ hp.ne']
  ring


end TruthMines.StrongCancellation
