module

public import TruthMines.Results.CancellativeStability.Calculus

/-!
# Curvature of the achievable rate near density one third

On [0.30, 0.35] the second derivative of binary entropy in nats
is at least −5. The corresponding lower tangent estimate controls
the cost of choosing opposite shifts of the two weights.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Cancellative.Stability

open Finset Real Filter
open scoped Classical
open TruthMines.Sandglass

private def corrected (x : ℝ) :=
  binEntropy x - x*log 2 + (5/2)*(x-1/3)^2

private def slope (x : ℝ) :=
  log (1-x) - log x - log 2 + 5*(x-1/3)

private theorem deriv {x : ℝ} (hx : 0 < x) (hu : x < 1) :
    HasDerivAt corrected (slope x) x := by
  have ha := hasDerivAt_id' x
  convert ((hasDerivAt_binEntropy hx.ne' hu.ne).sub (ha.mul_const (log 2))).add
    (((ha.sub_const (1/3)).pow 2).const_mul (5/2)) using 1
  · rfl
  unfold slope
  ring

private theorem mono : MonotoneOn slope (Set.Icc 0.30 0.35) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg
    (f' := fun x ↦ -1/(1-x) - 1/x + 5) (convex_Icc ..)
  · unfold slope
    exact ((((continuousOn_const.sub continuousOn_id).log
      (fun x hx ↦ by change 1-x ≠ 0; linarith [hx.2])).sub
      (continuousOn_id.log (fun x hx ↦ by change x ≠ 0; linarith [hx.1]))).sub
      continuousOn_const).add (by fun_prop)
  · rw [interior_Icc]
    intro x hx
    have ha := hasDerivAt_id' x
    have hh := ((((ha.const_sub 1).log (by linarith [hx.2])).sub
      (ha.log (by linarith [hx.1]))).sub_const (log 2)).add
        ((ha.sub_const (1/3)).const_mul 5)
    convert hh.hasDerivWithinAt using 1
    · rfl
    ring
  rw [interior_Icc]
  intro x hx
  have h₀ : 0 < x := by linarith [hx.1]
  have h₁ : 0 < 1-x := by linarith [hx.2]
  field_simp
  nlinarith [hx.1,hx.2]

private theorem at_third :
    slope (1/3) = 0 ∧ corrected (1/3) = log (3/2) := by
  unfold slope corrected
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub,negMulLog_def,
    show (1:ℝ)-1/3=2/3 by norm_num,log_div (by norm_num) (by norm_num),
    log_div (by norm_num) (by norm_num),log_one,log_div (by norm_num) (by norm_num)]
  constructor
  · ring
  dsimp only
  rw [log_div (by norm_num) (by norm_num),log_one,log_div (by norm_num) (by norm_num)]
  ring

theorem lower_tangent {x : ℝ} (hl : 0.30 ≤ x) (hr : x ≤ 0.35) :
    log (3/2) + x*log 2 - (5/2)*(x-1/3)^2 ≤ binEntropy x := by
  have hc : Continuous corrected :=
    (binEntropy_continuous.sub (by fun_prop)).add (by fun_prop)
  have ht : (1/3:ℝ) ∈ Set.Icc (0.30:ℝ) 0.35 := ⟨by norm_num,by norm_num⟩
  suffices corrected (1/3) ≤ corrected x by
    rw [at_third.2,corrected] at this
    linarith only [this]
  rcases le_total x (1/3) with h|h
  · have hh : AntitoneOn corrected (Set.Icc 0.30 (1/3)) := by
      apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := slope)
        (convex_Icc ..) hc.continuousOn
      · rw [interior_Icc]
        intro y hy
        exact (deriv (by linarith [hy.1]) (by linarith [hy.2])).hasDerivWithinAt
      rw [interior_Icc]
      intro y hy
      exact (mono ⟨hy.1.le,hy.2.le.trans ht.2⟩ ht hy.2.le).trans_eq at_third.1
    exact hh ⟨hl,h⟩ ⟨ht.1,le_rfl⟩ h
  have hh : MonotoneOn corrected (Set.Icc (1/3) 0.35) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := slope)
      (convex_Icc ..) hc.continuousOn
    · rw [interior_Icc]
      intro y hy
      exact (deriv (by linarith [hy.1]) (by linarith [hy.2])).hasDerivWithinAt
    rw [interior_Icc]
    intro y hy
    exact at_third.1.ge.trans (mono ht ⟨ht.1.trans hy.1.le,hy.2.le⟩ hy.1.le)
  exact hh ⟨le_rfl,ht.2⟩ ⟨h,hr⟩ h


end TruthMines.Cancellative.Stability
