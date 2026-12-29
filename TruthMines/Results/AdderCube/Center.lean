module

public import TruthMines.Results.AdderCube.Parameters

/-!
# A quadratic majorant tangent at an interior point
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.AdderCube

open Finset Function Real
open scoped Classical

open AdderSquare (avg grad diff_avg diff_grad sym)

variable {q t z : ℝ}

private theorem concave_grad (hq : 2 ≤ q) (hu : q ≤ 3) :
    ConcaveOn ℝ (Set.Icc (0:ℝ) 1) (grad q) := by
  apply concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc _ _)
    (f' := fun x ↦ q*(q-1)*avg (q-2) x) (f'' := fun x ↦ q*(q-1)*grad (q-2) x)
  · have hp : 0 ≤ q-1 := by linarith
    unfold grad
    apply Continuous.continuousOn
    fun_prop
  · intro x hx
    rw [interior_Icc, Set.mem_Ioo] at hx
    exact (diff_grad q hx.1.le hx.2).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc, Set.mem_Ioo] at hx
    exact ((diff_avg (q-2) hx.1.le hx.2).const_mul _).hasDerivWithinAt
  intro x hx
  rw [interior_Icc, Set.mem_Ioo] at hx
  have hh := rpow_le_rpow_of_nonpos (sub_pos.mpr hx.2)
    (show 1-x ≤ 1+x by linarith [hx.1]) (show q-2-1 ≤ 0 by linarith)
  exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by linarith) (by linarith))
    (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by linarith) (sub_nonpos.mpr hh)) (by norm_num))

private theorem ratio (hq : 2 ≤ q) (hu : q ≤ 3) (hz : 0 < z) (ht : z < t) (ht' : t ≤ 1) :
    z * grad q t ≤ t * grad q z := by
  have h := (concave_grad hq hu).neg.secant_mono_aux1 ⟨le_rfl, zero_le_one⟩
    ⟨(hz.trans ht).le, ht'⟩ hz ht
  simp only [Pi.neg_apply, show grad q 0 = 0 by simp [grad]] at h
  linarith

private def adj (q t z : ℝ) := avg q z - grad q t / (2*t) * z^2

private theorem diff_adj (q t : ℝ) (hz : 0 ≤ z) (hu : z < 1) :
    HasDerivAt (adj q t) (grad q z - grad q t / t * z) z := by
  convert (diff_avg q hz hu).sub (((hasDerivAt_id' z).pow 2).const_mul (grad q t/(2*t)))
    using 1
  · rfl
  norm_num
  ring

/-- For 2 ≤ q ≤ 3, the symmetric mean, viewed as a function of z², lies below
its tangent. The assertion here is restricted to the interval before the sign change. -/
theorem center_tangent (hq : 2 ≤ q) (hu : q ≤ 3) (ht : 0 < t) (ht' : t < 1)
    (hz : 0 ≤ z) (hz' : z ≤ 1) :
    sym q 1 z ≤ avg q t + grad q t/(2*t)*(z^2-t^2) := by
  have hp : 0 ≤ q := by linarith
  have hc : Continuous (adj q t) := by unfold adj avg; fun_prop
  have hh : adj q t z ≤ adj q t t := by
    rcases le_total z t with he|he
    · have h : MonotoneOn (adj q t) (Set.Icc 0 t) := by
        apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) hc.continuousOn
          (f' := fun x ↦ grad q x - grad q t / t * x)
        · intro x hx
          rw [interior_Icc, Set.mem_Ioo] at hx
          exact (diff_adj q t hx.1.le (hx.2.trans ht')).hasDerivWithinAt
        intro x hx
        rw [interior_Icc, Set.mem_Ioo] at hx
        rw [sub_nonneg, div_mul_eq_mul_div, div_le_iff₀ ht]
        linarith [ratio hq hu hx.1 hx.2 ht'.le]
      exact h ⟨hz,he⟩ ⟨ht.le,le_rfl⟩ he
    have h : AntitoneOn (adj q t) (Set.Icc t 1) := by
      apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) hc.continuousOn
        (f' := fun x ↦ grad q x - grad q t / t * x)
      · intro x hx
        rw [interior_Icc, Set.mem_Ioo] at hx
        exact (diff_adj q t (ht.trans hx.1).le hx.2).hasDerivWithinAt
      intro x hx
      rw [interior_Icc, Set.mem_Ioo] at hx
      rw [sub_nonpos, div_mul_eq_mul_div, le_div_iff₀ ht]
      linarith [ratio hq hu ht hx.1 hx.2.le]
    exact h ⟨le_rfl,ht'.le⟩ ⟨he,hz'⟩ he
  rw [show sym q 1 z = avg q z by
    rw [sym, avg, abs_of_nonneg (by linarith : 0 ≤ 1+z), abs_of_nonneg (sub_nonneg.mpr hz')]]
  unfold adj at hh
  linarith

end TruthMines.Results.AdderCube
