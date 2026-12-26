module

public import TruthMines.Results.CuspidalDensity.Inverse
public import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.LocalCount
import Mathlib.Analysis.PSeries
import Mathlib.Algebra.Order.Floor.Semiring

/-! # Weighted spacing for the diagonal pole -/

@[expose] public noncomputable section

namespace TruthMines.Results.CuspidalDensity

open Finset Complex
open scoped ComplexConjugate

open scoped Classical
open Metric MeromorphicOn
open TruthMines.Core.NumberTheory.Analytic

/-- Each sample carries its actual analytic order. -/
def Family.order {ι : Type} (B : Family ι) (z : ι × ℂ) : ℝ :=
  analyticOrderNatAt (B.f z.1) z.2

theorem Family.order_nonneg {ι : Type} (B : Family ι) (z : ι × ℂ) : 0 ≤ B.order z :=
  Nat.cast_nonneg _

theorem Family.order_zero {ι : Type} (B : Family ι) {z : ι × ℂ} (h : B.f z.1 z.2 ≠ 0) :
    B.order z = 0 := by
  by_cases ha : AnalyticAt ℂ (B.f z.1) z.2
  · simp [Family.order, analyticOrderNatAt, ha.analyticOrderAt_eq_zero.mpr h]
  · simp [Family.order, analyticOrderNatAt_of_not_analyticAt ha]

variable {ι : Type} {B : Family ι} {T p e δ H σ A : ℝ} {M : ℕ} {S : Finset (ι × ℂ)}

/-- We include points of order zero, so that no row has to be removed. -/
def Box (S : Finset (ι × ℂ)) (H σ : ℝ) : Prop :=
  ∀ z ∈ S, |z.2.im| ≤ H ∧ σ ≤ z.2.re ∧ z.2.re ≤ 1

def windowSet (S : Finset (ι × ℂ)) (i : ι) (v : ℝ) : Finset (ι × ℂ) :=
  S.filter fun z => z.1 = i ∧ |z.2.im - v| ≤ 1

def localBound (A δ T : ℝ) (M : ℕ) : ℝ :=
  Real.log (T ^ (A/2 + δ) * 4 ^ M * (2 * T ^ δ)) / Real.log (30 / 29)

theorem localBound_nonneg (hT : 1 ≤ T) (hA : 0 ≤ A) (hδ : 0 < δ) (M : ℕ) :
    0 ≤ localBound A δ T M := by
  refine div_nonneg (Real.log_nonneg ?_) (Real.log_nonneg (by norm_num))
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (Real.one_le_rpow hT (by positivity)) (one_le_pow₀ (by norm_num)))
    (one_le_mul_of_one_le_of_one_le (by norm_num) (Real.one_le_rpow hT hδ.le))

theorem jensen_window (h : B.Valid T p e δ H M) (hT : 1 ≤ T) (he : 0 ≤ e)
    (hA : e ≤ A) (hδ : 0 < δ) (hδ' : δ ≤ 1) (hσ : 1 / 2 ≤ σ)
    (hs : Box S H σ) (i : ι) (v : ℝ) :
    ∑ z ∈ windowSet S i v, B.order z ≤ localBound A δ T M := by
  let U := windowSet S i v
  let c := dirichletZeroCenter v
  let K := T ^ (A/2 + δ) * 4 ^ M
  change ∑ z ∈ U, B.order z ≤ _
  rcases U.eq_empty_or_nonempty with hh | ⟨r,hr⟩
  · rw [hh, sum_empty]
    exact localBound_nonneg hT (he.trans hA) hδ M
  have hK : 1 ≤ K := one_le_mul_of_one_le_of_one_le
    (Real.one_le_rpow hT (by linarith)) (one_le_pow₀ (by norm_num))
  have hc : c.re = 2 := dirichletZeroCenter_re _
  have hlo := reciprocal_bound (h.rows i) h.column (s := c) (by linarith) (h.target i c (by linarith))
  have hn : B.f i c ≠ 0 := by intro hz; norm_num [hz] at hlo
  have hd : AnalyticOnNhd ℂ (B.f i) (closedBall c |15 / 8|) :=
    fun w _ => (h.entire i).analyticAt w
  have hw (w : ℂ) (hh : w ∈ sphere c (15 / 8)) : ‖B.f i w‖ ≤ K := by
    have hh' : ‖w-c‖ ≤ 15/8 := mem_closedBall_iff_norm.mp (sphere_subset_closedBall hh)
    have hw1 := (Complex.abs_re_le_norm _).trans hh'
    have hw2 := (Complex.abs_im_le_norm _).trans hh'
    rw [sub_re, hc, abs_le] at hw1
    rw [sub_im, show c.im = v from dirichletZeroCenter_im _] at hw2
    obtain ⟨hrS, _, hrv⟩ := mem_filter.mp hr
    have hv : 1 + |w.im - r.2.im| ≤ 4 := by
      have ht := abs_sub_le w.im v r.2.im
      rw [abs_sub_comm v] at ht
      linarith
    refine (h.strip i w r.2.im (by linarith) (by linarith) (hs _ hrS).1).trans ?_
    unfold K
    gcongr
  have hj := hd.sum_divisor_le (r := (29 / 16 : ℝ)) (R := (15 / 8 : ℝ))
    (by norm_num) (by norm_num) hK hn (fun w h' => hw w (by simpa only [abs_of_pos (by norm_num : (0:ℝ) < 15/8)] using h'))
  rw [show |(29 / 16 : ℝ)| = 29 / 16 by norm_num,
    show (15 / 8 : ℝ) / (29 / 16) = 30 / 29 by norm_num] at hj
  have hi (z : ι × ℂ) (hz : z ∈ U) : z.1 = i := (mem_filter.mp hz).2.1
  have inj : Set.InjOn Prod.snd (↑U : Set (ι × ℂ)) := by
    intro z hz w hw he
    exact Prod.ext ((hi z hz).trans (hi w hw).symm) he
  have heq : ∑ z ∈ U, B.order z =
      ((∑ w ∈ U.image Prod.snd, (analyticOrderNatAt (B.f i) w : ℤ)) : ℝ) := by
    rw [sum_image inj]
    exact sum_congr rfl fun z hz => by simp [Family.order,hi z hz]
  have hdisc := sum_analyticOrderNat_le_disc (h.entire i) c (29 / 16) (U.image Prod.snd) (by
    intro w hw
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hw
    obtain ⟨hz',_,hzv⟩ := mem_filter.mp hz
    exact mem_dirichlet_jensen_disk (hσ.trans (hs _ hz').2.1) (hs _ hz').2.2 hzv)
  have hh : K / ‖B.f i c‖ ≤ K * (2 * T ^ δ) := by
    rw [div_le_iff₀ (norm_pos_iff.mpr hn), mul_assoc]
    exact le_mul_of_one_le_right (by linarith) hlo
  rw [heq]
  refine le_trans (by exact_mod_cast hdisc) (hj.trans ?_)
  exact div_le_div_of_nonneg_right
    (Real.log_le_log (div_pos (by linarith) (norm_pos_iff.mpr hn)) hh)
    (Real.log_nonneg (by norm_num))

end TruthMines.Results.CuspidalDensity
