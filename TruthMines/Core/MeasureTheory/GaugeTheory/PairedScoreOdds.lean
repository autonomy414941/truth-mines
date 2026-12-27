module

public import TruthMines.Core.MeasureTheory.GaugeTheory.PairedScoreBridge
import Mathlib.Tactic

/-!
# Two binary marks for a bounded conditional response

The interaction of two marks detects a conditional plaquette mean.
Taking a mixed difference of log weights removes every term that
does not involve both marks, including a torus-dependent constant.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.PairedScore

open _root_.MeasureTheory WilsonCorner MatchedAspect WilsonShapeTwo
open Filter Topology

def logOdds (z : ℝ) := (Real.log (1+z)-Real.log (1-z))/2

def contrast (f : Bool → Bool → ℝ) :=
  (f true true + f false false - f true false - f false true)/4

def marks (z : ℝ) (a b : Bool) := (if a=b then 1+z else 1-z)/4

theorem marks_mass (z : ℝ) :
    marks z true true + marks z false false + marks z true false + marks z false true = 1 := by
  simp [marks]
  ring

theorem marks_nonneg {z : ℝ} (h : |z| ≤ 1) (a b : Bool) : 0 ≤ marks z a b := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  unfold marks
  split <;> linarith

theorem mixed_log {c z : ℝ} (hc : 0 < c) (hz : |z| < 1) :
    contrast (fun i j => Real.log (c*marks z i j)) = logOdds z := by
  have hh := abs_lt.mp hz
  have ha : 0 < 1+z := by linarith
  have hb : 0 < 1-z := by linarith
  simp [contrast,marks,Real.log_mul hc.ne' (show (1+z)/4≠0 by positivity),
    Real.log_mul hc.ne' (show (1-z)/4≠0 by positivity),
    Real.log_div ha.ne' (by norm_num : (4:ℝ)≠0),
    Real.log_div hb.ne' (by norm_num : (4:ℝ)≠0), logOdds]
  ring

theorem cancel (f : Bool → Bool → ℝ) (a b : Bool → ℝ) (v : ℝ) :
    contrast (fun i j => f i j + a i + b j + v) = contrast f := by
  unfold contrast
  ring

theorem contrast_mono (f g : Bool → Bool → ℝ) {c : ℝ}
    (h : ∀ i j, |f i j - g i j| ≤ c) : |contrast f - contrast g| ≤ c := by
  obtain ⟨p₀,p₁⟩ := abs_le.mp (h true true)
  obtain ⟨q₀,q₁⟩ := abs_le.mp (h false true)
  obtain ⟨r₀,r₁⟩ := abs_le.mp (h true false)
  obtain ⟨s₀,s₁⟩ := abs_le.mp (h false false)
  unfold contrast
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem odds_deriv (z : ℝ) (h : |z| < 1) :
    HasDerivAt logOdds (1/(1-z^2)) z := by
  have hh := abs_lt.mp h
  have ha : 0 < 1+z := by linarith
  have hb : 0 < 1-z := by linarith
  have hd : 0 < 1-z^2 := by nlinarith [mul_pos ha hb]
  have ht := ((((hasDerivAt_id' z).const_add 1).log ha.ne').sub
    (((hasDerivAt_id' z).const_sub 1).log hb.ne')).div_const 2
  exact ht.congr_deriv (by field_simp;ring)

theorem odds_order {x y : ℝ} (hx : |x| < 1) (hy : |y| < 1) (h : x ≤ y) :
    y-x ≤ logOdds y-logOdds x := by
  rcases h.eq_or_lt with rfl|hlt
  · simp
  have he (t : ℝ) (ht : t ∈ Set.Icc x y) : |t| < 1 :=
    abs_lt.mpr ⟨(abs_lt.mp hx).1.trans_le ht.1,ht.2.trans_lt (abs_lt.mp hy).2⟩
  obtain ⟨t,ht,hg⟩ := exists_hasDerivAt_eq_slope logOdds (fun t => 1/(1-t^2)) hlt
    (fun i hi => (odds_deriv i (he i hi)).continuousAt.continuousWithinAt)
    (fun i hi => odds_deriv i (he i (Set.Ioo_subset_Icc_self hi)))
  have hh := abs_lt.mp (he t (Set.Ioo_subset_Icc_self ht))
  have hd : 0 < 1-t^2 := by nlinarith [mul_pos (sub_pos.mpr hh.1) (sub_pos.mpr hh.2)]
  have hu : 1 ≤ 1/(1-t^2) := (le_div_iff₀ hd).mpr (by nlinarith [sq_nonneg t])
  rw [hg,le_div_iff₀ (sub_pos.mpr hlt)] at hu
  linarith

theorem response {x y : ℝ} (hx : |x| < 1) (hy : |y| < 1) :
    |x-y| ≤ |logOdds x-logOdds y| := by
  rcases le_total x y with h|h
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h),abs_sub_comm]
    exact (odds_order hx hy h).trans (le_abs_self _)
  rw [abs_of_nonneg (sub_nonneg.mpr h)]
  exact (odds_order hy hx h).trans (le_abs_self _)

end TruthMines.Core.MeasureTheory.GaugeTheory.PairedScore
