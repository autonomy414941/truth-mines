module

public import TruthMines.Results.VacuumHarmonicContinuation.PastOscillation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Recovering the kinetic term by testing the pairing on all suffixes -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumHarmonicContinuation

open TruthMines.VacuumShrinkingEndContinuation
namespace Past

variable {u : Arc} {a t C h l m s : ℝ}

namespace Control

variable (b : Control u a t C h)
include b

theorem ple (hh : l ≤ t-a) (hm : ∀ x ∈ Icc (t-l) t, u.K x ≤ m) (hs : s ∈ Icc (t-l) t) :
    |u.P s| ≤ C^2*m * u.r s := by
  have hx := back_subset hh hs
  have hK := b.nK s hx
  have hY := b.nY s hx
  have hr := (b.nr s hx).le
  refine (b.Ple s hx).trans ?_
  have hle := mul_le_mul (mul_le_mul_of_nonneg_left (b.Yle s hx) b.Cp.le) (hm s hs) hK
    (mul_nonneg b.Cp.le (mul_nonneg b.Cp.le hr))
  exact hle.trans_eq (by ring)

theorem suffix {v : ℝ} (hl : 0 < l) (hh : l ≤ t-a) (hm : 0 < m) (hv : 0 ≤ v)
    (hk : ∀ x ∈ Icc (t-l) t, m/2 ≤ u.K x ∧ u.K x ≤ m)
    (hy : ∀ x ∈ Icc (t-l) t, u.Y x ≤ v) (hs : s ∈ Icc (t-l) t) :
    m^2/4 * (t-s) ≤ C^2*m*u.r s + (C^2*m*h + C*m*(l*avg u.A t l) + C*v*(l*avg u.q t l)) := by
  let e := fun x => C*m*u.A x + C*v*u.q x
  have ht := right_mem_Icc.mpr (sub_le_self t hl.le)
  have he := back_subset hh
  have hst : Icc s t ⊆ Icc (t-l) t := Icc_subset_Icc_left hs.1
  have ce : ContinuousOn e (Icc (t-l) t) :=
    (continuousOn_const.mul (b.cA.mono he)).add (continuousOn_const.mul (b.cq.mono he))
  have hne (x : ℝ) (hx : x ∈ Icc (t-l) t) : 0 ≤ e x :=
    add_nonneg (mul_nonneg (mul_pos b.Cp hm).le (b.nA _ (he hx)))
      (mul_nonneg (mul_nonneg b.Cp.le hv) (b.nq _ (he hx)))
  have hg : (∫ x in s..t, m^2/4 - e x) ≤ u.P t - u.P s := by
    refine gain hs.2 (b.cP.mono (hst.trans he))
      (continuousOn_const.sub (ce.mono hst)) ?_
    intro x hx
    have hx' := hst (Ioo_subset_Icc_self hx)
    obtain ⟨w,hw,hg⟩ := b.pair x (Ioo_subset_Ioo (he hs).1 le_rfl hx)
    refine ⟨w,hw,le_trans ?_ hg⟩
    have hk' := pow_le_pow_left₀ (by linarith : 0 ≤ m/2) (hk x hx').1 2
    have ha := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hk x hx').2 b.Cp.le)
      (b.nA _ (he hx'))
    have hq := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hy x hx') b.Cp.le)
      (b.nq _ (he hx'))
    simp only [e]
    linarith only [hk',ha,hq]
  rw [intervalIntegral.integral_sub intervalIntegrable_const
    ((ce.mono hst).intervalIntegrable_of_Icc hs.2),intervalIntegral.integral_const,
    smul_eq_mul] at hg
  have hm' : ∀ x ∈ Icc (t-l) t, u.K x ≤ m := fun x hx => (hk x hx).2
  have hp := (abs_le.mp (b.ple hh hm' ht)).2.trans (mul_le_mul_of_nonneg_left b.rt
    (mul_nonneg (sq_nonneg C) hm.le))
  have hi := segment_bound ce hne hs ht hs.2
  have he' : (∫ x in t-l..t, e x) = C*m*(l*avg u.A t l) + C*v*(l*avg u.q t l) := by
    have hc := sub_le_self t hl.le
    unfold e
    rw [intervalIntegral.integral_add,intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,avg_expand _ _ hl,avg_expand u.q t hl]
    · exact (continuousOn_const.mul (b.cA.mono he)).intervalIntegrable_of_Icc hc
    exact (continuousOn_const.mul (b.cq.mono he)).intervalIntegrable_of_Icc hc
  rw [he'] at hi
  linarith only [hg,hp,hi,(abs_le.mp (b.ple hh hm' hs)).1]

theorem kinetic {v : ℝ} (hl : 0 < l) (hh : l ≤ t-a) (hm : 0 < m) (hv : 0 ≤ v)
    (hk : ∀ x ∈ Icc (t-l) t, m/2 ≤ u.K x ∧ u.K x ≤ m)
    (hy : ∀ x ∈ Icc (t-l) t, u.Y x ≤ v) :
    m^2*l/8 ≤ C^2*m*avg u.r t l + (C^2*m*h + C*m*(l*avg u.A t l) + C*v*(l*avg u.q t l)) := by
  have h1 : ContinuousOn (fun x => C^2*m * u.r x) (Icc (t-l) t) :=
    continuousOn_const.mul (b.cr.mono (back_subset hh))
  have h2 : ContinuousOn (fun x => m^2/4 * (t-x)) (Icc (t-l) t) := by fun_prop
  have hh' := avg_mono (g := fun x => C^2*m*u.r x +
    (C^2*m*h + C*m*(l*avg u.A t l) + C*v*(l*avg u.q t l))) hl h2 (h1.add continuousOn_const) (fun _ hs => b.suffix hl hh hm hv hk hy hs)
  rw [avg_add hl h1 continuousOn_const,avg_const,avg_scale,avg_scale,avg_length] at hh'
  linarith only [hh']

end Control

end Past

end TruthMines.Results.VacuumHarmonicContinuation
