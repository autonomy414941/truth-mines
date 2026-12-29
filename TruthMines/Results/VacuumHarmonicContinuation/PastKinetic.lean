module

public import TruthMines.Results.VacuumHarmonicContinuation.PairGain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A one-sided interpolation alternative at the terminal point -/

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

def timeK (C : ℝ) := 8 * (3*C^2 + 2*C + 3)

theorem timeK_big {C : ℝ} (hc : 0 < C) : 2 ≤ timeK C := by
  unfold timeK
  nlinarith only [hc,sq_nonneg C]

variable {u : Arc} {a t C h l m s : ℝ}

namespace Control

variable (b : Control u a t C h)
include b

theorem large (hl : 0 < l) (hh : l ≤ t-a) (hm : 0 < m)
    (hk : ∀ x ∈ Icc (t-l) t, m/2 ≤ u.K x ∧ u.K x ≤ m) (hz : C*l*u.z a t ≤ m) :
    l*m ≤ timeK C * value C h (u.z a t) l := by
  let w := value C h (u.z a t) l
  let v := (2*C+1) * w + C*l*m
  have hc := b.Cp
  have hw : 0 < w := b.hc.trans_le (b.cost l)
  have hv : 0 ≤ v := by unfold v; positivity
  have hi := b.kinetic hl hh hm hv hk (fun x hx =>
    b.max_Y hl hh (fun y hy => (hk y hy).2) hx)
  have hr := mul_le_mul_of_nonneg_left (b.mean_r hl hh) (show 0 ≤ C^2*m by positivity)
  have ht := mul_le_mul_of_nonneg_left (b.cost l) (show 0 ≤ C^2*m by positivity)
  have ha := mul_le_mul_of_nonneg_left (b.mean_A hl hh) hm.le
  have hq : C*v*(l*avg u.q t l) ≤ (2*C+1)*w*m + m*w := by
    have h1 := mul_le_mul_of_nonneg_left (b.qle hl hh) (show 0 ≤ C*v*l by positivity)
    have h2 := mul_le_mul_of_nonneg_left hz (show 0 ≤ (2*C+1)*w by positivity)
    have h3 : C^2*l^2*u.z a t ≤ w := le_add_of_nonneg_left b.hc.le
    have h4 := mul_le_mul_of_nonneg_left h3 hm.le
    unfold v at h1 ⊢
    linarith only [h1,h2,h4]
  apply le_of_mul_le_mul_left _ hm
  unfold timeK
  unfold w at hq
  linarith only [hi,hr,ht,ha,hq]

theorem length_bound (hl : 0 < l) (hh : l ≤ t-a) :
    l*u.K t ≤ timeK C * value C h (u.z a t) l := by
  have ht := right_mem_Icc.mpr (sub_le_self t hl.le)
  obtain ⟨x,hx,hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨t,ht⟩
    (b.cK.mono (back_subset hh))
  have hz := b.zpos
  have hc := b.Cp
  refine (mul_le_mul_of_nonneg_left (hmax ht) hl.le).trans ?_
  rcases le_or_gt (u.K x) (2*C*l*u.z a t) with he|he
  · have hw := timeK_big hc
    have hi := mul_le_mul_of_nonneg_right hw (b.hc.le.trans (b.cost l))
    have hb : C ≤ C^2 := by nlinarith only [b.big]
    have hu := mul_le_mul_of_nonneg_right hb (show 0 ≤ l^2*u.z a t by positivity)
    refine le_trans ?_ hi
    unfold value
    linarith only [b.hc,hu,mul_le_mul_of_nonneg_left he hl.le]
  have hh' : 0 ≤ C*l*u.z a t := by positivity
  refine b.large hl hh (by linarith only [hh',he]) ?_ (by linarith only [he,hh'])
  intro y hy
  exact ⟨by linarith only [b.oscillation hl hh hx hy,he],hmax hy⟩

theorem alternative {L : ℝ} (hp : 0 < L) (ht : L ≤ t-a) :
    u.K t ≤ 2*timeK C/L * h ∨
    u.K t^2 ≤ (2*timeK C*C)^2 * h * u.z a t := by
  have hc := b.Cp
  have hh := b.hc
  have ht' : 0 < timeK C := by linarith only [timeK_big hc]
  refine or_iff_not_imp_left.mpr fun h' => ?_
  have hk := lt_of_not_ge h'
  have hk' : 0 < u.K t := lt_trans (by positivity) hk
  let l := 2*timeK C*h / u.K t
  have hl : 0 < l := by unfold l; positivity
  have he : l * u.K t = 2*timeK C*h := div_mul_cancel₀ _ hk'.ne'
  have hus : l < L := by
    apply (div_lt_iff₀ hk').mpr
    rw [div_mul_eq_mul_div,div_lt_iff₀ hp] at hk
    exact hk.trans_eq (mul_comm _ _)
  have hx := b.length_bound hl (hus.le.trans ht)
  rw [he,value] at hx
  have hi : h ≤ C^2*l^2*u.z a t := by
    apply le_of_mul_le_mul_left _ ht'
    linarith only [hx]
  apply le_of_mul_le_mul_left _ hh
  calc
    _ ≤ (C^2*l^2*u.z a t)*u.K t^2 := mul_le_mul_of_nonneg_right hi (sq_nonneg _)
    _ = C^2*(l*u.K t)^2*u.z a t := by ring
    _ = _ := by rw [he]; ring

end Control

end Past

end TruthMines.Results.VacuumHarmonicContinuation
