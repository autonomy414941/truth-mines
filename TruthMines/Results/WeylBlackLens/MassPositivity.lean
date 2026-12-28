module

public import TruthMines.Results.WeylBlackLens.Barrier
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Strict inverse-radius deficit for the lapse at infinity
-/

@[expose] public section

namespace TruthMines.Results.WeylBlackLens

noncomputable section

open Set Filter Topology
open scoped Matrix Matrix.Norms.Frobenius
open Matrix
open TruthMines.Results.VacuumLens

section

open TruthMines.Core.Geometry.Lorentzian.Ernst (directional directional_add_real
  directional_sub_real directional_mul_real directional_congr directional_contDiffAt
  weightedLaplacian weightedDivergence)
open TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate

namespace Sphere

variable {p : Plane} {b : ℝ}

open Weyl

variable {w : Weyl} {S : Finset ℝ} {a : ℝ}

theorem cube_mono : Monotone cube :=
  fun _ _ h => pow_le_pow_left₀ (le_max_right _ _) (max_le_max h le_rfl) _

private theorem bounded (hc : w.TimeSlices b) (ha : 0 < a) {R : ℝ} (hR : 0 < R) :
    ∃ B, ∀ p ∈ domain 0, p.1 ≤ R → barrier (liftLapse w b) a p ≤ B := by
  obtain ⟨B,hB⟩ := hc.bounded R hR
  refine ⟨cube B,?_⟩
  intro p hp hr
  unfold barrier
  split
  · rename_i hq
    apply cube_mono
    have ht : liftLapse w b p ≤ B := hB p hp.1 hp.2 hr
    unfold excess
    linarith [tail_bound ha hq]
  · exact pow_nonneg (le_max_right _ _) _

private theorem small_at_infinity (hc : w.TimeSlices b) (a : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ R, ∀ p ∈ domain 0, R ≤ p.1 → barrier (liftLapse w b) a p ≤ η := by
  have he : ∀ᶠ x in 𝓝[>] (0:ℝ), cube x < η :=
    cube_C2.continuous.continuousWithinAt.eventually
      (gt_mem_nhds (show cube 0 < η by simpa [cube] using hη))
  obtain ⟨d,hd,hδ⟩ := ((show ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x from self_mem_nhdsWithin).and he).exists
  obtain ⟨R,hR⟩ := hc.far (d/2) (by positivity)
  have ht : Tendsto (fun x : ℝ => a/2 * x⁻¹) atTop (𝓝 0) := by
    simpa using! (tendsto_const_nhds (x := a/2)).mul tendsto_inv_atTop_zero
  obtain ⟨N,hN⟩ := eventually_atTop.1 (ht.eventually
    (gt_mem_nhds (show 0 < d/2 by positivity)))
  refine ⟨max N R,?_⟩
  intro p hp hr
  obtain ⟨hn,hrr⟩ := max_le_iff.mp hr
  unfold barrier
  split
  · refine (cube_mono ?_).trans hδ.le
    have hb : liftLapse w b p ≤ 1+d/2 := hR p hp.1 hp.2 hrr
    unfold excess kernel
    linarith [hN p.1 hn]
  · exact hη.le

/-- The two endpoints of a segment and a puncture require no separate
boundary-flux estimates. The inner ball only needs a strict upper bound. -/
theorem decay (h : w.Vacuum S) (hc : w.TimeSlices b) :
    ∃ c : ℝ, 0 < c ∧ ∀ p ∈ domain 0, 2*c < p.1 →
      w.lapseSq (meridian b p) + c*p.1⁻¹ ≤ 1 := by
  obtain ⟨R,hR,ht⟩ := hc.horizon
  let a := R/2
  have ha : 0 < a := by unfold a; positivity
  have hs (p) (hp : p ∈ domain 0) := barrier_regular (f := liftLapse w b) ha
    (fun q hq hr => ht q hq.1 hq.2 (by unfold a at hr; linarith)) hp
    ((h.lapse_C2 hc (meridian_pos b hp)).comp p (meridian_C2 _ hp)) (laplace_nonneg h hc hp)
  refine ⟨a/2,by positivity,?_⟩
  intro p hp hr
  have hf := comparison_at_infinity (σ := barrier (liftLapse w b) a) le_rfl
    (fun q hq => (hs q hq).1) (fun q hq => (hs q hq).2)
    (fun _ hq => bounded hc ha hq) (fun _ hq => small_at_infinity hc a hq) hp
  rw [barrier,ite_eq_left (show a < p.1 by linarith)] at hf
  by_contra! hpos
  have hx : 0 < excess (liftLapse w b) a p := by
    unfold excess kernel liftLapse
    simp only [Function.comp_apply]
    linarith
  exact (pow_pos (lt_of_lt_of_le hx (le_max_left _ 0)) 3).not_ge hf

end Sphere

end

/-! ## Positive mass from the squared lapse deficit on the flat axis -/

open TruthMines.Core.Geometry.Lorentzian.Ernst (directional directional_add_real
  directional_sub_real directional_mul_real directional_congr directional_contDiffAt
  weightedLaplacian weightedDivergence)
open TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate

namespace Sphere

variable {p : Plane} {b : ℝ}

open Weyl

variable {w : Weyl} {e : Pattern} {S : Finset ℝ}

/-- Transfer the interior inequality to the clock along an open axis
using only continuity of the Gram matrix there. -/
theorem axis_estimate (h : w.Vacuum S) (hc : w.TimeSlices b) {r c : ℝ}
    (hr : 2*c < r) (hr₀ : 0 < r) (hg : ContinuousAt w.g (0,b/2-r))
    (hu : ∀ p ∈ domain 0, 2*c < p.1 → w.lapseSq (meridian b p) + c*p.1⁻¹ ≤ 1) :
    c*r⁻¹ ≤ w.g (0,b/2-r) 0 0 + 1 := by
  let path := fun t : ℝ => meridian b (r,t)
  have hpath : Continuous path := by unfold path meridian; fun_prop
  have hlim : Tendsto path (𝓝[>] (-1:ℝ)) (𝓝 (0,b/2-r)) := by
    have he : path (-1) = (0,b/2-r) := by simp [path,meridian,sub_eq_add_neg]
    rw [← he]
    exact hpath.continuousWithinAt
  have ht : Tendsto (fun t => w.g (path t) 0 0 + 1) (𝓝[>] (-1:ℝ))
      (𝓝 (w.g (0,b/2-r) 0 0 + 1)) :=
    (((entry 0 0).continuous.continuousAt.tendsto.comp (hg.tendsto.comp hlim))).add_const 1
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (show (-1:ℝ) < 1 by norm_num))]
      with t ht he
  have hp : (r,t) ∈ domain 0 := ⟨hr₀,ht,he⟩
  have ha : 0 ≤ w.g (path t) 0 0 + w.lapseSq (path t) := h.clock_lapse hc (meridian_pos b hp)
  have hb : w.lapseSq (path t) + c*r⁻¹ ≤ 1 := hu _ hp hr
  linarith

/-- The mass coefficient of the stationary norm is strictly positive.
No sign, flux or coefficient of the lapse expansion is assumed. -/
theorem mass_positive (h : w.Vacuum e.endpoints) (hc : w.TimeSlices e.h)
    (hh : 0 ≤ e.h) (hg : ∀ x ∉ e.endpoints, SimpleKernel w (e.n x) x)
    {μ : ℝ} (hm : Tendsto (fun x => x*(w.g (0,e.h-x) 0 0 + 1)) atTop (𝓝 μ)) :
    0 < μ := by
  obtain ⟨c,hc₀,hu⟩ := decay h hc
  obtain ⟨L,hL⟩ := e.endpoints.finite_toSet.bddBelow
  refine hc₀.trans_le (ge_of_tendsto hm ?_)
  filter_upwards [eventually_gt_atTop (e.h-L),eventually_gt_atTop (e.h/2 + 2*c)] with x hx ht
  have hx' : e.h-x ∉ e.endpoints := fun he => (show e.h-x < L by linarith).not_ge (hL he)
  have hr : 2*c < x-e.h/2 := by linarith
  have hr₀ : 0 < x-e.h/2 := by linarith
  have hb := axis_estimate h hc hr hr₀
    (by rw [show e.h/2-(x-e.h/2) = e.h-x by ring]; exact (hg _ hx').continuous) hu
  rw [show e.h/2-(x-e.h/2) = e.h-x by ring,← div_eq_mul_inv,div_le_iff₀ hr₀,mul_comm] at hb
  refine hb.trans (mul_le_mul_of_nonneg_right (sub_le_self _ (by positivity)) ?_)
  exact nonneg_of_mul_nonneg_right (hc₀.le.trans hb) hr₀

end Sphere

end

end TruthMines.Results.WeylBlackLens
