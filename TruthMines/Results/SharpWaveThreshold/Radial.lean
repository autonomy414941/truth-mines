/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SharpWaveThreshold.Cutoffs
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

@[expose] public section
noncomputable section
open Set Filter Topology Real
open scoped ContDiff
namespace TruthMines.Results.SharpWaveThreshold

def defect (f a : ℝ → ℝ) (r : ℝ) : ℝ :=
  deriv (deriv f) r + 2*deriv f r*a r

theorem defect_germ {f g : ℝ → ℝ} {r : ℝ} (a : ℝ → ℝ) (h : f =ᶠ[𝓝 r] g) :
    defect f a =ᶠ[𝓝 r] defect g a := by
  filter_upwards [h.deriv.deriv,h.deriv] with t ht ht' using by simp [defect,ht,ht']

theorem defect_const {f : ℝ → ℝ} {r c : ℝ} (a : ℝ → ℝ)
    (h : f =ᶠ[𝓝 r] (fun _ => c)) : defect f a =ᶠ[𝓝 r] (fun _ => 0) := by
  refine (defect_germ a h).trans (Eventually.of_forall fun x => ?_)
  simp [defect]

theorem defect_growth {S : Windows} {f a : Family} (hf : Modest S f) (ha : Modest S a) :
    Modest S (fun j => defect (f j) (a j)) :=
  hf.deriv.deriv.add (((modest_const S 2).left hf.deriv).left ha)

namespace Data

variable {β : ℝ} (m : Data β) {j : ℕ} {r : ℝ}

def lo (j : ℕ) := defect (m.up j) (m.a j)
def hi (j : ℕ) := defect (m.down j) (m.a j)

theorem lo_zero (hr : r ∉ m.before j) : m.lo j =ᶠ[𝓝 r] (fun _ => 0) := by
  rcases lt_or_ge r (m.s (j+1)-m.e (j+1)) with h | h
  · apply defect_const (c := 0)
    filter_upwards [gt_mem_nhds h] with t ht using m.up_zero ht.le
  · have h1 : m.s (j+1)-m.e (j+1)/2 < r := lt_of_not_ge fun h' => hr ⟨h,h'⟩
    apply defect_const (c := 1)
    filter_upwards [lt_mem_nhds h1] with t ht using m.up_one ht.le

theorem hi_zero (hr : r ∉ m.after j) : m.hi (j+1) =ᶠ[𝓝 r] (fun _ => 0) := by
  rcases lt_or_ge r (m.s (j+1)+m.e (j+1)/2) with h | h
  · apply defect_const (c := 1)
    filter_upwards [gt_mem_nhds h] with t ht using m.down_one ht.le
  · have h1 : m.s (j+1)+m.e (j+1) < r := lt_of_not_ge fun h' => hr ⟨h,h'⟩
    apply defect_const (c := 0)
    filter_upwards [lt_mem_nhds h1] with t ht using m.down_zero ht.le

theorem hi_first (hr : r ≤ m.s 1) : m.hi 0 r = 0 := by
  have h : r < m.s 0 + m.e 0/2 := by linarith [m.decreasing (show 0 < 1 by decide),m.e_pos 0]
  have hf : m.down 0 =ᶠ[𝓝 r] (fun _ => 1) := by
    filter_upwards [gt_mem_nhds h] with t ht using m.down_one ht.le
  exact (defect_const _ hf).eq_of_nhds

theorem split_defect (j : ℕ) (r : ℝ) :
    defect (m.cut j) (m.a j) r = m.lo j r + m.hi j r := by
  rcases m.split j r with h | h
  · have he : m.cut j =ᶠ[𝓝 r] m.down j := by
      filter_upwards [h] with t ht using by simp [cut,ht]
    rw [lo,(defect_const _ h).eq_of_nhds,zero_add]
    exact (defect_germ _ he).eq_of_nhds
  · have he : m.cut j =ᶠ[𝓝 r] m.up j := by
      filter_upwards [h] with t ht using by simp [cut,ht]
    rw [hi,(defect_const _ h).eq_of_nhds,add_zero]
    exact (defect_germ _ he).eq_of_nhds

def U : Family := m.cut * m.F

theorem U_zero (hr : r ∉ m.stage j) : m.U j =ᶠ[𝓝 r] (fun _ => 0) := by
  filter_upwards [m.cut_zero hr] with t ht using by simp [U,ht]

theorem U_rapid (hb : 0 ≤ β) : Rapid m.U :=
  (((m.up_growth hb).left (m.down_growth hb)).restrict
    (fun _ => subset_univ _ ) |>.left (m.F_rapid hb)).full fun _ _ hr => m.U_zero hr

theorem U_pos (hr : r ∈ m.band j) : 0 < m.U j r := by
  simp only [U,Pi.mul_apply,m.cut_one hr,one_mul]
  exact exp_pos _

private theorem radial_eq {u v a : ℝ → ℝ} {q : ℝ}
    (hu : ContDiff ℝ ∞ u) (hv : ∀ t, HasDerivAt v (v t * a t) t)
    (ha : HasDerivAt a (q-(a r)^2) r) :
    iteratedDeriv 2 (u*v) r - q*(u*v) r = defect u a r * v r := by
  have hd (t : ℝ) := (hu.differentiable (by simp) t).hasDerivAt
  have he : deriv (u*v) = (deriv u)*v + u*(v*a) :=
    funext fun t => ((hd t).mul (hv t)).deriv
  have hu' := ((contDiff_infty_iff_deriv.mp hu).2.differentiable (by simp) r).hasDerivAt
  have hx := ((hu'.mul (hv r)).add ((hd r).mul ((hv r).mul ha))).deriv
  rw [show (2:ℕ) = 1+1 by rfl,iteratedDeriv_succ,iteratedDeriv_one,he,hx]
  simp only [Pi.mul_apply,defect]
  ring

theorem radial (hb : 0 ≤ β) (j : ℕ) (r : ℝ) :
    iteratedDeriv 2 (m.U j) r - Q (m.p j) (m.n j) r * m.U j r =
      (m.lo j r + m.hi j r)*m.F j r := by
  rw [← m.split_defect]
  by_cases hr : r ∈ m.stage j
  · exact radial_eq (((m.up_growth hb).smooth j).mul ((m.down_growth hb).smooth j))
      (fun t => (m.phase_deriv j t).exp)
      (m.slope _ _ (mem_of_mem_nhds (m.inside hr))).1
  have h0 := m.U_zero hr
  rw [h0.iteratedDeriv_eq, h0.eq_of_nhds, (defect_const _ (m.cut_zero hr)).eq_of_nhds]
  simp

end Data

end TruthMines.Results.SharpWaveThreshold
