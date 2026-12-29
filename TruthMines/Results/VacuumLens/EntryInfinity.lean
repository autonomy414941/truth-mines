module

public import TruthMines.Results.VacuumLens.Laurent
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The first two coefficients of an exterior matrix entry
-/

public section

namespace TruthMines.Results.VacuumLens

open Finset

open Filter Topology

private theorem sumSecond (s : Finset ℝ) (r p : ℝ → ℝ) :
    Tendsto (fun w => w*(w*(∑ i ∈ s, r i/(w-p i))-∑ i ∈ s, r i))
      atTop (𝓝 (∑ i ∈ s, p i*r i)) := by
  simp only [mul_sum,← sum_sub_distrib]
  refine tendsto_finsetSum _ fun i _ => ?_
  have hc := spectralTerm (p i) (tendsto_const_nhds (x := p i*r i))
  refine hc.congr' ?_
  filter_upwards [eventually_gt_atTop (p i)] with w hw
  have := sub_pos.mpr hw
  field_simp
  ring

namespace Entry

variable (u : Entry) (s t : Finset ℝ) (h : ℝ)

@[expose] noncomputable def first := (∑ i ∈ s, u.near i)+(∑ j ∈ t, u.far j)

@[expose] noncomputable def second :=
  (∑ i ∈ s, i*u.near i)+(∑ j ∈ t, (h-j)*u.far j) + u.extra

/-- The entry from the opposite end is evaluated in the variable h-X. -/
@[expose] noncomputable def flip : Entry where
  slope := -u.slope
  base := u.slope*h+u.base
  extra := u.extra
  near i := -u.far i
  far j := -u.near j

theorem eval_flip (X : ℝ) :
    (u.flip h).eval t s h X = u.eval s t h (h-X) := by
  unfold eval flip
  simp only
  have h₁ : (∑ i ∈ t, -u.far i/(X-i)) = ∑ i ∈ t, u.far i/(h-X-(h-i)) := by
    refine sum_congr rfl fun i _ => ?_
    rw [show h-X-(h-i)=-(X-i) by ring,div_neg,neg_div]
  have h₂ : (∑ i ∈ s, -u.near i/(X-(h-i))) = ∑ i ∈ s, u.near i/(h-X-i) := by
    refine sum_congr rfl fun i _ => ?_
    rw [show h-X-i=-(X-(h-i)) by ring,div_neg,neg_div]
  rw [h₁,h₂,show (h-X)*(h-X-h)=X*(X-h) by ring]
  ring

theorem flip_first : (u.flip h).first t s = -u.first s t := by
  simp only [first,flip,sum_neg_distrib]
  ring

theorem flip_second : (u.flip h).second t s h = u.second s t h - h*u.first s t := by
  simp only [second,first,flip,mul_neg,sub_mul,sum_sub_distrib,sum_neg_distrib,mul_add,mul_sum]
  ring

theorem leading (hz : u.slope = 0) :
    Tendsto (fun w => w*(u.eval s t h w-u.base)) atTop (𝓝 (u.first s t)) := by
  have hl := spectralSum (s := s) id (b := fun i _ => u.near i) (c := u.near)
    fun _ _ => tendsto_const_nhds
  have hr := spectralSum (s := t) (h-·) (b := fun i _ => u.far i) (c := u.far)
    fun _ _ => tendsto_const_nhds
  have hd := spectralTerm h (spectralConst u.extra)
  have hm := (hl.add hr).add hd
  rw [add_zero] at hm
  refine hm.congr' (Eventually.of_forall fun w => ?_)
  simp only [eval,hz,id_eq,div_mul_eq_div_div]
  ring

theorem next (hz : u.slope = 0) :
    Tendsto (fun w => w*(w*(u.eval s t h w-u.base)-u.first s t)) atTop
      (𝓝 (u.second s t h)) := by
  have hl := sumSecond s u.near id
  have hr := sumSecond t u.far (h-·)
  have hd := spectralTerm h (tendsto_const_nhds (x := u.extra))
  refine ((hl.add hr).add hd).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with w hw
  simp only [eval,first,hz,id_eq,div_mul_eq_div_div]
  field_simp
  ring

theorem zero_leading (hz : u.slope = 0) (hb : u.base = 0) :
    Tendsto (fun w => w*u.eval s t h w) atTop (𝓝 (u.first s t)) := by
  simpa only [hb,sub_zero] using u.leading s t h hz

theorem zero_next (hz : u.slope = 0) (hb : u.base = 0) (hf : u.first s t = 0) :
    Tendsto (fun w => w^2*u.eval s t h w) atTop (𝓝 (u.second s t h)) := by
  simpa only [hb,hf,sub_zero,sq,mul_assoc] using u.next s t h hz

theorem from_quadratic {j : ℝ} (hz : u.slope = 0) (hb : u.base = 0)
    (hi : Tendsto (fun w => w^2*u.eval s t h w) atTop (𝓝 j)) :
    u.first s t = 0 ∧ u.second s t h = j := by
  have h₀ : Tendsto (fun w => w*u.eval s t h w) atTop (𝓝 0) := by
    refine (hi.div_atTop tendsto_id).congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with w hw
    change w^2*_ / w = _
    field_simp
  have hf := tendsto_nhds_unique (u.zero_leading s t h hz hb) h₀
  exact ⟨hf,tendsto_nhds_unique (u.zero_next s t h hz hb hf) hi⟩

end Entry

end TruthMines.Results.VacuumLens
