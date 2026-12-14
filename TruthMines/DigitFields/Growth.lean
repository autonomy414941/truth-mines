module

public import TruthMines.LowComplexityNumbers.Separation

/-!
# The logarithmic growth of a nonzero sequence class

A level u records exponential growth on both sides. Bounds at the
endpoint are interpreted through all strictly larger exponents.
-/

@[expose] public section
noncomputable section

namespace TruthMines.DigitFields

open Core.NumberTheory Arith Transcendence IndependentBases DigitIndependence LowComplexityNumbers MahlerPeriods Cobham PadicDynamics Filter Real Topology
open scoped Classical

variable [Sampling] {x y : Limit} {u v r : ℝ}

def AtMost (u : ℝ) (x : Limit) := ∀ r, u < r → Small r x

structure Level (u : ℝ) (x : Limit) : Prop where
  ne : x ≠ 0
  upper : AtMost u x
  lower : AtMost (-u) x⁻¹

theorem AtMost.mul (h : AtMost u x) (g : AtMost v y) : AtMost (u+v) (x*y) := by
  intro r hr
  obtain ⟨s,hs,hs'⟩ := exists_between (show u < r-v by linarith)
  simpa only [add_sub_cancel] using (h s hs).mul (g (r-s) (by linarith))

theorem AtMost.small_mul (h : AtMost u x) (g : Small v y) : Small (u+v) (x*y) := by
  obtain ⟨z,c,hz,hc,hc'⟩ := g
  obtain ⟨s,hs,hs'⟩ := exists_between hc
  have ht : Small s y := ⟨z,c,hz,hs,hc'⟩
  exact ((h (u+v-s) (by linarith)).mul ht).mono (by linarith)

theorem Level.mul (h : Level u x) (g : Level v y) : Level (u+v) (x*y) :=
  ⟨mul_ne_zero h.ne g.ne,h.upper.mul g.upper,by rw [mul_inv,neg_add]; exact h.lower.mul g.lower⟩

theorem Level.inv (h : Level u x) : Level (-u) x⁻¹ :=
  ⟨inv_ne_zero h.ne,h.lower,by rw [neg_neg,inv_inv]; exact h.upper⟩

theorem Level.div (h : Level u x) (g : Level v y) : Level (u-v) (x/y) := by
  rw [div_eq_mul_inv,sub_eq_add_neg]
  exact h.mul g.inv

theorem level_one : Level 0 1 := by
  have he : AtMost 0 1 := by
    intro r hr
    rw [← value_one,value_small (show Moderate (1 : ℕ → ℚ) from Moderate.const 1)]
    exact ⟨Moderate.const 1,fun _ => (rate_const realPlace 1).trans_lt hr⟩
  exact ⟨one_ne_zero,he,by simpa using he⟩

theorem Level.not_small (h : Level u x) : ¬Small u x := by
  intro hs
  have ht := h.lower.small_mul hs
  rw [inv_mul_cancel₀ h.ne,neg_add_cancel,← value_one,
    value_small (show Moderate (1 : ℕ → ℚ) from Moderate.const 1)] at ht
  exact ((rate_const realPlace 1).symm.trans_lt (ht.2 (by rw [map_one]; exact one_ne_zero))).false

theorem Level.small_iff (h : Level u x) : Small r x ↔ u < r :=
  ⟨fun hs => lt_of_not_ge fun hr => h.not_small (hs.mono hr),h.upper r⟩

theorem Level.unique (h : Level u x) (g : Level v x) : u = v :=
  le_antisymm (le_of_not_gt fun h' => h.not_small (g.upper u h'))
    (le_of_not_gt fun h' => g.not_small (h.upper v h'))

theorem atMost_of_lim {f : MildSeq} (hn : ∀ᶠ n in along, f.val n ≠ 0)
    (ht : Tendsto (fun n => log ‖f.val n‖ / n) along (𝓝 u)) :
    AtMost u (takeSeq f) := by
  intro r hr
  obtain ⟨c,hc,hc'⟩ := exists_between hr
  refine ⟨f,c,rfl,hc',?_⟩
  filter_upwards [ht.eventually (gt_mem_nhds hc),hn,
    scale_tendsto.eventually (eventually_gt_atTop 0)] with n hl hne hp
  exact (log_le_iff_le_exp (norm_pos_iff.mpr hne)).mp ((div_lt_iff₀ hp).mp hl).le

theorem level_of_lim {f : MildSeq} (hn : ∀ᶠ n in along, f.val n ≠ 0)
    (ht : Tendsto (fun n => log ‖f.val n‖ / n) along (𝓝 u)) :
    Level u (takeSeq f) := by
  let g := fun n => (f.val n)⁻¹
  have hn' : ∀ᶠ n in along, g n ≠ 0 := hn.mono fun _ h => inv_ne_zero h
  have ht' : Tendsto (fun n => log ‖g n‖ / n) along (𝓝 (-u)) := by
    simpa only [g,norm_inv,log_inv,neg_div] using ht.neg
  have hm : samplingScale.Mild g := by
    refine ⟨-u+1,samplingScale.big_of_eventually ?_⟩
    filter_upwards [ht'.eventually (gt_mem_nhds (lt_add_one _)),hn',
      scale_tendsto.eventually (eventually_gt_atTop 0)] with n hl hne hp
    exact (log_le_iff_le_exp (norm_pos_iff.mpr hne)).mp ((div_lt_iff₀ hp).mp hl).le
  let y : MildSeq := ⟨g,hm⟩
  have hh : takeSeq f * takeSeq y = 1 := by
    rw [← map_mul,← map_one takeSeq,takeSeq_eq]
    intro c
    filter_upwards [hn] with n he
    change ‖f.val n * (f.val n)⁻¹ - 1‖ ≤ _
    rw [mul_inv_cancel₀ he,sub_self,norm_zero]
    exact (scale_pos _ _).le
  refine ⟨left_ne_zero_of_mul (hh ▸ one_ne_zero),atMost_of_lim hn ht,?_⟩
  rw [inv_eq_of_mul_eq_one_right hh]
  exact atMost_of_lim hn' ht'

end TruthMines.DigitFields
