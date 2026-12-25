module

public import TruthMines.Results.StrictStability.Scores
public import Mathlib.Data.Set.Finite.List

/-! Uniformity at each scale. Only the finitely many windows of
length nine require Taylor expansion. -/

@[expose] public noncomputable section

namespace TruthMines.Results.StrictStability

open Filter Topology Asymptotics
attribute [local irreducible] spectrum

theorem nine (a : Bool) (w : Word) (hw : w.length = 8) : goodWindow a w := by
  match w with
  | [b,c,d,e,f,g,h,i] => exact window_certificate a b c d e f g h i
  | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | [_,_,_,_,_] | [_,_,_,_,_,_] |
    [_,_,_,_,_,_,_] | _::_::_::_::_::_::_::_::_::_ => simp at hw

theorem uniform_order {ι : Type} [Finite ι] (f : ι → ℝ → ℝ) (g : ℝ → ℝ)
    (h : ∀ i, f i =O[𝓝 0] g) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ s in 𝓝 0, ∀ i, |f i s| ≤ B * |g s| := by
  choose c hc using fun i => (h i).bound
  obtain ⟨B,hB⟩ := (Set.finite_range c).bddAbove
  refine ⟨max B 0,le_max_right _ _,?_⟩
  filter_upwards [eventually_all.mpr hc] with s hs i
  have he : c i ≤ max B 0 := (hB (Set.mem_range_self i)).trans (le_max_left _ _)
  exact (hs i).trans (mul_le_mul_of_nonneg_right he (norm_nonneg _))

structure Control (C s : ℝ) : Prop where
  pos : 0 < s
  small : s ≤ 1/8
  one : 1 ≤ C
  card : (spectrum.card:ℝ) ≤ C
  range : InRange s
  start (a : Bool) : |average s a []| ≤ C * s
  expansion (a : Bool) (w : Word) (hw : w.length = 8) :
    |average s a w - jetPoly s (Jet.mix a w)| ≤ C * s^9

theorem control_exists :
    ∃ C δ : ℝ, 0 < δ ∧ ∀ s, 0 < s → s ≤ δ → Control C s := by
  obtain ⟨A,hA,hA'⟩ := uniform_order (fun a s => average s a []) _ avg_start
  obtain ⟨B,hB,hB'⟩ := uniform_order
    (fun p : Bool × List.Vector Bool 8 => fun s =>
      average s p.1 p.2.val - jetPoly s (Jet.mix p.1 p.2.val)) (fun s => s^9)
    (fun p => average_expansion p.1 p.2.val (nine _ _ p.2.property))
  let C := (spectrum.card:ℝ) + 1 + A + B
  have ht : ∀ᶠ s in 𝓝 (0:ℝ), 0 < s → Control C s := by
    filter_upwards [hA',hB',eventually_inRange,gt_mem_nhds (by norm_num : (0:ℝ) < 1/8)]
      with s ha hb hr hs hp
    have hc : 0 ≤ (spectrum.card:ℝ) := by positivity
    refine ⟨hp,le_of_lt hs,by unfold C; linarith,by unfold C; linarith,hr,?_,?_⟩
    · intro a
      have hh := ha a
      rw [abs_of_pos hp] at hh
      exact hh.trans (mul_le_mul_of_nonneg_right (by unfold C; linarith) hp.le)
    · intro a w hw
      have hh := hb (a,⟨w,hw⟩)
      rw [abs_of_pos (pow_pos hp _)] at hh
      exact hh.trans (mul_le_mul_of_nonneg_right (by unfold C; linarith) (by positivity))
  obtain ⟨d,hd,h⟩ := Metric.eventually_nhds_iff.mp ht
  exact ⟨C,d/2,by positivity,fun s hs he => h (by rw [Real.dist_eq,sub_zero,abs_of_pos hs]; linarith) hs⟩

namespace Control

variable {C s : ℝ} (h : Control C s)
include h

theorem cpos : 0 < C := lt_of_lt_of_le zero_lt_one h.one

theorem le_one : s ≤ 1 := by linarith [h.small]

theorem forget (a : Bool) (w t : Word) :
    |average s a (w++t) - average s a w| ≤ C * s * (4*s)^w.length := by
  have hs := h.pos
  exact (avg_forget hs h.range a w t).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h.card hs.le) (by positivity))

theorem local_bound (a : Bool) (w : Word) : |average s a w| ≤ 2*C*s := by
  have he := h.forget a [] w
  simp only [List.nil_append,List.length_nil,pow_zero,mul_one] at he
  exact abs_le.mpr (by constructor <;> linarith [abs_le.mp he,abs_le.mp (h.start a)])

theorem order_nine (a : Bool) (w : Word) (hw : 8 ≤ w.length) :
    |average s a w - jetPoly s (Jet.mix a (w.take 8))| ≤ 65537*C*s^9 := by
  have hh : (w.take 8).length = 8 := by simp [hw]
  have he := h.forget a (w.take 8) (w.drop 8)
  rw [List.take_append_drop,hh] at he
  refine (abs_sub_le _ (average s a (w.take 8)) _).trans
    ((add_le_add he (h.expansion a _ hh)).trans ?_)
  exact le_of_eq (by ring)

theorem log_cost (w : Word) (hw : w ≠ []) :
    |Real.log ‖traced s w‖ - 210 * energy s w| ≤ 64*C*s :=
  (trace_cost h.pos h.range w hw).trans (by nlinarith [h.card,h.pos])

theorem fold {D : ℝ} (h' : Control D (s^2)) (w : Word) (hw : Even w.length) :
    |energy s (pad false w) - energy (s^2) w| ≤ (C+D)*s := by
  by_cases hn : w = []
  · rw [hn,pad,energy,energy,scan,scan,sub_self,abs_zero]
    have := h.cpos
    have := h'.cpos
    have := h.pos
    positivity
  have he := h.log_cost (pad false w) (by
    intro ht
    have hh := congrArg List.length ht
    simp at hh
    exact hn hh)
  rw [traced_fold h.pos h.range h'.range w hw] at he
  have he' := h'.log_cost w hn
  have hD := h'.cpos
  have hs := h.pos
  have hC := h.cpos
  have hl := mul_le_mul_of_nonneg_left (pow_le_of_le_one hs.le h.le_one
    (by decide : (2:ℕ) ≠ 0)) hD.le
  exact abs_le.mpr (by constructor <;> nlinarith [abs_le.mp he,abs_le.mp he'])

end Control

end TruthMines.Results.StrictStability
