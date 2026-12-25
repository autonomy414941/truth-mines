module

public import TruthMines.Results.StrictStability.TraceSeries

/-!
Comparison of the logarithmic series with a sum along the word.
The constants are independent of its length.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.StrictStability

open Filter Topology Asymptotics

attribute [local irreducible] spectrum

def average (s : ℝ) (a : Bool) (w : Word) : ℝ :=
  (spectrum.map (fun e => weight e.1 (point s e) a w)).sum / 210

def energy (s : ℝ) := scan (average s)

theorem sum_bound {ι : Type} (m : Multiset ι) (f : ι → ℝ) (c : ℝ)
    (h : ∀ i ∈ m, |f i| ≤ c) : |(m.map f).sum| ≤ m.card * c := by
  induction m using Multiset.induction_on with
  | empty => simp
  | @cons i m ih =>
    rw [Multiset.map_cons,Multiset.sum_cons,Multiset.card_cons,Nat.cast_succ,add_mul,one_mul,add_comm _ c]
    exact (abs_add_le _ _).trans (add_le_add (h i (by simp)) (ih fun j hj => h _ (by simp [hj])))

theorem log_prod_sq {ι : Type} (m : Multiset ι) (f : ι → ℂ) (h : ∀ i ∈ m, f i ≠ 0) :
    Real.log ‖(m.map fun i => f i ^ 2).prod‖ =
      (m.map (fun i => 2 * Real.log ‖f i‖)).sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | @cons i m ih =>
    have hn (j) (hj : j ∈ m) := h j (by simp [hj])
    have hh : (m.map (fun j => f j ^ 2)).prod ≠ 0 := by
      apply Multiset.prod_ne_zero
      intro he
      obtain ⟨j,hj,h0⟩ := Multiset.mem_map.mp he
      exact pow_ne_zero 2 (hn j hj) h0
    rw [Multiset.map_cons,Multiset.prod_cons,norm_mul,Real.log_mul
      (norm_ne_zero_iff.mpr (pow_ne_zero 2 (h i (by simp)))) (norm_ne_zero_iff.mpr hh),
      norm_pow,Real.log_pow,ih hn,Multiset.map_cons,Multiset.sum_cons]
    norm_num

theorem energy_sum (s : ℝ) (w : Word) :
    210 * energy s w =
      (spectrum.map (fun e => scan (weight e.1 (point s e)) w)).sum := by
  induction w with
  | nil => simp [energy,scan]
  | cons a w ih =>
    change 210 * (average s a w + energy s w) = _
    rw [mul_add,ih]
    simp only [scan,Multiset.sum_map_add,average]
    ring

theorem trace_cost {s : ℝ} (hs : 0 < s) (hr : InRange s) (w : Word) (hw : w ≠ []) :
    |Real.log ‖traced s w‖ - 210 * energy s w| ≤ (spectrum.card:ℝ) * (64*s) := by
  rw [energy_sum,traced,log_prod_sq spectrum (fun e => (runM e.1 (point s e) w).trace)
    (fun e he => (hr e he).trace_ne w),←Multiset.sum_map_sub]
  apply sum_bound
  intro e he
  have hh := (hr e he).log_trace w hw
  rw [point_norm he hs.le] at hh
  linarith

theorem avg_forget {s : ℝ} (hs : 0 < s) (hr : InRange s) (a : Bool) (w t : Word) :
    |average s a (w++t) - average s a w| ≤
      (spectrum.card : ℝ) * s * (4*s)^w.length := by
  unfold average
  rw [←sub_div,←Multiset.sum_map_sub,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 210),
    div_le_iff₀ (by norm_num)]
  refine (sum_bound _ _ (12 * s * (4*s)^w.length) ?_).trans ?_
  swap
  · nlinarith [show 0 ≤ (spectrum.card:ℝ) * s * (4*s)^w.length by positivity]
  intro e he
  have hh := (hr e he).log_forget a w t
  rw [point_norm he hs.le,show 8*(s/2) = 4*s by ring,show 24*(s/2) = 12*s by ring] at hh
  exact hh

theorem bigO_sum {ι : Type} (m : Multiset ι) (f : ι → ℝ → ℝ) (g : ℝ → ℝ)
    (h : ∀ i ∈ m, f i =O[𝓝 0] g) :
    (fun s => (m.map fun i => f i s).sum) =O[𝓝 0] g := by
  induction m using Multiset.induction_on with
  | empty => exact IsBigO.of_bound 0 (Eventually.of_forall fun s => by simp)
  | @cons i m ih =>
    simp only [Multiset.map_cons,Multiset.sum_cons]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

theorem bigO_point {f : ℂ → ℂ} {n : ℕ} (e : Sample)
    (h : f =O[𝓝 0] fun u => u^n) :
    (fun s => (f (point s e)).re) =O[𝓝 (0:ℝ)] fun s => s^n := by
  have hm : (fun s => point s e) =O[𝓝 (0:ℝ)] (fun s => s) := by
    refine IsBigO.of_bound (‖inc e.2‖/2) (Eventually.of_forall fun s => ?_)
    simp [point]
    exact le_of_eq (by ring)
  have he := (h.comp_tendsto (point_lim e)).trans (hm.pow n)
  obtain ⟨c,hc⟩ := he.bound
  apply IsBigO.of_bound c
  filter_upwards [hc] with s hs
  exact (Complex.abs_re_le_norm _).trans hs

theorem average_expansion (a : Bool) (w : Word) (hw : goodWindow a w) :
    (fun s => average s a w - jetPoly s (Jet.mix a w)) =O[𝓝 0] fun s => s^9 := by
  let f := fun (e : Sample) u => 840 * localLog e.1 u a w - (Jet.localJet e.1 a w).ev u
  have hh := bigO_sum spectrum (fun e s => (f e (point s e)).re) (fun s => s^9)
    (fun e _ => bigO_point e (localLog_fits e.1 a w))
  refine (hh.const_mul_left (1/176400:ℝ)).congr'
    (Eventually.of_forall fun s => ?_) EventuallyEq.rfl
  have aux (e : Sample) : (f e (point s e)).re = 840 * weight e.1 (point s e) a w -
      ((Jet.localJet e.1 a w).ev (point s e)).re := by simp [weight,f]
  simp only [aux,Multiset.sum_map_sub,Multiset.sum_map_mul_left,filter_jets s a w hw,average]
  ring

theorem avg_start (a : Bool) : (fun s => average s a []) =O[𝓝 (0:ℝ)] fun s => s := by
  have hh := bigO_sum spectrum (fun e s => 840 * weight e.1 (point s e) a []) (fun s => s)
    (fun e _ => by
      have ho := (localLog_fits e.1 a []).order
      rw [local_zero] at ho
      have he := bigO_point (n := 1) e (by simpa only [pow_one] using ho)
      simpa [weight] using he)
  refine (hh.const_mul_left (1/176400:ℝ)).congr'
    (Eventually.of_forall fun s => ?_) EventuallyEq.rfl
  simp only [average,Multiset.sum_map_mul_left]
  ring

end TruthMines.Results.StrictStability
