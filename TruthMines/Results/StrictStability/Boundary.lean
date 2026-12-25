module

public import TruthMines.Results.StrictStability.Expansion
public import TruthMines.Results.StrictStability.Vanishing

/-!
Cost of folding a single interval. Repeat a long interval arbitrarily
many times. Its actual score discrepancy stays bounded. The discrepancy
of its truncated score has fixed increments, whereas the two remainders
are additive to order nine. This isolates an endpoint polynomial which
must vanish. This proof works with open intervals throughout.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.StrictStability

def drift (s : ℝ) (w : Word) := energy s (pad false w) - energy (s^2) w

def discrepancy (s : ℝ) (w : Word) := rem8 s (pad false w) - rem4 (s^2) w

def driftPoly (s : ℝ) (w : Word) :=
  low s (pad false w) + high s (pad false w) - low (s^2) w

def charge (C B : ℝ) := 200000000*C + 3000*B

structure Scales (C B δ : ℝ) : Prop where
  bound : WindowBound B
  pos : 0 < δ
  control (s : ℝ) (hs : 0 < s) (hd : s ≤ δ) : Control C s

theorem scales_exist : ∃ C B δ, Scales C B δ := by
  obtain ⟨C,δ,hδ,h⟩ := control_exists
  obtain ⟨B,hb⟩ := windowBound_exists
  exact ⟨C,B,δ,hb,hδ,h⟩

namespace Scales

variable {C B δ s : ℝ} (H : Scales C B δ)
include H

theorem cpos : 0 < C := (H.control δ H.pos le_rfl).cpos
theorem bpos : 0 < B := H.bound.pos

theorem sq_le (hs : 0 < s) (hd : s ≤ δ) : s^2 ≤ δ :=
  (pow_le_of_le_one hs.le (H.control _ hs hd).le_one (by decide : (2:ℕ) ≠ 0)).trans hd

theorem disc_fixed (hs : 0 < s) (hd : s ≤ δ) (w : Word) :
    |discrepancy s w| ≤ w.length * ((200000*C + 2*B)*s^9) := by
  have h := H.control _ hs hd
  have hc := H.cpos
  have hb := H.bpos
  have hh := (H.control _ (pow_pos hs 2) (H.sq_le hs hd)).rem4_bound H.bound w
  rw [←pow_mul] at hh
  have ht := h.rem_bound (pad false w)
  rw [length_pad,Nat.cast_mul,Nat.cast_ofNat] at ht
  refine (abs_sub _ _).trans ((add_le_add ht hh).trans ?_)
  have he : s^(2*6) ≤ s^9 := pow_le_pow_of_le_one hs.le h.le_one (by decide)
  nlinarith [mul_le_mul_of_nonneg_left he (show 0 ≤ (w.length:ℝ)*(65537*C+2*B) by positivity),
    show 0 ≤ (w.length:ℝ)*C*s^9 by positivity]

theorem increment (hs : 0 < s) (hd : s ≤ δ) (v t : Word)
    (hv : Even v.length) (hl : 8 ≤ v.length) :
    |drift s (v++(v++t)) - drift s (v++t) -
      (discrepancy s v + (driftPoly s (v++v) - driftPoly s v))| ≤ charge C B*s^9 := by
  have h := H.control _ hs hd
  have h' := H.control _ (pow_pos hs 2) (H.sq_le hs hd)
  have hc := H.cpos
  have hb := H.bpos
  have hh := h'.rem4_quasi H.bound v (v++t)
  rw [←pow_mul] at hh
  have he : s^(2*6) ≤ s^9 := pow_le_pow_of_le_one hs.le h.le_one (by decide)
  have hb' : (80000000*C + 2048*B)*s^(2*6) ≤ (80000000*C + 2048*B)*s^9 :=
    mul_le_mul_of_nonneg_left he (by positivity)
  have hdv : 8 ≤ (pad false v).length := by simp; omega
  have hq := h.rem_quasi (pad false v) (pad false v ++ pad false t)
  have hpad (w : Word) : pad false (v++w) = pad false v ++ pad false w := by
    rw [pad_append,ite_eq_left hv]
  have h₁ := low_step s (pad false v) (pad false v) (pad false t) hdv
  have h₂ := high_step s (pad false v) (pad false v) (pad false t) hdv
  have h₃ := low_step (s^2) v v t hl
  have end₁ := ending_append s (pad false v) (pad false v ++ pad false t)
    (by rw [List.length_append]; omega)
  have end₂ := ending_append (s^2) v (v++t) (by rw [List.length_append]; omega)
  unfold drift discrepancy driftPoly
  simp only [hpad,score_eq,end₁,end₂]
  unfold rem4 at *
  unfold charge
  have hx : 0 ≤ C*s^9 := by positivity
  have hy : 0 ≤ B*s^9 := by positivity
  exact abs_le.mpr (by constructor <;> linarith only [abs_le.mp hq,abs_le.mp hh,hb',h₁,h₂,h₃,hx,hy])

theorem stationary (hs : 0 < s) (hd : s ≤ δ) (v : Word)
    (hv : Even v.length) (hl : 8 ≤ v.length) :
    |discrepancy s v + (driftPoly s (v++v) - driftPoly s v)| ≤ charge C B*s^9 := by
  have h := H.control _ hs hd
  have h' := H.control _ (pow_pos hs 2) (H.sq_le hs hd)
  apply bounded_increments (fun t : Word => Even t.length) (fun t => v++t)
    [] (by simp) _ (fun t => drift s (v++t)) ((C+C)*s)
  · intro t ht
    exact h.fold h' _ (by rw [List.length_append]; exact hv.add ht)
  · intro t _
    exact H.increment hs hd v t hv hl
  · intro t ht
    rw [List.length_append]
    exact hv.add ht

theorem drift_vanish (v : Word) (hv : Even v.length) (hl : 8 ≤ v.length) (s : ℝ) :
    driftPoly s (v++v) - driftPoly s v = 0 := by
  let a := fun w => integrated cubic (pad false w)
  let b := fun w => integrated quartic (pad false w)
  let c := fun w => integrated sextic (pad false w) - integrated cubic w
  let d := fun w => integrated octic (pad false w) - integrated quartic w
  have he (r : ℝ) : driftPoly r (v++v) - driftPoly r v =
      (a (v++v)-a v)*r^3 + (b (v++v)-b v)*r^4 +
      (c (v++v)-c v)*r^6 + (d (v++v)-d v)*r^8 := by
    unfold driftPoly low high a b c d
    ring
  rw [he]
  refine boundary_zero _ _ _ _ (charge C B + v.length * (200000*C + 2*B)) δ H.pos ?_ s
  intro r hr hr'
  rw [←he]
  exact abs_le.mpr (by constructor <;>
    linarith only [abs_le.mp (H.stationary hr hr' v hv hl),abs_le.mp (H.disc_fixed hr hr' v)])

theorem transfer (hs : 0 < s) (hd : s ≤ δ) (w : Word) (hw : Even w.length) :
    |rem8 s (pad false w) - rem4 (s^2) w| ≤ charge C B*s^9 := by
  by_cases hl : 8 ≤ w.length
  · simpa only [H.drift_vanish w hw hl,add_zero,discrepancy] using H.stationary hs hd w hw hl
  have hc := H.cpos
  have hb := H.bpos
  have hw' : (w.length:ℝ) ≤ 8 := by exact_mod_cast (show w.length ≤ 8 by omega)
  refine (H.disc_fixed hs hd w).trans ?_
  unfold charge
  nlinarith [mul_le_mul_of_nonneg_right hw' (show 0 ≤ (200000*C+2*B)*s^9 by positivity),
    show 0 ≤ C*s^9 by positivity,show 0 ≤ B*s^9 by positivity]

end Scales

end TruthMines.Results.StrictStability
