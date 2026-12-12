import TruthMines.HadwigerNelson.Slab
import TruthMines.HadwigerNelson.AnchorPrice

/-!
# Interpolating a default wave

A mesh of rational cuts defines a measurable choice of radius throughout
the placement box. The two reflections of the generating interval give
both symmetries of the wave. The midpoint cut makes the definitions
agree there. We bound the cost before removal of duplicate registrations
by the same affine majorants as for the count at the centre.
-/

noncomputable section

open MeasureTheory Set Real Function

namespace TruthMines.HadwigerNelson

namespace Wave

def extend (w : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  let y := max t (1 / 2 - t)
  if y ≤ 3 / 8 then f y else w - f (3 / 4 - y)

theorem meas_extend {f : ℝ → ℝ} (hf : Measurable f) (w : ℝ) : Measurable (extend w f) := by
  unfold extend
  exact Measurable.ite (measurableSet_le (by fun_prop) measurable_const)
    (hf.comp (by fun_prop)) (Measurable.sub measurable_const (hf.comp (by fun_prop)))

theorem even_extend (w : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    extend w f (1 / 2 - t) = extend w f t := by
  simp only [extend, sub_sub_cancel, max_comm (1 / 2 - t)]

theorem half_extend (w : ℝ) (f : ℝ → ℝ) {t : ℝ} (ht : 1 / 4 ≤ t) :
    extend w f t = if t ≤ 3 / 8 then f t else w - f (3 / 4 - t) := by
  simp only [extend, max_eq_left (show 1 / 2 - t ≤ t by linarith)]

theorem other_extend {w : ℝ} {f : ℝ → ℝ} (he : 2 * f (3 / 8) = w)
    {t : ℝ} (ht : t ∈ Icc (1 / 4 : ℝ) (1 / 2)) :
    extend w f (3 / 4 - t) = w - extend w f t := by
  rw [half_extend _ _ (by linarith [ht.2] : 1 / 4 ≤ 3 / 4 - t), half_extend _ _ ht.1,
    sub_sub_cancel]
  split <;> split
  · have hh : t = 3 / 8 := by linarith
    rw [hh, show (3/4 : ℝ) - 3/8 = 3/8 by norm_num]
    linarith
  · ring
  · rfl
  · linarith

theorem balance_extend {w : ℝ} {f : ℝ → ℝ} (he : 2 * f (3 / 8) = w)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1 / 2)) :
    extend w f (offsetRow t) = w - extend w f t := by
  unfold offsetRow
  split
  next h =>
    rw [← even_extend _ _ (t - 1/4), show 1/2 - (t - 1/4) = 3/4 - t by ring]
    exact other_extend he ⟨h, ht.2⟩
  next h =>
    rw [← even_extend _ _ t, show t + 1/4 = 3/4 - (1/2 - t) by ring]
    exact other_extend he ⟨by linarith, by linarith [ht.1]⟩

theorem side_extend {w : ℝ} {f : ℝ → ℝ}
    (hc : ∀ t ∈ Icc (1 / 4 : ℝ) (3 / 8), Cut w (f t))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1 / 2)) :
    w - 1 ≤ extend w f t ∧ extend w f t ≤ 1 := by
  have hh : max t (1/2 - t) ∈ Icc (1/4 : ℝ) (1/2) := by
    rcases le_total t (1/2 - t) with h | h
    · rw [max_eq_right h]; exact ⟨by linarith, by linarith [ht.1]⟩
    · rw [max_eq_left h]; exact ⟨by linarith, ht.2⟩
  unfold extend
  dsimp only
  split
  next h => exact (hc _ ⟨hh.1, h⟩).in_strip
  next h =>
    obtain ⟨h₁, h₂⟩ := (hc (3/4 - max t (1/2 - t)) ⟨by linarith [hh.2], by linarith⟩).in_strip
    constructor <;> linarith

end Wave

namespace Grid

structure Mesh where
  w : ℕ
  step : ℕ
  n : ℕ
  cut : ℕ → ℕ

namespace Mesh

def node (z : Mesh) (i : ℕ) := quarter + i * z.step

def part (z : Mesh) (i : ℕ) : Profile :=
  ⟨z.node i, z.node (i+1), z.cut (z.node i), z.cut (z.node (i+1))⟩

def good (z : Mesh) : ℕ → Bool
  | 0 => true
  | n+1 => good z n && (z.part n).check z.w

def check (z : Mesh) : Bool :=
  z.good z.n && decide (1800000000000 ≤ z.w ∧ z.w ≤ maxWidth ∧ 0 < z.step ∧
    0 < z.n ∧ z.node z.n = threeEighths ∧ 2 * z.cut threeEighths = z.w)

def total (z : Mesh) : ℕ → ℕ
  | 0 => 0
  | n+1 => total z n + (z.part n).total z.w

def estimate (z : Mesh) : ℝ := val z.step * (val (z.total z.n) / 2)

def interpolant (z : Mesh) (t : ℝ) : ℝ :=
  let s := (t - 1/4) / val z.step
  (z.part ⌊s⌋₊).r (s - ⌊s⌋₊)

variable {z : Mesh}

theorem val_node (z : Mesh) (i : ℕ) : val (z.node i) = 1 / 4 + i * val z.step := by
  rw [node, val_add, val_quarter, val_mul]

theorem val_next (z : Mesh) (i : ℕ) : val (z.node (i+1)) = val (z.node i) + val z.step := by
  rw [val_node, val_node]
  push_cast
  ring

theorem val_part (z : Mesh) (i : ℕ) (u : ℝ) :
    (z.part i).t u = 1 / 4 + (i + u) * val z.step := by
  simp only [Profile.t, part, mix, val_node]
  push_cast
  ring

theorem slab (hg : z.good z.n = true) {i : ℕ} (hi : i < z.n) : (z.part i).Slab z.w := by
  suffices ∀ n : ℕ, z.good n = true → i < n → (z.part i).Slab z.w from this _ hg hi
  intro n
  induction n with
  | zero => omega
  | succ n ih =>
    rw [good, Bool.and_eq_true]
    rintro ⟨hh, hp⟩ h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with rfl | hl
    · exact Profile.slab_of_check hp
    · exact ih hh hl

theorem measurable_interpolant (z : Mesh) : Measurable z.interpolant := by
  let s := fun t : ℝ => (t - 1/4) / val z.step
  have hs : Measurable s := by unfold s; fun_prop
  have hi := hs.nat_floor
  have hx := (measurable_of_countable fun i => val (z.part i).x).comp hi
  have hy := (measurable_of_countable fun i => val (z.part i).y).comp hi
  have hc := (measurable_of_countable fun i : ℕ => (i : ℝ)).comp hi
  exact hx.add ((hy.sub hx).mul (hs.sub hc))

theorem interpolant_eq (hs : 0 < z.step) (i : ℕ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    z.interpolant ((z.part i).t u) = (z.part i).r u := by
  rw [interpolant, val_part, add_sub_cancel_left, mul_div_cancel_right₀ _ (val_pos hs).ne']
  rcases hu.2.eq_or_lt with he | hl
  · rw [he, Nat.floor_add_one (Nat.cast_nonneg _), Nat.floor_natCast]
    simp only [Profile.r, mix, part, Nat.cast_add, Nat.cast_one, sub_self]
    ring
  · have he := (Nat.floor_eq_iff (add_nonneg (Nat.cast_nonneg i) hu.1)).mpr
      (show (i : ℝ) ≤ i + u ∧ (i : ℝ) + u < i + 1 from ⟨by linarith [hu.1], by linarith⟩)
    rw [he, add_sub_cancel_left]

theorem node_value (hs : 0 < z.step) (i : ℕ) : z.interpolant (val (z.node i)) =
    val (z.cut (z.node i)) := by
  have he := interpolant_eq hs i (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num)
  simpa [part, Profile.t, Profile.r, mix] using he

theorem in_part (hs : 0 < z.step) {i : ℕ} {t : ℝ} (ht : t ∈ Icc (val (z.node i)) (val (z.node (i+1)))) :
    ∃ u ∈ Icc (0 : ℝ) 1, (z.part i).t u = t := by
  rw [val_next, mem_Icc] at ht
  have hp := val_pos hs
  refine ⟨(t - val (z.node i)) / val z.step,
    ⟨div_nonneg (sub_nonneg.mpr ht.1) hp.le, (div_le_iff₀ hp).mpr (by linarith [ht.2])⟩, ?_⟩
  simp only [Profile.t, part, mix, val_next, add_sub_cancel_left, mul_div_cancel₀ _ hp.ne',
    add_sub_cancel]

/-- Every height between two mesh nodes belongs to one of the intervening parts. -/
theorem between (hs : 0 < z.step) {a b : ℕ} (h : a < b) {t : ℝ}
    (ht : t ∈ Icc (val (z.node a)) (val (z.node b))) :
    ∃ i, a ≤ i ∧ i < b ∧ ∃ u ∈ Icc (0 : ℝ) 1, (z.part i).t u = t := by
  induction b with
  | zero => omega
  | succ b ih =>
    by_cases hm : val (z.node b) ≤ t
    · exact ⟨b, by omega, by omega, in_part hs ⟨hm, ht.2⟩⟩
    · have hne : a ≠ b := by rintro rfl; exact hm ht.1
      obtain ⟨i, hi, hj, hu⟩ := ih (by omega) ⟨ht.1, le_of_not_ge hm⟩
      exact ⟨i, hi, by omega, hu⟩

structure Valid (z : Mesh) : Prop where
  blocks : z.good z.n = true
  width : 9 / 5 ≤ val z.w
  width' : val z.w ≤ 37 / 20
  positive : 0 < z.step
  nonempty : 0 < z.n
  stop : z.node z.n = threeEighths
  midpoint : 2 * z.cut threeEighths = z.w

theorem of_check (h : z.check = true) : z.Valid := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hg, hw, hw', hs, hn, ht, he⟩ := h
  exact ⟨hg, by rw [← show val 1800000000000 = 9/5 by norm_num [val, scale]]; exact val_mono hw, by simpa using val_mono hw', hs, hn, ht, he⟩

namespace Valid

variable (h : z.Valid)
include h

theorem cut (t : ℝ) (ht : t ∈ Icc (1 / 4 : ℝ) (3 / 8)) : Cut (val z.w) (z.interpolant t) := by
  obtain ⟨i, _, hi, u, hu, rfl⟩ := between h.positive h.nonempty
    (t := t) (by rw [h.stop, val_threeEighths, val_node]; simpa using ht)
  rw [interpolant_eq h.positive _ hu]
  exact (slab h.blocks hi).cut hu

theorem middle : 2 * z.interpolant (3 / 8) = val z.w := by
  have he := node_value h.positive z.n
  rw [h.stop, val_threeEighths] at he
  rw [he, ← h.midpoint, val_mul]
  norm_num

def wave : Wave where
  w := val z.w
  r := Wave.extend (val z.w) z.interpolant
  width := h.width
  width' := h.width'
  meas := Wave.meas_extend (measurable_interpolant z) _
  even := fun t _ => Wave.even_extend _ _ t
  balance := fun _ ht => Wave.balance_extend h.middle ht
  side := fun _ ht => Wave.side_extend h.cut ht
  cut := fun t ht => by rw [Wave.half_extend _ _ ht.1, ite_eq_left ht.2]; exact h.cut t ht

theorem radius {i : ℕ} (hi : i < z.n) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    h.wave.r ((z.part i).t u) = (z.part i).r u := by
  obtain ⟨hl, hh⟩ := (slab h.blocks hi).t_range hu
  change Wave.extend _ _ _ = _
  rw [Wave.half_extend _ _ hl, ite_eq_left hh, interpolant_eq h.positive _ hu]

theorem ii_bill_part (i : ℕ) :
    IntervalIntegrable (fun u => h.wave.bill ((z.part i).t u)) volume 0 1 := by
  have hc {f : ℝ → ℝ} (hf : Measurable f) :
      IntervalIntegrable (fun u => h.wave.charge (f u)) volume 0 1 :=
    ii_of_bound (h.wave.measurable_charge hf) (fun u => abs_interval (h.wave.fee_bound (f u))) _ _
  have hm : Measurable (z.part i).t := (show Continuous _ by unfold Profile.t; fun_prop).measurable
  exact (hc hm).add (hc (measurable_const.sub hm))

theorem bill_part {i : ℕ} (hi : i < z.n) :
    (∫ t in val (z.node i)..val (z.node (i+1)), h.wave.bill t) ≤
      val z.step * (val ((z.part i).total z.w) / 2) := by
  let p := z.part i
  have ha := slab h.blocks hi
  have he : val (z.node (i+1)) - val (z.node i) = val z.step := by
    rw [val_next, add_sub_cancel_left]
  rw [integral_mix_mul, he, Profile.total, val_add, ← integral_mix]
  refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on (zero_le_one' ℝ)
    (h.ii_bill_part i) (Continuous.intervalIntegrable (by fun_prop) _ _) ?_) (val_nonneg _)
  intro u hu
  obtain ⟨hl, hh⟩ := ha.t_range hu
  have hb := h.wave.bill_le hl hh
  rw [h.radius hi hu] at hb
  exact hb.trans (Profile.affine_bound ha hu)

theorem bill_sum (m : ℕ) (hm : m ≤ z.n) :
    (∫ t in (1 / 4 : ℝ)..val (z.node m), h.wave.bill t) ≤
      val z.step * (val (z.total m) / 2) := by
  induction m with
  | zero => simp [total, val_node]
  | succ m ih =>
    rw [← intervalIntegral.integral_add_adjacent_intervals (h.wave.ii_bill (1/4) (val (z.node m)))
      (h.wave.ii_bill _ _), total, val_add, add_div, mul_add]
    exact add_le_add (ih (by omega)) (h.bill_part hm)

theorem principal : h.wave.principal ≤ z.estimate := by
  have hb := h.bill_sum z.n le_rfl
  rw [h.stop, val_threeEighths] at hb
  exact hb

end Valid
end Mesh
end Grid
end TruthMines.HadwigerNelson
