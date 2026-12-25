module

public import TruthMines.Results.HadwigerNelson.WaveSlope
public import TruthMines.Results.HadwigerNelson.TriangleCredit

/-!
# Certifying angular windows from the mesh

Index the full height range from zero. The first and last ranges in
use are reflections of the generating interval. On each cell the chord
estimates bound the deviation for every real height. Taking a minimum
over consecutive cells therefore certifies an entire window.
-/

@[expose] public noncomputable section

open Set Real

namespace TruthMines.Results.HadwigerNelson.Grid.Mesh

def level (z : Mesh) (j : ℕ) : ℕ := j * z.step

def profile (z : Mesh) (j : ℕ) : Profile :=
  if j < 2 * z.n then (z.part (2 * z.n - (j+1))).small
  else if j < 3 * z.n then z.part (j - 2 * z.n)
  else (z.part (4 * z.n - (j+1))).flip z.w

def clear (z : Mesh) (Z : Zone) (j : ℕ) : ℕ :=
  if Z = .across then (z.profile j).inward else (z.profile j).tail 0

def least (f : ℕ → ℕ) (a : ℕ) : ℕ → ℕ
  | 0 => scale
  | m+1 => min (least f a m) (f (a + m))

def minimum (z : Mesh) (Z : Zone) (a b : ℕ) : ℕ := least (z.clear Z) a (b - a)

/-- Vertical intercept allowed by the local slope of the circle. -/
def altitude (z : Mesh) (Z : Zone) (j : ℕ) :=
  let t := z.level (j+1)
  quotient (down (z.clear Z j) (chord t)) t

def rise (z : Mesh) (Z : Zone) (a b : ℕ) := least (z.altitude Z) a (b - a)

variable {z : Mesh} {Z : Zone} {t : ℝ} {a b j : ℕ}

theorem least_le {f : ℕ → ℕ} {m : ℕ} (hj : a ≤ j) (hj' : j < a + m) :
    least f a m ≤ f j := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [least]
    rcases Nat.eq_or_lt_of_le (show j ≤ a + m by omega) with he | hl
    · rw [he]; exact min_le_right _ _
    · exact (min_le_left _ _).trans (ih hl)

theorem at_level (hab : a < b) (ht : t ∈ Icc (val (z.level a)) (val (z.level b))) :
    ∃ j, a ≤ j ∧ j < b ∧ t ∈ Icc (val (z.level j)) (val (z.level (j+1))) := by
  induction b with
  | zero => omega
  | succ b ih =>
    by_cases hm : val (z.level b) ≤ t
    · exact ⟨b, by omega, by omega, hm, ht.2⟩
    · have hne : a ≠ b := by rintro rfl; exact hm ht.1
      obtain ⟨i, hi, hj, hu⟩ := ih (by omega) ⟨ht.1, le_of_not_ge hm⟩
      exact ⟨i, hi, by omega, hu⟩

namespace Valid

variable (h : z.Valid)
include h

theorem extent : z.n * z.step = 125000000000 := by
  have he := h.stop
  unfold node quarter threeEighths at he
  omega

theorem down_level {i : ℕ} (hi : i + j = 2 * z.n) :
    val (z.level j) = 1/2 - val (z.node i) := by
  have he : z.node i + z.level j = half := by
    unfold node level
    rw [Nat.add_assoc, ← Nat.add_mul, hi, Nat.mul_assoc, h.extent]
    decide
  have hf := congrArg val he
  rw [val_add, val_half] at hf
  linarith

theorem mid_level {i : ℕ} (hi : i + 2 * z.n = j) :
    val (z.level j) = val (z.node i) := by
  unfold node level
  rw [← hi, Nat.add_mul, Nat.mul_assoc, h.extent, add_comm]
  rfl

theorem up_level {i : ℕ} (hi : i + j = 4 * z.n) :
    val (z.level j) = 3/4 - val (z.node i) := by
  have he : z.node i + z.level j = threeQuarters := by
    unfold node level
    rw [Nat.add_assoc, ← Nat.add_mul, hi, Nat.mul_assoc, h.extent]
    decide
  have hf := congrArg val he
  rw [val_add, val_threeQuarters] at hf
  linarith

theorem profile_at (hj : z.n ≤ j) (hj' : j < 4 * z.n)
    (ht : t ∈ Icc (val (z.level j)) (val (z.level (j+1)))) :
    (z.profile j).Valid ∧ ∃ u ∈ Icc (0 : ℝ) 1,
      (z.profile j).t u = t ∧ (z.profile j).r u = h.wave.r t := by
  rw [profile]
  split
  next h₁ =>
    let i := 2 * z.n - (j+1)
    have hi : i < z.n := by unfold i; omega
    have hc := slab h.blocks hi
    rw [h.down_level (show (i+1) + j = 2 * z.n by unfold i; omega),
      h.down_level (show i + (j+1) = 2 * z.n by unfold i; omega)] at ht
    obtain ⟨u, hu, he⟩ := in_part h.positive (i := i) (t := 1/2 - t)
      ⟨by linarith [ht.2], by linarith [ht.1]⟩
    refine ⟨hc.small_valid, u, hu, by rw [hc.small_t, he, sub_sub_cancel], ?_⟩
    obtain ⟨hl, hh⟩ := hc.t_range hu
    change (z.part i).r u = _
    rw [← h.radius hi hu, ← h.wave.even _ ⟨by linarith, by linarith⟩, he, sub_sub_cancel]
  next h₁ =>
    split
    next h₂ =>
      let i := j - 2 * z.n
      have hi : i < z.n := by unfold i; omega
      rw [h.mid_level (show i + 2 * z.n = j by unfold i; omega),
        h.mid_level (show (i+1) + 2 * z.n = j+1 by unfold i; omega)] at ht
      obtain ⟨u, hu, he⟩ := in_part h.positive ht
      exact ⟨(slab h.blocks hi).valid, u, hu, he, by rw [← he, h.radius hi hu]⟩
    next h₂ =>
      let i := 4 * z.n - (j+1)
      have hi : i < z.n := by unfold i; omega
      have hc := slab h.blocks hi
      rw [h.up_level (show (i+1) + j = 4 * z.n by unfold i; omega),
        h.up_level (show i + (j+1) = 4 * z.n by unfold i; omega)] at ht
      obtain ⟨u, hu, he⟩ := in_part h.positive (i := i) (t := 3/4 - t)
        ⟨by linarith [ht.2], by linarith [ht.1]⟩
      refine ⟨hc.flip_valid, u, hu, by rw [hc.flip_t, he, sub_sub_cancel], ?_⟩
      obtain ⟨hl, hh⟩ := hc.t_range hu
      have hb := h.wave.other hl (by linarith)
      rw [show 3/4 - (z.part i).t u = t by linarith, h.radius hi hu] at hb
      rw [hc.flip_r, hb]
      rfl

theorem minimum_le (ha : z.n ≤ a) (hb : b ≤ 4 * z.n) (hab : a < b)
    (hc : 0 < z.minimum Z a b) (ht : t ∈ Icc (val (z.level a)) (val (z.level b))) :
    val (z.minimum Z a b) ≤ Z.deviation h.wave t := by
  obtain ⟨j, hj, hj', hjt⟩ := at_level hab ht
  have hm : z.minimum Z a b ≤ z.clear Z j := least_le (f := z.clear Z) hj (by omega)
  obtain ⟨hp, u, hu, he, hr⟩ := h.profile_at (by omega) (by omega) hjt
  have hpos := hc.trans_le hm
  refine (val_mono hm).trans ?_
  unfold clear at hpos ⊢
  unfold Zone.deviation
  split
  next hZ =>
    rw [ite_eq_left hZ] at hpos
    simpa only [he, hr] using Profile.inward_lo hp hu hpos
  next hZ =>
    rw [ite_eq_right hZ] at hpos
    have hh := (Profile.tail_lo hp hu 0).resolve_left (val_pos hpos).ne'
    rw [he, hr, val_zero, mul_zero] at hh
    linarith

/-- A triangle may use both intercepts, even when they are attained
in different cells of the mesh. -/
theorem rise_le (hZ : Z ≠ .across) (ha : z.n ≤ a) (hb : b ≤ 4 * z.n) (hab : a < b)
    (hc : 0 < z.minimum Z a b) (ht : t ∈ Icc (val (z.level a)) (val (z.level b))) :
    val (z.rise Z a b) * t ≤ (h.wave.r t - run t) * run t := by
  obtain ⟨j, hj, hj', hjt⟩ := at_level hab ht
  have hm : z.minimum Z a b ≤ z.clear Z j := least_le (f := z.clear Z) hj (by omega)
  have hn : z.rise Z a b ≤ z.altitude Z j := least_le (f := z.altitude Z) hj (by omega)
  obtain ⟨hp, u, hu, he, hr⟩ := h.profile_at (by omega) (by omega) hjt
  have hpos := hc.trans_le hm
  have hd : val (z.clear Z j) ≤ h.wave.r t - run t := by
    rw [clear, ite_eq_right hZ] at hpos ⊢
    have hh := (Profile.tail_lo hp hu 0).resolve_left (val_pos hpos).ne'
    rw [he, hr, val_zero, mul_zero] at hh
    linarith
  have ht₀ := (val_nonneg _).trans ht.1
  refine (mul_le_mul (val_mono hn) hjt.2 ht₀ (val_nonneg _)).trans ?_
  unfold altitude
  refine (val_quotient _ _).trans ((val_down _ _).trans ?_)
  exact mul_le_mul hd ((chord_lo _).trans (run_antitone ht₀ hjt.2)) (val_nonneg _)
    ((val_nonneg _).trans hd)

theorem forward (hZ : Z ≠ .across) (ha : z.n ≤ a) (hb : b ≤ 4 * z.n) (hab : a < b)
    (hc : 0 < z.minimum Z a b) (ht : t ∈ Icc (val (z.level a)) (val (z.level b)))
    (hr : Z.range t) {s x v : ℝ} (hx : 0 ≤ x) (hv : v ∈ Icc (0 : ℝ) (1/40))
    (hs : 0 < s) (htri : x + s * v ≤ val (z.minimum Z a b))
    (hm : val (z.minimum Z a b) ≤ s * val (z.rise Z a b)) :
    x + run (t - v) ≤ h.wave.r t := by
  have hd := h.minimum_le ha hb hab hc ht
  rw [Zone.deviation, ite_eq_right hZ] at hd
  have hh := h.rise_le hZ ha hb hab hc ht
  obtain ⟨ht₀, ht₁⟩ := Zone.range_bounds hr
  let k := t / run t
  have hp := run_pos (by linarith : 0 ≤ t) (by linarith)
  have hk : k * run t = t := div_mul_cancel₀ _ hp.ne'
  have hu := chord_diff (by linarith [hv.2] : 0 ≤ t - v) (by linarith [hv.1] : t - v ≤ t)
    (by linarith) hk.ge
  rw [sub_sub_cancel] at hu
  rcases le_total k s with he | he
  · linarith [mul_le_mul_of_nonneg_right he hv.1]
  have hk' : val (z.rise Z a b) * k ≤ h.wave.r t - run t := by
    apply le_of_mul_le_mul_right _ hp
    rwa [mul_assoc, hk]
  have hv' : v ≤ val (z.rise Z a b) := by
    apply le_of_mul_le_mul_left _ hs
    linarith
  have hg := mul_le_mul_of_nonneg_left hv' (sub_nonneg.mpr he)
  linarith

end Valid
end TruthMines.Results.HadwigerNelson.Grid.Mesh
