module

public import TruthMines.Results.HadwigerNelson.Grid

/-!
# Certifying a height interval from its endpoints

Within an interval of heights the cut is interpolated linearly. Between
two points of the unit circle the chord lies below the circle, and we
bound the difference quadratically in the height increment. This controls
both the integrated baseline and the lengths of the comparison bands.
-/

@[expose] public noncomputable section

open Set Real

namespace TruthMines.Results.HadwigerNelson

theorem mix_between (a b : ℝ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    mix a b u ∈ Icc (min a b) (max a b) :=
  mix_mem hu ⟨min_le_left .., le_max_left ..⟩ ⟨min_le_right .., le_max_right ..⟩

private theorem run_diff_sq {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) (1 / 2))
    (hb : b ∈ Icc (0 : ℝ) (1 / 2)) : (run a - run b) ^ 2 ≤ (a - b) ^ 2 := by
  have ha' := run_sq (show a ∈ Icc (-1 : ℝ) 1 from ⟨by linarith [ha.1], by linarith [ha.2]⟩)
  have hb' := run_sq (show b ∈ Icc (-1 : ℝ) 1 from ⟨by linarith [hb.1], by linarith [hb.2]⟩)
  have he : |run a - run b| * (run a + run b) = |a - b| * (a + b) := by
    rw [← abs_of_nonneg (add_nonneg (run_nonneg a) (run_nonneg b)),
      ← abs_of_nonneg (add_nonneg ha.1 hb.1), ← abs_mul, ← abs_mul,
      show (run a - run b) * (run a + run b) = -((a - b) * (a + b)) by linarith, abs_neg]
  have hl := run_half ha.1 ha.2
  have hr := run_half hb.1 hb.2
  have hh : |run a - run b| ≤ |a - b| :=
    le_of_mul_le_mul_right (he.trans_le (mul_le_mul_of_nonneg_left
      (by linarith [ha.2, hb.2]) (abs_nonneg _))) (by linarith)
  exact sq_le_sq.mpr hh

theorem run_mix_le {a b u : ℝ} (ha : a ∈ Icc (0 : ℝ) (1 / 2))
    (hb : b ∈ Icc (0 : ℝ) (1 / 2)) (hu : u ∈ Icc (0 : ℝ) 1) :
    run (mix a b u) ≤ mix (run a) (run b) u + (a - b) ^ 2 / 2 := by
  have ha' : a ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [ha.1], by linarith [ha.2]⟩
  have hb' : b ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hb.1], by linarith [hb.2]⟩
  have hl := mix_run_le hu ha' hb'
  have he := circle_chord ha' hb' u
  rw [← run_sq (mix_mem hu ha' hb')] at he
  have hh : 866 / 1000 ≤ mix (run a) (run b) u :=
    (mix_self _ u).symm.trans_le (mix_mono hu (run_half ha.1 ha.2) (run_half hb.1 hb.2))
  have hm := mul_le_mul_of_nonneg_right
    (show u * (1 - u) ≤ 1 / 4 by nlinarith [sq_nonneg (u - 1 / 2)])
    (add_nonneg (sq_nonneg (a - b)) (sq_nonneg (run a - run b)))
  have ht := mul_le_mul_of_nonneg_left
    (show 1 ≤ run (mix a b u) + mix (run a) (run b) u by linarith)
    (sub_nonneg.mpr hl)
  linarith [run_diff_sq ha hb]

namespace Grid

/-- Two heights and two cuts, in either order. -/
structure Profile where
  a : ℕ
  b : ℕ
  x : ℕ
  y : ℕ

namespace Profile

def t (p : Profile) (u : ℝ) : ℝ := mix (val p.a) (val p.b) u

def r (p : Profile) (u : ℝ) : ℝ := mix (val p.x) (val p.y) u

def dif (p : Profile) : ℕ := max (p.a - p.b) (p.b - p.a)

def err (p : Profile) : ℕ := up p.dif p.dif / 2 + 1

structure Valid (p : Profile) : Prop where
  ha : val p.a ∈ Icc (1 / 8 : ℝ) (1 / 2)
  hb : val p.b ∈ Icc (1 / 8 : ℝ) (1 / 2)
  hx : val p.x ≤ 1
  hy : val p.y ≤ 1

variable {p : Profile} {u : ℝ}

theorem t_mem (hp : p.Valid) (hu : u ∈ Icc (0 : ℝ) 1) :
    p.t u ∈ Icc (1 / 8 : ℝ) (1 / 2) := mix_mem hu hp.ha hp.hb

theorem r_mem (hp : p.Valid) (hu : u ∈ Icc (0 : ℝ) 1) :
    p.r u ∈ Icc (0 : ℝ) 1 := mix_mem hu ⟨val_nonneg _, hp.hx⟩ ⟨val_nonneg _, hp.hy⟩

theorem t_ends (p : Profile) (hu : u ∈ Icc (0 : ℝ) 1) :
    p.t u ∈ Icc (val (min p.a p.b)) (val (max p.a p.b)) := by
  rw [val_min, val_max]; exact mix_between _ _ hu

theorem r_ends (p : Profile) (hu : u ∈ Icc (0 : ℝ) 1) :
    p.r u ∈ Icc (val (min p.x p.y)) (val (max p.x p.y)) := by
  rw [val_min, val_max]; exact mix_between _ _ hu

theorem err_le (p : Profile) : (val p.a - val p.b) ^ 2 / 2 ≤ val p.err := by
  have h : |val p.a - val p.b| ≤ val p.dif := by
    rw [dif, val_max]
    exact abs_sub_le_iff.mpr ⟨(val_sub_le ..).trans (le_max_left ..),
      (val_sub_le ..).trans (le_max_right ..)⟩
  have he := val_div_up (up p.dif p.dif) (by decide : 0 < 2)
  push_cast at he
  unfold err
  nlinarith [val_up p.dif p.dif, sq_le_sq.mpr (h.trans (le_abs_self _))]

theorem chord_below (hp : p.Valid) (hu : u ∈ Icc (0 : ℝ) 1) :
    mix (val (chord p.a)) (val (chord p.b)) u ≤ run (p.t u) := by
  refine (mix_mono hu (chord_lo p.a) (chord_lo p.b)).trans (mix_run_le hu ?_ ?_)
  · exact ⟨by linarith [hp.ha.1], by linarith [hp.ha.2]⟩
  · exact ⟨by linarith [hp.hb.1], by linarith [hp.hb.2]⟩

theorem chord_above (hp : p.Valid) (hu : u ∈ Icc (0 : ℝ) 1) :
    run (p.t u) ≤ mix (val (chordHi p.a)) (val (chordHi p.b)) u + val p.err := by
  refine (run_mix_le ?_ ?_ hu).trans
    (add_le_add (mix_mono hu (chord_hi p.a) (chord_hi p.b)) (err_le p))
  · exact ⟨val_nonneg _, hp.ha.2⟩
  · exact ⟨val_nonneg _, hp.hb.2⟩

/-- Reciprocal coefficient rounded up at the worst endpoints. -/
def factor (p : Profile) : ℕ :=
  let v := min p.a p.b
  let s := chord (max p.x p.y)
  (ceiling scale v + 4 * ceiling scale (v + s)) / 6 + 1

theorem factor_hi (hp : p.Valid) (hu : u ∈ Icc (0 : ℝ) 1) :
    coeff (p.t u) (run (p.r u)) ≤ val p.factor := by
  let v := min p.a p.b
  let s := chord (max p.x p.y)
  have hv : 0 < min p.a p.b := by
    by_contra! h
    have hh := val_mono h
    rw [val_zero, val_min] at hh
    exact (not_le_of_gt (lt_min (by linarith [hp.ha.1]) (by linarith [hp.hb.1]))) hh
  have hs : val s ≤ run (p.r u) :=
    (chord_lo _).trans (run_antitone (r_mem hp hu).1 (r_ends p hu).2)
  have h₁ := (one_div_le_one_div_of_le (val_pos hv) (t_ends p hu).1).trans
    (by simpa only [val_scale] using val_le_ceiling scale hv :
      1 / val v ≤ val (ceiling scale v))
  have hv' : 0 < v + s := Nat.add_pos_left hv s
  have hh : val (v + s) ≤ p.t u + run (p.r u) := by
    rw [val_add]; exact add_le_add (t_ends p hu).1 hs
  have h₂ := (one_div_le_one_div_of_le (val_pos hv') hh).trans
    (by simpa only [val_scale] using val_le_ceiling scale hv' :
      1 / val (v + s) ≤ val (ceiling scale (v + s)))
  have he := val_div_up (ceiling scale v + 4 * ceiling scale (v + s)) (by decide : 0 < 6)
  rw [val_add, val_mul] at he
  push_cast at he
  unfold coeff
  change _ ≤ val ((ceiling scale v + 4 * ceiling scale (v + s)) / 6 + 1)
  rw [show 4 / (p.t u + run (p.r u)) = 4 * (1 / (p.t u + run (p.r u))) by ring]
  linarith

/-- Only the positive deviation enters the small extra arc. -/
def deviation (oneSided : Bool) (a x e : ℕ) : ℕ :=
  if oneSided then x - chord a else max (x - chord a) (chordHi a + e - x)

def bound (p : Profile) (oneSided : Bool) (a x : ℕ) : ℕ :=
  let d := deviation oneSided a x p.err
  up (up d d) p.factor

theorem sq_bound (oneSided : Bool) (p : Profile) (a x : ℕ) :
    val (deviation oneSided a x p.err) ^ 2 * val p.factor ≤ val (p.bound oneSided a x) := by
  rw [sq]
  exact (mul_le_mul_of_nonneg_right (val_up ..) (val_nonneg _)).trans (val_up ..)

private theorem dev_pos (oneSided : Bool) (a x e : ℕ) :
    val x - val (chord a) ≤ val (deviation oneSided a x e) := by
  cases oneSided
  · exact (val_sub_le ..).trans (val_mono (le_max_left ..))
  · exact val_sub_le ..

private theorem dev_neg (a x e : ℕ) :
    val (chordHi a) + val e - val x ≤ val (deviation false a x e) := by
  rw [← val_add]
  exact (val_sub_le ..).trans (val_mono (le_max_right ..))

theorem dev_mix (hp : p.Valid) (hu : u ∈ Icc (0 : ℝ) 1) (oneSided : Bool) :
    (if oneSided then max (p.r u - run (p.t u)) 0 else |p.r u - run (p.t u)|) ≤
      mix (val (deviation oneSided p.a p.x p.err)) (val (deviation oneSided p.b p.y p.err)) u := by
  have hh : p.r u - run (p.t u) ≤
      mix (val (deviation oneSided p.a p.x p.err)) (val (deviation oneSided p.b p.y p.err)) u := by
    have he := mix_mono hu (dev_pos oneSided p.a p.x p.err) (dev_pos oneSided p.b p.y p.err)
    have hc := chord_below hp hu
    unfold r mix at *
    linarith
  cases oneSided
  · refine abs_le.mpr ⟨?_, hh⟩
    have he := mix_mono hu (dev_neg p.a p.x p.err) (dev_neg p.b p.y p.err)
    have hc := chord_above hp hu
    unfold r mix at *
    linarith
  · exact max_le hh ((mix_self 0 u).symm.trans_le (mix_mono hu (val_nonneg _) (val_nonneg _)))

theorem estimate_mix (hp : p.Valid) (hu : u ∈ Icc (0 : ℝ) 1) (oneSided : Bool) :
    (if oneSided then extra (p.t u) (p.r u) else estimate (p.t u) (p.r u)) ≤
      mix (val (p.bound oneSided p.a p.x)) (val (p.bound oneSided p.b p.y)) u := by
  let d := if oneSided then max (p.r u - run (p.t u)) 0 else |p.r u - run (p.t u)|
  let d₀ := val (deviation oneSided p.a p.x p.err)
  let d₁ := val (deviation oneSided p.b p.y p.err)
  have hd : 0 ≤ d := by unfold d; split; exact le_max_right ..; exact abs_nonneg _
  have he : d ^ 2 ≤ mix (d₀ ^ 2) (d₁ ^ 2) u := by
    have hh := pow_le_pow_left₀ hd (dev_mix hp hu oneSided) 2
    exact hh.trans (sub_nonneg.mp ((mix_sq d₀ d₁ u).symm ▸
      mul_nonneg (mul_nonneg hu.1 (sub_nonneg.mpr hu.2)) (sq_nonneg _)))
  calc
    _ = d ^ 2 * coeff (p.t u) (run (p.r u)) := by
      unfold d estimate extra
      split
      · rw [max_eq_left (t_mem hp hu).1]
      · rw [sq_abs]
    _ ≤ d ^ 2 * val p.factor := mul_le_mul_of_nonneg_left (factor_hi hp hu) (sq_nonneg _)
    _ ≤ mix (d₀ ^ 2) (d₁ ^ 2) u * val p.factor := mul_le_mul_of_nonneg_right he (val_nonneg _)
    _ = mix (d₀ ^ 2 * val p.factor) (d₁ ^ 2 * val p.factor) u := by unfold mix; ring
    _ ≤ _ := mix_mono hu (sq_bound ..) (sq_bound ..)

/-- Lower and upper bounds on distance to the circle on the inward side. -/
def inward (p : Profile) : ℕ := min (chord p.a - p.x) (chord p.b - p.y)

def inwardHi (p : Profile) : ℕ := max (chordHi p.a - p.x) (chordHi p.b - p.y) + p.err

/-- Guaranteed horizontal extent of same-column arcs of length at least `L`. -/
def tail (p : Profile) (L : ℕ) : ℕ :=
  min (p.x - chordHi p.a) (p.y - chordHi p.b) - (p.err + up (max p.a p.b) L)

theorem inward_lo (hp : p.Valid) (hu : u ∈ Icc (0 : ℝ) 1) (hi : 0 < p.inward) :
    val p.inward ≤ run (p.t u) - p.r u := by
  obtain ⟨hl, hr⟩ := lt_min_iff.mp hi
  have he : val p.inward ≤ mix (val (chord p.a) - val p.x) (val (chord p.b) - val p.y) u := by
    rw [inward, val_min, val_sub_of_pos hl, val_sub_of_pos hr]
    exact (mix_between _ _ hu).1
  have hc := chord_below hp hu
  unfold mix at he hc
  unfold r mix
  linarith

theorem inward_hi (hp : p.Valid) (hu : u ∈ Icc (0 : ℝ) 1) :
    run (p.t u) - p.r u ≤ val p.inwardHi := by
  have he := mix_mono hu (val_sub_le (chordHi p.a) p.x) (val_sub_le (chordHi p.b) p.y)
  have he' := he.trans (mix_between _ _ hu).2
  have hc := chord_above hp hu
  rw [inwardHi, val_add, val_max]
  unfold mix at he' hc
  unfold r mix
  linarith

theorem tail_lo (hp : p.Valid) (hu : u ∈ Icc (0 : ℝ) 1) (L : ℕ) :
    val (p.tail L) = 0 ∨ run (p.t u) + p.t u * val L + val (p.tail L) ≤ p.r u := by
  rcases Nat.eq_zero_or_pos (p.tail L) with ht | ht
  · left; rw [ht, val_zero]
  right
  have h₀ : 0 < min (p.x - chordHi p.a) (p.y - chordHi p.b) := by
    unfold tail at ht
    omega
  obtain ⟨hl, hr⟩ := lt_min_iff.mp h₀
  unfold tail at ht ⊢
  rw [val_sub_of_pos ht, val_min, val_sub_of_pos hl, val_sub_of_pos hr, val_add]
  have he := (mix_between (val p.x - val (chordHi p.a)) (val p.y - val (chordHi p.b)) hu).1
  have hc := chord_above hp hu
  have hh := (mul_le_mul_of_nonneg_right (t_ends p hu).2 (val_nonneg L)).trans (val_up ..)
  unfold mix at he hc
  unfold r mix
  linarith

end Profile
end Grid
end TruthMines.Results.HadwigerNelson
