module

public import TruthMines.Results.HadwigerNelson.LayerArithmetic

/-!
# Certifying the geometric fit of a sweep layer

The tests use bounds for the two circular boundaries over each full
mesh cell. The upper bound on the alternate arc may vary between
patches, while the two nested ramps remain fixed in each layer.
-/

@[expose] public noncomputable section

open Set Real

namespace TruthMines.Results.HadwigerNelson.Grid

theorem volume_le {a b c d : ℕ} (h : a * b * c ≤ d * scale * scale) :
    val a * val b * val c ≤ val d := by
  unfold val
  have hh : (a : ℝ) * b * c ≤ d * (scale : ℝ) * scale := by exact_mod_cast h
  have h₀ := scale_real_pos
  field_simp
  linarith only [hh]

namespace Profile

def outwardHi (p : Profile) : ℕ := max (p.x - chord p.a) (p.y - chord p.b)

theorem outward_hi {p : Profile} {u : ℝ} (hp : p.Valid) (hu : u ∈ Icc (0:ℝ) 1) :
    p.r u - run (p.t u) ≤ val p.outwardHi := by
  have he := mix_mono hu (val_sub_le p.x (chord p.a)) (val_sub_le p.y (chord p.b))
  have hs := he.trans (mix_between _ _ hu).2
  have hc := chord_below hp hu
  rw [outwardHi, val_max]
  unfold mix at hs hc
  unfold r mix
  linarith

theorem outward_lo {p : Profile} {u : ℝ} (hp : p.Valid) (hu : u ∈ Icc (0:ℝ) 1)
    (ht : 0 < p.tail 0) : run (p.t u) + val (p.tail 0) ≤ p.r u := by
  have hs := (tail_lo hp hu 0).resolve_left (val_pos ht).ne'
  simpa only [val_zero, mul_zero, add_zero] using hs

end Profile

namespace Patch

def checkInside (b : Patch) (q : Level) (p s : Profile) : Bool :=
  decide (0 < p.inward ∧ 0 < s.inward ∧ 5 * q.margin ≤ 3 * s.inward ∧
    q.margin * q.rate * chordHi (min s.x s.y) ≤ s.inward * scale * scale ∧
    p.inwardHi * scale ≤ b.head * min p.a p.b ∧
    scale * scale ≤ b.rise * min p.a p.b)

def checkOutside (b : Patch) (q : Level) (p s : Profile) : Bool :=
  let v := max s.x s.y + q.margin
  decide (max p.a p.b ≤ threeEighths ∧ 0 < s.tail 0 ∧ 0 < p.tail 0 ∧ q.margin ≤ p.tail 0 ∧
    v ≤ chord (max p.a p.b - quarter) ∧ q.margin * q.rate * max p.a p.b ≤ p.tail 0 * scale * scale ∧
    s.outwardHi * scale ≤ b.head * chord v ∧ scale * scale ≤ b.rise * chord v)

def test (b : Patch) (wide : Bool) (q : Level) (p s : Profile) : Bool :=
  decide (minCut + q.margin ≤ min p.x p.y ∧ minCut ≤ min s.x s.y) &&
    if wide then b.checkOutside q p s else b.checkInside q p s

variable {b : Patch} {q : Level} {p s : Profile} {u : ℝ} {w : ℕ} {wide rev : Bool}

theorem inside (h : b.checkInside q p s = true)
    (hp : p.Valid) (hs : s.Valid) (hu : u ∈ Icc (0:ℝ) 1)
    (ht : s.t u = 3/4 - p.t u) (hr : s.r u = val w - p.r u) :
    Inside q.ramp b.forecast (val w) (p.t u) (p.r u) := by
  obtain ⟨hl, hh, hm, hd, he, hj⟩ := of_decide_eq_true h
  have h₁ := (val_pos hl).trans_le (Profile.inward_lo hp hu hl)
  have h₂ := Profile.inward_lo hs hu hh
  rw [ht, hr] at h₂
  have ha := val_mono hm
  have h₃ := volume_le hd
  rw [val_mul, val_mul] at ha
  norm_num at ha
  have h₄ := product_le he
  rw [val_scale, mul_one] at h₄
  have h₅ := product_le hj
  rw [val_scale, one_mul] at h₅
  refine ⟨by linarith, ?_, ?_, ?_, ?_⟩
  · change 5 * val q.margin ≤ _
    linarith
  · refine (mul_le_mul_of_nonneg_left ?_
      (mul_nonneg (val_nonneg q.margin) (val_nonneg q.rate))).trans (h₃.trans h₂)
    rw [← hr]
    exact (run_antitone (val_nonneg _) (s.r_ends hu).1).trans (chord_hi _)
  · exact ((Profile.inward_hi hp hu).trans h₄).trans
      (mul_le_mul_of_nonneg_left (p.t_ends hu).1 (val_nonneg _))
  · exact h₅.trans (mul_le_mul_of_nonneg_left (p.t_ends hu).1 (val_nonneg _))

theorem outside (h : b.checkOutside q p s = true)
    (hp : p.Valid) (hs : s.Valid) (hu : u ∈ Icc (0:ℝ) 1)
    (hl : 1/4 ≤ p.t u) (ht : s.t u = 3/4 - p.t u) (hr : s.r u = val w - p.r u) :
    Outside q.ramp b.forecast (val w) (p.t u) (p.r u) := by
  obtain ⟨htop, ha, hh, hm, hc, hd, he, hj⟩ := of_decide_eq_true h
  have h₁ := Profile.outward_lo hs hu ha
  have h₂ := Profile.outward_lo hp hu hh
  have h₃ := volume_le hd
  have h₄ := product_le he
  rw [val_scale, mul_one] at h₄
  have h₅ := product_le hj
  rw [val_scale, one_mul] at h₅
  have hx : s.r u + val q.margin ≤ val (max s.x s.y + q.margin) := by
    rw [val_add]
    exact add_le_add_left (s.r_ends hu).2 _
  have hv := (chord_lo _).trans (run_antitone
    (add_nonneg (Profile.r_mem hs hu).1 (val_nonneg _)) hx)
  have hm' := (p.t_ends hu).2.trans (val_mono htop)
  rw [val_threeEighths] at hm'
  refine ⟨hm', ?_, ?_, (add_le_add_right (val_mono hm) _).trans h₂, ?_, ?_, ?_⟩
  all_goals try rw [← hr]
  all_goals try rw [← ht]
  · linarith [val_pos ha]
  · refine (hx.trans ((val_mono hc).trans (chord_lo _))).trans ?_
    apply run_antitone (by linarith)
    exact (sub_le_sub (p.t_ends hu).2 (le_of_eq val_quarter)).trans (val_sub_le ..)
  · exact (mul_le_mul_of_nonneg_left (p.t_ends hu).2
      (mul_nonneg (val_nonneg q.margin) (val_nonneg q.rate))).trans (h₃.trans (by linarith))
  · exact ((Profile.outward_hi hs hu).trans h₄).trans (mul_le_mul_of_nonneg_left hv (val_nonneg _))
  · exact h₅.trans (mul_le_mul_of_nonneg_left hv (val_nonneg _))

theorem fits_of_test (h : b.test wide q p s = true)
    (hp : p.Valid) (hs : s.Valid) (hu : u ∈ Icc (0:ℝ) 1)
    (hl : 1/4 ≤ p.t u) (ht : s.t u = 3/4 - p.t u) (hr : s.r u = val w - p.r u) :
    Fits wide q.ramp b.forecast (val w) (p.t u) (p.r u) := by
  rw [test, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨ha, hb⟩, he⟩ := h
  have h₁ := (val_mono ha).trans (p.r_ends hu).1
  rw [val_add, val_minCut] at h₁
  have h₂ := (val_mono hb).trans (s.r_ends hu).1
  rw [val_minCut, hr] at h₂
  refine ⟨hl, (Profile.t_mem hp hu).2, le_sub_iff_add_le.mpr h₁, h₂, (Profile.r_mem hp hu).2, ?_⟩
  split at he
  next hw =>
    rw [ite_eq_left hw]
    exact outside he hp hs hu hl ht hr
  next hw =>
    rw [ite_eq_right hw]
    exact inside he hp hs hu ht hr

def cell (b : Patch) (rev wide : Bool) (q : Level) (z : Mesh) (i : ℕ) : Bool :=
  let p := z.part i
  if rev then b.test wide q (p.flip z.w) p else b.test wide q p (p.flip z.w)

def cells (b : Patch) (rev wide : Bool) (q : Level) (z : Mesh) : ℕ → Bool
  | 0 => true
  | m+1 => b.cells rev wide q z m && b.cell rev wide q z (b.left + m)

variable {z : Mesh} {i : ℕ}

theorem mem_cells {n : ℕ} (h : b.cells rev wide q z n = true) (hi : b.left ≤ i)
    (hi' : i < b.left + n) : b.cell rev wide q z i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [cells, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (show i ≤ b.left + n by omega) with rfl | hl
    · exact h.2
    · exact ih h.1 hl

theorem fits_cell (hz : z.Valid) (hi : i < z.n) (hu : u ∈ Icc (0:ℝ) 1)
    (h : b.cell rev wide q z i = true) :
    Fits wide q.ramp b.forecast (val z.w) (sideCoord rev (3/4) ((z.part i).t u))
      (sideCoord rev (val z.w) (z.interpolant ((z.part i).t u))) := by
  rw [Mesh.interpolant_eq hz.positive i hu]
  have hs := Mesh.slab hz.blocks hi
  cases rev
  · exact fits_of_test h hs.valid hs.flip_valid hu (hs.t_range hu).1 (hs.flip_t u) (hs.flip_r u)
  · simp only [sideCoord, ite_true, ← hs.flip_t, ← hs.flip_r]
    exact fits_of_test h hs.flip_valid hs.valid hu (by rw [hs.flip_t]; linarith [(hs.t_range hu).2])
      (by rw [hs.flip_t, sub_sub_cancel]) (by rw [hs.flip_r, sub_sub_cancel])

end Patch
end TruthMines.Results.HadwigerNelson.Grid
