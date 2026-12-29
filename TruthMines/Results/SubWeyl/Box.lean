module

public import Mathlib.Analysis.Fourier.PoissonSummation
public import Mathlib.NumberTheory.Real.Irrational

/-!
# The two embeddings and the product formula

A frame records the two independent real scales, including their signs.
The counting argument only needs the separation of the unscaled lattice
by the norm form. The constants are independent of the eccentricity.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.SubWeyl

open Filter Topology Finset

abbrev Points := ℤ × ℤ

def line (d : ℝ) : Points →+ ℝ where
  toFun z := (z.1 : ℝ) + d * z.2
  map_zero' := by simp
  map_add' z w := by simp only [Prod.fst_add, Prod.snd_add, Int.cast_add]; ring

theorem line_ne {d : ℝ} (hd : Irrational d) {z : Points} (hz : z ≠ 0) :
    line d z ≠ 0 := by
  change (z.1 : ℝ) + d * z.2 ≠ 0
  intro he
  by_cases h : z.2 = 0
  · simp [h] at he
    exact hz (Prod.ext he h)
  · apply hd.ne_rational (-z.1) z.2
    rw [eq_div_iff (by exact_mod_cast h : (z.2 : ℝ) ≠ 0), Int.cast_neg]
    linarith

structure Angle where
  d : ℝ
  pos : 0 < d
  sep : ∀ z : Points, z ≠ 0 → 1 ≤ |line d z| * |line (-d) z|

def quadratic (D : ℕ) (hD : ¬ IsSquare D) : Angle where
  d := √(D : ℝ)
  pos := lt_of_le_of_ne (Real.sqrt_nonneg _) (irrational_sqrt_natCast_iff.2 hD).ne_zero.symm
  sep z hz := by
    have hd := irrational_sqrt_natCast_iff.2 hD
    let r := z.1 ^ 2 - (D : ℤ) * z.2 ^ 2
    have he : line √(D : ℝ) z * line (-√(D : ℝ)) z = (r : ℝ) := by
      change ((z.1 : ℝ) + _ * (z.2 : ℝ)) * ((z.1 : ℝ) + _ * (z.2 : ℝ)) = _
      unfold r
      push_cast
      linear_combination -(z.2 : ℝ)^2 * Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) D)
    have hn : r ≠ 0 := by
      intro hr
      rw [hr, Int.cast_zero] at he
      exact mul_ne_zero (line_ne hd hz) (line_ne hd.neg hz) he
    rw [← abs_mul, he]
    have hi : 1 ≤ |r| := by have h := abs_pos.mpr hn; omega
    exact_mod_cast hi

structure Frame where
  a : ℝ
  b : ℝ

def coord (d a : ℝ) : Points →+ ℝ where
  toFun z := line d z / a
  map_zero' := by simp
  map_add' z w := by rw [map_add, add_div]

namespace Frame

def x (B : Frame) (A : Angle) := coord A.d B.a
def y (B : Frame) (A : Angle) := coord (-A.d) B.b
def vol (B : Frame) := |B.a| * |B.b|

theorem nonneg (B : Frame) : 0 ≤ B.vol := mul_nonneg (abs_nonneg _) (abs_nonneg _)

variable {B : Frame} {A : Angle}

theorem left_ne (hb : 0 < B.vol) : B.a ≠ 0 := by
  rintro h
  simp [vol,h] at hb

theorem right_ne (hb : 0 < B.vol) : B.b ≠ 0 := by
  rintro h
  simp [vol,h] at hb

theorem sep (A : Angle) (hb : 0 < B.vol) {z : Points} (hz : z ≠ 0) :
    1 ≤ |B.x A z| * |B.y A z| * B.vol := by
  change 1 ≤ |line A.d z / B.a| * |line (-A.d) z / B.b| * (|B.a| * |B.b|)
  unfold vol at hb
  rw [abs_div, abs_div, div_mul_div_comm, div_mul_cancel₀ _ hb.ne']
  exact A.sep _ hz

theorem x_ne (A : Angle) (hb : 0 < B.vol) {z : Points} (hz : z ≠ 0) :
    B.x A z ≠ 0 := by
  intro h
  have := sep A hb hz
  norm_num [h] at this

theorem y_ne (A : Angle) (hb : 0 < B.vol) {z : Points} (hz : z ≠ 0) :
    B.y A z ≠ 0 := by
  intro h
  have := sep A hb hz
  norm_num [h] at this

def box (B : Frame) (A : Angle) (r s : ℝ) : Set Points :=
  {z | |B.x A z| ≤ r ∧ |B.y A z| ≤ s}

end Frame

def bins (r : ℝ) := Icc ⌊-r⌋ ⌊r⌋

theorem bin_mem {x r : ℝ} (h : |x| ≤ r) : ⌊x⌋ ∈ bins r :=
  mem_Icc.mpr ⟨Int.floor_mono (abs_le.mp h).1, Int.floor_mono (abs_le.mp h).2⟩

theorem bin_gap {x y : ℝ} (h : ⌊x⌋ = ⌊y⌋) : |x-y| < 1 := by
  have hx := Int.floor_le x
  have hx' := Int.lt_floor_add_one x
  rw [h] at hx hx'
  rw [abs_lt]
  constructor <;> linarith [Int.floor_le y, Int.lt_floor_add_one y]

theorem bin_count {r : ℝ} (hr : 0 ≤ r) : ((bins r).card : ℝ) ≤ 2*r + 2 := by
  rw [bins,Int.card_Icc]
  have hi := Int.floor_mono (neg_le_self hr)
  have hb : 0 ≤ ⌊r⌋ + 1 - ⌊-r⌋ := by omega
  rw [← Int.cast_natCast, Int.toNat_of_nonneg hb]
  push_cast
  linarith [Int.floor_le r, Int.lt_floor_add_one (-r)]

namespace Frame

variable {B : Frame} {A : Angle} {r s : ℝ}

private def label (B : Frame) (A : Angle) (s : ℝ) (z : Points) :=
  ⌊B.x A z * (2*s*B.vol)⌋

private theorem label_mem (hs : 0 ≤ s) :
    Set.MapsTo (label B A s) (B.box A r s) (bins (r * (2*s*B.vol)) : Set ℤ) := by
  intro z hz
  apply bin_mem
  have h := B.nonneg
  rw [abs_mul, abs_of_nonneg (show 0 ≤ 2*s*B.vol by positivity)]
  exact mul_le_mul_of_nonneg_right hz.1 (by positivity)

private theorem label_inj (hb : 0 < B.vol) :
    Set.InjOn (label B A s) (B.box A r s) := by
  intro z hz w hw he
  by_contra hn
  have h := sep A hb (sub_ne_zero.mpr hn)
  rw [map_sub, map_sub] at h
  have g := bin_gap he
  rw [← sub_mul, abs_mul] at g
  have hy : |B.y A z - B.y A w| ≤ 2*s :=
    (abs_sub _ _).trans (by linarith [hz.2,hw.2])
  apply g.not_ge
  refine h.trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right hy hb.le).trans (le_abs_self _)) (abs_nonneg _)

theorem finite (A : Angle) (hb : 0 < B.vol) (r s : ℝ) : (B.box A r s).Finite := by
  by_cases hs : 0 ≤ s
  · exact Set.Finite.of_injOn (label_mem hs) (label_inj hb) (Finset.finite_toSet _)
  · exact Set.finite_empty.subset fun z hz => (hs ((abs_nonneg _).trans hz.2)).elim

theorem count (hb : 0 < B.vol) (hr : 0 ≤ r) (hs : 0 ≤ s)
    {U : Finset Points} (hu : ∀ z ∈ U, z ∈ B.box A r s) :
    (U.card : ℝ) ≤ 4*r*s*B.vol + 2 := by
  have hi : (U : Set Points) ⊆ B.box A r s := fun z hz => hu z hz
  have h := card_le_card_of_injOn (label B A s) ((label_mem hs).mono_left hi)
    ((label_inj hb).mono hi)
  exact le_trans (Nat.cast_le.mpr h)
    ((bin_count (r := r * (2*s*B.vol)) (by positivity)).trans_eq (by ring))

end Frame

end TruthMines.Results.SubWeyl
