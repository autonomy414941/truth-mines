module

public import TruthMines.Core.NumberTheory.PowerFree.BinaryFormResidues
public import TruthMines.Core.NumberTheory.PowerFree.FiniteCounting
public import Mathlib.Data.Int.Interval
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Tactic.FieldSimp

/-!
# Arithmetic progression intervals and binary residue bands

Finite half-open real intervals restricted to an integral residue class,
with cardinality error at most one and the primitive-coordinate box/band
counting estimates used by the existing rational and power-twist proofs.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Core.NumberTheory.PowerFree.BinaryForms

open Filter Polynomial Real Finset TruthMines.Core.NumberTheory.PowerFree.FiniteCounting
open scoped Classical Topology

def segment (m : ℕ) (r : ℤ) (l u : ℝ) :=
  (Ico ⌈(l-r)/m⌉ ⌈(u-r)/m⌉).image (fun i => r + m*i)

variable {m : ℕ} {l u W : ℝ} {a r : ℤ}

lemma mem_segment (hm : 0 < m) :
    a ∈ segment m r l u ↔ a ≡ r [ZMOD (m : ℤ)] ∧ l ≤ (a : ℝ) ∧ (a : ℝ) < u := by
  have hp : (0 : ℝ) < m := by positivity
  have he (i : ℤ) : i ∈ Ico ⌈(l-r)/m⌉ ⌈(u-r)/m⌉ ↔
      l ≤ ((r + m*i : ℤ) : ℝ) ∧ ((r + m*i : ℤ) : ℝ) < u := by
    rw [mem_Ico,Int.ceil_le,Int.lt_ceil,div_le_iff₀' hp,lt_div_iff₀' hp,Int.cast_add,Int.cast_mul,
      Int.cast_natCast,sub_le_iff_le_add',lt_sub_iff_add_lt']
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    refine ⟨Int.ModEq.symm (Int.modEq_iff_dvd.mpr ?_), (he i).mp hi⟩
    rw [add_sub_cancel_left]
    exact dvd_mul_right ..
  rintro ⟨h,hh⟩
  obtain ⟨i,hi⟩ := Int.modEq_iff_dvd.mp h.symm
  have ha := (sub_eq_iff_eq_add'.mp hi)
  rw [ha] at hh ⊢
  exact mem_image.mpr ⟨i,(he i).mpr hh,rfl⟩

lemma card_segment (hm : 0 < m) (r : ℤ) (hl : l ≤ u) :
    |(#(segment m r l u) : ℝ) - (u-l)/m| ≤ 1 := by
  have hp : (0 : ℝ) < m := by positivity
  have hi : Function.Injective (fun i : ℤ => r + m*i) := by
    intro i j h
    exact mul_left_cancel₀ (by positivity : (m : ℤ) ≠ 0) (add_left_cancel h)
  let a := (l-r)/m
  let b := (u-r)/m
  have h : ⌈a⌉ ≤ ⌈b⌉ := Int.ceil_mono (div_le_div_of_nonneg_right (by linarith) hp.le)
  rw [segment,card_image_of_injective _ hi,Int.card_Ico]
  change |((⌈b⌉-⌈a⌉).toNat : ℝ) - _| ≤ _
  rw [← Int.cast_natCast,Int.toNat_of_nonneg (sub_nonneg.mpr h),Int.cast_sub,
    show (u-l)/m = b-a by unfold a b; ring,abs_le]
  constructor <;> linarith [Int.le_ceil a,Int.le_ceil b,Int.ceil_lt_add_one a,Int.ceil_lt_add_one b]

lemma band (hm : 0 < m) (r : ℤ) (c : ℝ) (hw : (m : ℝ) ≤ W) :
    Bound (fun a : ℤ => a ≡ r [ZMOD (m : ℤ)] ∧ |(a : ℝ)-c| ≤ W) (4*W/m) := by
  have hp : (0 : ℝ) < m := by positivity
  refine Bound.of_subset (s := segment m r (c-W) (c+W+m)) ?_ ?_
  · rintro a ⟨ha,h⟩
    rw [abs_le] at h
    exact (mem_segment hm).mpr ⟨ha,by linarith,by linarith⟩
  have h := (abs_le.mp (card_segment hm r (show c-W ≤ c+W+m by linarith))).2
  field_simp at h ⊢
  linarith

lemma central (hm : 0 < m) (r : ℤ) (hw : (m : ℝ) ≤ W) :
    Bound (fun a : ℤ => a ≡ r [ZMOD (m : ℤ)] ∧ |(a : ℝ)| ≤ W) (4*W/m) := by
  simpa only [sub_zero] using band hm r 0 hw

lemma square_residue (hm : 0 < m) (r : Point) (hw : (m : ℝ) ≤ W) :
    Bound (fun p => congr m p r ∧ ht p ≤ W) (16*W^2/(m : ℝ)^2) := by
  refine ((central hm r.1 hw).product (central hm r.2 hw)).weaken
    (le_of_eq (by ring)) |>.mono ?_
  rintro p ⟨⟨h₁,h₂⟩,hp⟩
  exact ⟨⟨h₁,(max_le_iff.mp hp).1⟩,h₂,(max_le_iff.mp hp).2⟩

end TruthMines.Core.NumberTheory.PowerFree.BinaryForms
