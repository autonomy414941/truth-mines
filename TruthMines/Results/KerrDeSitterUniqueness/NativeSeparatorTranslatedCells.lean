module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeSeparatorTrueSeam
import Mathlib.Algebra.Order.Floor.Semiring

/-!
# The literal translated closed cell partition

Keep exactly the translated lines strictly inside the coordinate
side. Add the two actual exterior endpoints. Consecutive cutpoints
give positive-width closed intervals (including the residual cells),
with width at most the mesh size. They cover the side, and distinct
intervals overlap only at an actual internal translated line.
-/

@[expose] public section
set_option autoImplicit false
open MeasureTheory Set Classical
open scoped BigOperators ENNReal
noncomputable section

namespace TruthMines.Results.KerrDeSitterUniqueness.NativeSeparator

/-- The exact number of strictly interior translated cut levels. -/
def translatedInteriorCount (a b h t : ℝ) : ℕ :=
  ⌈(b-a-t)/h⌉₊

theorem translatedInteriorCount_iff (a b h t : ℝ) (hh : 0 < h) (i : ℕ) :
    i < translatedInteriorCount a b h t ↔ t+(a+(i:ℝ)*h) < b := by
  change i+1 ≤ ⌈(b-a-t)/h⌉₊ ↔ _
  rw [Nat.add_one_le_ceil_iff,lt_div_iff₀ hh]
  constructor <;> intro hi <;> linarith

/-- Cutpoint zero is the actual lower side; the positive indices
through the number of internal lines are the actual shifted levels;
the final cutpoint is the actual upper side. -/
def translatedCutpoint (a b h t : ℝ) (i : ℕ) : ℝ :=
  if i = 0 then a else if i ≤ translatedInteriorCount a b h t then
    t+(a+((i-1:ℕ):ℝ)*h) else b

theorem translatedCutpoint_zero (a b h t : ℝ) :
    translatedCutpoint a b h t 0 = a := by simp [translatedCutpoint]

theorem translatedCutpoint_internal (a b h t : ℝ) {i : ℕ}
    (hi : i < translatedInteriorCount a b h t) :
    translatedCutpoint a b h t (i+1) = t+(a+(i:ℝ)*h) := by
  simp [translatedCutpoint,show i+1 ≤ translatedInteriorCount a b h t by omega]

theorem translatedCutpoint_last (a b h t : ℝ) :
    translatedCutpoint a b h t (translatedInteriorCount a b h t+1) = b := by
  simp [translatedCutpoint]

/-- Every consecutive cell has strictly positive side length at most
h, with the two possible residual cells treated literally. -/
theorem translatedCutpoint_width (a b h t : ℝ) (hab : a < b) (hh : 0 < h) (ht : t ∈ Ioo (0:ℝ) h)
    {i : ℕ} (hi : i ≤ translatedInteriorCount a b h t) :
    0 < translatedCutpoint a b h t (i+1)-translatedCutpoint a b h t i ∧
      translatedCutpoint a b h t (i+1)-translatedCutpoint a b h t i ≤ h := by
  let n := translatedInteriorCount a b h t
  change i ≤ n at hi
  by_cases hz : i = 0
  · subst i
    rw [translatedCutpoint_zero]
    by_cases hn : n = 0
    · have hn' : translatedInteriorCount a b h t = 0 := hn
      rw [show translatedCutpoint a b h t (0+1) = b by
        simpa only [hn'] using translatedCutpoint_last a b h t]
      have hb : b ≤ t+(a+((0:ℕ):ℝ)*h) := le_of_not_gt
        (fun hlt ↦ by have h' := (translatedInteriorCount_iff a b h t hh 0).mpr hlt; omega)
      simp only [Nat.cast_zero,zero_mul,add_zero] at hb
      exact ⟨by linarith,by linarith [ht.2]⟩
    · have hlt : 0 < translatedInteriorCount a b h t := Nat.pos_of_ne_zero hn
      rw [translatedCutpoint_internal a b h t hlt]
      simp only [Nat.cast_zero,zero_mul,add_zero]
      exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
  · have hprev : i-1 < translatedInteriorCount a b h t := by omega
    have hcp : translatedCutpoint a b h t i = t+(a+((i-1:ℕ):ℝ)*h) := by
      simpa only [show i-1+1 = i by omega] using translatedCutpoint_internal a b h t hprev
    rw [hcp]
    have hcast : (i:ℝ) = ((i-1:ℕ):ℝ)+1 := by exact_mod_cast (show i = i-1+1 by omega)
    by_cases hlast : i = n
    · have hlast' : i = translatedInteriorCount a b h t := hlast
      rw [hlast',translatedCutpoint_last]
      have hb : t+(a+((translatedInteriorCount a b h t-1:ℕ):ℝ)*h) < b :=
        (translatedInteriorCount_iff a b h t hh _).mp (by omega)
      have hb' : b ≤ t+(a+(translatedInteriorCount a b h t:ℝ)*h) :=
        le_of_not_gt (fun hlt ↦ (lt_irrefl _ ((translatedInteriorCount_iff a b h t hh _).mpr hlt)))
      rw [hlast'] at hcast
      exact ⟨by linarith,by nlinarith [hcast]⟩
    · rw [translatedCutpoint_internal a b h t (by omega : i < translatedInteriorCount a b h t)]
      exact ⟨by nlinarith [hcast],by nlinarith [hcast]⟩

theorem translatedCutpoint_le (a b h t : ℝ) (hab : a < b) (hh : 0 < h) (ht : t ∈ Ioo (0:ℝ) h)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ translatedInteriorCount a b h t+1) :
    translatedCutpoint a b h t i ≤ translatedCutpoint a b h t j := by
  induction j generalizing i with
  | zero =>
    have he : i = 0 := by omega
    simp [he]
  | succ j ih =>
    by_cases he : i = j+1
    · simp [he]
    · have h1 := ih (i := i) (by omega) (by omega)
      have h2 := (translatedCutpoint_width a b h t hab hh ht (by omega :
        j ≤ translatedInteriorCount a b h t)).1
      exact h1.trans (by linarith)

theorem translatedCutpoint_lt (a b h t : ℝ) (hab : a < b) (hh : 0 < h) (ht : t ∈ Ioo (0:ℝ) h)
    {i j : ℕ} (hij : i < j) (hj : j ≤ translatedInteriorCount a b h t+1) :
    translatedCutpoint a b h t i < translatedCutpoint a b h t j := by
  have h1 := (translatedCutpoint_width a b h t hab hh ht (by omega :
    i ≤ translatedInteriorCount a b h t)).1
  exact lt_of_lt_of_le (by linarith)
    (translatedCutpoint_le a b h t hab hh ht hij hj)

/-- Each true translated side interval includes both endpoints. -/
def translatedClosedInterval (a b h t : ℝ) (i : ℕ) : Set ℝ :=
  Icc (translatedCutpoint a b h t i) (translatedCutpoint a b h t (i+1))

theorem translatedClosedInterval_subset (a b h t : ℝ) (hab : a < b) (hh : 0 < h) (ht : t ∈ Ioo (0:ℝ) h)
    {i : ℕ} (hi : i ∈ Finset.range (translatedInteriorCount a b h t+1)) :
    translatedClosedInterval a b h t i ⊆ Icc a b := by
  intro x hx
  have hi' := Finset.mem_range.mp hi
  have h1 := translatedCutpoint_le a b h t hab hh ht (Nat.zero_le i) (by omega)
  have h2 := translatedCutpoint_le a b h t hab hh ht
    (show i+1 ≤ translatedInteriorCount a b h t+1 by omega) le_rfl
  rw [translatedCutpoint_zero] at h1
  rw [translatedCutpoint_last] at h2
  exact ⟨h1.trans hx.1,hx.2.trans h2⟩

private theorem union_consecutive_Icc (f : ℕ → ℝ) (n : ℕ) (hn : 0 < n)
    (hmono : ∀ i j, i ≤ j → j ≤ n → f i ≤ f j) :
    (⋃ i ∈ Finset.range n, Icc (f i) (f (i+1))) = Icc (f 0) (f n) := by
  ext x
  constructor
  · intro hx
    obtain ⟨i,hi,hxi⟩ := Set.mem_iUnion₂.mp hx
    have hi' := Finset.mem_range.mp hi
    exact ⟨(hmono 0 i (Nat.zero_le i) (by omega)).trans hxi.1,
      hxi.2.trans (hmono (i+1) n (by omega) le_rfl)⟩
  · induction n with
    | zero => omega
    | succ n ih =>
      intro hx
      by_cases hn0 : n = 0
      · subst n
        exact Set.mem_iUnion₂.mpr ⟨0,by simp,hx⟩
      · by_cases hcut : x ≤ f n
        · obtain ⟨i,hi,hxi⟩ := Set.mem_iUnion₂.mp
            (ih (Nat.pos_of_ne_zero hn0) (fun i j hij hj ↦ hmono i j hij (by omega)) ⟨hx.1,hcut⟩)
          exact Set.mem_iUnion₂.mpr ⟨i,Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hi)),hxi⟩
        · exact Set.mem_iUnion₂.mpr ⟨n,Finset.mem_range.mpr (by omega),⟨le_of_lt (lt_of_not_ge hcut),hx.2⟩⟩

/-- The true consecutive cells cover the whole side, not just its
complete interior intervals. -/
theorem translatedClosedInterval_union (a b h t : ℝ) (hab : a < b) (hh : 0 < h)
    (ht : t ∈ Ioo (0:ℝ) h) :
    (⋃ i ∈ Finset.range (translatedInteriorCount a b h t+1), translatedClosedInterval a b h t i) =
      Icc a b := by
  unfold translatedClosedInterval
  rw [union_consecutive_Icc _ _ (Nat.succ_pos _) (fun _ _ hij hj ↦ translatedCutpoint_le a b h t hab hh ht hij hj),
    translatedCutpoint_zero,translatedCutpoint_last]

/-- Distinct cells can overlap only at a genuine internal translated
level, never on a duplicated residual exterior interval. -/
theorem translatedClosedInterval_overlap (a b h t : ℝ) (hab : a < b) (hh : 0 < h)
    (ht : t ∈ Ioo (0:ℝ) h) {i j : ℕ}
    (hi : i ∈ Finset.range (translatedInteriorCount a b h t+1))
    (hj : j ∈ Finset.range (translatedInteriorCount a b h t+1)) (hne : i ≠ j)
    {x : ℝ} (hxi : x ∈ translatedClosedInterval a b h t i)
    (hxj : x ∈ translatedClosedInterval a b h t j) :
    ∃ k < translatedInteriorCount a b h t, x = t+(a+(k:ℝ)*h) := by
  wlog hij : i < j generalizing i j
  · exact this hj hi hne.symm hxj hxi (by omega)
  have hj' := Finset.mem_range.mp hj
  have hi' : i < translatedInteriorCount a b h t := by omega
  have hle := translatedCutpoint_le a b h t hab hh ht hij (by omega :
    j ≤ translatedInteriorCount a b h t+1)
  have he : x = translatedCutpoint a b h t (i+1) := le_antisymm hxi.2 (hle.trans hxj.1)
  exact ⟨i,hi',he.trans (translatedCutpoint_internal a b h t hi')⟩

/-- All true internal translated levels occur among the earlier
finite line list, including when the last residual cell is short. -/
theorem translatedInteriorCount_le_gridCount (a b h t : ℝ) (hh : 0 < h) (ht : 0 ≤ t)
    {i : ℕ} (hi : i < translatedInteriorCount a b h t) :
    i < meshCount (b-a) h+1 :=
  translated_grid_index_lt_count a (b-a) h t hh ht i
    (by linarith [(translatedInteriorCount_iff a b h t hh i).mp hi])

/-- Actual index pairs for the full translated rectangle partition. -/
def translatedCellIndices (L h tx ty : ℝ) : Finset (ℕ × ℕ) :=
  (Finset.range (translatedInteriorCount (-L) L h tx+1)).product
    (Finset.range (translatedInteriorCount 0 Real.pi h ty+1))

/-- The actual rectangular cells, including all four residual sides. -/
def translatedCell (L h tx ty : ℝ) (i : ℕ × ℕ) : Set (ℝ × ℝ) :=
  translatedClosedInterval (-L) L h tx i.1 ×ˢ translatedClosedInterval 0 Real.pi h ty i.2

theorem translatedCell_closed (L h tx ty : ℝ) (i : ℕ × ℕ) :
    IsClosed (translatedCell L h tx ty i) := isClosed_Icc.prod isClosed_Icc

theorem translatedCell_cover (L h tx ty : ℝ) (hL : 0 < L) (hh : 0 < h)
    (hX : tx ∈ Ioo (0:ℝ) h) (hY : ty ∈ Ioo (0:ℝ) h) :
    gridUnion (translatedCellIndices L h tx ty) (translatedCell L h tx ty) =
      Icc (-L) L ×ˢ Icc (0:ℝ) Real.pi := by
  ext z
  constructor
  · intro hz
    obtain ⟨i,hi,hzi⟩ := Set.mem_iUnion₂.mp hz
    have hi' := Finset.mem_product.mp hi
    exact ⟨translatedClosedInterval_subset (-L) L h tx (by linarith) hh hX hi'.1 hzi.1,
      translatedClosedInterval_subset 0 Real.pi h ty Real.pi_pos hh hY hi'.2 hzi.2⟩
  · intro hz
    have hx : z.1 ∈ ⋃ i ∈ Finset.range (translatedInteriorCount (-L) L h tx+1),
      translatedClosedInterval (-L) L h tx i := by
        rw [translatedClosedInterval_union (-L) L h tx (by linarith) hh hX]
        exact hz.1
    have hy : z.2 ∈ ⋃ i ∈ Finset.range (translatedInteriorCount 0 Real.pi h ty+1),
      translatedClosedInterval 0 Real.pi h ty i := by
        rw [translatedClosedInterval_union 0 Real.pi h ty Real.pi_pos hh hY]
        exact hz.2
    obtain ⟨i,hi,hxi⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨j,hj,hyj⟩ := Set.mem_iUnion₂.mp hy
    exact Set.mem_iUnion₂.mpr ⟨(i,j),Finset.mem_product.mpr ⟨hi,hj⟩,⟨hxi,hyj⟩⟩

/-- An overlap of distinct actual cells is on one of the actual
internal grid lines; in particular exterior-side arcs are not
automatically counted twice. -/
theorem translatedCell_overlap (L h tx ty : ℝ) (hL : 0 < L) (hh : 0 < h)
    (hX : tx ∈ Ioo (0:ℝ) h) (hY : ty ∈ Ioo (0:ℝ) h)
    {i j : ℕ × ℕ} (hi : i ∈ translatedCellIndices L h tx ty)
    (hj : j ∈ translatedCellIndices L h tx ty) (hne : i ≠ j) {z : ℝ × ℝ}
    (hzi : z ∈ translatedCell L h tx ty i) (hzj : z ∈ translatedCell L h tx ty j) :
    (∃ k < translatedInteriorCount (-L) L h tx, z.1 = tx+(-L+(k:ℝ)*h)) ∨
      (∃ k < translatedInteriorCount 0 Real.pi h ty, z.2 = ty+(0+(k:ℝ)*h)) := by
  have hi' := Finset.mem_product.mp hi
  have hj' := Finset.mem_product.mp hj
  by_cases hneX : i.1 = j.1
  · have hneY : i.2 ≠ j.2 := fun h ↦ hne (Prod.ext hneX h)
    exact Or.inr (translatedClosedInterval_overlap 0 Real.pi h ty Real.pi_pos hh hY hi'.2 hj'.2 hneY hzi.2 hzj.2)
  · exact Or.inl (translatedClosedInterval_overlap (-L) L h tx (by linarith) hh hX hi'.1 hj'.1 hneX hzi.1 hzj.1)

end TruthMines.Results.KerrDeSitterUniqueness.NativeSeparator
