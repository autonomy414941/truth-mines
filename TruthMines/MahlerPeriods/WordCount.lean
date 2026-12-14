module

public import TruthMines.MahlerPeriods.DigitBlocks
public import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Int.Interval

/-!
# Counting branching words

A block with more than one possible successor accounts for an extra
word at the next length. A linear bound at a single length therefore
gives a comparable length with few branching words.
-/

@[expose] public section
noncomputable section

namespace TruthMines.MahlerPeriods.Digits

open Set

variable {b n m : ℕ} {x : ℝ} {d : ℕ → ℤ}

theorem finite_digits (hb : 1 < b) (x : ℝ) : (range (digit b x)).Finite := by
  apply (finite_Ico (0 : ℤ) b).subset
  rintro _ ⟨i, rfl⟩
  simpa only [digit, mem_Ico, pow_one] using code_bounds hb x 1 i

theorem finite_blocks (hd : (range d).Finite) (m : ℕ) :
    (range (block d m)).Finite := by
  apply (Set.Finite.pi' (fun _ : Fin m => hd)).subset
  rintro _ ⟨i, rfl⟩ j
  exact ⟨i + j.val, rfl⟩

def words (d : ℕ → ℤ) (m : ℕ) : ℕ := (range (block d m)).ncard

/-- Number of distinct words of length n occurring in the base b expansion. -/
def complexity (b : ℕ) (x : ℝ) (n : ℕ) : ℕ := words (digit b x) n

theorem block_mono {i j : ℕ} (h : block d n i = block d n j) (hm : m ≤ n) :
    block d m i = block d m j :=
  funext fun r => congrFun h ⟨r.val, r.isLt.trans_le hm⟩

theorem block_succ {i j : ℕ} (h : block d (m + 1) i = block d (m + 1) j) :
    block d m (i + 1) = block d m (j + 1) := by
  funext r
  have hh := congrFun h r.succ
  simpa only [block, Fin.val_succ, Nat.add_assoc, add_comm 1] using hh

theorem append_digit {i j : ℕ} (h : block d m i = block d m j)
    (he : d (i + m) = d (j + m)) : block d (m + 1) i = block d (m + 1) j := by
  funext r
  by_cases hr : r.val = m
  · simpa only [block, hr] using he
  · exact congrFun h ⟨r.val, by omega⟩

/-- The state has at least two successors among occurrences in the word. -/
def branches (d : ℕ → ℤ) (m : ℕ) : Set (Fin m → ℤ) :=
  {u | ∃ i j, block d m i = u ∧ block d m j = u ∧
    block d m (i + 1) ≠ block d m (j + 1)}

theorem branches_subset : branches d m ⊆ range (block d m) := by
  rintro _ ⟨i, j, rfl, _⟩
  exact mem_range_self i

theorem count_branches (hd : (range d).Finite) (m : ℕ) :
    words d m + (branches d m).ncard ≤ words d (m + 1) := by
  classical
  let U := range (block d m)
  let V := branches d m
  let W := range (block d (m + 1))
  have : Finite U := (finite_blocks hd m).to_subtype
  have : Finite V := ((finite_blocks hd m).subset branches_subset).to_subtype
  have : Finite W := (finite_blocks hd (m + 1)).to_subtype
  choose i hi using (fun u : U => u.property)
  let e (v : V) : U := ⟨v.val, branches_subset v.property⟩
  have hh (v : V) : ∃ j, block d m j = v.val ∧
      block d m (j + 1) ≠ block d m (i (e v) + 1) := by
    obtain ⟨a, b, ha, hb, h⟩ := v.property
    by_cases h' : block d m (a + 1) = block d m (i (e v) + 1)
    · exact ⟨b, hb, fun h'' => h (h'.trans h''.symm)⟩
    exact ⟨a, ha, h'⟩
  choose j hj hj' using hh
  let g : U ⊕ V → W := Sum.elim (fun u => ⟨_, mem_range_self (i u)⟩)
    (fun v => ⟨_, mem_range_self (j v)⟩)
  have he (u : U) (v : V) (h : g (.inl u) = g (.inr v)) : False := by
    have h' : block d (m + 1) (i u) = block d (m + 1) (j v) := congrArg Subtype.val h
    have hu : u = e v := Subtype.ext ((hi u).symm.trans
      ((block_mono h' (Nat.le_succ m)).trans (hj v)))
    exact hj' v (by rw [← hu]; exact (block_succ h').symm)
  have hg : Function.Injective g := by
    rintro (u | v) (u' | v') h
    · have h' : block d (m + 1) (i u) = block d (m + 1) (i u') := congrArg Subtype.val h
      exact congrArg Sum.inl (Subtype.ext ((hi u).symm.trans
        ((block_mono h' (Nat.le_succ m)).trans (hi u'))))
    · exact (he u v' h).elim
    · exact (he u' v h.symm).elim
    · have h' : block d (m + 1) (j v) = block d (m + 1) (j v') := congrArg Subtype.val h
      exact congrArg Sum.inr (Subtype.ext ((hj v).symm.trans
        ((block_mono h' (Nat.le_succ m)).trans (hj v'))))
  have h := Nat.card_le_card_of_injective g hg
  rw [Nat.card_sum, Nat.card_coe_set_eq, Nat.card_coe_set_eq, Nat.card_coe_set_eq] at h
  exact h

theorem words_mono (hd : (range d).Finite) : Monotone (words d) :=
  monotone_nat_of_le_succ fun m =>
    (Nat.le_add_right _ _).trans (count_branches hd m)

theorem few_branches (hd : (range d).Finite) {K : ℕ} (hn : 0 < n)
    (h : words d (4 * n) ≤ K * n) :
    ∃ m, 2 * n ≤ m ∧ m ≤ 4 * n ∧ words d m ≤ K * n ∧ (branches d m).ncard ≤ K := by
  by_contra! h'
  have he (k : ℕ) (hk : k ≤ n) : (K + 1) * k ≤ words d (2 * n + k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hm : 2 * n + k ≤ 4 * n := by omega
      have hh := h' _ (Nat.le_add_right (2 * n) k) hm ((words_mono hd hm).trans h)
      rw [Nat.mul_succ, ← Nat.add_assoc]
      exact (Nat.add_le_add (ih (by omega)) hh).trans (count_branches hd _)
  have hk := (he n le_rfl).trans ((words_mono hd (by omega : 2 * n + n ≤ 4 * n)).trans h)
  rw [Nat.succ_mul] at hk
  omega

end TruthMines.MahlerPeriods.Digits
