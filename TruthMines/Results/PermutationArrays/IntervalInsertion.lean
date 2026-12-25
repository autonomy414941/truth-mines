module

public import TruthMines.Results.PermutationArrays.Parallel

/-!
# Single insertion with interval supports

Each block places the new symbol at a position in its own interval and
moves an old symbol from that same interval to the last position. When
the slope separates a k by k grid, all k² choices have distinct intercepts.
-/

@[expose] public section

open Function Sum Fintype

namespace TruthMines.Results.PermutationArrays

variable {p k b : ℕ} [Fact p.Prime]

/-- Every point of the grid lies on a different line with this slope. -/
def Separates (k : ℕ) (a : ZMod p) : Prop :=
  Injective fun z : Fin k × Fin k => (z.2.val : ZMod p) - a * z.1.val

theorem Separates.ne_zero {a : ZMod p} (h : Separates k a) (hk : 2 ≤ k) : a ≠ 0 := by
  rintro rfl
  let i : Fin k := ⟨0, by omega⟩
  let j : Fin k := ⟨1, by omega⟩
  exact Nat.zero_ne_one (congrArg (fun z => z.1.val) (h (a₁ := (i,i)) (a₂ := (j,i)) (by simp)))

theorem Separates.ne_one {a : ZMod p} (h : Separates k a) (hk : 2 ≤ k) : a ≠ 1 := by
  rintro rfl
  let i : Fin k := ⟨0, by omega⟩
  let j : Fin k := ⟨1, by omega⟩
  exact Nat.zero_ne_one (congrArg (fun z => z.1.val) (h (a₁ := (i,i)) (a₂ := (j,j)) (by simp)))

namespace IntervalInsertion

def entry (i : Fin b) (x : Fin k) : ZMod p := ↑(i.val * k + x.val)

theorem entry_inj (fit : b * k ≤ p) {i j : Fin b} {x y : Fin k}
    (eq : entry (p := p) i x = entry j y) : i = j ∧ x = y := by
  have lt (i : Fin b) (x : Fin k) : i.val * k + x.val < p := by
    have := Nat.mul_le_mul_right k i.isLt
    rw [Nat.succ_mul] at this
    omega
  unfold entry at eq
  have h := congrArg ZMod.val eq
  rw [ZMod.val_natCast_of_lt (lt i x), ZMod.val_natCast_of_lt (lt j y)] at h
  have le {i j : Fin b} {x y : Fin k} (h : i.val * k + x.val = j.val * k + y.val) :
      j.val ≤ i.val := by
    by_contra! hlt
    have := Nat.mul_le_mul_right k hlt
    rw [Nat.succ_mul] at this
    omega
  have ij := Fin.ext (le_antisymm (le h.symm) (le h))
  subst j
  exact ⟨rfl, Fin.ext (Nat.add_left_cancel h)⟩

def shift (a : ZMod p) (i : Fin b) (z : Fin k × Fin k) :=
  entry i z.2 - a * entry i z.1

theorem shift_inj {a : ZMod p} (h : Separates k a) (i : Fin b) :
    Injective (shift (k := k) a i) := by
  have split (z : Fin k × Fin k) :
      shift a i z = (↑(i.val * k) - a * ↑(i.val * k)) + ((z.2.val : ZMod p) - a * z.1.val) := by
    simp only [shift, entry, Nat.cast_add]
    ring
  intro z w eq
  rw [split, split] at eq
  exact h (add_left_cancel eq)

def base (a : ZMod p) (i : Fin b) (z : Fin k × Fin k) (x : ZMod p) :=
  a * x + shift a i z

theorem value (a : ZMod p) (i : Fin b) (z : Fin k × Fin k) :
    base a i z (entry i z.1) = entry i z.2 := by
  simp [base, shift]

noncomputable def row (a : ZMod p) (i : Fin b) (z : Fin k × Fin k) :=
  insertAll (base a i z) (fun _ : Fin 1 => entry i z.1)

theorem within {a : ZMod p} (h : Separates k a) (fit : b * k ≤ p)
    (i : Fin b) {z w : Fin k × Fin k} (ne : z ≠ w) : AtMostOne (row a i z) (row a i w) := by
  refine insertAll_within (fun x eq => ne (shift_inj h i (add_left_cancel eq)))
    (fun _ _ _ _ => Subsingleton.elim _ _) (fun _ _ _ _ => Subsingleton.elim _ _) ?_
  intro _ _ hx hy
  rw [value, value] at hy
  exact ne (Prod.ext (entry_inj fit hx).2 (entry_inj fit hy).2)

end IntervalInsertion

open IntervalInsertion in
/-- Use b distinct slopes on disjoint intervals, with all translations of
slope 1 as a final block fixing the extra symbol. -/
theorem interval_array (fit : b * k ≤ p) (hk : 2 ≤ k)
    (a : Fin b ↪ ZMod p) (good : ∀ i, Separates k (a i)) :
    HasParallelInsertion p 1 (b * k ^ 2) ∧ HasArray (p + 1) (b * k ^ 2 + p) := by
  let extra (c : ZMod p) := Sum.map (fun x : ZMod p => 1 * x + c) (id : Fin 1 → Fin 1)
  let R (t : Fin b × Fin k × Fin k) := row (a t.1) t.1 t.2
  have apart : ∀ ⦃t u⦄, t ≠ u → AtMostOne (R t) (R u) := by
    rintro ⟨i,z⟩ ⟨j,w⟩ ne
    by_cases eq : i = j
    · subst j
      exact within (good i) fit i (fun h => ne (Prod.ext rfl h))
    · refine insertAll_between (affine_apart (a.injective.ne eq) _ _) ?_ ?_
      · exact fun _ hx => eq (entry_inj fit hx).1
      · intro _ hy
        rw [value, value] at hy
        exact eq (entry_inj fit hy).1
  constructor
  · refine ⟨ZMod p, Fin b, Fin b × Fin k × Fin k, inferInstance, inferInstance,
      inferInstance, inferInstance, ZMod.card p, by simp [sq], ⟨{
        block := Prod.fst
        base := fun i x => a i * x
        perm := fun i _ _ eq => mul_left_cancel₀ ((good i).ne_zero hk) eq
        shift := fun t => shift (a t.1) t.1 t.2
        unique := ?_
        pos := fun t _ => entry t.1 t.2.1
        distinct := fun _ _ _ _ => Subsingleton.elim _ _
        separate_pos := fun _ _ _ eq => (entry_inj fit eq).1
        separate_val := ?_
        distance := apart
      }⟩⟩
    · rintro ⟨i,z⟩ ⟨j,w⟩ (rfl : i = j) eq
      exact Prod.ext rfl (shift_inj (good i) i eq)
    · intro t u _ h
      change base (a t.1) t.1 t.2 (entry t.1 t.2.1) =
        base (a u.1) u.1 u.2 (entry u.1 u.2.1) at h
      rw [value, value] at h
      exact (entry_inj fit h).1
  have mixed (t) (c) : AtMostOne (R t) (extra c) :=
    insertAll_vs_append (affine_apart ((good t.1).ne_one hk) _ _) _
  have hp := (Fact.out : p.Prime).two_le
  refine hasArray_of_rows (I := (Fin b × Fin k × Fin k) ⊕ ZMod p)
    (X := ZMod p ⊕ Fin 1) (by simp [ZMod.card]) (by simp [ZMod.card, sq]) (by omega)
    (Sum.elim R extra) ?_ ?_
  · rintro (⟨i,z⟩ | c)
    · exact insertAll_injective (affine_injective ((good i).ne_zero hk) _)
        (fun _ _ _ => Subsingleton.elim _ _)
    · exact Sum.map_injective.mpr ⟨affine_injective one_ne_zero _, injective_id⟩
  · rintro (⟨i,z⟩ | c) (⟨j,w⟩ | d) ne
    · exact apart (fun h => ne (congrArg inl h))
    · exact mixed _ _
    · exact (mixed _ _).symm
    · have diff (x : ZMod p) : extra c (inl x) ≠ extra d (inl x) :=
        fun e => ne (congrArg inr (add_left_cancel (inl.inj e)))
      change AtMostOne (extra c) (extra d)
      rintro (x | u) (y | v) hx hy
      · exact (diff x hx).elim
      · exact (diff x hx).elim
      · exact (diff y hy).elim
      · exact congrArg inr (Subsingleton.elim _ _)

end TruthMines.Results.PermutationArrays
