module

public import TruthMines.Results.MaximumDualVC.Chains
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Option

/-!
# Augmented cubical chains and a contraction on one layer

The cube $(R,D)$ has top vertex $R$ and free directions $D$. We will use
only cubes in which the free directions are selected columns of $R$.
The empty cell is in degree zero and a cube is in degree $|D|+1$.
-/

@[expose] public section

namespace TruthMines.Results.MaximumDualVC.Cubical

open Finset Parity

abbrev Row (n : ℕ) := Finset (Fin n)
abbrev Cell (n : ℕ) := Option (Row n × Row n)
abbrev Cubes (n : ℕ) := Chain (Cell n)

variable {n : ℕ} (R D : Row n)

/-- A single cube as a chain. -/
def cube : Cubes n := unitCell (some (R, D))

/-- The two facets in each free direction, with vertices augmented to
the empty cell. -/
def boundary : Cubes n →ₗ[F] Cubes n :=
  extend fun
    | none => 0
    | some (r, s) =>
        (if s = ∅ then unitCell none else 0) +
          ∑ i ∈ s, (cube r (s.erase i) + cube (r.erase i) (s.erase i))

@[simp] theorem boundary_empty : boundary (unitCell (none : Cell n)) = 0 := by
  simp [boundary]

theorem boundary_cube : boundary (cube R D) =
    (if D = ∅ then unitCell none else 0) +
      ∑ i ∈ D, (cube R (D.erase i) + cube (R.erase i) (D.erase i)) := by
  unfold cube boundary
  rw [extend_cell]
  rfl

@[simp] theorem boundary_vertex : boundary (cube R ∅) = unitCell none := by
  simp [boundary_cube]

private def cornerSum (i j : Fin n) : Cubes n :=
  let E := (D.erase i).erase j
  cube R E + cube (R.erase j) E + (cube (R.erase i) E + cube ((R.erase i).erase j) E)

private theorem boundary_twice_cube : boundary (boundary (cube R D)) = 0 := by
  have step (i : Fin n) :
      boundary (cube R (D.erase i) + cube (R.erase i) (D.erase i)) =
        ∑ j ∈ D.erase i, cornerSum R D i j := by
    rw [map_add, boundary_cube, boundary_cube, add_add_add_comm, twice, zero_add,
      ← sum_add_distrib]
    rfl
  rw [boundary_cube, map_add, map_sum]
  have hz : boundary (if D = ∅ then unitCell none else (0 : Cubes n)) = 0 := by
    split <;> simp
  rw [hz, zero_add]
  simp_rw [step]
  rw [sum_sigma']
  refine sum_involution (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨i, j⟩ _
    dsimp
    have h : cornerSum R D i j = cornerSum R D j i := by
      unfold cornerSum
      rw [erase_right_comm (s := D) (a := i) (b := j),
        erase_right_comm (s := R) (a := i) (b := j)]
      dsimp
      ac_rfl
    rw [h, twice]
  · rintro ⟨i, j⟩ h _ he
    exact (mem_erase.mp (mem_sigma.mp h).2).1 (congrArg Sigma.fst he)
  · rintro ⟨i, j⟩ h
    obtain ⟨hi, hj⟩ := mem_sigma.mp h
    obtain ⟨hne, hj⟩ := mem_erase.mp hj
    exact mem_sigma.mpr ⟨hj, mem_erase.mpr ⟨hne.symm, hi⟩⟩

theorem boundary_twice (c : Cubes n) : boundary (boundary c) = 0 := by
  have hc : On (fun _ => True) c := fun _ _ => trivial
  refine hc.induct (P := fun z => boundary (boundary z) = 0) (by simp) ?_ ?_
  · intro a b ha hb
    simp [ha, hb]
  · rintro (_ | ⟨r, s⟩) _
    · simp
    · exact boundary_twice_cube r s

variable (k : ℕ) (f : Row n → Fin n)

/-- At height $k$, add the direction specified by $f$ if it is not already free. -/
def prism : Cubes n →ₗ[F] Cubes n :=
  extend fun
    | none => 0
    | some (r, s) =>
        if r.card = k ∧ f r ∉ s then cube r (insert (f r) s) else 0

@[simp] theorem prism_empty : prism k f (unitCell none) = 0 := by
  simp [prism]

theorem prism_cube : prism k f (cube R D) =
    if R.card = k ∧ f R ∉ D then cube R (insert (f R) D) else 0 := by
  unfold prism cube
  rw [extend_cell]

private theorem prism_boundary (hd : D ⊆ R) (hr : R.card ≤ k) :
    prism k f (boundary (cube R D)) = ∑ i ∈ D, prism k f (cube R (D.erase i)) := by
  rw [boundary_cube, map_add, map_sum]
  have hz : prism k f (if D = ∅ then unitCell none else 0) = 0 := by split <;> simp
  rw [hz, zero_add]
  apply sum_congr rfl
  intro i hi
  have hlt : (R.erase i).card < k := (card_erase_lt_of_mem (hd hi)).trans_le hr
  rw [map_add, prism_cube (R.erase i)]
  simp [hlt.ne]

/-- Chain homotopy moving the height-$k$ cells to lower vertices. -/
def push (c : Cubes n) : Cubes n :=
  c + boundary (prism k f c) + prism k f (boundary c)

theorem push_below (hd : D ⊆ R) (hr : R.card < k) : push k f (cube R D) = cube R D := by
  rw [push, prism_boundary R D k f hd hr.le]
  simp [prism_cube, hr.ne]

theorem push_free (hd : D ⊆ R) (hr : R.card = k) (hx : f R ∈ D) :
    push k f (cube R D) = 0 := by
  rw [push, prism_boundary R D k f hd hr.le, sum_eq_single_of_mem (f R) hx]
  · simp [prism_cube, hr, hx, insert_erase hx, twice]
  · intro i _ hi
    have h : f R ∈ D.erase i := mem_erase.mpr ⟨hi.symm, hx⟩
    simp [prism_cube, h]

theorem push_fixed (hd : D ⊆ R) (hr : R.card = k) (hx : f R ∉ D) :
    push k f (cube R D) = cube (R.erase (f R)) D +
      ∑ i ∈ D, cube (R.erase i) (insert (f R) (D.erase i)) := by
  have h₁ : prism k f (boundary (cube R D)) =
      ∑ i ∈ D, cube R (insert (f R) (D.erase i)) := by
    rw [prism_boundary R D k f hd hr.le]
    refine sum_congr rfl fun i _ => ?_
    have hn : f R ∉ D.erase i := fun h => hx (mem_of_mem_erase h)
    simp [prism_cube, hr, hn]
  have h₂ : boundary (prism k f (cube R D)) =
      (cube R D + cube (R.erase (f R)) D) +
      ((∑ i ∈ D, cube R (insert (f R) (D.erase i))) +
        ∑ i ∈ D, cube (R.erase i) (insert (f R) (D.erase i))) := by
    rw [prism_cube, ite_eq_left (And.intro hr hx), boundary_cube,
      ite_eq_right (insert_ne_empty _ _), zero_add, sum_insert hx, erase_insert hx,
      ← sum_add_distrib]
    refine congrArg (_ + ·) (sum_congr rfl fun i hi => ?_)
    rw [erase_insert_of_ne (show f R ≠ i by rintro rfl; exact hx hi)]
  rw [push, h₁, h₂]
  let a := ∑ i ∈ D, cube R (insert (f R) (D.erase i))
  refine Eq.trans ?_ (show cube R D + cube R D + (a + a) +
    (cube (R.erase (f R)) D + ∑ i ∈ D, cube (R.erase i) (insert (f R) (D.erase i))) = _
      by rw [twice, twice, add_zero, zero_add])
  unfold a
  ac_rfl

end TruthMines.Results.MaximumDualVC.Cubical
