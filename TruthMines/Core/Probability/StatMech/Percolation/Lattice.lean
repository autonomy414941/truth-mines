module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Pi.Interval
public import TruthMines.Core.Probability.StatMech.Percolation.Sharpness

/-!
# Bernoulli bond percolation on `ℤ^d`

The nearest-neighbour graph on `ι → ℤ`, for a finite type `ι`, is connected, locally finite and
vertex-transitive. The file contains its translations and signed permutations of the coordinates,
and the cubes `[-n, n]^d`. The sharpness theorem gives exponential decay of the probability that the
origin is connected to the complement of the box `(-n, n)^d` for `p < p_c`, and the bound
`θ(p) ≥ (p - p_c) / (p (1 - p_c))` for `p > p_c`.

Reference: H. Duminil-Copin and V. Tassion, *Enseign. Math.* 62 (2016) 199–206, Theorem 1.1.
-/

@[expose] public section

namespace TruthMines.Core.Probability.StatMech

open MeasureTheory ProbabilityTheory unitInterval

variable {ι : Type*} [Fintype ι]

variable (ι) in
/-- The nearest-neighbour graph on `ℤ^d`, where `d` is the cardinality of `ι`. -/
def integerLattice : SimpleGraph (ι → ℤ) where
  Adj x y := ∑ i, |x i - y i| = 1
  symm := ⟨fun x y h ↦ by simpa only [abs_sub_comm] using h⟩
  loopless := ⟨fun x h ↦ by simp at h⟩

theorem integerLattice_adj {x y : ι → ℤ} :
    (integerLattice ι).Adj x y ↔ ∑ i, |x i - y i| = 1 := Iff.rfl

/-- Neighbouring points differ by at most `1` in every coordinate. -/
theorem abs_sub_le_one_of_adj {x y : ι → ℤ} (h : (integerLattice ι).Adj x y) (i : ι) :
    |x i - y i| ≤ 1 :=
  (Finset.single_le_sum (f := fun i ↦ |x i - y i|) (fun _ _ ↦ abs_nonneg _)
    (Finset.mem_univ i)).trans_eq h

noncomputable instance : (integerLattice ι).LocallyFinite := fun x ↦ by
  classical
  refine Set.Finite.fintype ((Finset.Icc (x - 1) (x + 1)).finite_toSet.subset fun y hy ↦ ?_)
  have h := abs_sub_le_one_of_adj hy
  rw [Finset.coe_Icc, Set.mem_Icc, Pi.le_def, Pi.le_def]
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;>
  · have := abs_le.1 (h i)
    simp only [Pi.sub_apply, Pi.add_apply, Pi.one_apply]
    omega

/-- The translation of the lattice by `v`. -/
def latticeShift (v : ι → ℤ) : integerLattice ι ≃g integerLattice ι where
  toEquiv := Equiv.addRight v
  map_rel_iff' := by intro a b; simp [integerLattice_adj]

@[simp]
theorem latticeShift_apply (v x : ι → ℤ) : latticeShift v x = x + v := rfl

private theorem abs_unit_mul (s : ℤˣ) (a : ℤ) : |(s : ℤ) * a| = |a| := by
  rcases Int.units_eq_one_or s with rfl | rfl <;> simp

/-- The symmetry of the lattice which permutes the coordinates and multiplies them by signs. -/
def latticeSignedPerm (s : ι → ℤˣ) (e : Equiv.Perm ι) : integerLattice ι ≃g integerLattice ι where
  toFun x i := s i * x (e i)
  invFun x i := s (e.symm i) * x (e.symm i)
  left_inv x := by ext i; simp [← mul_assoc, ← Units.val_mul, Int.units_mul_self]
  right_inv x := by ext i; simp [← mul_assoc, ← Units.val_mul, Int.units_mul_self]
  map_rel_iff' := by
    intro a b
    simp only [Equiv.coe_fn_mk, integerLattice_adj, ← mul_sub, abs_unit_mul]
    rw [Equiv.sum_comp e fun i ↦ |a i - b i|]

@[simp]
theorem latticeSignedPerm_apply (s : ι → ℤˣ) (e : Equiv.Perm ι) (x : ι → ℤ) (i : ι) :
    latticeSignedPerm s e x i = s i * x (e i) := rfl

/-- Translations act transitively on the lattice. -/
theorem integerLattice_transitive (x y : ι → ℤ) :
    ∃ φ : integerLattice ι ≃g integerLattice ι, φ x = y :=
  ⟨latticeShift (y - x), by simp⟩

theorem integerLattice_connected : (integerLattice ι).Connected := by
  classical
  have h (n : ℕ) : ∀ x y : ι → ℤ, ∑ i, (x i - y i).natAbs = n →
      (integerLattice ι).Reachable x y := by
    induction n with
    | zero =>
      intro x y hxy
      have : x = y := funext fun i ↦ by
        have := (Finset.sum_eq_zero_iff.1 hxy) i (Finset.mem_univ i)
        omega
      exact this ▸ .refl _
    | succ n ih =>
      intro x y hxy
      obtain ⟨i, -, hi⟩ : ∃ i ∈ Finset.univ, (x i - y i).natAbs ≠ 0 := by
        by_contra! h0
        rw [Finset.sum_eq_zero h0] at hxy
        omega
      -- Move the coordinate `i` of `x` one step towards `y`.
      let z := Function.update x i (x i + (y i - x i).sign)
      have hsign : (y i - x i).sign.natAbs = 1 := Int.natAbs_sign_of_ne_zero (by omega)
      have hxz : (integerLattice ι).Adj x z := by
        rw [integerLattice_adj, Finset.sum_eq_single i]
        · simp only [z, Function.update_self]
          rw [sub_add_cancel_left, abs_neg, Int.abs_eq_natAbs, hsign, Nat.cast_one]
        · intro j _ hj
          simp [z, hj]
        · simp
      have hzy : ∑ j, (z j - y j).natAbs = n := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hxy ⊢
        have : ∑ j ∈ Finset.univ.erase i, (z j - y j).natAbs =
            ∑ j ∈ Finset.univ.erase i, (x j - y j).natAbs :=
          Finset.sum_congr rfl fun j hj ↦ by simp [z, Finset.ne_of_mem_erase hj]
        rw [this]
        simp only [z, Function.update_self]
        rcases lt_trichotomy (y i - x i) 0 with h | h | h
        · rw [Int.sign_eq_neg_one_of_neg h]; omega
        · omega
        · rw [Int.sign_eq_one_of_pos h]; omega
      exact hxz.reachable.trans (ih z y hzy)
  exact ⟨fun x y ↦ h _ x y rfl⟩

/-- A coordinate changes by at most the graph distance. -/
theorem abs_sub_le_dist (x y : ι → ℤ) (i : ι) : |y i - x i| ≤ (integerLattice ι).dist x y := by
  obtain ⟨w, hw⟩ := (integerLattice_connected x y).exists_walk_length_eq_dist
  rw [← hw]
  clear hw
  induction w with
  | nil => simp
  | @cons a b c h w ih =>
    have h1 := abs_sub_le_one_of_adj h i
    rw [SimpleGraph.Walk.length_cons]
    push_cast
    rw [abs_le] at h1 ih ⊢
    constructor <;> linarith [h1.1, h1.2, ih.1, ih.2]

/-! ## Cubes -/

variable (ι) in
open Classical in
/-- The cube `[-n, n]^d`. -/
noncomputable def cube (n : ℕ) : Finset (ι → ℤ) := Finset.Icc (fun _ ↦ -(n : ℤ)) fun _ ↦ (n : ℤ)

@[simp]
theorem mem_cube {n : ℕ} {x : ι → ℤ} : x ∈ cube ι n ↔ ∀ i, |x i| ≤ n := by
  simp only [cube, Finset.mem_Icc, Pi.le_def, abs_le, forall_and]

theorem cube_mono : Monotone fun n ↦ (cube ι n : Set (ι → ℤ)) := fun m n hmn x hx ↦ by
  have hx : ∀ i, |x i| ≤ m := by simpa using hx
  simpa using fun i ↦ (hx i).trans (by exact_mod_cast hmn)

theorem exists_mem_cube (x : ι → ℤ) : ∃ n, x ∈ cube ι n :=
  ⟨Finset.univ.sup fun i ↦ (x i).natAbs, mem_cube.2 fun i ↦ by
    rw [Int.abs_eq_natAbs]
    exact_mod_cast Finset.le_sup (f := fun i ↦ (x i).natAbs) (Finset.mem_univ i)⟩

theorem mem_cube_succ_of_adj {n : ℕ} {x y : ι → ℤ} (h : (integerLattice ι).Adj x y)
    (hx : x ∈ cube ι n) : y ∈ cube ι (n + 1) := mem_cube.2 fun i ↦ by
  have h₁ := abs_le.1 (abs_sub_le_one_of_adj h i)
  have h₂ := abs_le.1 (mem_cube.1 hx i)
  exact abs_le.2 (by push_cast; omega)

theorem card_cube (n : ℕ) : (cube ι n).card = (2 * n + 1) ^ Fintype.card ι := by
  have : ((n : ℤ) + 1 - -n).toNat = 2 * n + 1 := by omega
  simp only [cube, Pi.card_Icc, Int.card_Icc, this, Finset.prod_const, Finset.card_univ]

/-! ## Sharpness -/

variable (ι) in
/-- The critical probability of Bernoulli bond percolation on `ℤ^d`. -/
noncomputable def latticeCriticalProbability : ℝ := criticalProbability (integerLattice ι) 0

/-- **Sharpness of the phase transition on `ℤ^d`** (Duminil-Copin–Tassion, Theorem 1.1).
For `p < p_c` the probability that the origin is connected to a vertex with some coordinate of
absolute value at least `n` is at most `exp (-c n)`; for `p > p_c` the percolation probability is
at least `(p - p_c) / (p (1 - p_c))`. -/
theorem integerLattice_sharpness :
    (∀ p : I, (p : ℝ) < latticeCriticalProbability ι → ∃ c > 0, ∀ n : ℕ, 1 ≤ n →
      setBer((integerLattice ι).edgeSet, p).real
        {ω | ∃ y ∈ cluster (integerLattice ι) ω 0, ∃ i, (n : ℤ) ≤ |y i|} ≤ Real.exp (-c * n)) ∧
    (∀ p : I, latticeCriticalProbability ι < p →
      (p - latticeCriticalProbability ι) / (p * (1 - latticeCriticalProbability ι)) ≤
        theta (integerLattice ι) 0 p) := by
  refine ⟨fun p hp ↦ ?_, fun p hp ↦ le_theta_of_criticalProbability_lt
    integerLattice_connected integerLattice_transitive 0 hp⟩
  obtain ⟨c, hc, h⟩ := exp_decay_of_lt_criticalProbability
    integerLattice_connected integerLattice_transitive 0 hp
  refine ⟨c, hc, fun n hn ↦ (measureReal_mono ?_).trans (h n hn)⟩
  rintro ω ⟨y, hy, i, hi⟩
  have := abs_sub_le_dist 0 y i
  rw [Pi.zero_apply, sub_zero] at this
  exact ⟨y, hy, by exact_mod_cast hi.trans this⟩

end TruthMines.Core.Probability.StatMech
