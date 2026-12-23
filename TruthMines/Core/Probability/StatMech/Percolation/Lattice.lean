module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Pi.Interval
public import TruthMines.Core.Probability.StatMech.Percolation.Sharpness

/-!
# Bernoulli bond percolation on `ℤ^d`

The nearest-neighbour graph on `ι → ℤ`, for a finite type `ι`, is connected, locally finite and
vertex-transitive. The sharpness theorem gives exponential decay of the probability that the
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

noncomputable instance : (integerLattice ι).LocallyFinite := fun x ↦ by
  classical
  refine Set.Finite.fintype ((Finset.Icc (x - 1) (x + 1)).finite_toSet.subset fun y hy ↦ ?_)
  have h (i : ι) : |x i - y i| ≤ 1 :=
    (Finset.single_le_sum (f := fun i ↦ |x i - y i|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_univ i)).trans_eq hy
  rw [Finset.coe_Icc, Set.mem_Icc, Pi.le_def, Pi.le_def]
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;>
  · have := abs_le.1 (h i)
    simp only [Pi.sub_apply, Pi.add_apply, Pi.one_apply]
    omega

/-- Translations act transitively on the lattice. -/
theorem integerLattice_transitive (x y : ι → ℤ) :
    ∃ φ : integerLattice ι ≃g integerLattice ι, φ x = y :=
  ⟨{ toEquiv := Equiv.addRight (y - x)
     map_rel_iff' := by intro a b; simp [integerLattice_adj] }, by simp⟩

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
    have h1 : |a i - b i| ≤ 1 :=
      (Finset.single_le_sum (f := fun i ↦ |a i - b i|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_univ i)).trans_eq h
    rw [SimpleGraph.Walk.length_cons]
    push_cast
    rw [abs_le] at h1 ih ⊢
    constructor <;> linarith [h1.1, h1.2, ih.1, ih.2]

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
