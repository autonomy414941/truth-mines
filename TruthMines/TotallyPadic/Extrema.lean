module

public import TruthMines.Core.NumberTheory.TotallyPadic.Local
public import TruthMines.TotallyPadic.Upper

/-!
# The two height extrema in Dimitrov's question

The infimum omits zero and roots of unity. For the limit inferior,
discard arbitrary finite sets of algebraic numbers of the given relative
degree, with no restriction on the remaining points.
-/

@[expose] public noncomputable section

namespace TruthMines.TotallyPadic

open Core.NumberTheory.Arith Core.NumberTheory.TotallyPadic Polynomial Real
open scoped Classical

/-- Infimum of the positive heights at exact relative degree n. -/
def infimum (p : Nat.Primes) (n : ℕ) : ℝ :=
  sInf (height '' {x : A | Nontorsion x ∧ relativeDegree p x = n})

def exceptFinite (p : Nat.Primes) (n : ℕ) (s : Finset A) : ℝ :=
  sInf (height '' {x : A | x ∉ s ∧ relativeDegree p x = n})

/-- The liminf at exact relative degree n, taken over the cofinite filter. -/
def essentialMinimum (p : Nat.Primes) (n : ℕ) : ℝ :=
  sSup (Set.range (exceptFinite p n))

variable {n : ℕ} {p : Nat.Primes}

private lemma lower_at {x : A} (hd : relativeDegree p x = n)
    (h : x^p.val ∉ conjugates p x) :
    (log p.val - n*log 2) / (n * (p.val + 1 : ℝ)) ≤ height x := by
  have hn : 0 < n := hd ▸ relativeDegree_pos p x
  have H := relative_lower p h
  rw [hd] at H
  rw [div_le_iff₀ (by positivity)]
  linarith

private lemma heights_below (s : Set A) : BddBelow (height '' s) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨x,_,rfl⟩
  exact height_nonneg x

private lemma upper_except (p : Nat.Primes) (hn : 0 < n) (s : Finset A) :
    exceptFinite p n s ≤ cap p / n := by
  obtain ⟨x,⟨_,hd,hx⟩,hs⟩ := (relative_upper p hn).exists_notMem_finset s
  refine le_trans (b := height x) (csInf_le (heights_below _) ?_) ?_
  · exact ⟨x,⟨hs,hd⟩,rfl⟩
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact hx

private theorem finite_collisions (p : Nat.Primes) (n : ℕ) :
    {x : A | relativeDegree p x = n ∧ x ^ p.val ∈ conjugates p x}.Finite := by
  let S := fun i j : Fin (n + 1) ↦
    {x : A | i ≠ j ∧ x ^ (p.val ^ i.val) = x ^ (p.val ^ j.val)}
  have hs (i j : Fin (n + 1)) : (S i j).Finite := by
    by_cases hij : i = j
    · simp [S, hij]
    have hn : (X ^ (p.val ^ i.val) - X ^ (p.val ^ j.val) : A[X]) ≠ 0 := by
      intro h
      have hh := congrArg natDegree (sub_eq_zero.mp h)
      rw [natDegree_X_pow, natDegree_X_pow] at hh
      exact hij (Fin.ext ((pow_right_strictMono₀ p.property.one_lt).injective hh))
    apply (finite_setOfPred_isRoot hn).subset
    rintro z ⟨_, hz⟩
    simp [IsRoot, hz]
  refine (Set.finite_iUnion fun i ↦ Set.finite_iUnion (hs i)).subset ?_
  rintro z ⟨hd, h⟩
  obtain ⟨i, j, hij, he⟩ := orbit_collision (totallyPadic p) p.val hd h
  exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨j, hij, he⟩⟩

/-- The same explicit interval contains both quantities. -/
theorem extrema_bounds (p : Nat.Primes) (hn : 0 < n) :
    let I := Set.Icc ((log p.val - n * log 2) / (n * (p.val + 1 : ℝ))) (cap p / n)
    infimum p n ∈ I ∧ essentialMinimum p n ∈ I := by
  obtain ⟨x,hx,hd,hc⟩ := (relative_upper p hn).nonempty
  have hb : BddAbove (Set.range (exceptFinite p n)) := by
    refine ⟨cap p / n, ?_⟩
    rintro _ ⟨s,rfl⟩
    exact upper_except p hn s
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · refine le_csInf ?_ ?_
    · exact ⟨_,x,⟨hx,hd⟩,rfl⟩
    rintro _ ⟨z,⟨hz,he⟩,rfl⟩
    exact lower_at he (power_notMem p hz)
  · refine le_trans (b := height x) (csInf_le (heights_below _) ?_) ?_
    · exact ⟨x,⟨hx,hd⟩,rfl⟩
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact hc
  · let T := (finite_collisions p n).toFinset
    obtain ⟨z,⟨_,he,_⟩,hz⟩ := (relative_upper p hn).exists_notMem_finset T
    refine le_trans ?_ (le_csSup hb (Set.mem_range_self T))
    refine le_csInf ?_ ?_
    · exact ⟨_,z,⟨hz,he⟩,rfl⟩
    rintro _ ⟨w,⟨hw,hd'⟩,rfl⟩
    exact lower_at hd' (fun h ↦ hw (by simpa [T] using And.intro hd' h))
  · apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨s,rfl⟩
    exact upper_except p hn s

end TruthMines.TotallyPadic
