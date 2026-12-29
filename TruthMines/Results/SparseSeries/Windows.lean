module

public import TruthMines.Results.SparseSeries.Density
public import TruthMines.Core.Combinatorics.Words.SubwordComplexity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Common sampling scales

A list of positions up to a horizon of length 2^t costs O(t) in
total over all dyadic scales. For a finite family take the sum of
these costs, and retain scales whose square still fits in the horizon.
-/

@[expose] public section
noncomputable section

namespace TruthMines.SparseSeries

open TruthMines.Core.Combinatorics.Words Filter Real Finset
open scoped Classical Topology

def total (P : ℕ → Finset ℕ) (d : ℕ → ℕ) (t n : ℕ) :=
  ∑ k ∈ P t, density (d k) n

theorem total_nonneg (P : ℕ → Finset ℕ) (d : ℕ → ℕ) (t n : ℕ) : 0 ≤ total P d t n :=
  sum_nonneg fun _ _ => density_nonneg _ _

private theorem total_bound (P : ℕ → Finset ℕ) (d : ℕ → ℕ) (t : ℕ) :
    ∑ r ∈ range t, total P d t (2^r) ≤ 4 * #(P t) := by
  unfold total
  rw [sum_comm]
  exact (sum_le_sum (fun k _ => density_sum (d k) t)).trans_eq (by
    rw [sum_const, nsmul_eq_mul, mul_comm])

private theorem select_scale (C : ℕ → ℕ → ℝ) (hc : ∀ t n, 0 ≤ C t n)
    (R : ℝ) (h : ∀ᶠ t : ℕ in atTop, ∑ r ∈ range t, C t (2^r) ≤ R * t) :
    ∃ᶠ n : ℕ in atTop, ∃ t : ℕ, n^2 ≤ 2^t ∧ C t n ≤ 4*R := by
  refine frequently_atTop.mpr fun M => ?_
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  let A := M + N + 1
  have hA : 0 < A := by dsimp [A]; omega
  have hs : Ico A (2*A) ⊆ range (4*A) := fun r hr => by
    obtain ⟨_,hr⟩ := mem_Ico.mp hr
    exact mem_range.mpr (by omega)
  have he : ∑ r ∈ Ico A (2*A), C (4*A) (2^r) ≤ ∑ _r ∈ Ico A (2*A), 4*R := by
    refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => hc ..)).trans
      ((hN _ (by dsimp [A]; omega)).trans_eq ?_)
    rw [sum_const, Nat.card_Ico, show 2*A-A = A by omega, nsmul_eq_mul]
    push_cast
    ring
  obtain ⟨r,hr,hc⟩ := exists_le_of_sum_le (s := Ico A (2*A))
    ⟨A, mem_Ico.mpr ⟨le_rfl,by omega⟩⟩ he
  obtain ⟨h₁,h₂⟩ := mem_Ico.mp hr
  refine ⟨2^r, le_trans (show M ≤ r by dsimp [A] at h₁; omega) Nat.lt_two_pow_self.le,
    4*A, ?_, hc⟩
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

structure Window [Sampling] (P : ℕ → Finset ℕ) (d T : ℕ → ℕ) (M : ℝ) : Prop where
  nonneg : 0 ≤ M
  large : ∀ᶠ n : ℕ in along, n^2 ≤ 2^(T n)
  bound : ∀ᶠ n in along, total P d (T n) n ≤ M

theorem common_windows {J : Type} [Fintype J] (P : J → ℕ → Finset ℕ) (d : J → ℕ → ℕ)
    (R : J → ℝ) (hR : ∀ j, 0 ≤ R j) (hP : ∀ j, ∀ᶠ t : ℕ in atTop, (#(P j t) : ℝ) ≤ R j * t) :
    ∃ (_ : Sampling) (T : ℕ → ℕ) (M : ℝ), ∀ j, Window (P j) (d j) T M := by
  let C t n := ∑ j, total (P j) (d j) t n
  let A := 4 * ∑ j, R j
  have hb : ∀ᶠ t : ℕ in atTop, ∑ r ∈ range t, C t (2^r) ≤ A * t := by
    filter_upwards [eventually_all.mpr hP] with t ht
    unfold C A
    rw [sum_comm, mul_assoc, sum_mul, Finset.mul_sum]
    exact sum_le_sum fun j _ => (total_bound ..).trans
      (mul_le_mul_of_nonneg_left (ht j) (by norm_num))
  obtain ⟨s,hs⟩ := sampling_of_frequently
    (select_scale C (fun _ _ => sum_nonneg fun _ _ => total_nonneg ..) A hb)
  obtain ⟨E,hE,he⟩ := eventually_iff_exists_mem.mp hs
  choose! T hT hC using he
  refine ⟨s,T,4*A,fun j => ⟨?_,?_,?_⟩⟩
  · have := sum_nonneg (s := univ) (fun j _ => hR j)
    unfold A
    positivity
  · filter_upwards [hE] with n hn
    exact hT n hn
  · filter_upwards [hE] with n hn
    exact (single_le_sum (f := fun i => total (P i) (d i) (T n) n)
      (fun _ _ => total_nonneg ..) (mem_univ j)).trans (hC n hn)

end TruthMines.SparseSeries
