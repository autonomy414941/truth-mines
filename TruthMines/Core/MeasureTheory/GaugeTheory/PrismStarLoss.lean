module

public import TruthMines.Core.MeasureTheory.GaugeTheory.PrismStarCharacters
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Losses in a superposition of even subgraphs of maximum degree six

The input at a vertex consists of the number of factors hitting it,
their summed degrees of each color, and the two surviving degrees.
The last hypothesis of the global lemma records that every cancelled
link has two distinct endpoints.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.MeasureTheory.GaugeTheory.PrismStar

/-- Pre and post parity degrees at one vertex. -/
structure Local where
  hits : ℕ
  a : ℕ
  b : ℕ
  oddA : ℕ
  oddB : ℕ
  evenSupport : 2 * hits ≤ a + b
  degree : a + b ≤ 6 * hits
  subA : oddA ≤ a
  subB : oddB ≤ b
  single : hits ≤ 1 → oddA + oddB = a + b

namespace Local

def mark (h : ℕ) : ℕ := if h = 0 then 0 else 1

variable (x : Local)

def overlap := x.hits - mark x.hits

def lost := mark x.hits - mark (x.oddA + x.oddB)

def missing := mark x.hits - mark (x.a + x.oddB)

def erasedA := x.a - x.oddA

def erasedB := x.b - x.oddB

theorem local_bounds :
    x.missing ≤ x.lost ∧ x.lost ≤ x.overlap ∧
    4*x.missing ≤ x.erasedB ∧ 4*x.lost ≤ x.erasedA + x.erasedB ∧
    x.erasedA + x.erasedB ≤ 12*x.overlap := by
  have := x.evenSupport
  have := x.degree
  have := x.subA
  have := x.subB
  have := x.single
  unfold missing lost overlap erasedA erasedB mark
  split_ifs <;> omega

end Local

variable {ι : Type*} [Fintype ι]

def overlap (x : ι → Local) := ∑ i, (x i).overlap

def lost (x : ι → Local) := ∑ i, (x i).lost

def missing (x : ι → Local) := ∑ i, (x i).missing

/-- The inequalities imposed before the affine price fit.
The half-link deficits are X and Y. Each lost pair costs four incidences. -/
theorem feasible (x : ι → Local) (X Y : ℕ)
    (ha : ∑ i, (x i).erasedA = 4*X) (hb : ∑ i, (x i).erasedB = 4*Y)
    (hlink : 0 < X+Y → ∃ i j, i ≠ j ∧ 0 < (x i).overlap ∧ 0 < (x j).overlap) :
    missing x ≤ lost x ∧ missing x ≤ Y ∧ lost x ≤ overlap x ∧
    lost x ≤ X+Y ∧ X+Y ≤ 3*overlap x ∧ (0 < X+Y → 2 ≤ overlap x) := by
  classical
  unfold missing lost overlap
  have h (i : ι) := (x i).local_bounds
  refine ⟨Finset.sum_le_sum fun i _ => (h i).1, ?_,
    Finset.sum_le_sum fun i _ => (h i).2.1, ?_, ?_, ?_⟩
  · have he := Finset.sum_le_sum (s := Finset.univ) fun i _ => (h i).2.2.1
    rw [← Finset.mul_sum,hb] at he
    omega
  · have hd := Finset.sum_le_sum (s := Finset.univ) fun i _ => (h i).2.2.2.1
    rw [← Finset.mul_sum,Finset.sum_add_distrib,ha,hb] at hd
    omega
  · have hc := Finset.sum_le_sum (s := Finset.univ) fun i _ => (h i).2.2.2.2
    rw [← Finset.mul_sum,Finset.sum_add_distrib,ha,hb] at hc
    omega
  · intro hxy
    obtain ⟨i,j,hij,hi,hj⟩ := hlink hxy
    have hp : (∑ k ∈ ({i,j} : Finset ι), (x k).overlap) ≤ ∑ k, (x k).overlap :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => Nat.zero_le _
    rw [Finset.sum_pair hij] at hp
    omega

end TruthMines.Core.MeasureTheory.GaugeTheory.PrismStar
