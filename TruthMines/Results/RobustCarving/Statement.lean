module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Finset.Union
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Finite estimates for robust graph width

The graph may have parallel edges. Edge labels and vertices are separate
finite types. Cluster cuts include the whole cluster.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.RobustCarving

open Finset
open scoped Classical

/-- A binary decomposition using only sets satisfying P. Empty pieces
are permitted. Suppressing them recovers the usual binary tree. -/
inductive Admits {V : Type} (P : Finset V → Prop) : Finset V → Prop where
  | small (S) : S.card ≤ 1 → P S → Admits P S
  | join (S T) : Disjoint S T → Admits P S → Admits P T → P (S ∪ T) → Admits P (S ∪ T)

/-- Number of surviving edges crossing a vertex set. -/
def boundary {V E : Type} (x y : E → V) (F : Finset E) (S : Finset V) : ℕ :=
  (F.filter fun e => ¬(x e ∈ S ↔ y e ∈ S)).card

/-- A cluster is wide if one of its designated cuts has too many
crossing edges, measured before any deletions. -/
def wide {V E : Type} [Fintype E] (x y : E → V) (K : ℕ) (P : Finset V → Prop) : Prop :=
  ∃ S, P S ∧ K < boundary x y univ S

/-- Deleting the boundary of each narrow piece and all incidences of wide
pieces produces bounded carving width. This gives a lower bound on the
number of wide pieces for a graph far from small width. -/
def Claim.deletion : Prop :=
  ∀ (V E I : Type) [Fintype V] [Fintype E] [Fintype I] (x y : E → V)
    (K D B : ℕ) (C : I → Finset V) (P : I → Finset V → Prop),
    (∀ v, (univ.filter fun e => x e = v ∨ y e = v).card ≤ D) →
    (∀ i, (C i).card ≤ B) → (∀ i j, i ≠ j → Disjoint (C i) (C j)) →
    (univ.biUnion C = univ) → (∀ i, Admits (P i) (C i)) →
    ∃ F : Finset E, Admits (fun S => boundary x y F S ≤ K) univ ∧
      (univ \ F).card ≤ Fintype.card I * K +
        (univ.filter (fun i => wide x y K (P i))).card * (B * D)

/-- A maximal merging of tree pieces of size at most k, with at most
three incident tree edges, has at most sixteen pieces per k vertices.
Only the average degree and the local merge obstruction are needed. -/
def Claim.clusters : Prop :=
  ∀ (I : Type) [Fintype I] (N : I → Finset I) (a : I → ℕ) (k : ℕ),
    (∀ i, 1 ≤ (N i).card ∧ (N i).card ≤ 3) → (∀ i j, j ∈ N i → i ∈ N j) →
    (∑ i, (N i).card) ≤ 2 * Fintype.card I →
    (∀ i j, j ∈ N i → (N i).card + (N j).card ≤ 5 → k < a i + a j) →
    k * Fintype.card I ≤ 16 * ∑ i, a i

/-- If the sum of the unit directions projected onto a displacement
direction beats the normalized label cost by at least one, moving a
distance 1/n saves at least 1/(2n). The hypotheses bound squared lengths. -/
def Claim.saving : Prop :=
  ∀ (I : Type) [Fintype I] [Nonempty I] (a L : I → ℝ) (c : ℝ),
    let n : ℝ := Fintype.card I
    c + 1 ≤ ∑ i, a i →
    (∀ i, L i ^ 2 ≤ 1 + (1/n)^2 - 2 * (1/n) * a i) →
    ∑ i, L i + c * (1/n) ≤ n - 1/(2*n)

/-- Sum of f on the first k members of all permutations of n objects. -/
def firstSum {n : ℕ} (f : Finset (Fin n) → ℝ) (k : ℕ) : ℝ :=
  ∑ π : Equiv.Perm (Fin n), f ((univ.filter fun i : Fin n => i.val < k).image π)

/-- Average the signed information increments in descending absolute
height order. For paired ports f is the entropy of the initial first
ends plus the entropy of all ports except the corresponding last ends,
minus total entropy. Both summands are submodular. -/
def Claim.ordering : Prop :=
  ∀ (n : ℕ) (f : Finset (Fin n) → ℝ) (g : ℕ → ℝ),
    (∀ (S : Finset (Fin n)) (i j : Fin n), i ≠ j →
      f S + f (insert i (insert j S)) ≤ f (insert i S) + f (insert j S)) →
    AntitoneOn g (Set.Iio n) →
    (∑ i ∈ range n, g i) * (Fintype.card (Equiv.Perm (Fin n)) * (f univ - f ∅)) ≤
      n * ∑ i ∈ range n, g i * (firstSum f (i+1) - firstSum f i)

end TruthMines.Results.RobustCarving
