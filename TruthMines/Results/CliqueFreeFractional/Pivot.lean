module

public import TruthMines.Results.CliqueFreeFractional.Union

/-!
# An edge saving from the first shared tag
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace TruthMines.Results.CliqueFreeFractional

variable {V : Type*}

variable {G : SimpleGraph V} {S T U : Finset V} {x y z : V} {d r : ℕ} {p : ℝ}

variable {ι : Type*} {F : V → Finset ι} {D : ℝ}

/-- Only the tags of the two ends matter for an edge. The first of their
tags lies in the intersection with probability at least the intersection
size divided by D. -/
def allowance (F : V → Finset ι) (D p : ℝ) (x y : V) :=
  p^2 * (1 - (#(F x ∩ F y) : ℝ) / D)

/-- The upper bound on the pair probability, conditional on the next tag i. -/
def conditional (F : V → Finset ι) (D p : ℝ) (x y : V) (i : ι) :=
  if i ∈ F x ∩ F y then 0 else
    if i ∈ F x ∪ F y then p^2 else allowance F D p x y

theorem conditional_sum {R : Finset ι} (h : F x ∪ F y ⊆ R)
    (size : (#(F x ∪ F y) : ℝ) ≤ D) (pos : 0 < D) :
    ∑ i ∈ R, conditional F D p x y i ≤ allowance F D p x y * #R := by
  let a := allowance F D p x y
  have sub : F x ∩ F y ⊆ R := inter_subset_left.trans (subset_union_left.trans h)
  have he (i : ι) :
      conditional F D p x y i = a +
        (if i ∈ F x ∪ F y then (p^2-a) else 0) -
        (if i ∈ F x ∩ F y then p^2 else 0) := by
    by_cases c : i ∈ F x ∩ F y
    · have u : i ∈ F x ∪ F y := mem_union_left _ (mem_inter.mp c).1
      rw [conditional, ite_eq_left c, ite_eq_left u, ite_eq_left c]
      ring
    simp only [conditional, ite_eq_right c, sub_zero]
    split <;> unfold a <;> ring
  have filter {A : Finset ι} (subA : A ⊆ R) : R.filter (· ∈ A) = A := by
    ext i
    exact mem_filter.trans (and_iff_right_of_imp fun hi => subA hi)
  simp only [he, sum_sub_distrib, sum_add_distrib, ← sum_filter, filter h, filter sub,
    sum_const, nsmul_eq_mul]
  have pay : (#(F x ∪ F y) : ℝ) * (p^2-a) ≤ (#(F x ∩ F y) : ℝ)*p^2 := by
    unfold a allowance
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_right size
      (show 0 ≤ (#(F x ∩ F y) : ℝ) * p^2 by positivity)]
  change _ ≤ a * _
  linarith

structure Tagged (G : SimpleGraph V) (S : Finset V) (F : V → Finset ι)
    (D p : ℝ) (M : Law (Inside S)) : Prop extends Thin G S p M where
  edge : ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → M.E (allIn {x,y}) ≤ allowance F D p x y

theorem conditional_edge {i : ι} {L : Law (Independent G U)}
    {M : Law (Inside (S \ U))} (sub : U ⊆ S)
    (mem : ∀ z ∈ S, z ∈ U ↔ i ∈ F z)
    (thin : Thin G S p (Law.join sub L M))
    (tag : Tagged G (S \ U) F D p M) (hx : x ∈ S) (hy : y ∈ S) (e : G.Adj x y) :
    (Law.join sub L M).E (allIn {x,y}) ≤ conditional F D p x y i := by
  have cl : G.IsClique (({x,y} : Finset V) : Set V) := by
    rw [coe_insert, coe_singleton, SimpleGraph.isClique_pair]
    exact fun _ => e
  unfold conditional
  split
  next h =>
    obtain ⟨xx,yy⟩ := mem_inter.mp h
    have hu : {x,y} ⊆ U := insert_subset_iff.mpr ⟨(mem x hx).mpr xx,
      singleton_subset_iff.mpr ((mem y hy).mpr yy)⟩
    rw [Law.join_all, inter_eq_left.mpr hu, L.vanish cl (by rw [card_pair e.ne]; decide),
      zero_mul]
  split
  · have hs : {x,y} ⊆ S := insert_subset_iff.mpr ⟨hx, singleton_subset_iff.mpr hy⟩
    simpa only [card_pair e.ne] using thin.clique _ hs cl
  next neither =>
    have nx : x ∉ U := fun h => neither (mem_union_left _ ((mem x hx).mp h))
    have ny : y ∉ U := fun h => neither (mem_union_right _ ((mem y hy).mp h))
    have a : {x,y} ∩ U = ∅ := by ext; simp; grind
    have b : {x,y} \ U = {x,y} := by ext; simp; grind
    rw [Law.join_all, a,b,allIn_empty,L.const,one_mul]
    exact tag.edge _ (mem_sdiff.mpr ⟨hx,nx⟩) _ (mem_sdiff.mpr ⟨hy,ny⟩) e

end TruthMines.Results.CliqueFreeFractional
