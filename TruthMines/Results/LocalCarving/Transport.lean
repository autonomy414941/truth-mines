module

public import TruthMines.Results.LocalCarving.Representatives
public import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

noncomputable section

namespace TruthMines.Results.LocalCarving

open Finset
open scoped BigOperators Classical

variable {V L C : Type} [Fintype C]

/-- Multiplicities of the representatives. -/
def mass (U : Finset V) (f : V → V) (x : V) : ℕ := #(U.filter fun u => f u = x)

theorem traffic_sum (g : V → V) (τ : V → C) (U : Finset V) :
    ∑ a, ∑ b, traffic g τ U a b = #U := by
  have fiber (A : Finset V) (f : V → C) :
      (∑ b : C, #(A.filter fun u => f u = b)) = #A := by
    simpa using sum_card_fiberwise_eq_card_filter A univ f
  refine Eq.trans ?_ (fiber U τ)
  refine sum_congr rfl fun a _ => ?_
  simpa [traffic, filter_filter] using fiber (U.filter fun u => τ u = a) (τ ∘ g)

omit [Fintype C] in
/-- A dual cut inequality. Count first those representatives lying in X.
If even one such forward arc exists, all reverse arcs with that label
end in X after transport. -/
private theorem one_way (g : V → V) (τ : V → C) (U : Finset V) (f : V → V)
    (hf : ∀ u v, u ∈ U → v ∈ U → τ (g u) = τ v → τ (g v) = τ u → g (f u) = f v)
    (X : Finset V) (a b : C) :
    traffic g τ (U.filter fun u => f u ∈ X) a b ≤
      traffic g τ (U.filter fun u => g (f u) ∈ X) b a +
        (traffic g τ U a b - traffic g τ U b a) := by
  let A := (U.filter fun u => f u ∈ X).filter fun u => τ u = a ∧ τ (g u) = b
  have hl : #A ≤ traffic g τ U a b := by
    refine card_le_card ?_
    intro u hu
    have h := mem_filter.mp hu
    exact mem_filter.mpr ⟨(mem_filter.mp h.1).1,h.2⟩
  rcases eq_empty_or_nonempty A with h | ⟨u,hu⟩
  · change #A ≤ _
    rw [h, card_empty]; exact Nat.zero_le _
  obtain ⟨hux, h₁, h₂⟩ := mem_filter.mp hu
  obtain ⟨hu,hX⟩ := mem_filter.mp hux
  have hr : traffic g τ U b a ≤ traffic g τ (U.filter fun u => g (f u) ∈ X) b a := by
    refine card_le_card ?_
    intro v hv
    obtain ⟨hv,h₃,h₄⟩ := mem_filter.mp hv
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨hv, ?_⟩,h₃,h₄⟩
    rw [hf v u hv hu (h₄.trans h₁.symm) (h₂.trans h₃.symm)]
    exact hX
  change #A ≤ _
  omega

private theorem dual (g : V → V) (τ : V → C) (U : Finset V) (f : V → V)
    (hf : ∀ u v, u ∈ U → v ∈ U → τ (g u) = τ v → τ (g v) = τ u → g (f u) = f v)
    (X : Finset V) :
    #(U.filter fun u => f u ∈ X) ≤ #(U.filter fun u => g (f u) ∈ X) +
      ∑ a, ∑ b, (traffic g τ U a b - traffic g τ U b a) := by
  have h := sum_le_sum (s := univ) fun a _ => sum_le_sum (s := univ)
    fun b _ => one_way g τ U f hf X a b
  simp only [sum_add_distrib] at h
  rw [traffic_sum, sum_comm (f := fun a b =>
    traffic g τ (U.filter fun u => g (f u) ∈ X) b a), traffic_sum] at h
  exact h

variable [Fintype V]

theorem count_mass (U : Finset V) (f : V → V) :
    ∑ x, mass U f x = #U := by
  simpa [mass] using sum_card_fiberwise_eq_card_filter U univ f

theorem transport (g : V → V) (hg : Function.Involutive g) (τ : V → C) (U : Finset V)
    (f : V → V)
    (hf : ∀ u v, u ∈ U → v ∈ U → τ (g u) = τ v → τ (g v) = τ u → g (f u) = f v) :
    (∑ x, (mass U f x - mass U f (g x))) ≤
      ∑ a, ∑ b, (traffic g τ U a b - traffic g τ U b a) := by
  let X := univ.filter fun x => mass U f (g x) < mass U f x
  have hL : (∑ x ∈ X, mass U f x) = #(U.filter fun u => f u ∈ X) :=
    sum_card_fiberwise_eq_card_filter U X f
  have hR : (∑ x ∈ X, mass U f (g x)) = #(U.filter fun u => g (f u) ∈ X) := by
    refine Eq.trans ?_ (sum_card_fiberwise_eq_card_filter U X (g ∘ f))
    refine sum_congr rfl fun x _ => congrArg card ?_
    refine filter_congr fun u _ => ?_
    simp only [Function.comp_apply]
    exact ⟨fun h => by rw [h, hg x], fun h => by rw [← h, hg (f u)]⟩
  have hs :
      (∑ x, (mass U f x - mass U f (g x))) =
        ∑ x ∈ X, (mass U f x - mass U f (g x)) := by
    symm
    apply sum_subset (subset_univ X)
    intro x _ hx
    have hn : ¬mass U f (g x) < mass U f x := fun h =>
      hx (mem_filter.mpr ⟨mem_univ _, h⟩)
    exact Nat.sub_eq_zero_of_le (not_lt.mp hn)
  have he : (∑ x ∈ X, mass U f (g x)) + (∑ x ∈ X, (mass U f x - mass U f (g x))) =
      ∑ x ∈ X, mass U f x := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun x hx => Nat.add_sub_of_le (mem_filter.mp hx).2.le
  rw [← hs,hL,hR] at he
  have hd := dual g τ U f hf X
  omega

end TruthMines.Results.LocalCarving
