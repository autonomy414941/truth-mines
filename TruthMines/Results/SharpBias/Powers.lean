module

public import Mathlib.Algebra.Algebra.Operations
public import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-! Spans of homogeneous products in a commutative algebra. -/

@[expose] public section

namespace TruthMines.Results.SharpBias
open Finset Submodule
open scoped Pointwise

noncomputable section
variable {K A I J : Type*} [Field K] [CommRing A] [Algebra K A]

def lin (K : Type*) [Field K] [Algebra K A] (x : I → A) : Submodule K A :=
  span K (Set.range x)

theorem lin_mem (x : I → A) (i : I) : x i ∈ lin K x := subset_span ⟨i,rfl⟩

theorem lin_le {x : I → A} {U : Submodule K A} (h : ∀ i, x i ∈ U) :
    lin K x ≤ U :=
  span_le.mpr (by rintro _ ⟨i, rfl⟩; exact h i)

theorem prod_mem_powers (U : Submodule K A) (s : Finset I) (f : I → A)
    (n : I → ℕ) (h : ∀ i ∈ s, f i ∈ U ^ n i) :
    ∏ i ∈ s, f i ∈ U ^ (∑ i ∈ s, n i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Submodule.mem_one]; exact ⟨1, map_one _⟩
  | @insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi, pow_add]
    exact mul_mem_mul (h i (mem_insert_self ..)) (ih fun j hj => h j (mem_insert_of_mem hj))

theorem lin_mul_powers {u : I → A} {y : J → A} {n : ℕ} {U : Submodule K A}
    (h : ∀ i, ∀ f : Fin n → J, u i * ∏ l, y (f l) ∈ U) :
    lin K u * lin K y ^ n ≤ U := by
  unfold lin
  rw [span_pow, span_mul_span, span_le]
  intro a ha
  obtain ⟨_, ⟨i, rfl⟩, b, hb, rfl⟩ := Set.mem_mul.mp ha
  obtain ⟨f, hf, rfl⟩ := Set.mem_pow_iff_prod.mp hb
  choose g hg using hf
  simpa only [SetLike.mem_coe, ← funext hg] using h i g

def symprod (y : J → A) {k : ℕ} (p : Sym J k) : A := (p.val.map y).prod

theorem powers_le (K : Type*) [Field K] [Algebra K A] (y : J → A) (k : ℕ) :
    lin K y ^ k ≤ lin K (fun p : Sym J k => symprod y p) := by
  unfold lin
  rw [span_pow, span_le]
  intro a ha
  obtain ⟨f, hf, rfl⟩ := Set.mem_pow_iff_prod.mp ha
  choose g hg using hf
  apply subset_span
  refine ⟨Sym.mk ((univ : Finset (Fin k)).val.map g) (by simp), ?_⟩
  change ((univ.val.map g).map y).prod = _
  rw [Multiset.map_map]
  have h : y ∘ g = f := funext hg
  rw [h]
  rfl

theorem scale_prod (U : Submodule K A) {y : J → A} [Fintype J] (h : ∀ j, y j ∈ U)
    (n : J → ℕ) : ∏ j, y j ^ (n j) ∈ U ^ (∑ j, n j) :=
  prod_mem_powers _ _ _ _ (fun j _ => U.pow_mem_pow (h j) _)

end
end TruthMines.Results.SharpBias
