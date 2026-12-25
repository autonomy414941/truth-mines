-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.BooleanOracle.Selection
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod

/-!
# Adaptive resampling on a finite product

The choice of blocks to resample may depend on the values at earlier blocks.
It is made once on the original assignment. A triangular exchange on two
copies of the product preserves uniform measure even for unions of masks.
-/

@[expose] public section

namespace TruthMines.Results.BooleanOracle

open Finset Polynomial
open scoped BigOperators
noncomputable section

variable {A I : Type*} {V : A → Type*}

abbrev Board {A : Type*} (V : A → Type*) := ∀ a, V a

abbrev Masks {A : Type*} (V : A → Type*) (I : Type*) := Board V → A → Finset I

def Triangular (m : Masks V I) : Prop :=
  ∃ r : A → ℕ, ∀ x y : Board V, ∀ a,
    (∀ b, r b < r a → x b = y b) → m x a = m y a

/-- This counts the selectors that could replace a given block. -/
def Overlap (m : Masks V I) (x : Board V) (l : ℕ) : Prop :=
  ∀ a, (m x a).card ≤ l

/-- Sums of arbitrary functions depending on at most d separate blocks each.
This includes all degree-d polynomials of the individual bits of the blocks. -/
inductive LocalSum (V : A → Type*) (d : ℕ) : (Board V → ℝ) → Prop where
  | atom (f : Board V → ℝ) (s : Finset A) (hs : s.card ≤ d)
      (hf : ∀ x y : Board V, (∀ a ∈ s, x a = y a) → f x = f y) : LocalSum V d f
  | add {f g : Board V → ℝ} (hf : LocalSum V d f) (hg : LocalSum V d g) :
      LocalSum V d (fun x ↦ f x + g x)

section Selection
variable [DecidableEq I]

def replace (m : Masks V I) (x y : Board V) (t : Finset I) : Board V :=
  fun a ↦ if Disjoint (m x a) t then x a else y a

@[simp] lemma replace_empty (m : Masks V I) (x y : Board V) :
    replace m x y ∅ = x := by
  funext a
  simp [replace]

lemma replace_one (m : Masks V I) (x y : Board V) (i : I) (a : A) :
    replace m x y {i} a = if i ∈ m x a then y a else x a := by
  simp [replace, disjoint_singleton_right, ite_not]

def exchange (m : Masks V I) (t : Finset I) (z : Board V × Board V) :
    Board V × Board V :=
  (replace m z.1 z.2 t, fun a ↦ if Disjoint (m z.1 a) t then z.2 a else z.1 a)

lemma Triangular.injective {m : Masks V I} (hm : Triangular m) (t : Finset I) :
    Function.Injective (exchange m t) := by
  obtain ⟨r, hr⟩ := hm
  rintro ⟨x,y⟩ ⟨x',y'⟩ h
  have hx : ∀ n : ℕ, ∀ a, r a < n → x a = x' a ∧ y a = y' a := by
    intro n
    induction n with
    | zero => intro a ha; omega
    | succ n ih =>
      intro a ha
      have he := hr x x' a (fun b hb ↦ (ih b (by omega)).1)
      have h1 := congrArg (fun z ↦ z.1 a) h
      have h2 := congrArg (fun z ↦ z.2 a) h
      by_cases hd : Disjoint (m x' a) t
      · simp only [exchange, replace, he, ite_eq_left hd] at h1 h2
        exact ⟨h1,h2⟩
      · simp only [exchange, replace, he, ite_eq_right hd] at h1 h2
        exact ⟨h2,h1⟩
  exact Prod.ext (funext fun a ↦ (hx (r a + 1) a (by omega)).1)
    (funext fun a ↦ (hx (r a + 1) a (by omega)).2)

lemma LocalSum.degree {m : Masks V I} {d l : ℕ} {f : Board V → ℝ}
    (hf : LocalSum V d f) {x : Board V} (hl : Overlap m x l) (y : Board V)
    (s : Finset I) :
    (bias s fun t ↦ f (replace m x y t)).natDegree ≤ d*l := by
  induction hf with
  | atom f u hu hdep =>
    have hcard : (u.biUnion (m x)).card ≤ d*l :=
      (card_biUnion_le_card_mul u (m x) l (fun a _ ↦ hl a)).trans (Nat.mul_le_mul_right l hu)
    refine le_trans (bias_support _ _ _ ?_) hcard
    intro s₁ s₂ hag
    apply hdep
    intro a ha
    have he : Disjoint (m x a) s₁ ↔ Disjoint (m x a) s₂ := by
      rw [disjoint_left, disjoint_left]
      constructor
      · intro h i hi hi'
        exact h hi ((hag i (mem_biUnion.mpr ⟨a, ha, hi⟩)).mpr hi')
      · intro h i hi hi'
        exact h hi ((hag i (mem_biUnion.mpr ⟨a, ha, hi⟩)).mp hi')
    simp only [replace, he]
  | add hf hg ihf ihg =>
    rw [bias_add]
    exact natDegree_add_le_of_degree_le ihf ihg

section Uniform
variable [Fintype A] [DecidableEq A] [∀ a, Fintype (V a)] [∀ a, Nonempty (V a)]

lemma Triangular.uniform {m : Masks V I} (hm : Triangular m) (t : Finset I)
    (f : Board V → ℝ) :
    (𝔼 x, 𝔼 y, f (replace m x y t)) = 𝔼 x, f x := by
  have hb := (Fintype.bijective_iff_injective_and_card _).mpr ⟨hm.injective t, rfl⟩
  let e := Equiv.ofBijective _ hb
  calc
    _ = 𝔼 z : Board V × Board V, f (replace m z.1 z.2 t) := by
      rw [← expect_product' univ univ (fun x y ↦ f (replace m x y t))]
      simp
    _ = 𝔼 z : Board V × Board V, f z.1 :=
      Fintype.expect_equiv e _ _ (fun _ ↦ rfl)
    _ = _ := by
      have h := expect_product' (univ : Finset (Board V)) (univ : Finset (Board V))
        (fun x _ ↦ f x)
      simpa only [univ_product_univ, Fintype.expect_const] using h

def meanOn (m : Masks V I) (f : Board V → ℝ) (x : Board V) (t : Finset I) : ℝ :=
  𝔼 y, f (replace m x y t)

@[simp] lemma meanOn_empty (m : Masks V I) (f : Board V → ℝ) (x : Board V) :
    meanOn m f x ∅ = f x := by simp [meanOn]

omit [∀ a, Nonempty (V a)] in
lemma LocalSum.mean_degree {m : Masks V I} {d l : ℕ} {f : Board V → ℝ}
    (hf : LocalSum V d f) {x : Board V} (hl : Overlap m x l) (s : Finset I) :
    (bias s (meanOn m f x)).natDegree ≤ d*l :=
  bias_expect_natDegree s (fun y t ↦ f (replace m x y t)) (fun y ↦ hf.degree hl y s)

lemma Triangular.bias_uniform {m : Masks V I} (hm : Triangular m) (s : Finset I)
    (f : Board V → ℝ) (r : ℝ) :
    (𝔼 x, eval r (bias s (meanOn m f x))) = 𝔼 x, f x := by
  rw [← eval_bias_expect s (fun x t ↦ meanOn m f x t) r]
  simp only [meanOn, hm.uniform, bias_const, eval_C]

end Uniform
end Selection
end
end TruthMines.Results.BooleanOracle
