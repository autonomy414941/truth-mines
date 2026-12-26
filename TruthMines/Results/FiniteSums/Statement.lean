module

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-!
# Statements for Dimension-Free Rényi Comparison for Independent Finite Sums
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.FiniteSums

open Finset Function Real
open scoped Classical

/-- The support is exact. The ambient type need not be finite. -/
structure Law (A : Type) where
  s : Finset A
  p : A → ℝ
  nn : ∀ x, 0 ≤ p x
  mem : ∀ x, x ∈ s ↔ 0 < p x
  total : ∑ x ∈ s, p x = 1

namespace Law

variable {A B C G : Type} [AddCommGroup G]

def E (q : Law A) (g : A → ℝ) : ℝ := ∑ x ∈ q.s, q.p x * g x

theorem maximum (q : Law A) : ∃ t ∈ q.s, ∀ x, q.p x ≤ q.p t := by
  have hne : q.s.Nonempty := by
    by_contra! h
    have := q.total
    simp [h] at this
  obtain ⟨t, ht, hm⟩ := exists_max_image q.s q.p hne
  refine ⟨t, ht, fun x ↦ ?_⟩
  by_cases hx : x ∈ q.s
  · exact hm x hx
  · have hout : q.p x = 0 := le_antisymm (not_lt.mp (mt (q.mem _).mpr hx)) (q.nn _)
    rw [hout]
    exact q.nn _

def fiber (s : Finset A) (w : A → ℝ) (f : A → B) (y : B) :=
  ∑ x ∈ s, if f x = y then w x else 0

def image (s : Finset A) (w : A → ℝ) (hp : ∀ x ∈ s, 0 < w x)
    (ht : ∑ x ∈ s, w x = 1) (f : A → B) : Law B where
  s := s.image f
  p := fiber s w f
  nn _ := sum_nonneg fun x hx ↦ ite_nonneg (hp x hx).le le_rfl
  mem y := by
    constructor
    · intro hy
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      exact sum_pos' (fun i hi ↦ ite_nonneg (hp i hi).le le_rfl)
        ⟨x, hx, by simpa using hp x hx⟩
    · intro hy
      by_contra h
      exact hy.ne' (sum_eq_zero fun x hx ↦ ite_eq_right (by
        intro he; exact h (mem_image.mpr ⟨x, hx, he⟩)))
  total := by
    unfold fiber
    rw [sum_comm]
    refine Eq.trans ?_ ht
    exact sum_congr rfl fun x hx ↦ by simp [mem_image_of_mem f hx]

def combine (p : Law A) (q : Law B) (f : A → B → C) : Law C :=
  image (p.s ×ˢ q.s) (fun u ↦ p.p u.1 * q.p u.2)
    (fun _ hu ↦ mul_pos ((p.mem _).mp (mem_product.mp hu).1) ((q.mem _).mp (mem_product.mp hu).2))
    (by rw [sum_product]; simp only [← mul_sum, q.total, mul_one, p.total])
    (fun u ↦ f u.1 u.2)

def plus (p q : Law G) := combine p q (· + ·)

def unit : Law G where
  s := {0}
  p x := if x = 0 then 1 else 0
  nn _ := by split <;> norm_num
  mem x := by by_cases h : x = 0 <;> simp [h]
  total := by simp

/-- Independent addition of a finite list of laws. -/
def roll : List (Law G) → Law G
  | [] => unit
  | p :: ps => p.plus (roll ps)

/-- Lower bound on nonzero atoms. -/
def Floor (p : Law A) (δ : ℝ) : Prop := ∀ x ∈ p.s, δ ≤ p.p x

def M (q : Law A) (a : ℝ) : ℝ := ∑ x ∈ q.s, q.p x ^ a

def H (q : Law A) : ℝ := q.E fun x ↦ -log (q.p x)

def R (q : Law A) (a : ℝ) : ℝ := if a = 1 then q.H else log (q.M a) / (1 - a)

/-- Min-entropy, using a maximizer of the mass on its support. -/
def Hinf (p : Law A) := -log (p.p p.maximum.choose)

def dyad (k : ℕ) := (1 / 2 : ℝ) ^ k

end Law

/-- Explicit power sum bound, of order `k/δ` in the logarithm at order `2⁻ᵏ`. -/
def Claim.dyadic_comparison : Prop :=
  ∀ {G : Type} [AddCommGroup G] {δ : ℝ} (ps : List (Law G)),
    0 < δ → (∀ p ∈ ps, p.Floor δ) → ∀ (k : ℕ),
      log ((Law.roll ps).M (Law.dyad k)) ≤ 8 * (k + 1 : ℝ) / δ * (Law.roll ps).Hinf

/-- All orders `a ≥ 2⁻ᵏ`, including Shannon entropy at `a = 1`. -/
def Claim.entropy_comparison : Prop :=
  ∀ {G : Type} [AddCommGroup G] {δ a : ℝ} (ps : List (Law G)),
    0 < δ → (∀ p ∈ ps, p.Floor δ) → ∀ (k : ℕ), 0 < k → Law.dyad k ≤ a →
      (Law.roll ps).R a ≤ 16 * (k + 1 : ℝ) / δ * (Law.roll ps).Hinf

/-- A single constant works simultaneously for every abelian group,
every number of independent variables and all finite supports. -/
def Claim.dimension_free : Prop :=
  ∀ {a δ : ℝ}, 0 < a → 0 < δ →
    ∃ C : ℝ, 0 < C ∧ ∀ {G : Type} [AddCommGroup G] (ps : List (Law G)),
      (∀ p ∈ ps, p.Floor δ) → (Law.roll ps).R a ≤ C * (Law.roll ps).Hinf

end TruthMines.Results.FiniteSums
