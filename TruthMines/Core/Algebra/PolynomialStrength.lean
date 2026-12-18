module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Homogeneous monomial peeling, quartic polynomial strength, and hyperbolic pairings

Shared multilinear-algebraic foundations for homogeneous polynomial strength, border strength, and
quadratic-pair polarization into finite-dimensional hyperbolic spaces across `CubicStrength`,
`BorderStrength`, and `MultilinearStrength`:

* `peel`, `eval_one` — single-variable peeling on fixed-degree `Finsupp` monomials and linear-form
  representation of degree-`1` homogeneous multivariate polynomials;
* `Hyper`, `pair`, `pair_symm`, `nondegenerate`, `dimension`, `orthogonal_bound` — canonical
  nondegenerate symmetric bilinear pairing on `(B → K) × (B → K)` of dimension `2 |B|` and its
  orthogonal-subspace dimension sum bound;
* `Quartic.Splits`, `Quartic.strength`, `Quartic.BorderAtMost`, `Quartic.quadrics` — quartic
  homogeneous `(1, 3) + (2, 2)` strength decompositions, coefficientwise Zariski-closure border
  strength, and pure `(2, 2)` quadric-product bounds.
-/

@[expose] public noncomputable section

open Finset Module LinearMap MvPolynomial

namespace TruthMines.Core.Algebra.PolynomialStrength

section Homogeneous

variable {ι K : Type} [Field K]

/-- Peel one variable from a multi-index of positive total degree `n + 1`. -/
theorem peel {n : ℕ} (a : ι →₀ ℕ) (h : a.degree = n + 1) :
    ∃ (i : ι) (b : ι →₀ ℕ), a = b + Finsupp.single i 1 ∧ b.degree = n := by
  have hh : ∃ i, 1 ≤ a i := by
    by_contra! hn
    have hz : a = 0 := by ext i; simp; have := hn i; omega
    simp [hz] at h
  obtain ⟨i, hi⟩ := hh
  have he := tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hi)
  refine ⟨i, _, he.symm, ?_⟩
  have hd := congrArg Finsupp.degree he
  rw [map_add, Finsupp.degree_single, h] at hd
  exact Nat.succ.inj hd

/-- Every degree-`1` homogeneous polynomial evaluates as a `K`-linear functional on `ι → K`. -/
theorem eval_one {P : MvPolynomial ι K} (h : P.IsHomogeneous 1) :
    ∃ f : (ι → K) →ₗ[K] K, ∀ x, f x = eval x P := by
  induction h using IsWeightedHomogeneous.induction_on with
  | zero => exact ⟨0, by simp⟩
  | add _ _ _ _ h₁ h₂ =>
    obtain ⟨f, hf⟩ := h₁
    obtain ⟨g, hg⟩ := h₂
    exact ⟨f + g, fun x => by simp [hf, hg]⟩
  | monomial d r hr =>
    have hd : d.degree = 1 := by rw [Finsupp.degree_eq_weight_one]; exact hr
    obtain ⟨j, b, rfl, hb⟩ := peel d hd
    rw [(Finsupp.degree_eq_zero_iff b).mp hb, monomial_add_single, monomial_zero', pow_one]
    exact ⟨r • LinearMap.proj j, fun x => by simp⟩

end Homogeneous

section Hyperbolic

/-- Hyperbolic coordinate space `(B → K) × (B → K)` of dimension `2 |B|`. -/
abbrev Hyper (B K : Type) := (B → K) × (B → K)

variable {B K : Type} [Field K] [Fintype B]

/-- Canonical split hyperbolic symmetric bilinear form `∑ i, (a.1 i * b.2 i + a.2 i * b.1 i)`. -/
def pair (B K : Type) [Field K] [Fintype B] : LinearMap.BilinForm K (Hyper B K) :=
  LinearMap.mk₂ K (fun (a b : Hyper B K) => ∑ i, (a.1 i * b.2 i + a.2 i * b.1 i))
    (by intros; simp [add_mul, sum_add_distrib, add_add_add_comm])
    (by intros; simp [mul_sum, mul_add, mul_assoc])
    (by intros; simp [mul_add, sum_add_distrib, add_add_add_comm])
    (by intros; simp [mul_sum, mul_add, mul_left_comm])

theorem pair_symm (u v : Hyper B K) : pair B K u v = pair B K v u := by
  refine sum_congr rfl fun i _ => ?_
  rw [mul_comm, mul_comm (u.2 i), add_comm]

theorem nondegenerate (B K : Type) [Field K] [Fintype B] : (pair B K).Nondegenerate := by
  classical
  have h (u : Hyper B K) (hu : ∀ v, pair B K u v = 0) : u = 0 := by
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · simpa [pair, Pi.single_apply] using hu (0, Pi.single i 1)
    · simpa [pair, Pi.single_apply] using hu (Pi.single i 1, 0)
  exact ⟨h, fun v hv => h v fun u => (pair_symm _ _).trans (hv u)⟩

theorem dimension (B K : Type) [Field K] [Fintype B] :
    finrank K (Hyper B K) = 2 * Fintype.card B := by
  rw [finrank_prod, finrank_pi, two_mul]

theorem orthogonal_bound (W Z : Submodule K (Hyper B K))
    (h : ∀ w ∈ W, ∀ z ∈ Z, pair B K w z = 0) :
    finrank K W + finrank K Z ≤ 2 * Fintype.card B := by
  have he : Z ≤ (pair B K).orthogonal W :=
    fun z hz => LinearMap.BilinForm.mem_orthogonal_iff.mpr fun w hw => h w hw z hz
  have hh := Submodule.finrank_mono he
  rw [LinearMap.BilinForm.finrank_orthogonal (nondegenerate B K), dimension] at hh
  have hw := W.finrank_le
  rw [dimension] at hw
  omega

end Hyperbolic

namespace Quartic

variable {V K : Type} [Field K]

/-- Decomposition of a quartic into at most `r` homogeneous `(1, 3)` and `(2, 2)` products. -/
def Splits (P : MvPolynomial V K) (r : ℕ) : Prop :=
  ∃ (A B : Type) (_ : Fintype A) (_ : Fintype B)
      (L C : A → MvPolynomial V K) (Q R : B → MvPolynomial V K),
    Fintype.card A + Fintype.card B ≤ r ∧
    (∀ i, (L i).IsHomogeneous 1 ∧ (C i).IsHomogeneous 3) ∧
    (∀ i, (Q i).IsHomogeneous 2 ∧ (R i).IsHomogeneous 2) ∧
    P = (∑ i, L i * C i) + ∑ i, Q i * R i

/-- Quartic polynomial strength `inf {r | Splits P r}`. -/
def strength (P : MvPolynomial V K) : ℕ := sInf {r | Splits P r}

/-- Coefficientwise Zariski closure of the locus of quartics of strength at most `r`. -/
def BorderAtMost (P : MvPolynomial V K) (r : ℕ) : Prop :=
  ∀ f : MvPolynomial (V →₀ ℕ) K, (∀ Q : MvPolynomial V K,
    Splits Q r → eval (fun a => Q.coeff a) f = 0) → eval (fun a => P.coeff a) f = 0

/-- A sum of `|B|` products of homogeneous quadrics has quartic strength at most `|B|`. -/
theorem quadrics {B : Type} [Fintype B] (Q R : B → MvPolynomial V K)
    (h : ∀ i, (Q i).IsHomogeneous 2 ∧ (R i).IsHomogeneous 2) :
    Splits (∑ i, Q i * R i) (Fintype.card B) :=
  ⟨Empty, B, inferInstance, inferInstance, Empty.elim, Empty.elim, Q, R, by simp,
    fun i => isEmptyElim i, h, by simp⟩

end Quartic

end TruthMines.Core.Algebra.PolynomialStrength
