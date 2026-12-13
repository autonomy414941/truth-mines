-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702b) for TruthMines.Core.
-- Modified for Truth Mines. Group the definitions and proofs from
-- Witt.Weight, Witt.WeightsSupport.
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Support conditions and real-weighted polynomials

In particular `Deg` gives a weighted degree bound and `High` a condition
of vanishing through some weight. All predicates below are definitionally
membership in `MvPolynomial.restrictSupport` for the corresponding set.
-/

@[expose] public section
noncomputable section
namespace TruthMines.Core.NumberTheory.ABC.Witt
open MvPolynomial
variable {σ τ R : Type*} [CommSemiring R]

/-- Predicate holds on every monomial in the support. -/
def OnSupp (P : (σ →₀ ℕ) → Prop) (f : MvPolynomial σ R) : Prop :=
  ∀ m ∈ f.support, P m

/-- Weighted degree ≤ `d`. -/
def Deg (w : σ → ℝ) (d : ℝ) (f : MvPolynomial σ R) : Prop :=
  OnSupp (fun m => Finsupp.weight w m ≤ d) f

/-- `d` is a lower bound on weights. -/
def Low (w : σ → ℝ) (d : ℝ) (f : MvPolynomial σ R) : Prop :=
  OnSupp (fun m => d ≤ Finsupp.weight w m) f

/-- Vanishing through weight `d`. -/
def High (w : σ → ℝ) (d : ℝ) (f : MvPolynomial σ R) : Prop :=
  OnSupp (fun m => d < Finsupp.weight w m) f

/-- Homogeneous for the weight `w`. -/
def Homog (w : σ → ℝ) (d : ℝ) (f : MvPolynomial σ R) : Prop :=
  OnSupp (fun m => Finsupp.weight w m = d) f


/-- Coefficient extraction on the first block of variables. -/
def coeffL (m : σ →₀ ℕ) : MvPolynomial (σ ⊕ τ) R →ₗ[R] MvPolynomial τ R :=
  ((lcoeff (MvPolynomial τ R) m).restrictScalars R).comp (sumAlgEquiv R σ τ).toLinearMap

open Classical in
/-- Projection onto monomials satisfying `P`. -/
def keep (P : (σ →₀ ℕ) → Prop) : MvPolynomial σ R →ₗ[R] MvPolynomial σ R :=
  let e := (AddMonoidAlgebra.coeffLinearEquiv R :
    MvPolynomial σ R ≃ₗ[R] (σ →₀ ℕ) →₀ R)
  let g : ((σ →₀ ℕ) →₀ R) →ₗ[R] (σ →₀ ℕ) →₀ R :=
    { Finsupp.filterAddHom P with map_smul' := by intros; exact Finsupp.filter_smul }
  e.symm.toLinearMap.comp (g.comp e.toLinearMap)
end TruthMines.Core.NumberTheory.ABC.Witt
end
end

/-!
# Elementary tools for weights and support

* Linearity, bounds and finite boxes for `Finsupp.weight` (we always
  use source `σ →₀ ℕ`).
* Rules for support predicates on multivariate polynomials.
-/

public section
noncomputable section

namespace TruthMines.Core.NumberTheory.ABC.Witt

section

open Finsupp

variable {σ τ M : Type*}

section
variable [AddCommMonoid M]

theorem weight_mapDomain (v : τ → M) (φ : σ → τ) (m : σ →₀ ℕ) :
    weight v (mapDomain φ m) = weight (v ∘ φ) m := by
  rw [weight_apply, sum_mapDomain_index]
  · rfl
  · intro; rw [zero_nsmul]
  · intros; rw [add_nsmul]

theorem weight_zero (m : σ →₀ ℕ) : weight (0 : σ → M) m = 0 := by
  simp [weight_apply]

theorem weight_add (w v : σ → M) (m : σ →₀ ℕ) :
    weight (w + v) m = weight w m + weight v m := by
  simp only [weight_apply, Pi.add_apply, smul_add, sum_add]

variable [Preorder M] [IsOrderedAddMonoid M] {w v : σ → M}

theorem weight_nonneg (hw : ∀ i, 0 ≤ w i) (m : σ →₀ ℕ) : 0 ≤ weight w m :=
  sum_nonneg fun i _ => nsmul_nonneg (hw i) _

theorem weight_mono (h : ∀ i, w i ≤ v i) (m : σ →₀ ℕ) : weight w m ≤ weight v m :=
  Finset.sum_le_sum fun i _ => nsmul_le_nsmul_right (h i) _

theorem weight_monotone (hw : ∀ i, 0 ≤ w i) :
    Monotone (fun m : σ →₀ ℕ => weight w m) := by
  intro m n h
  obtain ⟨k, rfl⟩ := le_iff_exists_add.mp h
  simp only [map_add]
  exact le_add_of_nonneg_right (weight_nonneg hw k)

theorem nsmul_le_weight (hw : ∀ i, 0 ≤ w i) (m : σ →₀ ℕ) (i : σ) :
    m i • w i ≤ weight w m := by
  rw [← weight_single]
  exact weight_monotone hw (single_le_iff.mpr le_rfl)

end

theorem weight_neg [AddCommGroup M] (w : σ → M) (m : σ →₀ ℕ) :
    weight (-w) m = - weight w m := by
  simp only [weight_apply, Pi.neg_apply, smul_neg, sum_neg]

theorem weight_sub [AddCommGroup M] (w v : σ → M) (m : σ →₀ ℕ) :
    weight (w - v) m = weight w m - weight v m := by
  rw [sub_eq_add_neg, weight_add, weight_neg, sub_eq_add_neg]

theorem weight_natCast [Semiring M] (w : σ → ℕ) (m : σ →₀ ℕ) :
    weight (fun i => (w i : M)) m = (weight w m : M) := by
  simp [weight_apply, sum, nsmul_eq_mul]

theorem weight_smul [Semiring M] (c : M) (w : σ → M) (m : σ →₀ ℕ) :
    weight (c • w) m = c * weight w m := by
  simp only [weight_apply, sum, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_smul_comm]

theorem weight_one [Semiring M] (m : σ →₀ ℕ) :
    weight (1 : σ → M) m = (↑(degree m) : M) := by
  simp [weight_apply, sum, degree_apply]

end

open MvPolynomial
variable {σ R S K ι : Type*}

/-- Finite monomial basis under any strictly positive weight bound. -/
theorem finite_weight_le [Finite σ] {w : σ → ℝ} (hw : ∀ i, 0 < w i) (d : ℝ) :
    Finite {m : σ →₀ ℕ // Finsupp.weight w m ≤ d} := by
  let φ (m : {m : σ →₀ ℕ // Finsupp.weight w m ≤ d}) (i : σ) : Fin (⌊d / w i⌋₊ + 1) :=
    ⟨m.val i, Nat.lt_succ_of_le (Nat.le_floor <| (le_div_iff₀ (hw i)).mpr <| by
      rw [← nsmul_eq_mul]
      exact (nsmul_le_weight (fun j => (hw j).le) _ i).trans m.property)⟩
  refine Finite.of_injective φ fun m n h => Subtype.ext ?_
  ext i
  exact congrArg Fin.val (congrFun h i)

variable [CommSemiring R] [CommSemiring S] [CommRing K]
variable {P Q : (σ →₀ ℕ) → Prop} {f g : MvPolynomial σ R}

theorem coeff_keep (P : (σ →₀ ℕ) → Prop) (f : MvPolynomial σ R) (m : σ →₀ ℕ)
    [Decidable (P m)] :
    (keep P f).coeff m = if P m then f.coeff m else 0 := by
  simp [keep, MvPolynomial, Finsupp.filterAddHom, Finsupp.filter_apply]

@[simp] theorem mem_support_keep {m : σ →₀ ℕ} :
    m ∈ (keep P f).support ↔ m ∈ f.support ∧ P m := by
  classical
  simp [mem_support_iff, coeff_keep, and_comm]

theorem onSupp_keep (P : (σ →₀ ℕ) → Prop) (f : MvPolynomial σ R) :
    OnSupp P (keep P f) :=
  fun _ h => (mem_support_keep.mp h).2

theorem onSupp_sub_keep (P : (σ →₀ ℕ) → Prop) (f : MvPolynomial σ K) :
    OnSupp (fun m => ¬P m) (f - keep P f) := by
  classical
  intro m h hm
  exact mem_support_iff.mp h (by rw [coeff_sub, coeff_keep, ite_eq_left hm, sub_self])

theorem OnSupp.iff_mem :
    OnSupp P f ↔ f ∈ restrictSupport R {m | P m} := Iff.rfl

@[simp] theorem OnSupp.zero : OnSupp P (0 : MvPolynomial σ R) :=
  (restrictSupport R {m | P m}).zero_mem

theorem OnSupp.add (hf : OnSupp P f) (hg : OnSupp P g) : OnSupp P (f + g) :=
  (restrictSupport R {m | P m}).add_mem hf hg

theorem OnSupp.sum {s : Finset ι} {p : ι → MvPolynomial σ R} (h : ∀ i ∈ s, OnSupp P (p i)) :
    OnSupp P (∑ i ∈ s, p i) :=
  (restrictSupport R {m | P m}).sum_mem h

theorem OnSupp.neg {f : MvPolynomial σ K} (hf : OnSupp P f) : OnSupp P (-f) :=
  (restrictSupport K {m | P m}).neg_mem hf

theorem OnSupp.sub {f g : MvPolynomial σ K} (hf : OnSupp P f) (hg : OnSupp P g) :
    OnSupp P (f - g) :=
  (restrictSupport K {m | P m}).sub_mem hf hg

theorem OnSupp.smul {M : Type*} [SMulZeroClass M R] (hf : OnSupp P f) (r : M) :
    OnSupp P (r • f) :=
  fun _ h => hf _ (support_smul h)

theorem OnSupp.C_mul (hf : OnSupp P f) (r : R) : OnSupp P (C r * f) :=
  by rw [C_mul']; exact hf.smul r

theorem OnSupp.map (hf : OnSupp P f) (φ : R →+* S) : OnSupp P (map φ f) :=
  fun _ h => hf _ (support_map_subset _ _ h)

theorem OnSupp.keep (hf : OnSupp P f) (Q : (σ →₀ ℕ) → Prop) : OnSupp P (keep Q f) :=
  fun _ h => hf _ (mem_support_keep.mp h).1

theorem OnSupp.monomial {m : σ →₀ ℕ} {r : R} (h : P m) : OnSupp P (monomial m r) :=
  fun _ hn => (Finset.mem_singleton.mp (support_monomial_subset hn)).symm ▸ h

theorem OnSupp.mul {U : (σ →₀ ℕ) → Prop} (hf : OnSupp P f) (hg : OnSupp Q g)
    (h : ∀ m n, P m → Q n → U (m + n)) :
    OnSupp U (f * g) := by
  classical
  intro i hi
  obtain ⟨m, hm, n, hn, rfl⟩ := Finset.mem_add.mp (support_mul f g hi)
  exact h _ _ (hf _ hm) (hg _ hn)

theorem OnSupp.coeff_eq_zero {m : σ →₀ ℕ} (hf : OnSupp P f) (h : ¬P m) :
    f.coeff m = 0 :=
  notMem_support_iff.mp (fun hm => h (hf _ hm))

end TruthMines.Core.NumberTheory.ABC.Witt
