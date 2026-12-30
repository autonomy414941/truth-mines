module

public import TruthMines.Core.LinearAlgebra.Matrix.TensorPower
public import TruthMines.Core.MeasureTheory.GaugeTheory.SUNSchurWeingarten.TensorPower
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Finset.BooleanAlgebra

/-! # Symmetrized tensor products are spanned by tensor powers

Polarization uses the inclusion–exclusion identity on all subsets of
the tensor positions. The surviving maps of positions are precisely
the permutations. The proof counts repeated factors with their
multiplicities and does not assume the tensor degree is at most N.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open scoped BigOperators Matrix
open Finset Matrix
open TruthMines.Core.LinearAlgebra.TensorPower
namespace TruthMines.Core.MeasureTheory.GaugeTheory.SUNSchurWeingarten

open TruthMines.Core.NumberTheory.Transcendence.MatrixApprox
  TruthMines.Core.NumberTheory.Transcendence.TPower

variable {N k : ℕ}

private theorem fiber_sign_sum (f : Fin k → Fin k) :
    (∑ S ∈ (Finset.univ : Finset (Fin k)).powerset,
      if ∀ t, f t ∈ S then (-1 : ℂ)^(k - S.card) else 0) =
      if Function.Surjective f then 1 else 0 := by
  classical
  let R := Finset.univ.image f
  let C : Finset (Finset (Fin k)) :=
    ((Finset.univ : Finset (Fin k)).powerset).filter (fun S => ∀ t, f t ∈ S)
  let e : Finset (Fin k) ↪ Finset (Fin k) := ⟨compl, compl_injective⟩
  have he : C.map e = Rᶜ.powerset := by
    ext S
    constructor
    · intro hs
      obtain ⟨T,ht,rfl⟩ := Finset.mem_map.mp hs
      have hT : ∀ t, f t ∈ T := (Finset.mem_filter.mp ht).2
      apply Finset.mem_powerset.mpr
      change Tᶜ ⊆ Rᶜ
      rw [Finset.compl_subset_compl]
      intro x hx
      obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hx
      exact hT t
    · intro hs
      have h := Finset.mem_powerset.mp hs
      refine Finset.mem_map.mpr ⟨Sᶜ,?_,compl_compl S⟩
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),?_⟩
      have hR : R ⊆ Sᶜ := by
        rw [← Finset.compl_subset_compl, compl_compl]; exact h
      intro t
      exact hR (Finset.mem_image.mpr ⟨t,Finset.mem_univ _,rfl⟩)
  have hsur : Rᶜ = ∅ ↔ Function.Surjective f := by
    change (Finset.univ.image f)ᶜ = (⊥ : Finset (Fin k)) ↔ _
    rw [compl_eq_bot]
    simp [Finset.eq_univ_iff_forall, Function.Surjective]
  have hsign : (∑ S ∈ Rᶜ.powerset, (-1 : ℂ)^S.card) =
      if Rᶜ = ∅ then 1 else 0 := by
    exact_mod_cast (Finset.sum_powerset_neg_one_pow_card (x := Rᶜ))
  calc
    _ = ∑ S ∈ C, (-1 : ℂ)^(k-S.card) := by
      rw [Finset.sum_filter]
    _ = ∑ S ∈ C, (-1 : ℂ)^((e S).card) := by
      apply Finset.sum_congr rfl
      intro S _
      simp [e, Finset.card_compl]
    _ = ∑ S ∈ Rᶜ.powerset, (-1 : ℂ)^S.card := by rw [← he, Finset.sum_map]
    _ = _ := by rw [hsign]; simp [hsur]

private theorem prod_sum_subset (F : Fin k → Fin k → ℂ) (S : Finset (Fin k)) :
    (∏ t, ∑ j ∈ S, F t j) =
      ∑ f : Fin k → Fin k, if ∀ t, f t ∈ S then ∏ t, F t (f t) else 0 := by
  classical
  rw [Finset.prod_univ_sum, ← Finset.sum_filter]
  congr 1
  ext f
  simp [Fintype.mem_piFinset]

private theorem sum_surjective_perms (g : (Fin k → Fin k) → ℂ) :
    (∑ f : Fin k → Fin k, if Function.Surjective f then g f else 0) =
      ∑ σ : Equiv.Perm (Fin k), g σ := by
  classical
  rw [← Finset.sum_filter]
  refine Finset.sum_bij'
    (fun f hf => Equiv.ofBijective f ((Finset.mem_filter.mp hf).2.bijective_of_finite))
    (fun σ _ => (σ : Fin k → Fin k))
    (by simp)
    (by intro a _; simp [a.surjective])
    (by intro a _; rfl)
    (by intro a _; apply Equiv.ext; intro x; rfl)
    (by intro a _; rfl)

/-- Ryser's inclusion–exclusion identity for the permanent, with all
ordered bijections retained. -/
theorem polarization_scalar (F : Fin k → Fin k → ℂ) :
    (∑ S ∈ (Finset.univ : Finset (Fin k)).powerset,
      (-1 : ℂ)^(k-S.card) * ∏ t, ∑ j ∈ S, F t j) =
      ∑ σ : Equiv.Perm (Fin k), ∏ t, F t (σ t) := by
  classical
  simp only [prod_sum_subset, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  calc
    _ = ∑ f : Fin k → Fin k,
        (∑ S ∈ (Finset.univ : Finset (Fin k)).powerset,
          if ∀ t, f t ∈ S then (-1 : ℂ)^(k-S.card) else 0) * ∏ t, F t (f t) := by
      apply Finset.sum_congr rfl
      intro f _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro S _
      split_ifs <;> simp
    _ = _ := by
      simp only [fiber_sign_sum, ite_mul, one_mul, zero_mul, sum_surjective_perms]

/-- The complete polarization identity in the tensor-product coordinate basis. -/
theorem polarization (A : Fin k → Matrix (Fin N) (Fin N) ℂ) :
    (∑ S ∈ (Finset.univ : Finset (Fin k)).powerset,
      ((-1 : ℂ)^(k-S.card)) • tmat (Fin k) (∑ s ∈ S, A s)) =
      ∑ σ : Equiv.Perm (Fin k), piKronecker (fun t => A (σ t)) := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, tmat_apply, piKronecker_apply]
  exact polarization_scalar (fun t s => A s (i t) (j t))

/-- The symmetrization by conjugation of the true place permutations equals
the polarization sum of tensor powers. -/
theorem sum_place_conj_tensorMatrix (A : Fin k → Matrix (Fin N) (Fin N) ℂ) :
    (∑ σ : Equiv.Perm (Fin k), placeMatrix (N := N) σ * piKronecker A * (placeMatrix σ)ᴴ) =
      ∑ S ∈ (Finset.univ : Finset (Fin k)).powerset,
        ((-1 : ℂ)^(k-S.card)) • tmat (Fin k) (∑ s ∈ S, A s) := by
  simp only [placeMatrix_conj_tensorMatrix]
  rw [polarization]
  exact Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin k))) _ _ (fun σ => rfl)

/-- A tensor product of elementary matrices is the corresponding single
matrix unit of the full tensor-product basis. -/
theorem tensorMatrix_single (i j : MultiIndex N k) :
    piKronecker (fun t => Matrix.single (i t) (j t) (1 : ℂ)) = Matrix.single i j 1 := by
  ext x y
  by_cases hx : x = i
  · subst x
    by_cases hy : y = j
    · subst y; simp [piKronecker_apply]
    · obtain ⟨t, ht⟩ : ∃ t, y t ≠ j t := by by_contra! h'; exact hy (funext h')
      simp only [piKronecker_apply, Matrix.single_apply_of_col_ne i i (Ne.symm hy) (1 : ℂ)]
      exact Finset.prod_eq_zero (Finset.mem_univ t)
        (Matrix.single_apply_of_col_ne (i t) (i t) (Ne.symm ht) (1 : ℂ))
  · obtain ⟨t, ht⟩ : ∃ t, x t ≠ i t := by by_contra! h'; exact hx (funext h')
    simp only [piKronecker_apply, Matrix.single_apply_of_row_ne (Ne.symm hx) j y (1 : ℂ)]
    exact Finset.prod_eq_zero (Finset.mem_univ t)
      (Matrix.single_apply_of_row_ne (Ne.symm ht) (j t) (y t) (1 : ℂ))

end TruthMines.Core.MeasureTheory.GaugeTheory.SUNSchurWeingarten
