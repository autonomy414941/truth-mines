module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.Rank

/-! Rank factorizations and concatenation with variable column counts. -/

@[expose] public noncomputable section

open scoped Classical
open Finset Matrix
namespace TruthMines.PairedTrees

open scoped ComplexOrder

variable {A B : Type} [Fintype B]

theorem injective_of_full {X : Matrix A B ℂ} (h : Fintype.card B ≤ X.rank) :
    Function.Injective X.mulVec := by
  have he := X.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card] at he
  change Fintype.card B ≤ Module.finrank ℂ X.mulVecLin.range at h
  have hk : Module.finrank ℂ X.mulVecLin.ker = 0 := by omega
  exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp hk)

/-- Both sides of a block factorization use precisely its active directions. -/
theorem rank_factors (D : Matrix A B ℂ) :
    ∃ (L : Matrix A (Fin D.rank) ℂ) (R : Matrix B (Fin D.rank) ℂ),
      Function.Injective L.mulVec ∧ Function.Injective R.mulVec ∧ L * Rᴴ = D := by
  let f := D.mulVecLin
  let e : f.range ≃ₗ[ℂ] Fin D.rank → ℂ := (Module.finBasis ℂ f.range).equivFun
  let L := LinearMap.toMatrix' (f.range.subtype.comp e.symm.toLinearMap)
  let N := LinearMap.toMatrix' (e.toLinearMap.comp f.rangeRestrict)
  have he : L * N = D := by
    apply Matrix.mulVec_injective
    funext x
    rw [← mulVec_mulVec]
    simp only [L, N, LinearMap.toMatrix'_mulVec, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply]
    rfl
  refine ⟨L, Nᴴ, injective_of_full ?_, injective_of_full ?_, by rw [conjTranspose_conjTranspose, he]⟩
  · rw [Fintype.card_fin]
    exact (show D.rank = (L * N).rank from congrArg Matrix.rank he.symm).le.trans
      (rank_mul_le_left _ _)
  · rw [Fintype.card_fin, rank_conjTranspose]
    exact (show D.rank = (L * N).rank from congrArg Matrix.rank he.symm).le.trans
      (rank_mul_le_right _ _)

/-- A generator with one of its two orientations. -/
abbrev Letter (T : Type) := Bool × T

variable {T : Type}

/-- Reversal leaves the port index set unchanged. -/
abbrev rev (s : Letter T) : Letter T := (!s.1, s.2)

@[simp] theorem rev_rev (s : Letter T) : rev (rev s) = s := by simp [rev]

theorem sum_letters [Fintype T] {C : Type} [AddCommMonoid C] (f : Letter T → C) :
    ∑ s, f s = ∑ t, (f (false, t) + f (true, t)) := by
  rw [Fintype.sum_prod_type, Fintype.sum_bool, Finset.sum_add_distrib, add_comm]

variable {K : T → Type} [Fintype T] [∀ t, Fintype (K t)]

def pack (X : (s : Letter T) → Matrix A (K s.2) ℂ) :
    Matrix A (Σ s : Letter T, K s.2) ℂ :=
  Matrix.of fun i j => X j.1 i j.2

omit [Fintype B] in
theorem pack_mul (X : (s : Letter T) → Matrix A (K s.2) ℂ)
    (Y : (s : Letter T) → Matrix B (K s.2) ℂ) :
    pack X * (pack Y)ᴴ = ∑ s, X s * (Y s)ᴴ := by
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_sigma, Matrix.sum_apply]
  rfl

theorem card_ports :
    Fintype.card (Σ s : Letter T, K s.2) = 2 * ∑ t, Fintype.card (K t) := by
  rw [Fintype.card_sigma, sum_letters, two_mul, Finset.sum_add_distrib]

/-- A basis of the column span, with coordinates for every oriented block. -/
theorem pack_basis (X : (s : Letter T) → Matrix A (K s.2) ℂ) :
    ∃ Q : Matrix A (Fin (pack X).rank) ℂ, Function.Injective Q.mulVec ∧
      ∀ s : Letter T, ∃ C : Matrix (Fin (pack X).rank) (K s.2) ℂ, Q * C = X s := by
  obtain ⟨Q, R, hq, _, he⟩ := rank_factors (pack X)
  refine ⟨Q, hq, fun s => ⟨Matrix.of fun i j => Rᴴ i ⟨s, j⟩, ?_⟩⟩
  ext i j
  exact congrArg (fun M => M i ⟨s, j⟩) he

end TruthMines.PairedTrees
