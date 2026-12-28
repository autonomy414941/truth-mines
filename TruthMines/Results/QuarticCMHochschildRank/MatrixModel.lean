module

public import TruthMines.Results.QuarticCMHochschildRank.Statement.MatrixModel
public import TruthMines.Results.QuarticCMHochschildRank.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Two-Place `36`-Dimensional Algebra Operations and Galois-Conjugacy Rank Lemmas

Re-exports the definitions from `Statement/MatrixModel.lean` together with `placeMulCoeff`,
`twoPlaceCup`, `twoPlaceCh`, and the Galois-conjugacy lemmas (`map_hankel`, `map_block`,
`onto_map`, `both_full`, `maximal_of_full`).
-/

@[expose] public section
noncomputable section

namespace TruthMines.QuarticCMHochschildRank

open Matrix
open scoped BigOperators

section TwoPlaceAlgebraAndMatrices

variable {K : Type*} [Field K]

/-- Structure constants of the single-place `6`-dimensional subalgebra `K[θ, w]/(θ⁵, θ w, w² - u θ⁴)`. -/
def placeMulCoeff (u : K) (i j k : Place) : K :=
  if i = 0 then if j = k then 1 else 0
  else if j = 0 then if i = k then 1 else 0
  else if i = 5 ∧ j = 5 ∧ k = 4 then u
  else if k.val ≤ 4 ∧ i.val + j.val = k.val then 1 else 0

/-- Cup / exterior product on `TwoPlaceCoh K`. -/
def twoPlaceCup (u v : K) (f g : TwoPlaceCoh K) : TwoPlaceCoh K := fun i j =>
  ∑ a : Place, ∑ b : Place, ∑ c : Place, ∑ d : Place,
    f a b * g c d * placeMulCoeff u a c i * placeMulCoeff v b d j

/-- Degree-`(k, k)` component of the two-place character in `TwoPlaceCoh K`. -/
def twoPlaceCh (e : Entry K) (k : ℕ) : TwoPlaceCoh K := fun i j =>
  if hi : i.val < 5 then
    if hj : j.val < 5 then
      if i.val + j.val = k then
        e ⟨i.val, hi⟩ ⟨j.val, hj⟩ / ((i.val.factorial : K) * (j.val.factorial : K))
      else 0
    else if i = 0 ∧ k = 2 then 1 else 0
  else if j = 0 ∧ k = 2 then 1 else 0

theorem map_hankel (σ : K ≃+* K) (e : Entry K)
    (he : ∀ i j, σ (e i j) = e j i) :
    (hankel e).map σ = hankel e.transpose := by
  ext i j
  exact he _ _

theorem map_block (σ : K ≃+* K) (u : K) (e : Entry K)
    (he : ∀ i j, σ (e i j) = e j i) :
    (kernelMatrix u e).map σ = kernelMatrix (σ u) e.transpose := by
  ext i j
  rcases j with j | j
  · fin_cases i <;> fin_cases j <;>
      simp [kernelMatrix, kernelBase, he, map_ofNat]
  · rcases j with j | j <;> fin_cases i <;>
      simp [kernelMatrix, mixCol, hankel, he]

theorem onto_map {I J : Type*} [Fintype J] (σ : K ≃+* K) (M : Matrix I J K)
    (hM : Function.Surjective M.mulVec) :
    Function.Surjective (M.map σ).mulVec := by
  intro y
  obtain ⟨v, hv⟩ := hM (σ.symm ∘ y)
  refine ⟨σ ∘ v, ?_⟩
  funext i
  have h := σ.toRingHom.map_mulVec M v i
  rw [hv] at h
  change σ (σ.symm (y i)) = (M.map σ *ᵥ (σ ∘ v)) i at h
  rw [σ.apply_symm_apply] at h
  exact h.symm

theorem both_full {I J : Type*} [Fintype I] [Fintype J] (σ : K ≃+* K)
    {M N : Matrix I J K} (he : M.map σ = N) :
    M.rank = Fintype.card I ↔ N.rank = Fintype.card I := by
  rw [← Matrix.mulVec_surjective_iff_rank_eq_card, ← Matrix.mulVec_surjective_iff_rank_eq_card]
  subst N
  refine ⟨onto_map σ M, fun h => ?_⟩
  have q := onto_map σ.symm (M.map σ) h
  have e : (M.map σ).map σ.symm = M := by ext; simp
  rwa [e] at q

theorem maximal_of_full (σ : K ≃+* K) (u : K) (e : Entry K)
    (he : ∀ i j, σ (e i j) = e j i) (hm : hasMix e)
    (hh : (hankel e).rank = 2) (hk : (kernelMatrix u e).rank = 4) :
    contractionNumber u (σ u) e = 112 := by
  have hh' := both_full σ (map_hankel σ e he)
  have hk' := both_full σ (map_block σ u e he)
  rw [Fintype.card_fin] at hh' hk'
  rw [contractionNumber, ite_eq_left hm, hh, hh'.mp hh, hk, hk'.mp hk]

end TwoPlaceAlgebraAndMatrices

end TruthMines.QuarticCMHochschildRank
