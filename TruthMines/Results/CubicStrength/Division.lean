module

public import TruthMines.Results.CubicStrength.Cubic
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Division of a cubic by the linear equations of any subspace on which it
vanishes. Use a linear section of the quotient map and telescope the three factors. -/

open Finset Module MvPolynomial TruthMines.Core.Algebra.TensorStrength

namespace TruthMines.Results.CubicStrength

noncomputable section

variable {ι : Type} [Fintype ι] {K : Type} [Field K]

def linear (f : (ι → K) →ₗ[K] K) : MvPolynomial ι K :=
  ∑ j, C (f (Pi.basisFun K ι j)) * X j

theorem linear_homogeneous (f : (ι → K) →ₗ[K] K) : (linear f).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ fun j _ => (isHomogeneous_X K j).C_mul _

theorem reconstruct (x : ι → K) : ∑ j, x j • Pi.basisFun K ι j = x := by
  simpa only [Pi.basisFun_equivFun, LinearEquiv.refl_symm, LinearEquiv.refl_apply] using
    ((Pi.basisFun K ι).equivFun_symm_apply x).symm

theorem eval_linear (x : ι → K) (f : (ι → K) →ₗ[K] K) : eval x (linear f) = f x := by
  have he := congrArg f (reconstruct x)
  simp only [map_sum, map_smul, smul_eq_mul] at he
  rw [← he]
  simp [linear, mul_comm]

variable {r : ℕ}

theorem difference (a : (ι → K) →ₗ[K] (Fin r → K)) (s : (Fin r → K) →ₗ[K] (ι → K))
    {P : MvPolynomial ι K} (h : P.IsHomogeneous 3) :
    ∃ Q : Fin r → MvPolynomial ι K, (∀ i, (Q i).IsHomogeneous 2) ∧
      ∀ x, eval x P - eval (x - s (a x)) P = ∑ i, a x i * eval x (Q i) := by
  let q := LinearMap.id - s.comp a
  let L (j : ι) := linear ((LinearMap.proj j).comp q)
  have he (j : ι) (x : ι → K) : eval x (L j) = x j - s (a x) j := eval_linear _ _
  let v (i : Fin r) := s (Pi.basisFun K (Fin r) i)
  have hv (x : ι → K) (j : ι) : ∑ i, a x i * v i j = s (a x) j := by
    have hh := congrArg s (reconstruct (a x))
    simp only [map_sum, map_smul] at hh
    simpa only [v, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hh j
  refine cubic_induction (q := fun F => ∃ Q : Fin r → MvPolynomial ι K,
    (∀ i, (Q i).IsHomogeneous 2) ∧ ∀ x, eval x F - eval (x - s (a x)) F =
      ∑ i, a x i * eval x (Q i)) h ?_ ?_ ?_
  · exact ⟨0,fun _ => isHomogeneous_zero _ _ _,by simp⟩
  · rintro F G ⟨Q,hQ,hF⟩ ⟨R,hR,hG⟩
    refine ⟨Q+R,fun i => (hQ i).add (hR i),fun x => ?_⟩
    simp only [Pi.add_apply, map_add, mul_add, sum_add_distrib, ← hF, ← hG]
    ring
  · intro c j k l
    refine ⟨fun i => C c * (C (v i j) * (X k * X l) +
      C (v i k) * (L j * X l) + C (v i l) * (L j * L k)), ?_, ?_⟩
    · intro i
      have hl (u : ι) : (L u).IsHomogeneous 1 := linear_homogeneous _
      exact (((((isHomogeneous_X K k).mul (isHomogeneous_X K l)).C_mul _).add
        (((hl j).mul (isHomogeneous_X K l)).C_mul _)).add (((hl j).mul (hl k)).C_mul _)).C_mul _
    · intro x
      simp only [map_mul, map_add, eval_X, eval_C, Pi.sub_apply, he]
      have hh (i : Fin r) (u w : K) (j : ι) :
          a x i * (c * (v i j * (u*w))) = c * ((a x i * v i j) * (u*w)) := by ring
      simp only [mul_add, hh, sum_add_distrib, ← mul_sum, ← sum_mul, hv]
      ring

theorem split_of_zero {p : ℕ} [CharP K p] (hp : 3 < p) {P : MvPolynomial ι K}
    (h : P.IsHomogeneous 3) (U : Submodule K (ι → K)) (hu : ∀ x ∈ U, eval x P = 0) :
    Splits P (codim U) := by
  let V := (ι → K) ⧸ U
  have he : codim U = finrank K V := by
    have := U.finrank_quotient_add_finrank
    rw [finrank_pi] at this
    unfold codim V
    omega
  rw [he]
  let e := (finBasis K V).equivFun
  let a := e.toLinearMap.comp U.mkQ
  obtain ⟨s,hs⟩ := a.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (e.surjective.comp U.mkQ_surjective))
  have hz (x : ι → K) : x - s (a x) ∈ U := by
    apply (Submodule.Quotient.mk_eq_zero U).mp
    change U.mkQ _ = 0
    apply e.injective
    rw [map_zero, map_sub, map_sub, sub_eq_zero]
    exact (LinearMap.congr_fun hs (a x)).symm
  obtain ⟨Q,hQ,hq⟩ := difference a s h
  let L (i) := linear ((LinearMap.proj i).comp a)
  have hl (i) : (L i).IsHomogeneous 1 := linear_homogeneous _
  refine ⟨L,Q,fun i => ⟨hl i,hQ i⟩,?_⟩
  apply h.funext_of_le_card (IsHomogeneous.sum _ _ _ fun i _ => (hl i).mul (hQ i)) _
    (card_three hp)
  intro x
  have hh := hq x
  rw [hu _ (hz x), sub_zero] at hh
  simp only [L, map_sum, map_mul, eval_linear]
  exact hh

end
end TruthMines.Results.CubicStrength
