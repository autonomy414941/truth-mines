/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.FieldTheory.C1.WeightedSystems

/-! The variable-degree homogeneous-system version of the
Tsen--Lang rational and algebraic extension steps. -/

@[expose] public noncomputable section

open scoped Polynomial RatFunc
open MvPolynomial

namespace TruthMines.Core.FieldTheory.C1

set_option backward.isDefEq.respectTransparency false
universe u v
variable {K : Type u} [Field K]

/-- Rational extension raises the index of the weighted
homogeneous-system property by one. Different equation degrees
give exactly the weighted coefficient count. -/
theorem HasWeightedCi.ratFunc {i : ℕ} (hK : HasWeightedCi K i) :
    HasWeightedCi (RatFunc K) (i+1) := by
  classical
  intro n r d hd hn f hf
  choose b g hb hg hclear using fun j : Fin r => exists_clear_homogeneous_ratFunc (f j) (hf j)
  let R := Finset.univ.sup (fun j : Fin r => (g j).support.sup (fun m => ((g j).coeff m).natDegree))
  have hR (j : Fin r) (m : Fin n →₀ ℕ) (hm : m ∈ (g j).support) :
      ((g j).coeff m).natDegree ≤ R :=
    (Finset.le_sup (f := fun m => ((g j).coeff m).natDegree) hm).trans
      (Finset.le_sup (f := fun j : Fin r => (g j).support.sup (fun m => ((g j).coeff m).natDegree)) (Finset.mem_univ j))
  let W := ∑ j, d j ^ i
  let N := (R+1)*W
  let D (j : Fin r) := d j*N+R
  let q (j : Fin r) := parameterizedForm N (g j)
  let V := Fin n × Fin (N+1)
  let J := Σ j : Fin r, Fin (D j+1)
  have hdeg (j : Fin r) : (q j).natDegree ≤ D j :=
    parameterizedForm_natDegree_le N (hg j) (hR j)
  have hcount : (∑ a : J, d a.1 ^ i) < Fintype.card V := by
    simp only [J,V,Fintype.sum_sigma,Fintype.card_prod,Fintype.card_fin,
      Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    let S := ∑ j, d j^(i+1)
    have hsum : (∑ j, (D j+1)*d j^i) = S*N+N := by
      calc
        _ = ∑ j, (d j^(i+1)*N+(R+1)*d j^i) := by
          apply Finset.sum_congr rfl
          intro j _
          dsimp [D]
          rw [pow_succ]
          ring
        _ = _ := by
          rw [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum]
    change (∑ j, (D j+1)*d j^i) < n*(N+1)
    rw [hsum]
    calc
      S*N+N = (S+1)*N := by ring
      _ < (S+1)*(N+1) := Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) (by omega)
      _ ≤ n*(N+1) := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hn)
  have hh (a : J) : ((q a.1).coeff a.2).IsHomogeneous (d a.1) :=
    parameterizedForm_coeff_homogeneous N (hg a.1) a.2
  obtain ⟨c,hc,hcz⟩ := hK.exists_common_zero (fun a : J => d a.1) (fun a => hd a.1) hcount
    (fun a : J => (q a.1).coeff a.2) hh
  have hqzero (j : Fin r) : (q j).map (MvPolynomial.eval c) = 0 := by
    ext k
    rw [Polynomial.coeff_map,Polynomial.coeff_zero]
    by_cases hk : k ≤ D j
    · exact hcz ⟨j,⟨k,Nat.lt_succ_of_le hk⟩⟩
    · have he := Polynomial.coeff_eq_zero_of_natDegree_lt ((hdeg j).trans_lt (Nat.lt_of_not_ge hk))
      rw [he,map_zero]
  let y := evaluatedCoordinate N c
  have hy (j : Fin r) : MvPolynomial.eval y (g j) = 0 := by
    rw [← parameterizedForm_eval]
    exact hqzero j
  let x : Fin n → RatFunc K := (algebraMap K[X] (RatFunc K)) ∘ y
  refine ⟨x,?_ ,?_⟩
  · intro hx
    apply hc
    funext p
    have hy0 : y p.1 = 0 := by
      apply (IsFractionRing.injective K[X] (RatFunc K))
      simpa [x,Function.comp_apply] using congrFun hx p.1
    have he := evaluatedCoordinate_coeff N c p.1 p.2
    rw [show evaluatedCoordinate N c p.1 = y p.1 by rfl,hy0,Polynomial.coeff_zero] at he
    exact he.symm
  · intro j
    have he : (MvPolynomial.eval x)
        (MvPolynomial.map (algebraMap K[X] (RatFunc K)) (g j)) = 0 := by
      rw [MvPolynomial.eval_map]
      change MvPolynomial.eval₂ _ ((algebraMap K[X] (RatFunc K)) ∘ y) (g j) = 0
      rw [← MvPolynomial.eval₂_comp,hy j,map_zero]
    rw [hclear j,map_mul,MvPolynomial.eval_C] at he
    exact (mul_eq_zero.mp he).resolve_left
      ((map_ne_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))).2 (hb j))

variable {L : Type v} [Field L] [Algebra K L]

/-- Finite field extensions preserve the weighted homogeneous-system
property: the degree of each equation is unchanged, while the
numbers of coordinates and component equations both multiply by
the actual extension degree. -/
theorem HasWeightedCi.finiteExtension {i : ℕ} (hK : HasWeightedCi K i) [FiniteDimensional K L] :
    HasWeightedCi L i := by
  classical
  intro n r d hd hn f hf
  let m := Module.finrank K L
  let b := Module.finBasis K L
  let V := Fin n × Fin m
  let y (j : Fin n) : MvPolynomial V L := ∑ a : Fin m, C (b a) * X (j,a)
  let q (j : Fin r) := bind₁ y (f j)
  have hyh (j : Fin n) : (y j).IsHomogeneous 1 := by
    apply IsHomogeneous.sum
    intro a _
    exact isHomogeneous_C_mul_X _ _
  have hq (j : Fin r) : (q j).IsHomogeneous (d j) := by
    simpa only [one_mul,MvPolynomial.aeval_eq_bind₁] using (hf j).aeval y hyh
  have hc : (∑ a : Fin r × Fin m, d a.1 ^ i) < Fintype.card V := by
    rw [Fintype.sum_prod_type]
    simp only [V,Fintype.card_prod,Fintype.card_fin,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    rw [← Finset.mul_sum,Nat.mul_comm n m]
    exact Nat.mul_lt_mul_of_pos_left hn Module.finrank_pos
  obtain ⟨c,hc,hcz⟩ := hK.exists_common_zero (fun a : Fin r × Fin m => d a.1) (fun a => hd a.1) hc
    (fun a => coordinatePolynomial b a.2 (q a.1)) (fun a => coordinatePolynomial_homogeneous b a.2 (hq a.1))
  have hqz (j : Fin r) : eval (algebraMap K L ∘ c) (q j) = 0 := by
    apply b.equivFun.injective
    funext a
    rw [← coordinatePolynomial_eval,map_zero,Pi.zero_apply]
    exact hcz (j,a)
  let z (j : Fin n) : L := b.equivFun.symm (fun a => c (j,a))
  have hy (j : Fin n) : eval (algebraMap K L ∘ c) (y j) = z j := by
    simp [y,z,Module.Basis.equivFun_symm_apply,Algebra.smul_def,mul_comm]
    apply Finset.sum_congr rfl
    intro a _
    rw [MvPolynomial.eval_C]
  refine ⟨z,?_ ,?_⟩
  · intro hz
    apply hc
    funext p
    have he := congrArg b.equivFun (congrFun hz p.1)
    change b.equivFun (b.equivFun.symm (fun j => c (p.1,j))) = b.equivFun 0 at he
    rw [LinearEquiv.apply_symm_apply,map_zero] at he
    exact congrFun he p.2
  · intro j
    have h := hqz j
    change eval₂Hom (RingHom.id L) (algebraMap K L ∘ c) (bind₁ y (f j)) = 0 at h
    rw [eval₂Hom_bind₁] at h
    change eval (fun k => eval (algebraMap K L ∘ c) (y k)) (f j) = 0 at h
    rwa [funext hy] at h

/-- Arbitrary algebraic extensions preserve weighted diophantine
dimension by descending the finite union of all equation coefficients. -/
theorem HasWeightedCi.algebraicExtension {i : ℕ} (hK : HasWeightedCi K i)
    [Algebra.IsAlgebraic K L] : HasWeightedCi L i := by
  classical
  intro n r d hd hn f hf
  let T : Finset L := Finset.univ.biUnion (fun j => (f j).coeffs)
  let S := IntermediateField.adjoin K (T : Set L)
  letI : Finite (T : Set L) := Finite.of_fintype _
  letI : FiniteDimensional K S := IntermediateField.finiteDimensional_adjoin
    (fun x _ => Algebra.IsIntegral.isIntegral x)
  have he (j : Fin r) : f j ∈ Set.range (MvPolynomial.map (algebraMap S L)) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro z hz
    have hT : z ∈ (T : Set L) := Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ j,hz⟩
    exact ⟨⟨z,IntermediateField.subset_adjoin K _ hT⟩,rfl⟩
  choose g hg using he
  have hgh (j : Fin r) : (g j).IsHomogeneous (d j) := by
    intro m hm
    apply hf j
    rw [← hg j,MvPolynomial.coeff_map]
    exact (map_ne_zero_iff _ (algebraMap S L).injective).2 hm
  obtain ⟨x,hx,hxz⟩ := (hK.finiteExtension (L := S)) n r d hd hn g hgh
  refine ⟨algebraMap S L ∘ x,?_ ,?_⟩
  · intro hh
    apply hx
    funext j
    apply (algebraMap S L).injective
    simpa using congrFun hh j
  · intro j
    have hh := congrArg (algebraMap S L) (hxz j)
    rwa [MvPolynomial.map_eval,hg j,map_zero] at hh

end TruthMines.Core.FieldTheory.C1
