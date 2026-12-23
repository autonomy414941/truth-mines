module


public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.SchwingerOSII
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Finset.Sort
public import Mathlib.Tactic

@[expose] public section

noncomputable section
open Set Filter Module Submodule Polynomial
open scoped BigOperators Topology InnerProductSpace RealInnerProductSpace
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger

namespace OSWDistinctEuclideanChart
set_option maxHeartbeats 500000

private def M := Euclidean4
private def e₀ : Euclidean4 := EuclideanSpace.single 0 1
private def e₁ : Euclidean4 := EuclideanSpace.single 1 1

private theorem e₀_norm : ‖e₀‖=1 := by simp [e₀,EuclideanSpace.single,PiLp.norm_single]
private theorem e₁_norm : ‖e₁‖=1 := by simp [e₁,EuclideanSpace.single,PiLp.norm_single]
private theorem e₀_inner (X : Euclidean4) : inner ℝ e₀ X=X 0 := by
  simp [e₀,EuclideanSpace.inner_single_left]
private theorem e₁_inner_e₀ : inner ℝ e₁ e₀=0 := by
  simp [e₀,e₁,EuclideanSpace.inner_single_left,EuclideanSpace.single]

private def refl (v : Euclidean4) : Euclidean4≃ₗᵢ[ℝ]Euclidean4 := ((ℝ∙v)ᗮ).reflection

private theorem refl_apply (v x : Euclidean4) :
    refl v x=x-(2*(inner ℝ v x/‖v‖^2))•v := by
  unfold refl
  rw [reflection_orthogonal_apply,reflection_singleton_apply,neg_sub,mul_smul,two_smul ℕ,two_smul ℝ]
  rfl

private theorem refl_det (v : Euclidean4) (hv : v≠0) : LinearMap.det (refl v).toLinearMap = -1 := by
  unfold refl
  rw [det_reflection,orthogonal_orthogonal,finrank_span_singleton hv,pow_one]

private theorem direction_to_time (v : Euclidean4) (hv : ‖v‖=1) :
    ∃ R : Euclidean4≃ₗᵢ[ℝ]Euclidean4,
      LinearMap.det R.toLinearMap=1 ∧ ∀ X : Euclidean4,R X 0=inner ℝ v X := by
  by_cases hv0 : v=e₀
  · exact ⟨LinearIsometryEquiv.refl ℝ _, by simp,fun X=>by rw [hv0,e₀_inner];rfl⟩
  let w := v-e₀
  have hw : w≠0 := sub_ne_zero.mpr hv0
  let R := (refl w).trans (refl e₁)
  have he1 : e₁≠0 := by intro e; have h := e₁_norm; rw [e,norm_zero] at h; exact zero_ne_one h
  have hDet : LinearMap.det R.toLinearMap=1 := by
    change LinearMap.det ((refl e₁).toLinearMap.comp (refl w).toLinearMap)=1
    rw [LinearMap.det_comp,refl_det w hw,refl_det e₁ he1]
    norm_num
  have hW : refl w v=e₀ := by
    rw [refl_apply]
    have hD : ‖w‖^2=2*(inner ℝ w v) := by
      rw [←real_inner_self_eq_norm_sq]
      simp only [w,inner_sub_left,inner_sub_right,real_inner_comm v e₀,
        real_inner_self_eq_norm_sq,hv,e₀_norm]
      ring
    have hN : ‖w‖^2≠0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hw)
    have he : 2*(inner ℝ w v / ‖w‖^2)=1 := by field_simp; exact hD.symm
    rw [he,one_smul]
    dsimp [w]
    abel
  have hR : R v=e₀ := by
    change refl e₁ (refl w v)=e₀
    rw [hW,refl_apply,e₁_inner_e₀]
    simp
  refine ⟨R,hDet,fun X=>?_⟩
  rw [←e₀_inner,←hR,LinearIsometryEquiv.inner_map_map]

private def curveDirection (t : ℝ) : Euclidean4 := WithLp.toLp 2 (fun j : Fin 4=>t^j.val)

private def separationPolynomial (d : Euclidean4) : ℝ[X] := ∑ i : Fin 4,C (d i) * X^i.val

private theorem separationPolynomial_coeff (d : Euclidean4) (j : Fin 4) :
    (separationPolynomial d).coeff j.val=d j := by
  simp only [separationPolynomial,Polynomial.finsetSum_coeff,coeff_C_mul_X_pow]
  have H (i : Fin 4) : (j.val=i.val) ↔ j=i := Fin.ext_iff.symm
  simp [H]

private theorem separationPolynomial_ne_zero {d : Euclidean4} (hd : d≠0) :
    separationPolynomial d≠0 := by
  intro h
  apply hd
  ext j
  have e := congrArg (fun p : ℝ[X]=>p.coeff j.val) h
  rwa [separationPolynomial_coeff,coeff_zero] at e

private theorem separationPolynomial_eval (d : Euclidean4) (t : ℝ) :
    (separationPolynomial d).eval t=inner ℝ (curveDirection t) d := by
  unfold separationPolynomial
  rw [Polynomial.eval_finset_sum,PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X]
  change d i*t^i.val=inner ℝ (t^i.val:ℝ) (d i)
  simp [Real.inner_apply,mul_comm]

private theorem generic_time_direction {n : ℕ} (X : Fin n→Euclidean4) (hX : Function.Injective X) :
    ∃ v : Euclidean4, ‖v‖=1 ∧ Function.Injective (fun i=>inner ℝ v (X i)) := by
  classical
  let I := {ij : Fin n×Fin n // ij.1≠ij.2}
  let E (ij : I) : Set ℝ := {t | (separationPolynomial (X ij.val.1-X ij.val.2)).IsRoot t}
  have hE (ij : I) : (E ij).Finite :=
    Polynomial.finite_setOfPred_isRoot (separationPolynomial_ne_zero
      (sub_ne_zero.mpr (fun h => ij.property (hX h))))
  obtain ⟨t,ht⟩ := (Set.finite_iUnion hE).exists_notMem
  let u := curveDirection t
  have hu : u≠0 := by
    intro h
    have e := congrArg (fun z : Euclidean4=>z 0) h
    change t^0=0 at e
    norm_num at e
  let v := ‖u‖⁻¹ • u
  have hv : ‖v‖=1 := by
    simp only [v,norm_smul,Real.norm_eq_abs,abs_inv,abs_norm,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]
  refine ⟨v,hv,?_⟩
  intro i j e
  by_contra h
  have hEq : inner ℝ u (X i-X j)=0 := by
    simp only [v,real_inner_smul_left] at e
    have e' := mul_left_cancel₀ (inv_ne_zero (norm_ne_zero_iff.mpr hu)) e
    simp [inner_sub_right,e']
  exact ht (mem_iUnion.2 ⟨⟨(i,j),h⟩,show (separationPolynomial (X i-X j)).eval t=0 by
    rw [separationPolynomial_eval]; exact hEq⟩)

/-- Distinct Euclidean slots always admit a proper rotation and a
permutation into a genuinely strictly ordered chart. No generic
configuration exception is left in this local chart statement. -/
theorem exists_ordered_proper_chart {n : ℕ} (X : Fin n→Euclidean4) (hX : Function.Injective X) :
    ∃ R : Euclidean4≃ₗᵢ[ℝ]Euclidean4, ∃ σ : Equiv.Perm (Fin n),
      LinearMap.det R.toLinearMap=1 ∧ StrictMono (fun i=>R (X (σ i)) 0) := by
  obtain ⟨v,hv,hV⟩ := generic_time_direction X hX
  obtain ⟨R,hR,hRT⟩ := direction_to_time v hv
  let C (i : Fin n) : ℝ := R (X i) 0
  have hC : Function.Injective C := by
    intro i j he
    exact hV (by simpa only [C,hRT] using he)
  let S : Finset ℝ := Finset.univ.image C
  have hS : S.card=n := by
    rw [show S=Finset.univ.image C from rfl,Finset.card_image_of_injective _ hC]
    simp
  let order := S.orderIsoOfFin hS
  let m (i : Fin n) : S := ⟨C i,Finset.mem_image_of_mem C (Finset.mem_univ _)⟩
  have hM : Function.Bijective m := by
    constructor
    · intro i j he
      exact hC (congrArg Subtype.val he)
    · intro x
      obtain ⟨i,_,he⟩ := Finset.mem_image.1 x.property
      exact ⟨i,Subtype.ext he⟩
  let M := Equiv.ofBijective m hM
  let σ : Equiv.Perm (Fin n) := order.toEquiv.trans M.symm
  refine ⟨R,σ,hR,?_⟩
  have e (i : Fin n) : C (σ i)=((order i):ℝ) :=
    congrArg Subtype.val (M.apply_symm_apply (order i))
  intro i j hij
  change C (σ i) < C (σ j)
  rw [e,e]
  exact order.strictMono hij

end OSWDistinctEuclideanChart
