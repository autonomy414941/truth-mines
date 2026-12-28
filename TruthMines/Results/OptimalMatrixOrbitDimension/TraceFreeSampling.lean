module

public import TruthMines.Results.OptimalMatrixOrbitDimension.HermitianDirections

/-! # Sampling disjoint diagonal and upper-triangular entries in Hilbert–Schmidt norm -/

@[expose] public section

open WithLp
open scoped BigOperators InnerProductSpace ComplexConjugate
namespace TruthMines.Results.OptimalMatrixOrbitDimension

variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} {J : Type*} [Fintype J]

noncomputable def modelAtom (b : OrthonormalBasis J ℝ 𝕜) (a : TraceAtom n J) :
    SquareSpace 𝕜 (n+1) := rowProjector (posDirection b a)-rowProjector (negDirection b a)

open Classical in
theorem modelAtom_diag (b : OrthonormalBasis J ℝ 𝕜) (a : TraceAtom n J) (k : Fin n) :
    modelAtom b a (k.castSucc,k.castSucc) = if a = Sum.inl k then 1 else 0 := by
  classical
  cases a with
  | inl i =>
    by_cases hik : i=k <;>
      simp [modelAtom,posDirection,negDirection,axis,rowProjector,PiLp.sub_apply,PiLp.single_apply,
        hik,Ne.symm,Fin.castSucc_ne_last]
  | inr w =>
    obtain ⟨p,j⟩ := w
    simp only [modelAtom,posDirection,negDirection,Sum.elim_inr,bisector_projectors_diff]
    simp only [rowCross,PiLp.toLp_apply,phaseAxis,axis,PiLp.smul_apply,smul_eq_mul,
      PiLp.single_apply,Sum.inr_ne_inl,ite_false]
    split_ifs <;> simp_all
    grind [p.property.ne]

theorem modelAtom_upper (b : OrthonormalBasis J ℝ 𝕜) (a : TraceAtom n J) (q : Upper (n+1)) :
    modelAtom b a q.val = Sum.elim (fun _ => (0:𝕜))
      (fun (p : Upper (n+1) × J) => if p.1=q then b p.2 else 0) a := by
  classical
  cases a with
  | inl i =>
    simp only [modelAtom,posDirection,negDirection,Sum.elim_inl,rowProjector,
      PiLp.sub_apply,axis,PiLp.single_apply]
    split_ifs <;> simp_all <;> grind [q.property.ne]
  | inr w =>
    obtain ⟨p,j⟩ := w
    simp only [modelAtom,posDirection,negDirection,Sum.elim_inr,bisector_projectors_diff]
    simp only [rowCross,PiLp.toLp_apply,phaseAxis,axis,PiLp.smul_apply,smul_eq_mul,
      PiLp.single_apply]
    have hap := p.property
    have haq := q.property
    by_cases he : p=q
    · subst q
      simp [hap.ne,hap.ne.symm]
    · have hs : ¬(p.val.1=q.val.1 ∧ p.val.2=q.val.2) := by
        rintro ⟨hh,kk⟩
        exact he (Subtype.ext (Prod.ext hh kk))
      have hr : ¬(p.val.1=q.val.2 ∧ p.val.2=q.val.1) := by
        rintro ⟨hh,kk⟩
        rw [hh,kk] at hap
        exact hap.not_gt haq
      simp only [he,ite_false]
      split_ifs <;>
        simp only [map_zero,map_one,mul_zero,zero_mul,mul_one,one_mul,zero_add,add_zero] <;>
        grind

theorem model_synthesis_diag (b : OrthonormalBasis J ℝ 𝕜) (x : TraceAtom n J → ℝ)
    (k : Fin n) : (∑ a, x a • modelAtom b a) (k.castSucc,k.castSucc)=(x (.inl k):𝕜) := by
  classical
  simp only [WithLp.ofLp_sum,Finset.sum_apply,PiLp.smul_apply,modelAtom_diag]
  simp [smul_ite,RCLike.real_smul_eq_coe_mul]

theorem model_synthesis_upper (b : OrthonormalBasis J ℝ 𝕜) (x : TraceAtom n J → ℝ)
    (p : Upper (n+1)) : (∑ a, x a • modelAtom b a) p.val = ∑ j, x (.inr (p,j)) • b j := by
  classical
  have hh : (∑ a, x a • modelAtom b a) p.val = ∑ a, x a • (modelAtom b a p.val) := by
    simp only [WithLp.ofLp_sum,Finset.sum_apply,PiLp.smul_apply]
  rw [hh]
  simp_rw [modelAtom_upper b _ p]
  simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,smul_zero,Finset.sum_const_zero,
    zero_add,Fintype.sum_prod_type,smul_ite]
  simp [Finset.sum_ite_irrel]

def sampleEntry : Fin n ⊕ Upper (n+1) ↪ Fin (n+1) × Fin (n+1) where
  toFun := Sum.elim (fun i => (i.castSucc,i.castSucc)) Subtype.val
  inj' := by
    rintro (i|p) (j|q) h
    · change (i.castSucc,i.castSucc)=(j.castSucc,j.castSucc) at h
      exact congrArg Sum.inl (Fin.castSucc_injective _ (congrArg Prod.fst h))
    · change (i.castSucc,i.castSucc)=q.val at h
      exfalso; have := q.property; rw [← h] at this; exact lt_irrefl _ this
    · change p.val=(j.castSucc,j.castSucc) at h
      exfalso; have := p.property; rw [h] at this; exact lt_irrefl _ this
    · exact congrArg Sum.inr (Subtype.ext h)

theorem model_frame (b : OrthonormalBasis J ℝ 𝕜) (x : TraceAtom n J → ℝ) :
    ∑ a, (x a)^2 ≤ ‖∑ a, x a • modelAtom b a‖^2 := by
  classical
  let V := ∑ a, x a • modelAtom b a
  have hb (p : Upper (n+1)) : ‖V p.val‖^2 = ∑ j, (x (.inr (p,j)))^2 := by
    rw [show V p.val=∑ j, x (.inr (p,j)) • b j from model_synthesis_upper b x p]
    rw [← b.repr.norm_map, map_sum]
    simp [OrthonormalBasis.repr_self,PiLp.norm_sq_eq_of_L2,WithLp.ofLp_sum,
      Finset.sum_apply,Real.norm_eq_abs,Pi.single_apply,mul_ite]
  have hd (i : Fin n) : ‖V (i.castSucc,i.castSucc)‖^2=(x (.inl i))^2 := by
    rw [show V (i.castSucc,i.castSucc)=(x (.inl i):𝕜) from model_synthesis_diag b x i,
      RCLike.norm_ofReal,sq_abs]
  have hsum : ∑ a, (x a)^2 = ∑ i : Fin n ⊕ Upper (n+1), ‖V (sampleEntry i)‖^2 := by
    rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_prod_type]
    simp only [sampleEntry,Function.Embedding.coeFn_mk,Sum.elim_inl,Sum.elim_inr,hd,hb]
  rw [hsum,← Finset.sum_map (f:=fun p => ‖V p‖^2)]
  change _ ≤ ‖V‖^2
  rw [PiLp.norm_sq_eq_of_L2]
  apply Finset.sum_le_univ_sum_of_nonneg
  intro _; positivity

end TruthMines.Results.OptimalMatrixOrbitDimension
