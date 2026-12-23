module
public import TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.LogHaarRows
/-! # Exact lower Haar measure of the Godement coordinates -/
@[expose] public section
noncomputable section
open MeasureTheory Matrix Set
open TruthMines.Core.LinearAlgebra TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic.Intertwining
open scoped BigOperators Matrix ENNReal
namespace TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
set_option autoImplicit false
variable {n:ℕ}

def logLowerGroup (hx:(Fin n→ℝ)×UpperCoordinates n):Gn n ℝ:=
  realGLTranspose n ((rawBorelHomeomorph n).symm (expPositive hx.1,hx.2)).val

theorem continuous_expPositive (n:ℕ):Continuous (expPositive (n:=n)):=by
  apply Continuous.subtype_mk
  exact continuous_pi (fun i=>Real.continuous_exp.comp (continuous_apply i))

theorem continuous_logLowerGroup (n:ℕ):Continuous (logLowerGroup (n:=n)):=by
  exact (realGLTranspose n).continuous.comp
    (continuous_subtype_val.comp ((rawBorelHomeomorph n).symm.continuous.comp
      (((continuous_expPositive n).comp continuous_fst).prodMk continuous_snd)))

theorem logLowerGroup_row (p:GodementRows n):
    logLowerGroup (godementRowSplit p)=godementRowGroup p:=by
  let z:=godementRowSplit p
  let B:positiveBorel n:=(rawBorelHomeomorph n).symm (expPositive z.1,z.2)
  have h:(rawBorelHomeomorph n) B=(expPositive z.1,z.2):=(rawBorelHomeomorph n).apply_symm_apply _
  apply Units.ext;ext i j
  change B.val.val j i=(godementRowGroup p).val i j
  rcases lt_trichotomy j i with hji|rfl|hij
  · let q:Unitriangular.UpperIndex n:=⟨(j,i),hji⟩
    have u:=rawBorelHomeomorph_snd n B q
    rw [h] at u
    rw [←u]
    change (p i).2 ⟨j.val,hji⟩=prefixCoefficients i _ _ j
    rw [prefixCoefficients,dite_eq_left (show j.val < i.val from hji)]
  · rw [←rawBorelHomeomorph_fst n B j,h,godementGroup_diag]
    rfl
  · rw [godementGroup_lower p i j hij]
    exact ((mem_positiveBorel_iff n B).mp B.property).1 hij

def logLowerDensity (h:Fin n→ℝ):ℝ:=∏i:Fin n,Real.exp (-((n-1-i.val:ℕ):ℝ)*h i)

private theorem logLower_density_balance (h:Fin n→ℝ):
    (∏i,Real.exp (h i))*((2:ℝ)^n*(∏ i:Fin n,Real.exp (h i)^(n-i.val))⁻¹)=
      (2:ℝ)^n*logLowerDensity h:=by
  let A:=∏i:Fin n,Real.exp (h i)
  let B:=∏i:Fin n,Real.exp (h i)^(n-1-i.val)
  have hA:A≠0:=(Finset.prod_pos (fun i _=>Real.exp_pos _)).ne'
  have hB:B≠0:=(Finset.prod_pos (fun i _=>pow_pos (Real.exp_pos _) _)).ne'
  have H:(∏i:Fin n,Real.exp (h i)^(n-i.val))=B*A:=by
    dsimp only [A,B];rw [←Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl;intro i _
    rw [show n-i.val=(n-1-i.val)+1 from by have:=i.isLt;omega,pow_succ]
  have D:logLowerDensity h=B⁻¹:=by
    unfold logLowerDensity B
    rw [←Finset.prod_inv_distrib]
    apply Finset.prod_congr rfl;intro i _
    rw [neg_mul,Real.exp_neg,Real.exp_nat_mul]
  rw [H,D]
  change A*(2^n*(B*A)⁻¹)=2^n*B⁻¹
  field_simp

/-- Lower-triangular logarithmic Godement rows integrate the actual real
Haar measure, with no free unimodular constant or determinant density. -/
theorem godementHaar_lintegral (f:Gn n ℝ→ℝ≥0∞)(hf:Measurable f)
    (hK:∀(k:orthInGL n)(g:Gn n ℝ),f (k.val*g)=f g):
    (∫⁻g,f g ∂realGLHaar n)=∫⁻p:GodementRows n,
      ENNReal.ofReal ((2:ℝ)^n*godementLowerDensity p)*f (godementRowGroup p):=by
  classical
  let W:=fun h:Fin n→ℝ=>ENNReal.ofReal ((2:ℝ)^n*logLowerDensity h)
  have hm:Measurable W:=by unfold W logLowerDensity;fun_prop
  let Q:=fun z:(Fin n→ℝ)×UpperCoordinates n=>W z.1*f (logLowerGroup z)
  have hmQ:Measurable Q:=(hm.comp measurable_fst).mul (hf.comp (continuous_logLowerGroup n).measurable)
  rw [realGLHaar_lower_lintegral n f hf hK]
  rw [realPositiveBorel_raw_lintegral (fun b:positiveBorel n=>f (realGLTranspose n b.val)) (hf.comp ((realGLTranspose n).continuous.measurable.comp measurable_subtype_coe))]
  rw [positiveDiagonal_log_lintegral]
  calc
    _=∫⁻h:Fin n→ℝ, ∫⁻x:UpperCoordinates n,Q (h,x):=by
      apply lintegral_congr;intro h
      change ENNReal.ofReal (∏i,Real.exp (h i))*
          (ENNReal.ofReal ((2:ℝ)^n*(∏i:Fin n,Real.exp (h i)^(n-i.val))⁻¹)*
            ∫⁻x:UpperCoordinates n,f (logLowerGroup (h,x)))=_
      rw [←mul_assoc,←ENNReal.ofReal_mul (Finset.prod_nonneg (fun i _=>(Real.exp_pos _).le)),logLower_density_balance]
      exact (lintegral_const_mul _ ((hf.comp (continuous_logLowerGroup n).measurable).comp
        (measurable_const.prodMk measurable_id))).symm
    _=∫⁻z:(Fin n→ℝ)×UpperCoordinates n,Q z:=(lintegral_prod Q hmQ.aemeasurable).symm
    _=∫⁻p:GodementRows n,Q (godementRowSplit p):=((godementRowSplit_volume n).lintegral_comp hmQ).symm
    _=_:=by
      apply lintegral_congr;intro p;dsimp only [Q];rw [logLowerGroup_row];rfl

end TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
end
#print axioms TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.godementHaar_lintegral
