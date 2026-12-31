/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.ReferenceMPDifferential
import Mathlib.Tactic.Ring

/-!
# Differentiating a finite isometry on the actual section

The section pairing is evaluated on the moving section and the two
moving tangent vectors; thus the infinitesimal Killing identity does
not require equality of the two metrics off the frozen section.
-/
@[expose] public noncomputable section
open Set Matrix Finset TruthMines.Core.Geometry.Lorentzian
open scoped ContDiff
namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

def refSectionProj (i : I4) : E4→L[ℝ]ℝ := ContinuousLinearMap.proj i

lemma refSectionFrame (v : E4) : v=∑ i,v i • e4 i := by
  ext i
  simp [e4,Pi.single_apply]

lemma refSectionD_directional {f : E4→ℝ} {q v : E4} :
    fderiv ℝ f q v=∑ i : I4,v i*D4 i f q := by
  conv_lhs=>rw [refSectionFrame v,map_sum]
  simp only [D4,Coordinate.partialAlong,map_smul,smul_eq_mul]

def refEmbedCLM : E4→L[ℝ] E := embed4CLM.comp
  (ContinuousLinearMap.prod (0 : E4→L[ℝ]ℝ) (ContinuousLinearMap.id ℝ E4))

lemma refEmbedCLM_apply (v : E4) : refEmbedCLM v=embed4 0 v := by
  simp [refEmbedCLM,embed4CLM_apply]

lemma refSectionDifferentiable {S : HorizonShell4} {g : MetricField}
    (hs : ∀ i j, ContDiffOn ℝ ∞ (fun x=>g x i j) (S.collar S.r₀))
    {q : E4} (hq : q∈S.crossSection) (i j : I) :
    DifferentiableAt ℝ (fun y=>g (embed4 0 y) i j) q := by
  have hx : embed4 0 q∈S.collar S.r₀ := by
    refine ⟨by simpa using hq.1,?_⟩
    simpa [hq.2] using S.rad_pos
  have h := ((hs i j).contDiffAt ((S.collar_isOpen S.r₀).mem_nhds hx)).differentiableAt (by simp)
  have he : DifferentiableAt ℝ (fun x=>g x i j) (refEmbedCLM q) := by
    rw [refEmbedCLM_apply]
    exact h
  simpa only [Function.comp_def,refEmbedCLM_apply] using he.comp q refEmbedCLM.differentiableAt

lemma refSectionLie_deriv {g : MetricField} {q u v k u' v' : E4}
    (hg : ∀ i j, DifferentiableAt ℝ (fun y=>g (embed4 0 y) i j) q)
    {Q U V : ℝ→E4} (hQ0 : Q 0=q) (hU0 : U 0=u) (hV0 : V 0=v)
    (hQ : HasDerivAt Q k 0) (hU : HasDerivAt U u' 0) (hV : HasDerivAt V v' 0) :
    HasDerivAt (fun t=>sectionForm g (Q t) (U t) (V t))
      ((∑ a : I4,k a*D4 a (fun y=>sectionForm g y u v) q)+
        sectionForm g q u' v+sectionForm g q u v') 0 := by
  have hG (i j : I) : HasDerivAt (fun t=>g (embed4 0 (Q t)) i j)
      (fderiv ℝ (fun y=>g (embed4 0 y) i j) q k) 0 := by
    have h := (hg i j).hasFDerivAt
    rw [← hQ0] at h
    have h' := h.comp_hasDerivAt 0 hQ
    rw [hQ0] at h'
    exact h'
  have hX (i : I) : HasDerivAt (fun t=>embed4 0 (U t) i) (embed4 0 u' i) 0 := by
    let L := (refProj i).comp refEmbedCLM
    simpa [L,Function.comp_def,ContinuousLinearMap.comp_apply,refEmbedCLM_apply,refProj] using L.hasFDerivAt.comp_hasDerivAt 0 hU
  have hY (i : I) : HasDerivAt (fun t=>embed4 0 (V t) i) (embed4 0 v' i) 0 := by
    let L := (refProj i).comp refEmbedCLM
    simpa [L,Function.comp_def,ContinuousLinearMap.comp_apply,refEmbedCLM_apply,refProj] using L.hasFDerivAt.comp_hasDerivAt 0 hV
  have h := HasDerivAt.fun_sum (u:=Finset.univ) (A:=fun (i:I) t=>
    ∑ j:I, g (embed4 0 (Q t)) i j*embed4 0 (U t) i*embed4 0 (V t) j)
    (fun i _=> HasDerivAt.fun_sum (u:=Finset.univ)
      (A:=fun (j:I) t=>g (embed4 0 (Q t)) i j*embed4 0 (U t) i*embed4 0 (V t) j)
      (fun j _=>((hG i j).mul (hX i)).mul (hY j)))
  have hfix (i j : I) := (((hg i j).hasFDerivAt.mul_const (embed4 0 u i)).mul_const (embed4 0 v j))
  have hfix' := HasFDerivAt.fun_sum (u:=Finset.univ) (A:=fun (i:I) y=>
    ∑ j:I,g (embed4 0 y) i j*embed4 0 u i*embed4 0 v j)
    (fun i _=>HasFDerivAt.fun_sum (u:=Finset.univ)
      (A:=fun (j:I) y=>g (embed4 0 y) i j*embed4 0 u i*embed4 0 v j)
      (fun j _=>hfix i j))
  have hd : fderiv ℝ (fun y=>sectionForm g y u v) q k=
      ∑ i:I,∑ j:I,fderiv ℝ (fun y=>g (embed4 0 y) i j) q k*embed4 0 u i*embed4 0 v j := by
    unfold sectionForm form
    rw [hfix'.fderiv]
    simp only [_root_.sum_apply,_root_.smul_apply,smul_eq_mul]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [← refSectionD_directional,hd]
  unfold sectionForm form
  convert h using 1
  simp only [hQ0,hU0,hV0,Pi.mul_apply,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
