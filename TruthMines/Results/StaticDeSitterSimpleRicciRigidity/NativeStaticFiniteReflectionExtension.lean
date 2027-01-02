/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.StaticDeSitterSimpleRicciRigidity.NativeStaticReflectionMoments
public import TruthMines.Results.StaticDeSitterSimpleRicciRigidity.NativeStaticClosedJetGluing
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Genuine half-space finite-order reflection extension

The extension uses the actual finite Vandermonde coefficients and
matches all mixed jets through the required finite order on the
closed seam. The result does not assert a single C-infinity extension
from a fixed finite construction. -/

@[expose] public noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology ContDiff BigOperators

namespace TruthMines.Results.StaticDeSitterSimpleRicciRigidity
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def positiveHalfSpace (E : Type*) : Set (ℝ×E) := Ici 0 ×ˢ univ
def negativeHalfSpace (E : Type*) : Set (ℝ×E) := Iic 0 ×ˢ univ

omit [NormedSpace ℝ E] in
theorem positiveHalfSpace_closed : IsClosed (positiveHalfSpace E) :=
  isClosed_Ici.prod isClosed_univ

omit [NormedSpace ℝ E] in
theorem negativeHalfSpace_closed : IsClosed (negativeHalfSpace E) :=
  isClosed_Iic.prod isClosed_univ

theorem positiveHalfSpace_uniqueDiff : UniqueDiffOn ℝ (positiveHalfSpace E) :=
  (uniqueDiffOn_Ici 0).prod uniqueDiffOn_univ

theorem negativeHalfSpace_uniqueDiff : UniqueDiffOn ℝ (negativeHalfSpace E) :=
  (uniqueDiffOn_Iic 0).prod uniqueDiffOn_univ

def reflectionScale (c : ℝ) : (ℝ×E)→L[ℝ](ℝ×E) :=
  (c • ContinuousLinearMap.fst ℝ ℝ E).prod (ContinuousLinearMap.snd ℝ ℝ E)

theorem reflectionScale_apply (c : ℝ) (z : ℝ×E) :
    reflectionScale c z=(c*z.1,z.2) := rfl

theorem reflectionScale_preimage {c : ℝ} (hc : c<0) :
    reflectionScale (E:=E) c ⁻¹' positiveHalfSpace E=negativeHalfSpace E := by
  ext z
  change (0≤c*z.1 ∧ z.2∈(univ : Set E)) ↔ (z.1≤0 ∧ z.2∈(univ : Set E))
  simp [mul_nonneg_iff,show ¬0≤c from not_le.mpr hc,hc.le]

theorem reflectionScale_seam (c : ℝ) {z : ℝ×E}
    (hz : z∈positiveHalfSpace E∩negativeHalfSpace E) : reflectionScale c z=z := by
  have hx : z.1=0 := le_antisymm hz.2.1 hz.1.1
  rw [reflectionScale_apply,hx,mul_zero]
  exact Prod.ext hx.symm rfl

/-- For every finite order, a genuine C^k function on the *closed*
half-space has a genuine C^k extension to the whole real product
space, equal to the input throughout the closed half-space. -/
theorem finite_halfSpace_extension (k : ℕ) (f : ℝ×E→F)
    (hf : ContDiffOn ℝ k f (positiveHalfSpace E)) :
    ∃ h : ℝ×E→F, ContDiff ℝ k h ∧ EqOn h f (positiveHalfSpace E) := by
  obtain ⟨a,ha⟩ := reflection_coefficients_exist k
  let g (z : ℝ×E) := ∑ j : Fin (k+1),a j • f (reflectionScale (reflectionNode j) z)
  have hcomp (j : Fin (k+1)) :
      ContDiffOn ℝ k (f ∘ reflectionScale (E:=E) (reflectionNode j)) (negativeHalfSpace E) := by
    rw [←reflectionScale_preimage (reflectionNode_neg j)]
    exact hf.comp_continuousLinearMap _
  have hg : ContDiffOn ℝ k g (negativeHalfSpace E) := by
    apply ContDiffOn.sum
    intro j _
    exact (hcomp j).const_smul _
  have hj (m : ℕ) (hm : m≤k) (z : ℝ×E) (hz : z∈positiveHalfSpace E∩negativeHalfSpace E) :
      iteratedFDerivWithin ℝ m f (positiveHalfSpace E) z =
        iteratedFDerivWithin ℝ m g (negativeHalfSpace E) z := by
    have hmk : (m : ℕ∞ω)≤k := by exact_mod_cast hm
    have hG : ∀ j : Fin (k+1),
        ContDiffWithinAt ℝ m (fun x=>a j • f (reflectionScale (reflectionNode j) x))
          (negativeHalfSpace E) z :=
      fun j=>(((hcomp j).of_le hmk) z hz.2).const_smul _
    unfold g
    rw [iteratedFDerivWithin_fun_sum_apply negativeHalfSpace_uniqueDiff hz.2
      (fun j _=>hG j)]
    ext w
    simp only [sum_apply]
    have he (j : Fin (k+1)) :
        (iteratedFDerivWithin ℝ m (fun x=>a j • f (reflectionScale (reflectionNode j) x))
          (negativeHalfSpace E) z) w =
        a j • (iteratedFDerivWithin ℝ m f (positiveHalfSpace E) z)
          (fun i=>reflectionScale (reflectionNode j) (w i)) := by
      change (iteratedFDerivWithin ℝ m (a j • (f ∘ reflectionScale (E:=E) (reflectionNode j)))
        (negativeHalfSpace E) z) w=_
      rw [iteratedFDerivWithin_const_smul_apply ((hcomp j).of_le hmk z hz.2)
        negativeHalfSpace_uniqueDiff hz.2]
      have hh := (reflectionScale (E:=E) (reflectionNode j)).iteratedFDerivWithin_comp_right
        hf positiveHalfSpace_uniqueDiff
        (by rw [reflectionScale_preimage (reflectionNode_neg j)];exact negativeHalfSpace_uniqueDiff)
        (show reflectionScale (reflectionNode j) z∈positiveHalfSpace E by
          rw [reflectionScale_seam _ hz]; exact hz.1) hmk
      rw [reflectionScale_preimage (reflectionNode_neg j),reflectionScale_seam _ hz] at hh
      rw [hh]
      rfl
    rw [Finset.sum_congr rfl (fun j _=>he j)]
    let u (i : Fin m) : ℝ×E := (0,(w i).2)
    let v (i : Fin m) : ℝ×E := ((w i).1,0)
    have hsum (j : Fin (k+1)) : (fun i=>reflectionScale (reflectionNode j) (w i)) =
        fun i=>u i+reflectionNode j • v i := by
      funext i
      simp [u,v,reflectionScale_apply]
    have hsum' : (fun i=>u i+v i)=w := by
      funext i
      simp [u,v]
    simp only [hsum]
    rw [reflection_multilinear_moment hm a ha,hsum']
  obtain ⟨h,hEq,_,hC⟩ := contDiffOn_closed_jet_glue positiveHalfSpace_closed negativeHalfSpace_closed
    positiveHalfSpace_uniqueDiff negativeHalfSpace_uniqueDiff f g hf hg hj
  have hu : positiveHalfSpace E∪negativeHalfSpace E=univ := by
    ext z
    simp only [positiveHalfSpace,negativeHalfSpace,mem_union,mem_prod,mem_Ici,mem_Iic,mem_univ,and_true,iff_true]
    exact le_total 0 z.1
  rw [hu,contDiffOn_univ] at hC
  exact ⟨h,hC,hEq⟩

end TruthMines.Results.StaticDeSitterSimpleRicciRigidity
