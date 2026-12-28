module

public import TruthMines.Results.SubextremalKerrHorizonGluing.SphereIntegration

/-!
# Half-turn symmetry and radial cutoffs on the stereographic disk
-/
@[expose] public section
noncomputable section

open Filter Set Topology MeasureTheory
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Optics.Rotation

open TruthMines.BlackHoleUniqueness

lemma even_fderiv {f : Pt2→ℝ} (hf : Differentiable ℝ f)
    (ho : ∀ p,f (-p)=f p) (p : Pt2) :
    fderiv ℝ f (-p)= -(fderiv ℝ f p) := by
  have hneg : HasFDerivAt (fun p : Pt2=> -p) (-ContinuousLinearMap.id ℝ Pt2) p :=
    (hasFDerivAt_id (𝕜:=ℝ) p).neg
  have h := ((hf (-p)).hasFDerivAt.comp p hneg).congr_of_eventuallyEq
    (Eventually.of_forall fun q=>(ho q).symm)
  apply ContinuousLinearMap.ext
  intro v
  have he := DFunLike.congr_fun (h.unique (hf p).hasFDerivAt) v
  simp at he ⊢
  linarith

lemma density_even (p : Pt2) : roundAreaWeight2 (-p)=roundAreaWeight2 p := by
  simp [roundAreaWeight2,normSq2]

def poleCut (a b : ℝ) (p : Pt2) :=
  1-Real.smoothTransition ((normSq2 p-a)/(b-a))

lemma poleCut_smooth (a b : ℝ) : ContDiff ℝ smoothOrder (poleCut a b) := by
  have h : ContDiff ℝ smoothOrder normSq2 := by unfold normSq2; fun_prop
  unfold poleCut
  exact contDiff_const.sub (Real.smoothTransition.contDiff.comp
    ((h.sub contDiff_const).div_const _))

lemma poleCut_even (a b : ℝ) (p : Pt2) :
    poleCut a b (-p)=poleCut a b p := by simp [poleCut,normSq2]

lemma poleCut_one {a b : ℝ} (hab : a<b) {p : Pt2} (hp : normSq2 p≤a) :
    poleCut a b p=1 := by
  unfold poleCut
  rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hp)
    (sub_pos.mpr hab).le),sub_zero]

lemma poleCut_zero {a b : ℝ} (hab : a<b) {p : Pt2} (hp : b≤normSq2 p) :
    poleCut a b p=0 := by
  unfold poleCut
  rw [Real.smoothTransition.one_of_one_le ((one_le_div (sub_pos.mpr hab)).mpr (by linarith)),sub_self]

end TruthMines.SubextremalKerrHorizonGluing.Optics.Rotation
