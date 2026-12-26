module

public import TruthMines.Results.SubextremalKerrHorizonGluing.KillingTranslation
public import TruthMines.Results.SubextremalKerrHorizonGluing.CompactIntegral

/-!
# Mixed derivatives of finite-order pulse families
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Pulse


open TruthMines.BlackHoleUniqueness

set_option backward.isDefEq.respectTransparency false


abbrev Family := ℝ → Vec4 → ℝ

/-- First variation in an arbitrary real direction of the controls. -/
def variation (F : Family) (z : Vec4) :=
  fderiv ℝ (Function.uncurry F) (0,z) (1,0)

def pd (i : Fin 4) (F : Family) : Family := fun x => pderiv4 i (F x)

variable {F : Family} {z : Vec4} {n : ℕ} {p : ℝ × Vec4}

lemma variation_spec (h : DifferentiableAt ℝ (Function.uncurry F) (0,z)) :
    HasDerivAt (fun x => F x z) (variation F z) 0 := by
  have hi : HasDerivAt (fun x : ℝ => (x,z)) (1,0) 0 :=
    (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const 0 z)
  exact h.hasFDerivAt.comp_hasDerivAt 0 hi

lemma pd_eq (i : Fin 4) (h : DifferentiableAt ℝ (Function.uncurry F) p) :
    pd i F p.1 p.2 = fderiv ℝ (Function.uncurry F) p (0,basisVec4 i) := by
  have he : HasFDerivAt (fun w => (p.1,w)) (ContinuousLinearMap.inr ℝ ℝ Vec4) p.2 :=
    (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
  exact congrArg (fun L : Vec4 →L[ℝ] ℝ => L (basisVec4 i))
    (h.hasFDerivAt.comp p.2 he).fderiv

lemma pd_germ (i : Fin 4) (h : ContDiffAt ℝ (n+1) (Function.uncurry F) p) :
    Function.uncurry (pd i F) =ᶠ[𝓝 p] fun q =>
      fderiv ℝ (Function.uncurry F) q (0,basisVec4 i) := by
  filter_upwards [h.eventually (by simp)] with q hq
  exact pd_eq i (hq.differentiableAt (by simp))

lemma pd_smooth (i : Fin 4) (h : ContDiffAt ℝ (n+1) (Function.uncurry F) p) :
    ContDiffAt ℝ n (Function.uncurry (pd i F)) p :=
  ((h.fderiv_right le_rfl).clm_apply contDiffAt_const).congr_of_eventuallyEq (pd_germ i h)

lemma variation_smooth (h : ContDiffAt ℝ (n+1) (Function.uncurry F) (0,z)) :
    ContDiffAt ℝ n (variation F) z :=
  ((h.fderiv_right le_rfl).comp z
    (contDiffAt_const.prodMk contDiffAt_id)).clm_apply contDiffAt_const

lemma variation_pd (i : Fin 4) (h : ContDiffAt ℝ 2 (Function.uncurry F) (0,z)) :
    variation (pd i F) z = pderiv4 i (variation F) z := by
  let T := Function.uncurry F
  let ev (v : ℝ × Vec4) := ContinuousLinearMap.apply ℝ ℝ v
  have hd := (h.fderiv_right (m := (1 : ℕ)) (by norm_num)).differentiableAt one_ne_zero
  have he : HasFDerivAt (fun w => ((0 : ℝ),w)) (ContinuousLinearMap.inr ℝ ℝ Vec4) z :=
    (hasFDerivAt_const (0 : ℝ) z).prodMk (hasFDerivAt_id z)
  have h₁ := ((ev (0,basisVec4 i)).hasFDerivAt.comp (0,z)
    hd.hasFDerivAt).congr_of_eventuallyEq (pd_germ (n := 1) i (h.of_le (by norm_num)))
  have h₂ : HasFDerivAt (variation F) ((ev (1,0)).comp
      ((fderiv ℝ (fderiv ℝ T) (0,z)).comp (ContinuousLinearMap.inr ℝ ℝ Vec4))) z :=
    (ev (1,0)).hasFDerivAt.comp z (hd.hasFDerivAt.comp z he)
  rw [variation,h₁.fderiv,pderiv4,h₂.fderiv]
  exact (h.isSymmSndFDerivAt (by simp)).eq (1,0) (0,basisVec4 i)


end TruthMines.SubextremalKerrHorizonGluing.Pulse
