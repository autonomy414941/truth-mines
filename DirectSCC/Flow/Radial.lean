module

public import DirectSCC.Flow.Jet
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! # Differentiating the radial covector in a singular direction -/

@[expose] public noncomputable section
open Set Filter Function Bundle
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.StrongCosmicCensorship.Direct.Flow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Form (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := E →L[ℝ] E →L[ℝ] ℝ

def rayCov (B : E → Form E) (F : E → E) (z : E) : E →L[ℝ] ℝ :=
  B (F z) (fderiv ℝ F z z)

variable {B : E → Form E} {F : E → E} {x v w : E} {t : ℝ}

lemma rayCov_smooth (hB : ContDiffAt ℝ ∞ B (F x)) (hF : ContDiffAt ℝ ∞ F x) :
    ContDiffAt ℝ ∞ (rayCov B F) x :=
  (hB.comp x hF).clm_apply ((hF.fderiv_right (by simp)).clm_apply contDiffAt_id)

lemma rayCov_focal (hB : ContDiffAt ℝ ∞ B (F x)) (hF : ContDiffAt ℝ ∞ F x)
    (hk : fderiv ℝ F x w = 0) :
    fderiv ℝ (rayCov B F) x w = B (F x) (fderiv ℝ (fderiv ℝ F) x w x) := by
  have hd := (hB.differentiableAt (by simp)).hasFDerivAt.comp x
    (hF.differentiableAt (by simp)).hasFDerivAt
  have hD : ContDiffAt ℝ ∞ (fderiv ℝ F) x := hF.fderiv_right (by simp)
  have hm := hd.clm_apply ((hD.differentiableAt (by simp)).hasFDerivAt.clm_apply
    (hasFDerivAt_id (𝕜 := ℝ) x))
  change fderiv ℝ (fun y => ((B ∘ F) y) ((fderiv ℝ F y) (id y))) x w = _
  rw [hm.fderiv]
  simp only [add_apply,ContinuousLinearMap.comp_apply,id_eq, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.flip_apply, hk, map_zero, zero_apply,add_zero,zero_add,comp_apply]

/-- A covector from a later point supplies an upper support for squared
proper time along the whole central ray. -/
lemma crossing_test {W : E → E →L[ℝ] ℝ} {H : E → ℝ}
    (ht : 0 < t) (hB : ContDiffAt ℝ ∞ B (F (t • v)))
    (hF : ContDiffAt ℝ ∞ F (t • v))
    (hW : ContDiffAt ℝ ∞ W (F (t • v)))
    (hw : ∀ᶠ s in 𝓝 t, W (F (s • v)) = rayCov B F (s • v))
    (hm : ∀ᶠ s in 𝓝 t, IsLocalMax H (s • v))
    (hh : ∀ᶠ z in 𝓝 (t • v), HasFDerivAt H
      (((W ∘ F - rayCov B F) z).comp (fderiv ℝ F z)) z)
    (hk : fderiv ℝ F (t • v) w = 0) :
    let a := fderiv ℝ (fderiv ℝ F) (t • v) v w
    B (F (t • v)) a a = 0 := by
  let x := t • v
  let C := W ∘ F - rayCov B F
  have hb := rayCov_smooth hB hF
  have hc : ContDiffAt ℝ ∞ C x := (hW.comp x hF).sub hb
  have hz : ∀ᶠ s in 𝓝 t, C (s • v) = 0 := hw.mono fun _ hs => sub_eq_zero.mpr hs
  have hu := mixed_zero (hc.of_le (by simp)) (hF.of_le (by simp)) hz hm hh hk
  have hd := (hW.differentiableAt (by simp)).hasFDerivAt.comp x
    (hF.differentiableAt (by simp)).hasFDerivAt
  have hdc := hd.sub (hb.differentiableAt (by simp)).hasFDerivAt
  have hsym := hF.isSymmSndFDerivAt (by simp)
  have he : fderiv ℝ C x w = -(t • B (F x) (fderiv ℝ (fderiv ℝ F) x v w)) := by
    dsimp only [C]
    rw [hdc.fderiv, sub_apply, ContinuousLinearMap.comp_apply, hk, map_zero, zero_sub,
      rayCov_focal hB hF hk]
    change -B (F x) (fderiv ℝ (fderiv ℝ F) x w (t • v)) = _
    rw [map_smul,hsym.eq w v,map_smul]
  rw [he, neg_apply,smul_apply,smul_eq_mul,neg_eq_zero] at hu
  exact (mul_eq_zero.mp hu).resolve_left ht.ne'


lemma radial_perp {A : Form E}
    (ht : 0 < t) (hB : ContDiffAt ℝ ∞ B (F (t • v)))
    (hF : ContDiffAt ℝ ∞ F (t • v))
    (hgauss : ∀ᶠ z in 𝓝 (t • v), ∀ u : E, rayCov B F z (fderiv ℝ F z u) = A z u)
    (hk : fderiv ℝ F (t • v) w = 0) :
    rayCov B F (t • v) (fderiv ℝ (fderiv ℝ F) (t • v) v w) = 0 := by
  let x := t • v
  have ha : A v w = 0 := by
    have he : rayCov B F x (fderiv ℝ F x w) = A x w := hgauss.self_of_nhds w
    rw [hk, map_zero] at he
    have h' : A (t • v) w = 0 := he.symm
    rw [map_smul,smul_apply,smul_eq_mul] at h'
    exact (mul_eq_zero.mp h').resolve_left ht.ne'
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ F) x := hF.fderiv_right (by simp)
  have h1 := (rayCov_smooth hB hF).differentiableAt (by simp)
  have h2 := (hd.differentiableAt (by simp)).hasFDerivAt.clm_apply
    (hasFDerivAt_const w x (𝕜 := ℝ))
  have h3 := h1.hasFDerivAt.clm_apply h2
  have he : (fun z => rayCov B F z (fderiv ℝ F z w)) =ᶠ[𝓝 x] (A.flip : E →L[ℝ] E →L[ℝ] ℝ) w :=
    hgauss.mono (fun z hz => hz w)
  have heq := (h3.congr_of_eventuallyEq he.symm).unique (A.flip w).hasFDerivAt
  have hu := congrArg (fun L : E →L[ℝ] ℝ => L v) heq
  simpa only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    hk, zero_apply, map_zero, add_zero,zero_add,ha] using hu

end TruthMines.Results.StrongCosmicCensorship.Direct.Flow
