module

public import TruthMines.Results.Zolotarev.Projection
public import Mathlib.Analysis.Analytic.IteratedFDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Interchanging the first two slots of a smooth derivative
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.Zolotarev

open TruthMines.EvenSlicing TruthMines.Core.MeasureTheory.OrthogonalHaar
open TruthMines.MomentSlicing hiding loss
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold (gap massBeyond axis)
open TruthMines.Core.Analysis.TransportDual TruthMines.FourierTransport
open Finset
open scoped ContDiff

open TruthMines.WeightedFourier
open TruthMines.SlicingSharpness hiding axis

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {f : E → ℝ}

lemma head (h : ContDiff ℝ ∞ f) (x : E) (v : Fin (n+1) → E) :
    iteratedFDeriv ℝ (n+1) f x v =
      fderiv ℝ (fun y => iteratedFDeriv ℝ n f y (Fin.tail v)) x (v 0) := by
  let A := ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => E) ℝ (Fin.tail v)
  have hc : ContDiff ℝ ∞ (iteratedFDeriv ℝ n f) := h.iteratedFDeriv_right (by simp)
  have he := (A.hasFDerivAt.comp x ((hc.differentiable (by simp) x).hasFDerivAt)).fderiv
  rw [iteratedFDeriv_succ_apply_left]
  change _ = fderiv ℝ (A ∘ iteratedFDeriv ℝ n f) x (v 0)
  rw [he]
  rfl

lemma two_heads (h : ContDiff ℝ ∞ f) (x : E) (v : Fin (n+2) → E) :
    iteratedFDeriv ℝ (n+2) f x v =
      fderiv ℝ (fderiv ℝ (fun y => iteratedFDeriv ℝ n f y (Fin.tail (Fin.tail v))))
        x (v 0) (v (0 : Fin (n+1)).succ) := by
  let A := ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => E) ℝ (Fin.tail (Fin.tail v))
  have hc : ContDiff ℝ ∞ (iteratedFDeriv ℝ n f) := h.iteratedFDeriv_right (by simp)
  have hd : ContDiff ℝ ∞ (fderiv ℝ (A ∘ iteratedFDeriv ℝ n f)) :=
    (A.contDiff.comp hc).fderiv_right (by simp)
  rw [head h]
  simp_rw [head h (n := n)]
  change fderiv ℝ (fun y => fderiv ℝ (A ∘ iteratedFDeriv ℝ n f) y (Fin.tail v 0)) x (v 0) =
    fderiv ℝ (fderiv ℝ (A ∘ iteratedFDeriv ℝ n f)) x (v 0) (Fin.tail v 0)
  rw [fderiv_clm_apply (hd.differentiable (by simp) x) (differentiableAt_const _)]
  simp

lemma swap_first (h : ContDiff ℝ ∞ f) (x : E) (v : Fin (n+2) → E) :
    iteratedFDeriv ℝ (n+2) f x (v ∘ Equiv.swap 0 (0 : Fin (n+1)).succ) =
      iteratedFDeriv ℝ (n+2) f x v := by
  have he : Fin.tail (Fin.tail (v ∘ Equiv.swap 0 (0 : Fin (n+1)).succ)) = Fin.tail (Fin.tail v) := by
    funext j
    simp only [Fin.tail,Function.comp_apply,Equiv.swap_apply_def,Fin.succ_ne_zero,
      Fin.succ_inj,↓reduceIte]
  let A := ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => E) ℝ (Fin.tail (Fin.tail v))
  have hc : ContDiff ℝ ∞ (iteratedFDeriv ℝ n f) := h.iteratedFDeriv_right (by simp)
  have hs : IsSymmSndFDerivAt ℝ (A ∘ iteratedFDeriv ℝ n f) x :=
    (A.contDiff.comp hc).contDiffAt.isSymmSndFDerivAt (by simp)
  rw [two_heads h,two_heads h,he]
  simp only [Function.comp_apply,Equiv.swap_apply_left,Equiv.swap_apply_right]
  exact hs _ _

end TruthMines.Zolotarev
