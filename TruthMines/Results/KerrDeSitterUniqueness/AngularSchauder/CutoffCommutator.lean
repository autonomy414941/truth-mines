/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.AngularSchauder.ZonalEquation
public import TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces.CompactExtension
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! # Exact cutoff commutator loses one derivative -/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 600000

open Set Filter InnerProductSpace
open scoped NNReal ContDiff Topology

namespace TruthMines.Results.KerrDeSitterUniqueness.AngularSchauder

open TruthMines.Core.Analysis.EllipticRegularity.Schauder

open TruthMines.Core.Analysis.HolderSpaces
open TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {m : ℕ} {α : ℝ≥0}

def firstAlong (v : E) (f : E→ℝ) (x : E) := fderiv ℝ f x v

def secondAlong (v : E) (f : E→ℝ) (x : E) := iteratedFDeriv ℝ 2 f x (fun _=>v)

theorem firstAlong_line (v : E) {f : E→ℝ} {x : E} (hf : DifferentiableAt ℝ f x) :
    deriv (f ∘ ambientLine x v) 0=firstAlong v f x := by
  have h0 : ambientLine x v 0=x := by simp [ambientLine]
  have h : HasFDerivAt f (fderiv ℝ f x) (ambientLine x v 0) := h0.symm ▸ hf.hasFDerivAt
  exact (h.comp_hasDerivAt 0 (ambientLine_hasDerivAt x v 0)).deriv

theorem secondAlong_mul (v : E) {f g : E→ℝ} {x : E}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    secondAlong v (f*g) x=f x*secondAlong v g x+g x*secondAlong v f x+2*firstAlong v f x*firstAlong v g x := by
  have h0 : ambientLine x v 0=x := by simp [ambientLine]
  have hl : ContDiffAt ℝ 2 (ambientLine x v) 0 := ((ambientLine_contDiff x v).of_le (by simp)).contDiffAt
  have hf' : ContDiffAt ℝ 2 f (ambientLine x v 0) := h0.symm ▸ hf
  have hg' : ContDiffAt ℝ 2 g (ambientLine x v 0) := h0.symm ▸ hg
  have hfg : ContDiffAt ℝ 2 (f*g) x := hf.mul hg
  rw [secondAlong,← ambientLine_second hfg,
    show ((f*g) ∘ ambientLine x v)=(f ∘ ambientLine x v)*(g ∘ ambientLine x v) from rfl,
    iteratedDeriv_mul (hf'.comp 0 hl) (hg'.comp 0 hl)]
  simp only [show (2:ℕ)+1=3 by rfl,Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,
    Nat.reduceSub,Nat.choose_zero_right,Nat.choose_one_right,Nat.choose_self,Nat.cast_one,Nat.cast_ofNat,
    zero_add,one_mul,iteratedDeriv_zero,iteratedDeriv_one,Function.comp_apply,h0]
  rw [ambientLine_second hf,ambientLine_second hg,firstAlong_line v (hf.differentiableAt (by simp)),
    firstAlong_line v (hg.differentiableAt (by simp))]
  unfold secondAlong
  ring

private theorem firstAlong_smooth {f : E→ℝ} (hf : ContDiff ℝ ∞ f) (v : E) :
    ContDiff ℝ ∞ (firstAlong v f) :=
  (ContinuousLinearMap.apply ℝ ℝ v).contDiff.comp (hf.fderiv_right (by simp))

private theorem secondAlong_eq (v : E) {f : E→ℝ} (hf : ContDiff ℝ ∞ f) :
    secondAlong v f=firstAlong v (firstAlong v f) := by
  funext x
  unfold secondAlong firstAlong
  rw [iteratedFDeriv_two_apply]
  have h : (fun x=>fderiv ℝ f x v)=(ContinuousLinearMap.apply ℝ ℝ v) ∘ fderiv ℝ f := rfl
  rw [h]
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    ((hf.fderiv_right (m:=1) (by simp)).differentiable (by simp)) x
  rw [((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp x hd.hasFDerivAt).fderiv]
  rfl

private theorem secondAlong_smooth {f : E→ℝ} (hf : ContDiff ℝ ∞ f) (v : E) :
    ContDiff ℝ ∞ (secondAlong v f) := by
  rw [secondAlong_eq v hf]
  exact firstAlong_smooth (firstAlong_smooth hf v) v

private theorem firstAlong_support (v : E) (f : E→ℝ) :
    tsupport (firstAlong v f) ⊆ tsupport f :=
  tsupport_fderiv_apply_subset ℝ v

private theorem secondAlong_support (v : E) {f : E→ℝ} (hf : ContDiff ℝ ∞ f) :
    tsupport (secondAlong v f) ⊆ tsupport f := by
  rw [secondAlong_eq v hf]
  exact (firstAlong_support v _).trans (firstAlong_support v _)

private theorem cutoffSecond_compact (v : E) {q χ : E→ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) :
    HasCompactSupport (fun x=>q x*secondAlong v χ x) :=
  HasCompactSupport.mul_left (hc.of_isClosed_subset (isClosed_tsupport _) (secondAlong_support v hχ))

private theorem cutoffFirst_compact (v : E) {q χ : E→ℝ} (hc : HasCompactSupport χ) :
    HasCompactSupport (fun x=>2*q x*firstAlong v χ x) :=
  HasCompactSupport.mul_left (hc.of_isClosed_subset (isClosed_tsupport _) (firstAlong_support v χ))

/-- An order-one bounded map giving the exact weighted second derivative
cutoff commutator. Its coefficients have compact support. -/
@[no_expose] def cutoffCommCLM (hα : α≤1) (v : E) {q χ : E→ℝ} (hq : ContDiff ℝ ∞ q)
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) :
    BoundedHolder E ℝ (m+1) α →L[ℝ] BoundedHolder E ℝ m α :=
  let a : BoundedHolder E ℝ m α := BoundedHolder.ofFun _
    (hasBoundedHolder_of_compactSupport hα (hq.mul (secondAlong_smooth hχ v)) (cutoffSecond_compact v hχ hc))
  let b : BoundedHolder E ℝ m α := BoundedHolder.ofFun _
    (hasBoundedHolder_of_compactSupport hα ((contDiff_const.mul hq).mul (firstAlong_smooth hχ v))
      (cutoffFirst_compact v hc))
  (BoundedHolder.mulCLM hα a).comp (BoundedHolder.lowerCLM (Nat.le_succ m) hα)+
    (BoundedHolder.mulCLM hα b).comp (BoundedHolder.directionalCLM v)

theorem cutoffCommCLM_apply (hα : α≤1) (v : E) {q χ : E→ℝ} (hq : ContDiff ℝ ∞ q)
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (u : BoundedHolder E ℝ (m+1) α) (x : E) :
    cutoffCommCLM hα v hq hχ hc u x=q x*(secondAlong v χ x*u x+2*firstAlong v χ x*firstAlong v u x) := by
  unfold cutoffCommCLM
  simp only [add_apply,BoundedHolder.add_apply,ContinuousLinearMap.comp_apply,
    BoundedHolder.mulCLM_apply,BoundedHolder.lowerCLM_apply,BoundedHolder.directionalCLM_apply,
    BoundedHolder.coe_ofFun,firstAlong]
  ring

/-- Exact identity including the complement of the cutoff support. The
broad cutoff agrees with the original function on germs of the narrow
support, so the commutator uses only its lower-order norm. -/
theorem cutoffComm_identity (hα : α≤1) (v : E) {q χ U : E→ℝ} (hq : ContDiff ℝ ∞ q)
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (W₀ : BoundedHolder E ℝ (m+1) α)
    (hU : ∀ x∈tsupport χ,ContDiffAt ℝ 2 U x)
    (hW₀ : ∀ x∈tsupport χ,(W₀ : E→ℝ)=ᶠ[𝓝 x] U) (x : E) :
    q x*secondAlong v (χ*U) x=χ x*(q x*secondAlong v U x)+cutoffCommCLM hα v hq hχ hc W₀ x := by
  rw [cutoffCommCLM_apply]
  by_cases hx : x∈tsupport χ
  · have he := hW₀ x hx
    have he₁ : firstAlong v W₀ x=firstAlong v U x := congrArg (fun L:E→L[ℝ] ℝ=>L v) he.fderiv_eq
    rw [secondAlong_mul v ((hχ.of_le (by simp)).contDiffAt) (hU x hx),he.eq_of_nhds,he₁]
    ring
  · have he := notMem_tsupport_iff_eventuallyEq.mp hx
    have hx0 : χ x=0 := he.eq_of_nhds
    have hχ₁ : firstAlong v χ x=0 := image_eq_zero_of_notMem_tsupport (fun h=>hx (firstAlong_support v _ h))
    have hχ₂ : secondAlong v χ x=0 := image_eq_zero_of_notMem_tsupport (fun h=>hx (secondAlong_support v hχ h))
    have hprod : χ*U=ᶠ[𝓝 x] (0:E→ℝ) := by
      filter_upwards [he] with y hy
      simp [Pi.mul_apply,hy]
    have hp : secondAlong v (χ*U) x=0 := by
      unfold secondAlong
      rw [(hprod.iteratedFDeriv ℝ 2).eq_of_nhds]
      simp
    simp [hx0,hχ₁,hχ₂,hp]

end TruthMines.Results.KerrDeSitterUniqueness.AngularSchauder
end
