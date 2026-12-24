module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube.NativePackets.PacketCharts
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Compensation of reflected conjugate-linearity and actual analytic mixed Gram. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

open Filter Set MeasureTheory Complex
open scoped Topology BigOperators InnerProductSpace Interval NNReal
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.TimeTube

noncomputable section
open scoped InnerProductSpace
namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube.NativePackets.ReflectedHolomorphy

variable {W H : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
  [NormedSpace ℝ W] [IsScalarTower ℝ ℂ W]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Conjugating the reflected variables compensates the conjugate
linearity of the physical Gram. The derivative is genuinely complex
linear in all joint variables, not merely separately holomorphic. -/
theorem reflected_inner_hasFDerivAt (C : W →L⋆[ℂ] W) (CR : W →L[ℝ] W)
    (hCR : ∀ x, CR x = C x) {F G : W → H} {a b : W →L[ℂ] H} {z : W}
    (hF : HasFDerivAt F a (C z)) (hG : HasFDerivAt G b z) :
    HasFDerivAt (fun w => inner ℂ (F (C w)) (G w))
      ((((innerSLFlip ℂ (G z)).comp a).comp C) + (innerSL ℂ (F (C z))).comp b) z := by
  let aR : W →L[ℝ] H := (a.restrictScalars ℝ).comp CR
  let bR : W →L[ℝ] H := b.restrictScalars ℝ
  have hF' : HasFDerivAt (F ∘ CR) aR z := by
    rw [← hCR z] at hF
    exact (hF.restrictScalars ℝ).comp z CR.hasFDerivAt
  have hR := (hF'.inner ℂ (show HasFDerivAt G bR z from hG.restrictScalars ℝ))
  let J : W →L[ℂ] ℂ :=
    (((innerSLFlip ℂ (G z)).comp a).comp C) + (innerSL ℂ (F (C z))).comp b
  let JR : W →L[ℝ] ℂ := (fderivInnerCLM ℂ (F (CR z),G z)).comp (aR.prod bR)
  have hEq : J.restrictScalars ℝ = JR := by
    ext x
    have hL : (J.restrictScalars ℝ) x =
        inner ℂ (a (C x)) (G z) + inner ℂ (F (C z)) (b x) := rfl
    rw [hL]
    change _ = fderivInnerCLM ℂ (F (CR z),G z) (aR x,bR x)
    rw [fderivInnerCLM_apply]
    change _ = inner ℂ (F (CR z)) (b x) + inner ℂ (a (CR x)) (G z)
    simp only [hCR]
    exact add_comm _ _
  have h' : HasFDerivAt (fun w => inner ℂ (F (CR w)) (G w)) JR z := hR
  have h'' : HasFDerivAt (fun w => inner ℂ (F (CR w)) (G w)) J z :=
    hasFDerivAt_of_restrictScalars ℝ h' hEq
  simpa only [hCR] using h''

theorem reflected_inner_differentiableAt (C : W →L⋆[ℂ] W) (CR : W →L[ℝ] W)
    (hCR : ∀ x, CR x = C x) {F G : W → H} {z : W}
    (hF : DifferentiableAt ℂ F (C z)) (hG : DifferentiableAt ℂ G z) :
    DifferentiableAt ℂ (fun w => inner ℂ (F (C w)) (G w)) z :=
  (reflected_inner_hasFDerivAt C CR hCR hF.hasFDerivAt hG.hasFDerivAt).differentiableAt

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube.NativePackets.ReflectedHolomorphy

noncomputable section
namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube.NativePackets.ComplexJets
open Set Filter TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube.NativePackets.PhysicalCharts
open scoped Topology InnerProductSpace

private def conjugateTuple (d : ℕ) : (Fin d → ℂ) →L⋆[ℂ] (Fin d → ℂ) where
  toFun := fun z i => star (z i)
  map_add' := by intro x y; funext i; exact star_add (x i) (y i)
  map_smul' := by
    intro a z
    funext i
    change star (a*z i) = (starRingEnd ℂ a)*star (z i)
    simp only [star_mul,starRingEnd_apply]
    ring
  cont := continuous_pi fun i => Complex.continuous_conj.comp (continuous_apply i)

private def conjugateTupleR (d : ℕ) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  ContinuousLinearMap.pi fun i => Complex.conjLIE.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (ContinuousLinearMap.proj i)

private theorem conjugateTuple_real (d : ℕ) (x : Fin d → ℝ) :
    conjugateTuple d (realVectorCutoff x) = realVectorCutoff x := by
  funext i
  change (starRingEnd ℂ) ((x i:ℝ):ℂ) = (x i:ℂ)
  exact Complex.conj_ofReal _

def physicalLeftBlock (m n : ℕ) : (Fin (m+n) → ℂ) →L[ℂ] (Fin m → ℂ) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (Fin.castAdd n i)

def physicalRightBlock (m n : ℕ) : (Fin (m+n) → ℂ) →L[ℂ] (Fin n → ℂ) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (Fin.natAdd m i)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The exact mixed Gram for two packets of different lengths on their
actual shared analytic chart. Neither of the two diagonal charts need
contain the other's scalar kernel; only the common allowed angular
domain controls this identity. -/
theorem actual_mixed_state_gram_from_real {m n : ℕ}
    {Wl : (Fin m → ℂ) → H} {Wr : (Fin n → ℂ) → H}
    {Ul : Set (Fin m → ℂ)} {Ur : Set (Fin n → ℂ)}
    (hUl : IsOpen Ul) (hUr : IsOpen Ur) (hL : DifferentiableOn ℂ Wl Ul)
    (hR : DifferentiableOn ℂ Wr Ur)
    {D : Set (Fin (m+n) → ℂ)} (hD : IsOpen D) {K : (Fin (m+n) → ℂ) → ℂ}
    (hK : DifferentiableOn ℂ K D)
    (hFace : ∀ z ∈ D, physicalLeftBlock m n (fun i => star (z i)) ∈ Ul ∧ physicalRightBlock m n z ∈ Ur)
    (hReal : ∀ x : Fin (m+n) → ℝ, realVectorCutoff x ∈ D →
      K (realVectorCutoff x) = inner ℂ (Wl (physicalLeftBlock m n (realVectorCutoff x)))
        (Wr (physicalRightBlock m n (realVectorCutoff x))))
    (hVertical : ∀ z ∈ D, ∀ t ∈ Icc (0:ℝ) 1, physicalVertical z ((t:ℂ)*Complex.I) ∈ D) :
    EqOn K (fun z => inner ℂ (Wl (physicalLeftBlock m n (fun i => star (z i))))
      (Wr (physicalRightBlock m n z))) D := by
  let C := conjugateTuple (m+n)
  let CR := conjugateTupleR (m+n)
  have hCC (z : Fin (m+n) → ℂ) : CR z = C z := by funext i; rfl
  have hG : DifferentiableOn ℂ
      (fun z => inner ℂ (Wl (physicalLeftBlock m n (C z))) (Wr (physicalRightBlock m n z))) D := by
    intro z hz
    have hl : physicalLeftBlock m n (C z) ∈ Ul := (hFace z hz).1
    have hr : physicalRightBlock m n z ∈ Ur := (hFace z hz).2
    have hLF : DifferentiableAt ℂ (Wl ∘ physicalLeftBlock m n) (C z) :=
      ((hL _ hl).differentiableAt (hUl.mem_nhds hl)).comp (C z) (physicalLeftBlock m n).differentiableAt
    have hRF : DifferentiableAt ℂ (Wr ∘ physicalRightBlock m n) z :=
      ((hR _ hr).differentiableAt (hUr.mem_nhds hr)).comp z (physicalRightBlock m n).differentiableAt
    exact (TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube.NativePackets.ReflectedHolomorphy.reflected_inner_differentiableAt C CR hCC hLF hRF).differentiableWithinAt
  have hReal' (x : Fin (m+n) → ℝ) (hx : realVectorCutoff x ∈ D) :
      K (realVectorCutoff x) =
        inner ℂ (Wl (physicalLeftBlock m n (C (realVectorCutoff x)))) (Wr (physicalRightBlock m n (realVectorCutoff x))) := by
    rw [show C (realVectorCutoff x) = realVectorCutoff x from conjugateTuple_real (m+n) x]
    exact hReal x hx
  intro z hz
  exact eq_of_real_along_physical_vertical hD hK hG hReal' (hVertical z hz)

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube.NativePackets.ComplexJets
