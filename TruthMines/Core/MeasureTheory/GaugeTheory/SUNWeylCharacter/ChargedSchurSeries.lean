/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.SUNWeylCharacter.ChargedSchurPairing
public import TruthMines.Core.MeasureTheory.GaugeTheory.SUNWeylCharacter.SchurExponential
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! # Absolute charged exponential Schur expansion

The actual full-unitary exponential integral has a single absolutely
convergent series over partitions, after the genuine determinant charge
selects both matching shifted weights. Uniform factorial bounds justify
termwise Haar integration of the full double exponential series.
-/

@[expose] public noncomputable section
set_option autoImplicit false
namespace TruthMines.Core.MeasureTheory.GaugeTheory.SUNWeylCharacter
open BigOperators Matrix Finset _root_.MeasureTheory Classical
open scoped Matrix
open SUNWeylIntegration CompactGraph CompactHarmonic
open TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
variable {N : ℕ}

/-- The single-partition term selected by the fixed determinant charge. -/
def chargedSchurTermMatrix [NeZero N] (ν : ℕ) (τ : ℂ) (A B : Matrix (Fin N) (Fin N) ℂ)
    (s : SchurPartition N) : ℂ :=
  (τ^(∑ i,s.val i)*schurTaylorWeight s) *
    (τ^(∑ i,(shiftedPartition s ν).val i)*schurTaylorWeight (shiftedPartition s ν)) *
      (B.det^ν * matrixSchur s (A*B) /
        ((irrepOfIndex (NeZero.pos N) (partitionIndex (NeZero.pos N) s)).dimension:ℂ))

/-- The charged series specialized to complex diagonal entries. -/
def chargedSchurTerm [NeZero N] (ν : ℕ) (τ : ℂ) (x y : Fin N → ℂ)
    (s : SchurPartition N) : ℂ :=
  chargedSchurTermMatrix ν τ (diagonal x) (diagonal y) s

set_option maxHeartbeats 800000 in
open scoped Matrix.Norms.L2Operator in
/-- Absolute convergence and equality of the full charged exponential
Schur series for all complex matrix pairs. -/
theorem hasSum_charged_matrix [NeZero N] (ν : ℕ) (τ : ℂ) (hτ : τ≠0) (A B : Matrix (Fin N) (Fin N) ℂ) :
    HasSum (chargedSchurTermMatrix ν τ A B)
      (∫ U : UN N, U.val.det^ν *
        Complex.exp (τ*((A*U.val).trace+(B*U.valᴴ).trace)) ∂unHaar N) ∧
    Summable (fun s => ‖chargedSchurTermMatrix ν τ A B s‖) := by
  classical
  let hN := NeZero.pos N
  let _ : Nonempty (Fin N) := ⟨⟨0,hN⟩⟩
  let L (s : SchurPartition N) := τ^(∑ i,s.val i)*schurTaylorWeight s
  let F (p : SchurPartition N × SchurPartition N) (U : UN N) :=
    (L p.1*L p.2)*(U.val.det^ν*matrixSchur p.1 (A*U.val)*matrixSchur p.2 (B*U.valᴴ))
  have hn (U : UN N) : ‖U.val‖=1 := CStarRing.norm_of_mem_unitary U.prop
  have hn' (U : UN N) : ‖U.valᴴ‖=1 := by rw [← Matrix.star_eq_conjTranspose,norm_star,hn]
  have hd (U : UN N) : ‖U.val.det‖=1 :=
    CStarRing.norm_of_mem_unitary (Matrix.det_of_mem_unitary U.prop)
  have hA (U : UN N) : ‖A*U.val‖≤‖A‖ := by rw [← mul_one ‖A‖,← hn U]; exact norm_mul_le ..
  have hB (U : UN N) : ‖B*U.valᴴ‖≤‖B‖ := by simpa [hn'] using norm_mul_le B U.valᴴ
  obtain ⟨C,hC,hca⟩ := matrixSchur_taylor_bound hN τ
    (norm_nonneg A) (show ‖A‖<‖A‖+1 by linarith)
  obtain ⟨D,hD,hcb⟩ := matrixSchur_taylor_bound hN τ
    (norm_nonneg B) (show ‖B‖<‖B‖+1 by linarith)
  let MA (s : SchurPartition N) := C*(‖schurTaylorWeight s‖*(‖τ‖*(‖A‖+1))^(∑ i,s.val i))
  let MB (s : SchurPartition N) := D*(‖schurTaylorWeight s‖*(‖τ‖*(‖B‖+1))^(∑ i,s.val i))
  have hMA : Summable MA := (summable_schurTaylor_majorant _ (by positivity)).mul_left C
  have hMB : Summable MB := (summable_schurTaylor_majorant _ (by positivity)).mul_left D
  have hMa (s : SchurPartition N) : 0≤MA s := by dsimp [MA]; positivity
  have hMb (s : SchurPartition N) : 0≤MB s := by dsimp [MB]; positivity
  have hboundA (s : SchurPartition N) (U : UN N) :
      ‖L s*matrixSchur s (A*U.val)‖≤MA s := hca s _ (hA U)
  have hboundB (s : SchurPartition N) (U : UN N) :
      ‖L s*matrixSchur s (B*U.valᴴ)‖≤MB s := hcb s _ (hB U)
  have hMAn : Summable (fun s => ‖MA s‖) := hMA.congr (fun s => (Real.norm_of_nonneg (hMa s)).symm)
  have hMBn : Summable (fun s => ‖MB s‖) := hMB.congr (fun s => (Real.norm_of_nonneg (hMb s)).symm)
  have hM : Summable (fun p : SchurPartition N × SchurPartition N => MA p.1*MB p.2) :=
    summable_mul_of_summable_norm hMAn hMBn
  have hF (p : SchurPartition N × SchurPartition N) (U : UN N) :
      F p U = U.val.det^ν*((L p.1*matrixSchur p.1 (A*U.val))*
        (L p.2*matrixSchur p.2 (B*U.valᴴ))) := by dsimp [F]; ring
  have hi (p : SchurPartition N × SchurPartition N) : Integrable (F p) (unHaar N) :=
    (continuous_const.mul (((continuous_subtype_val.matrix_det.pow ν).mul
      ((continuous_matrixSchur p.1).comp (continuous_const.mul continuous_subtype_val))).mul
      ((continuous_matrixSchur p.2).comp (continuous_const.mul continuous_subtype_val.star)))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hbound (p : SchurPartition N × SchurPartition N) (U : UN N) :
      ‖F p U‖≤MA p.1*MB p.2 := by
    rw [hF,norm_mul,norm_pow,hd,one_pow,one_mul,norm_mul]
    exact mul_le_mul (hboundA p.1 U) (hboundB p.2 U) (norm_nonneg _) (hMa _)
  have hni : Summable (fun p => ∫ U, ‖F p U‖ ∂unHaar N) := by
    refine Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _)) ?_ hM
    intro p
    simpa using integral_mono (hi p).norm (integrable_const (MA p.1*MB p.2)) (hbound p)
  have h := hasSum_integral_of_summable_integral_norm hi hni
  have hp (U : UN N) : (∑' p, F p U) =
      U.val.det^ν*Complex.exp (τ*((A*U.val).trace+(B*U.valᴴ).trace)) := by
    let f (s : SchurPartition N) := L s*matrixSchur s (A*U.val)
    let g (s : SchurPartition N) := L s*matrixSchur s (B*U.valᴴ)
    have hsa : Summable (fun s => ‖f s‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun s => hboundA s U) hMA
    have hsb : Summable (fun s => ‖g s‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun s => hboundB s U) hMB
    have hfa : HasSum f (Complex.exp (τ*(A*U.val).trace)) :=
      hasSum_exp_matrixSchur hN τ hτ _
    have hfb : HasSum g (Complex.exp (τ*(B*U.valᴴ).trace)) :=
      hasSum_exp_matrixSchur hN τ hτ _
    have hprod : Summable (fun p : SchurPartition N × SchurPartition N => f p.1*g p.2) :=
      summable_mul_of_summable_norm hsa hsb
    have hh := hfa.mul hfb hprod
    have hh' := hh.mul_left (U.val.det^ν)
    rw [← Complex.exp_add,← mul_add] at hh'
    rw [← hh'.tsum_eq]
    apply tsum_congr
    intro p
    exact hF p U
  simp_rw [hp] at h
  let G (p : SchurPartition N × SchurPartition N) := ∫ U, F p U ∂unHaar N
  let S : Set (SchurPartition N × SchurPartition N) := {p | p.2=shiftedPartition p.1 ν}
  have hI (p : SchurPartition N × SchurPartition N) :
      G p = if p.2=shiftedPartition p.1 ν then chargedSchurTermMatrix ν τ A B p.1 else 0 := by
    change (∫ U, (L p.1*L p.2)*(U.val.det^ν*matrixSchur p.1 (A*U.val)*
      matrixSchur p.2 (B*U.valᴴ)) ∂unHaar N) = _
    rw [integral_const_mul,charged_matrixSchur]
    split_ifs with ht
    · simp only [chargedSchurTermMatrix,L,ht]
    · simp
  let e : SchurPartition N ≃ S :=
    { toFun := fun s => ⟨(s,shiftedPartition s ν),rfl⟩
      invFun := fun p => p.val.1
      left_inv := fun _ => rfl
      right_inv := fun p => Subtype.ext (Prod.ext rfl p.prop.symm) }
  have hE (s : SchurPartition N) : G (e s).val = chargedSchurTermMatrix ν τ A B s := by
    rw [hI]; simp [e]
  have hnG : Summable (fun p => ‖G p‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => norm_integral_le_integral_norm _) hni
  have hnS : Summable (fun s => ‖chargedSchurTermMatrix ν τ A B s‖) := by
    simpa only [Function.comp_def,hE] using
      hnG.comp_injective (Subtype.val_injective.comp e.injective)
  have hT : (∑' s, chargedSchurTermMatrix ν τ A B s) = ∑' p, G p := by
    simp_rw [← hE]
    rw [e.tsum_eq (fun p : S => G p.val),_root_.tsum_subtype]
    apply tsum_congr
    intro p
    rw [Set.indicator_apply]
    split_ifs with hp
    · rfl
    · have hne : p.2≠shiftedPartition p.1 ν := hp
      simp [hI,hne]
  refine ⟨?_,hnS⟩
  rw [← h.tsum_eq,← hT]
  exact hnS.of_norm.hasSum


/-- Absolute convergence of the same series specialized to diagonal entries. -/
theorem hasSum_charged_diagonal [NeZero N] (ν : ℕ) (τ : ℂ) (hτ : τ≠0) (x y : Fin N → ℂ) :
    HasSum (chargedSchurTerm ν τ x y)
      (∫ U : UN N, U.val.det^ν *
        Complex.exp (τ*((diagonal x*U.val).trace+(diagonal y*U.valᴴ).trace)) ∂unHaar N) ∧
    Summable (fun s => ‖chargedSchurTerm ν τ x y s‖) :=
  hasSum_charged_matrix ν τ hτ (diagonal x) (diagonal y)

end TruthMines.Core.MeasureTheory.GaugeTheory.SUNWeylCharacter
