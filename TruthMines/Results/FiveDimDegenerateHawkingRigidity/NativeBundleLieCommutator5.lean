/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeBundleFlux5
public import Mathlib.Analysis.Calculus.VectorField

@[expose] public noncomputable section

open Filter Finset Function Matrix Set
open scoped ContDiff BigOperators InnerProductSpace Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity

/-- The bracket of two genuine bundle directional operators consists
of the ordinary vector-field bracket and a pointwise endomorphism.
This uses the second derivative symmetry theorem in Mathlib, not a
formal operator-domain or adjoint postulate. -/
theorem nativeBundleDirectional_commutator4 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E]
    {X Y : Vec4→Vec4} {A B : Vec4→E→L[ℝ]E} {f : Vec4→E} {x : Vec4}
    (hX : DifferentiableAt ℝ X x) (hY : DifferentiableAt ℝ Y x)
    (hA : DifferentiableAt ℝ A x) (hB : DifferentiableAt ℝ B x)
    (hf : ContDiffAt ℝ 2 f x) :
    nativeBundleDirectional4 X A (nativeBundleDirectional4 Y B f) x-
      nativeBundleDirectional4 Y B (nativeBundleDirectional4 X A f) x=
      fderiv ℝ f x (VectorField.lieBracket ℝ X Y x)+
      (fderiv ℝ B x (X x)) (f x)-(fderiv ℝ A x (Y x)) (f x)+
      A x (B x (f x))-B x (A x (f x)) := by
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) x := (hf.fderiv_right (by decide : 1+1≤(2 : ℕ∞ω))).differentiableAt (by simp)
  have hfu : DifferentiableAt ℝ f x := hf.differentiableAt (by simp)
  have hXf : DifferentiableAt ℝ (fun z=>fderiv ℝ f z (X z)) x := hdf.clm_apply hX
  have hYf : DifferentiableAt ℝ (fun z=>fderiv ℝ f z (Y z)) x := hdf.clm_apply hY
  unfold nativeBundleDirectional4
  rw [fderiv_fun_add hYf (hB.clm_apply hfu),fderiv_fun_add hXf (hA.clm_apply hfu),
    fderiv_clm_apply hB hfu,fderiv_clm_apply hA hfu]
  simp only [_root_.add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,map_add]
  rw [VectorField.fderiv_apply_lieBracket hf (by simp) hY hX]
  abel

/-- Cancellation of the derivative-index rotation in the quadratic
Rellich identity. A rotation of the differentiation frame must be
included both in the coefficient derivative and the commutator;
the individually singular terms cancel exactly. -/
lemma nativeDerivativeIndexRotation_cancel {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (G J : ι→ι→ℝ) (z : ι→E)
    (hG : ∀ i j,G i j=G j i) (hJ : ∀ i j,J i j= -J j i) :
    (1/2:ℝ)*(∑ i,∑ j,(∑ k,(J i k*G k j-G i k*J k j))*⟪z i,z j⟫_ℝ)+
      ∑ i,⟪(∑ j,G i j • z j),(∑ k,J i k • z k)⟫_ℝ=0 := by
  have h1 :
      (∑ i,∑ j,(∑ k,J i k*G k j)*⟪z i,z j⟫_ℝ)=
      -(∑ i,∑ j,∑ k,G i j*J i k*⟪z j,z k⟫_ℝ) := by
    simp_rw [Finset.sum_mul]
    calc
      _ = ∑ j,∑ i,∑ k,J i k*G k j*⟪z i,z j⟫_ℝ := Finset.sum_comm
      _ = ∑ j,∑ k,∑ i,J i k*G k j*⟪z i,z j⟫_ℝ := Finset.sum_congr rfl fun j _=>Finset.sum_comm
      _ = ∑ k,∑ j,∑ i,J i k*G k j*⟪z i,z j⟫_ℝ := Finset.sum_comm
      _ = ∑ k,∑ j,∑ i,-(G k j*J k i*⟪z j,z i⟫_ℝ) :=
        Finset.sum_congr rfl fun k _=>Finset.sum_congr rfl fun j _=>Finset.sum_congr rfl fun i _=>by
          rw [hJ i k,real_inner_comm (z i) (z j)]
          ring
      _ = _ := by simp only [Finset.sum_neg_distrib]
  have h2 :
      (∑ i,∑ j,(∑ k,G i k*J k j)*⟪z i,z j⟫_ℝ)=
      ∑ i,∑ j,∑ k,G i j*J i k*⟪z j,z k⟫_ℝ := by
    simp_rw [Finset.sum_mul]
    calc
      _ = ∑ i,∑ k,∑ j,G i k*J k j*⟪z i,z j⟫_ℝ := Finset.sum_congr rfl fun i _=>Finset.sum_comm
      _ = ∑ k,∑ i,∑ j,G i k*J k j*⟪z i,z j⟫_ℝ := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun k _=>Finset.sum_congr rfl fun i _=>Finset.sum_congr rfl fun j _=>by
        rw [hG i k]
  have h3 : (∑ i,⟪(∑ j,G i j • z j),(∑ k,J i k • z k)⟫_ℝ)=
      ∑ i,∑ j,∑ k,G i j*J i k*⟪z j,z k⟫_ℝ := by
    refine Finset.sum_congr rfl fun i _=>?_
    simp only [sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _=>Finset.sum_congr rfl fun k _=>by ring
  simp only [Finset.sum_sub_distrib,sub_mul,h1,h2,h3]
  ring

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
