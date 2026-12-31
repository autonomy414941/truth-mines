/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicRadialParallelFrame
import Mathlib.Tactic.NoncommRing

/-!
# Actual Gram preservation for the affine parallel frame

Metric compatibility is used in its already verified coordinate
form. The matrix product rule is proved entry by entry, so no
matrix operator-norm instance or boundedness of the connection is
needed. The complete Gram matrix is preserved, not just individual
null vectors.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open Filter Set Finset Matrix
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
namespace NormalChart4

open TruthMines.Core.Geometry.Lorentzian

variable {S:HorizonShell4} (c:NormalChart4 S)

private lemma matrix_mul_hasDerivAt_entry {A B:ℝ→Matrix I I ℝ} {t:ℝ}
    {A' B':Matrix I I ℝ}
    (hA:∀ i j:I,HasDerivAt (fun s=>A s i j) (A' i j) t)
    (hB:∀ i j:I,HasDerivAt (fun s=>B s i j) (B' i j) t) (i j:I) :
    HasDerivAt (fun s=>(A s*B s) i j) ((A'*B t+A t*B') i j) t := by
  have h := HasDerivAt.fun_sum (u:=Finset.univ)
    (A:=fun (k:I) s=>A s i k*B s k j) (fun k _=>(hA i k).mul (hB k j))
  simpa only [Matrix.mul_apply,Matrix.add_apply,Finset.sum_add_distrib] using h

private lemma radialGram_derivative_algebra (G J A:Matrix I I ℝ) :
    ((-(A*Jᵀ))*G+A*(Jᵀ*G+G*J))*Aᵀ+
      (A*G)*(-(A*Jᵀ))ᵀ=0 := by
  rw [Matrix.transpose_neg,Matrix.transpose_mul,Matrix.transpose_transpose]
  noncomm_ring

/-- The five real vectors solving the actual affine-coordinate
parallel transport system preserve the complete metric matrix. -/
theorem radialParallel_gram {Ω:ℝ} {g:MetricField}
    (hg:GaussianNullVacuumData4 S Ω g) {ε:ℝ} (hε:0<ε) {z:E}
    (hz:∀ r∈Ioo (-ε) ε,z+r • e 1∈c.spacetimeDomain)
    {F:ℝ→FrameColumns}
    (hF:∀ r∈Ioo (-ε) ε,∀ i a:I,
      HasDerivAt (fun s=>F s i a) (-∑ b:I,c.Γc g (z+r • e 1) a 1 b*F r i b) r)
    (hzero:F 0=e) {r:ℝ} (hr:r∈Ioo (-ε) ε) :
    (show Matrix I I ℝ from F r)*c.metric g (z+r • e 1)*(show Matrix I I ℝ from F r)ᵀ=
      c.metric g z := by
  let A:ℝ→Matrix I I ℝ:=fun s=>F s
  let G:ℝ→Matrix I I ℝ:=fun s=>c.metric g (z+s • e 1)
  let J:ℝ→Matrix I I ℝ:=fun s a b=>c.Γc g (z+s • e 1) a 1 b
  have hA (s:ℝ) (hs:s∈Ioo (-ε) ε) (i a:I) :
      HasDerivAt (fun t=>A t i a) ((-(A s*(J s)ᵀ)) i a) s := by
    refine (hF s hs i a).congr_deriv ?_
    simp only [A,J,Matrix.neg_apply,Matrix.mul_apply,Matrix.transpose_apply]
    congr 1
    exact Finset.sum_congr rfl fun _ _=>mul_comm _ _
  have hG (s:ℝ) (hs:s∈Ioo (-ε) ε) (i j:I) :
      HasDerivAt (fun t=>G t i j) (((J s)ᵀ*G s+G s*J s) i j) s := by
    have hD : DifferentiableAt ℝ (fun y=>c.metric g y i j) (z+s • e 1) :=
      ((c.metric_smooth hg i j).contDiffAt (c.spacetimeDomain_open.mem_nhds (hz s hs))).differentiableAt (by simp)
    have h := hD.hasFDerivAt.comp_hasDerivAt s (affineLine_hasDerivAt z (e 1) s)
    refine h.congr_deriv ?_
    change D 1 (fun y=>c.metric g y i j) (z+s • e 1)=_
    rw [show D 1 (fun y=>c.metric g y i j) (z+s • e 1) =
      (∑ l:I,c.metric g (z+s • e 1) j l*c.Γc g (z+s • e 1) l 1 i)+
        ∑ l:I,c.metric g (z+s • e 1) i l*c.Γc g (z+s • e 1) l 1 j from
        Coordinate.metric_compatible e c.spacetimeDomain_open
          (fun _ hy=>c.metric_symmetric hg hy) (hz s hs)
          (c.metric_det_ne_zero hg (hz s hs)) 1 i j]
    simp only [J,G,Matrix.add_apply,Matrix.mul_apply,Matrix.transpose_apply]
    congr 1
    refine Finset.sum_congr rfl fun l _=>?_
    rw [show c.metric g (z+s • e 1) j l=c.metric g (z+s • e 1) l j from
      congrFun (congrFun (c.metric_symmetric hg (hz s hs)) l) j,mul_comm]
    rfl
  have hzero' (s:ℝ) (hs:s∈Ioo (-ε) ε) (i j:I) :
      HasDerivAt (fun t=>(A t*G t*(A t)ᵀ) i j) 0 s := by
    have hprod:=matrix_mul_hasDerivAt_entry (hA s hs) (hG s hs)
    have hT (i j:I) :
        HasDerivAt (fun t=>(A t)ᵀ i j) ((-(A s*(J s)ᵀ))ᵀ i j) s :=
      hA s hs j i
    have hfull:=matrix_mul_hasDerivAt_entry hprod hT i j
    rw [radialGram_derivative_algebra,Matrix.zero_apply] at hfull
    exact hfull
  ext i j
  have h0 : (0:ℝ)∈Ioo (-ε) ε := ⟨by linarith,hε⟩
  have hconst : (A r*G r*(A r)ᵀ) i j=(A 0*G 0*(A 0)ᵀ) i j :=
    (convex_Ioo (-ε) ε).is_const_of_fderivWithin_eq_zero
      (fun s hs=>(hzero' s hs i j).differentiableAt.differentiableWithinAt)
      (fun s hs=>by
        rw [fderivWithin_eq_fderiv (isOpen_Ioo.uniqueDiffWithinAt hs)
          (hzero' s hs i j).differentiableAt,((hzero' s hs i j).hasFDerivAt).fderiv]
        simp) hr h0
  change (A r*G r*(A r)ᵀ) i j =_
  rw [hconst]
  have hI : A 0=1 := by
    unfold A
    rw [hzero]
    ext a b
    simp [e,Matrix.one_apply,Pi.single_apply,eq_comm]
  rw [hI,Matrix.transpose_one,one_mul,mul_one]
  simp [G]

/-- Nonsingularity of the real frame is a consequence of preserved
Gram and the actual metric determinant. -/
lemma radialParallel_frame_det {Ω:ℝ} {g:MetricField}
    (hg:GaussianNullVacuumData4 S Ω g) {z x:E}
    (hz:z∈c.spacetimeDomain) (A:Matrix I I ℝ)
    (hGram:A*c.metric g x*Aᵀ=c.metric g z) :
    A.det≠0 := by
  intro h
  have he:=congrArg Matrix.det hGram
  rw [Matrix.det_mul,Matrix.det_mul,h,zero_mul,zero_mul] at he
  exact c.metric_det_ne_zero hg hz he.symm

end NormalChart4
end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

