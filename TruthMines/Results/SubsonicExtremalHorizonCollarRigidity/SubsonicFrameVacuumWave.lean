/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeIKFrameWaveSource5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeMovingWaveLowerOrder5
import Mathlib.Tactic.NoncommRing

/-!
# The actual vacuum wave for curvature in the transported frame

The pure Riemann curvature source is the already verified Penrose
contraction. Arbitrary moving-frame naturality is used first, before
isolating the scalar wave and its ordinary connection correction.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open Set Finset Matrix
open scoped ContDiff BigOperators
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open IKFive

/-- The actual quadratic Penrose source in any frame. -/
def frameVacuumPenrose (G:Matrix (Fin 5) (Fin 5) ℝ) (R:IKTensor5 3) : IKTensor5 3 :=
  fun k i => -ikFrameTrace5 G (ikFramePenrose5 R R) k i

theorem nativeVacuumWave_eq {g:Sym2Field5} {U:Set Vec5}
    (hg:SatisfiesEinsteinVacuum5 g U) {x:Vec5} (hx:x∈U) :
    nativeTensorWave5 g (nativeRiemannTensor5 g) x =
      frameVacuumPenrose (g x)⁻¹ (nativeRiemannTensor5 g x) := by
  funext k i
  change nativeTensorWave5 g (ikTensorField13_5 (riemann5 g)) x k i = _
  rw [nativeIKTensorWave_eq_cov14_5]
  rw [penrose_einstein_vacuum_riemann_wave_equation hg hx]
  simp only [frameVacuumPenrose,ikFrameTrace5,ikFramePenrose5_apply,nativeRiemannTensor5,
    Fin.cons_zero,Matrix.cons_val_zero]
  rfl

theorem frameVacuumPenrose_transform (B:Matrix (Fin 5) (Fin 5) ℝ) (hB:B.det≠0)
    (G:Matrix (Fin 5) (Fin 5) ℝ) (R:IKTensor5 3) :
    frameTensor B (frameVacuumPenrose G R) =
      frameVacuumPenrose (B⁻¹*G*(B⁻¹).transpose) (frameTensor B R) := by
  funext k i
  unfold frameVacuumPenrose
  have h := frameTensor_const_mul5 B (-1) (ikFrameTrace5 G (ikFramePenrose5 R R)) k i
  simp only [neg_mul,one_mul] at h
  rw [h,ikFrameTrace_transform5 B hB,frameTensor_ikFramePenrose5 B hB]

/-- The true scalar wave of one ordinary frame component, with all
covariant derivative slots in the canonical connection order. -/
def componentScalarWave (g B:Sym2Field5) (f:Vec5→ℝ) (x:Vec5) : ℝ :=
  ∑ a:Fin 5,∑ b:Fin 5,(nativeFrameMetric5 g B x)⁻¹ a b*
    (frameDirectional5 B (fun z=>frameDirectional5 B f z b) x a -
      ∑ s:Fin 5,movingFrameConnection5 g B x a s b*frameDirectional5 B f x s)

/-- The ordinary curvature components really satisfy the scalar wave
with a quadratic algebraic source and derivative-loss-free connection
terms. This is an equation of the actual vacuum metric, not a new
hypothesis on independent arrays. -/
theorem componentScalarWave_curvature {g B:Sym2Field5} {U:Set Vec5}
    (hg:SatisfiesEinsteinVacuum5 g U)
    (hB:∀ i j,ContDiffOn ℝ ∞ (fun z=>B z i j) U)
    (hdB:∀ z∈U,(B z).det≠0)
    (hC:∀ a i j,ContDiffOn ℝ ∞ (fun z=>movingFrameConnection5 g B z a i j) U)
    (ht:∀ k i,ContDiffOn ℝ ∞ (fun z=>frameTensor (B z) (nativeRiemannTensor5 g z) k i) U)
    {x:Vec5} (hx:x∈U) (k:Fin 5) (i:Fin 3→Fin 5) :
    let t:=fun z=>frameTensor (B z) (nativeRiemannTensor5 g z)
    componentScalarWave g B (fun z=>t z k i) x =
      frameVacuumPenrose (nativeFrameMetric5 g B x)⁻¹ (t x) k i -
      ∑ a:Fin 5,∑ b:Fin 5,(nativeFrameMetric5 g B x)⁻¹ a b*
        frameTensorWaveError5 g B t x a b k i := by
  intro t
  have hdg : ∀ z∈U,(g z).det≠0 := fun z hz=>(hg.lorentzian z hz).det_neg.ne
  have hw := nativeMovingTensorWave_eq5 hg.isOpen_domain hg.smooth hdg hB hdB
    (nativeRiemannTensor_smooth5 hg.isOpen_domain hg.smooth hdg) hx k i
  rw [nativeVacuumWave_eq hg hx,frameVacuumPenrose_transform _ (hdB x hx)] at hw
  have hG : (nativeFrameMetric5 g B x)⁻¹ =
      (B x)⁻¹*(g x)⁻¹*((B x)⁻¹).transpose := by
    unfold nativeFrameMetric5
    let A:=B x
    let N:=(Aᵀ*g x*A)⁻¹
    have h := nativeFrameInverse_congruence5 (g x) A (hdg x hx) (hdB x hx)
    have hdAt:(Aᵀ).det≠0 := by simpa [A] using hdB x hx
    change N=A⁻¹*(g x)⁻¹*(A⁻¹).transpose
    calc
      N=(A⁻¹*A)*N*(Aᵀ*(Aᵀ)⁻¹) := by
        rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hdB x hx)),
          Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdAt),one_mul,mul_one]
      _=A⁻¹*(A*N*Aᵀ)*(Aᵀ)⁻¹ := by noncomm_ring
      _=A⁻¹*(g x)⁻¹*(A⁻¹).transpose := by
        change A*N*Aᵀ=(g x)⁻¹ at h
        rw [h,Matrix.transpose_nonsing_inv]
  rw [←hG] at hw
  simp_rw [movingFrameSecondDerivative_error5 hg.isOpen_domain g hB hC ht hx,
    mul_add,Finset.sum_add_distrib] at hw
  dsimp [componentScalarWave,t]
  linarith only [hw]

end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
