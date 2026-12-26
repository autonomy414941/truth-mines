/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.Lorentzian.HorizontalSpin.DiracLichnerowicz
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Local Spin(3) gauge covariance

Two orthonormal spin trivializations of the same geometric connection
are related by a smooth unit quaternion lift of their frame rotation.
The ordinary spin connection, and then its full Clifford trace, obey
the corresponding gauge covariance. This is the local transition law;
a global spin structure itself is separate topological input. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Set
open scoped Manifold ContDiff Topology BigOperators RealInnerProductSpace
namespace TruthMines.Core.Geometry.Lorentzian.HorizontalSpin
open scoped TruthMines.Core.Geometry.Lorentzian.HorizontalSpin

private theorem center_of_cliff (z : Spinor)
    (hI : z * cliff 0 = cliff 0 * z) (hJ : z * cliff 1 = cliff 1 * z) :
    z = (z.re : Spinor) := by
  have hy := congrArg (fun z : Spinor => z.imK) hI
  have hz := congrArg (fun z : Spinor => z.imJ) hI
  have hx := congrArg (fun z : Spinor => z.imK) hJ
  simp [cliff_eq] at hx hy hz
  ext <;> simp <;> linarith

private theorem inner_right_mul (q z : Spinor) :
    ⟪q*z,q⟫ = Quaternion.normSq q * z.re := by
  simp [Quaternion.inner_def,Quaternion.normSq_def']
  ring

/-- The unit quaternion transition is an isometry of the real spinor
inner product (in particular also of the real Dirac current). -/
theorem unitQuaternion_inner (q z w : Spinor) (hq : ‖q‖ = 1) :
    ⟪q*z,q*w⟫ = ⟪z,w⟫ := by
  have h : ⟪q*z,q*w⟫ = Quaternion.normSq q * ⟪z,w⟫ := by
    simp [Quaternion.inner_def,Quaternion.normSq_def']
    ring
  rw [h,Quaternion.normSq_eq_norm_mul_self,hq]
  simp

/-- Invariance of the complete spatial Clifford trace under an
orthogonal basis change. -/
theorem orthogonal_clifford_trace (u : Fin 3 → Triple) (S : Fin 3 → Spinor)
    (ho : ∀ j k, (∑ i, u i j * u i k) = if j=k then 1 else 0) :
    (∑ i, symbol (u i) * (∑ k, u i k • S k)) = ∑ j, cliff j * S j := by
  calc
    _ = ∑ i, ∑ j, ∑ k, (u i j * u i k) • (cliff j * S k) := by
      simp only [symbol_component_sum,Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,mul_smul_comm,
        Finset.smul_sum,smul_smul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      simp only [mul_comm]
    _ = ∑ j, ∑ k, (∑ i, u i j * u i k) • (cliff j * S k) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_comm]
      simp only [Finset.sum_smul]
    _ = _ := by
      simp [ho,ite_smul]

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I₀" => 𝓘(ℝ,E)
local notation "Field" => PseudoRiemannianMetric.TangentField I₀ M
local notation "SmoothSpin" f => ContMDiff I₀ 𝓘(ℝ,Spinor) ∞ f
namespace FramedGeometry
variable (A B : FramedGeometry E M)

theorem cliffordField_frame (i : Fin 3) (p : M) :
    A.cliffordField (A.frame i) p = cliff i := by
  have h : A.component p (A.frame i p) = Pi.single i 1 := by
    funext j
    simp [component,frame,A.gram,Pi.single_apply,eq_comm]
  rw [cliffordField,h,cliff]

variable (q : M → Spinor) (hq : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,Spinor) ∞ q) (hunit : ∀ p, ‖q p‖ = 1)
    (hg : A.g = B.g)
    (hrot : ∀ p v, symbol (B.component p v) * q p = q p * symbol (A.component p v))

include hq hunit hg hrot

private theorem gauge_defect_zero (X : Field) (p : M) :
    dir X q p + B.spinRate X p * q p - q p * A.spinRate X p = 0 := by
  let z := q p
  let T := dir X q p + B.spinRate X p * z - z * A.spinRate X p
  have huv : Quaternion.normSq z = 1 := by simp [Quaternion.normSq_eq_norm_mul_self,z,hunit p]
  have hl : star z * z = 1 := by simp [Quaternion.star_mul_self,huv]
  have hr : z * star z = 1 := by simp [Quaternion.self_mul_star,huv]
  have intertwiner (Y : Field) (hY : CMDiff ∞ (T% Y)) :
      B.cliffordField Y p * T = T * A.cliffordField Y p := by
    let F := A.cliffordField Y
    let G := B.cliffordField Y
    let R := B.spinRate X p
    let S := A.spinRate X p
    have he : (fun x => G x * q x) = fun x => q x * F x :=
      funext fun x => hrot x (Y x)
    have hd := congrArg (fun f : M → Spinor => dir X f p) he
    rw [dir_mul _ _ _ (B.cliffordField_smooth Y hY) hq,
      dir_mul _ _ _ hq (A.cliffordField_smooth Y hY)] at hd
    have hi : G p*z = z*F p := hrot p (Y p)
    have hb := B.cliffordField_rate X Y hY p
    have ha := A.cliffordField_rate X Y hY p
    have hh := hrot p (B.cov Y p (X p))
    rw [A.cov_eq_at B hg p Y ((hY p).mdifferentiableAt (by simp)) (X p)] at ha
    change G p * T = T * F p
    apply sub_eq_zero.mp
    calc
      G p*T - T*F p =
        (G p*dir X q p + dir X G p*z - (z*dir X F p + dir X q p*F p)) +
        (z*(dir X F p + (S*F p-F p*S)) - (dir X G p + (R*G p-G p*R))*z) +
        R*(G p*z-z*F p) - (G p*z-z*F p)*S := by
        dsimp [T,R,S]
        noncomm_ring
      _ = 0 := by
        rw [hd,sub_self]
        rw [show dir X F p + (S*F p-F p*S) =
          symbol (A.component p (B.cov Y p (X p))) from ha]
        rw [show dir X G p + (R*G p-G p*R) =
          symbol (B.component p (B.cov Y p (X p))) from hb]
        rw [hh,sub_self,hi,sub_self]
        simp
  let K := star z * T
  have commute (i : Fin 3) : K * cliff i = cliff i * K := by
    have hi := intertwiner (A.frame i) (A.frame_smooth i)
    rw [A.cliffordField_frame] at hi
    have hrot' : B.cliffordField (A.frame i) p * z = z * cliff i := by
      have h := hrot p (A.frame i p)
      change B.cliffordField (A.frame i) p * z = z * A.cliffordField (A.frame i) p at h
      rwa [A.cliffordField_frame] at h
    have hbar : star z * B.cliffordField (A.frame i) p = cliff i * star z := by
      calc
        _ = (star z * B.cliffordField (A.frame i) p) * (z * star z) := by rw [hr,mul_one]
        _ = (star z * (B.cliffordField (A.frame i) p * z)) * star z := by simp [mul_assoc]
        _ = _ := by rw [hrot',← mul_assoc,hl,one_mul]
    change (star z*T)*cliff i = cliff i*(star z*T)
    rw [mul_assoc,←hi,←mul_assoc,hbar,mul_assoc]
  have hk := center_of_cliff K (commute 0) (commute 1)
  have hnorm : (fun x => ⟪q x,q x⟫) = fun _ => (1:ℝ) := by
    funext x
    simp [real_inner_self_eq_norm_mul_norm,hunit x]
  have hd := dir_inner X q q hq hq p
  rw [hnorm,dir_const] at hd
  have hd0 : ⟪dir X q p,z⟫ = 0 := by
    change 0 = ⟪dir X q p,z⟫ + ⟪z,dir X q p⟫ at hd
    linarith [real_inner_comm z (dir X q p)]
  have hb0 : ⟪B.spinRate X p*z,z⟫ = 0 := by
    have h := spinLift_skew (B.omega p (X p)) z z
    change ⟪B.spinRate X p*z,z⟫ = - ⟪z,B.spinRate X p*z⟫ at h
    linarith [real_inner_comm z (B.spinRate X p*z)]
  have ha0 : ⟪z*A.spinRate X p,z⟫ = 0 := by
    rw [inner_right_mul]
    simp [spinRate,spinLift,symbol]
  have hT : ⟪T,z⟫ = 0 := by simp [T,inner_add_left,inner_sub_left,hd0,hb0,ha0]
  have hKre : K.re = 0 := by
    rw [Quaternion.inner_def] at hT
    change (star z*T).re = 0
    simpa [Quaternion.re_mul,mul_comm] using hT
  have hK : K = 0 := by rw [hk,hKre]; rfl
  change T = 0
  calc
    T = z * K := by simp [K,← mul_assoc,hr]
    _ = 0 := by rw [hK,mul_zero]

/-- The local connection transforms under the actual Spin(3) lift of
an orthonormal-frame rotation. Clifford compatibility and the real
metric rule force the transition law. -/
theorem spinAlong_gauge (X : Field) (ψ : M → Spinor) (hψ : SmoothSpin ψ) (p : M) :
    B.spinAlong X (fun x => q x * ψ x) p = q p * A.spinAlong X ψ p := by
  have h := A.gauge_defect_zero B q hq hunit hg hrot X p
  change dir X (fun x => q x*ψ x) p + B.spinRate X p*(q p*ψ p) =
    q p*(dir X ψ p + A.spinRate X p*ψ p)
  rw [dir_mul X q ψ hq hψ]
  apply sub_eq_zero.mp
  calc
    _ = (dir X q p + B.spinRate X p*q p - q p*A.spinRate X p)*ψ p := by noncomm_ring
    _ = 0 := by rw [h,zero_mul]

/-- The Dirac operator transforms by the same unitary gauge law; the
basis contraction is invariant under the actual orthonormal change. -/
theorem dirac_gauge (ψ : M → Spinor) (hψ : SmoothSpin ψ) (p : M) :
    B.dirac (fun x => q x * ψ x) p = q p * A.dirac ψ p := by
  let u (i : Fin 3) := A.component p (B.frame i p)
  let S (j : Fin 3) := A.spinAlong (A.frame j) ψ p
  have ho (j k : Fin 3) : (∑ i, u i j*u i k) = if j=k then 1 else 0 := by
    have h := B.metric_components p (A.frame j p) (A.frame k p)
    have hcomp (i a : Fin 3) : B.component p (A.frame a p) i = u i a := by
      change B.g.form p (A.frame a p) (B.frame i p) = A.g.form p (B.frame i p) (A.frame a p)
      rw [←hg,A.g.symmetric]
    have hgram : A.g.form p (A.frame j p) (A.frame k p) = if j=k then 1 else 0 :=
      A.gram p j k
    rw [←hg,hgram] at h
    simpa only [hcomp] using h.symm
  have hi (i : Fin 3) : cliff i * q p = q p * symbol (u i) := by
    have h := hrot p (B.frame i p)
    change B.cliffordField (B.frame i) p * q p = _
      at h
    rwa [B.cliffordField_frame] at h
  have hS (i : Fin 3) : A.spinAlong (B.frame i) ψ p = ∑ j, u i j • S j :=
    A.spinAt_frame_components p (B.frame i p) ψ
  unfold dirac
  simp_rw [A.spinAlong_gauge B q hq hunit hg hrot _ ψ hψ,← mul_assoc,hi,hS]
  simp only [mul_assoc]
  rw [← Finset.mul_sum,orthogonal_clifford_trace u S ho]

/-- The negative metric trace of the corrected spin Hessian is gauge
covariant as well. This follows from the two genuine Lichnerowicz
identities, the intrinsic scalar curvature and the Dirac transition law. -/
theorem roughLaplacian_gauge (ψ : M → Spinor) (hψ : SmoothSpin ψ) (p : M) :
    B.roughLaplacian (fun x => q x*ψ x) p = q p*A.roughLaplacian ψ p := by
  have hψ' : SmoothSpin (fun x => q x*ψ x) := hq.mul hψ
  have hD : B.dirac (fun x => q x*ψ x) = fun x => q x*A.dirac ψ x :=
    funext fun x => A.dirac_gauge B q hq hunit hg hrot ψ hψ x
  have ha := A.lichnerowicz ψ hψ p
  have hb := B.lichnerowicz (fun x => q x*ψ x) hψ' p
  rw [hD,A.dirac_gauge B q hq hunit hg hrot (A.dirac ψ) (A.dirac_smooth ψ hψ),
    A.scalarCurvature_metric B hg p,ha,mul_add,mul_smul_comm] at hb
  exact (add_right_cancel hb).symm

end FramedGeometry
end TruthMines.Core.Geometry.Lorentzian.HorizontalSpin
end
