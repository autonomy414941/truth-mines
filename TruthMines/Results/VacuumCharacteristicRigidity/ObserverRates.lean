module
public import TruthMines.Results.VacuumCharacteristicRigidity.ObserverNorm
public import TruthMines.Results.VacuumCharacteristicRigidity.TorsionRecovery
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The recovered rates imply all affine observer bounds -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle Filter
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.CurvatureOperator
open TruthMines.Results.VacuumSimilarityRigidity
namespace TruthMines.Results.VacuumCharacteristicRigidity
local notation "I₄" => 𝓘(ℝ, V)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold I₄ ∞ M]
local notation "Fld" => PseudoRiemannianMetric.TangentField I₄ M
local notation "Conn" => CovariantDerivative I₄ V (TangentSpace I₄ : M → Type _)
variable {g : LorentzianMetric I₄ M} {D : CovariantDerivative I₄ V (TangentSpace I₄ : M → Type _)}
  {T : PseudoRiemannianMetric.TangentField I₄ M} {A : Marking M}
  {S : Set M} {d ε : ℝ} {p : M}

private theorem incoming_length (s : Spin ℝ) (he : 0 < ε)
    (hk : |s.κ| ≤ 8*ε) (h₁ : s.torsionSq ≤ 32*ε^2) (h₂ : s.f^2+s.g^2 ≤ ε^2) :
    Real.sqrt (s.κ^2 + (s.p+s.f)^2 + (s.q+s.g)^2) ≤ 20*ε := by
  apply (Real.sqrt_le_left (by positivity)).mpr
  have h := pow_le_pow_left₀ (abs_nonneg s.κ) hk 2
  rw [sq_abs] at h
  unfold Spin.torsionSq at h₁
  linarith only [h,h₁,h₂,sq_nonneg (s.p-s.f),sq_nonneg (s.q-s.g),sq_nonneg ε]

private theorem angular_length (s : Spin ℝ) {z : ℝ} (he : 0 < ε) (hm : 10^8*ε ≤ 1)
    (hz : 0 < z) (hle : z ≤ ε) (u v : ℝ) (hτ : s.torsionSq ≤ 32*ε^2)
    (hl : -3 ≤ s.l ∧ s.l ≤ -7/4) (hx : z^2*s.square ≤ 32768*ε^2)
    (hy : s.shear ≤ 2048*ε^2) :
    z * Real.sqrt (s.angular u v) ≤ 200*ε*Real.sqrt (u^2+v^2) := by
  have hs : s.l^2 ≤ 9 := by nlinarith [hl.1,hl.2]
  have ne : 10^8*ε^2 ≤ ε := by
    linarith only [mul_le_mul_of_nonneg_right hm he.le]
  have ha : s.torsionSq + s.l^2/2 + s.shear ≤ 6 := by
    linarith only [hs,hτ,hy,ne,hm]
  have h2 : z^2*(s.torsionSq+s.square+s.l^2/2+s.shear) ≤ (200*ε)^2 := by
    linarith only [hx,mul_le_mul_of_nonneg_left ha (sq_nonneg z),
      pow_le_pow_left₀ hz.le hle 2,sq_nonneg ε]
  rw [← Real.sqrt_sq hz.le,← Real.sqrt_mul (sq_nonneg z),Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  exact (mul_le_mul_of_nonneg_left (angular_algebra s u v) (sq_nonneg z)).trans
    (by rw [← mul_assoc];exact mul_le_mul_of_nonneg_right h2 (by positivity))

private theorem speed_scale {x : TangentSpace I₄ p} (a : ℝ) (ha : 0 < a) :
    speed g D T (a • x) = a*speed g D T x := by
  simp only [speed,map_smul,smul_apply,smul_eq_mul]
  rw [← mul_assoc,← sq,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq ha.le]

namespace Band

variable {S' : Set M} (H : Band A S d ε) (P : NullPair g T A S')
  (sub : S ⊆ S') (K : Layer g D T A S d ε)
  (hT : ContMDiff I₄ (I₄).tangent ∞ (T% T))
variable (hs : ∀ W : Set M, IsOpen W → ContMDiffCovariantDerivativeOn V ∞ D.toFun W)
  (ht : D.torsion = 0) (hc : g.toPseudoRiemannianMetric.Compatible D)
  (hr : ∀ p, ricciTensor D hs ht p = 0)
include H P sub K hT hs ht hr

theorem rates (hp : p ∈ S) {c : ℝ} (he : 10^6*ε ≤ c) : Rates g D T A c p := by
  obtain ⟨B,C,hi,hg⟩ := K.frame_small hs ht hr P sub H hT hp
  obtain ⟨rp,zp,zd⟩ := K.scales p hp
  have hx := sub hp
  have md := (hT p).mdifferentiableAt (by simp)
  have he' := H.pos
  have zs := zd.trans H.small
  have hq : -A.w p / (-A.u p) = A.z p^4 :=
    (div_eq_iff rp.ne').mpr ((mul_comm (A.z p^4) (A.r p)).trans
      (K.fourth p hp).self_of_nhds).symm
  have key : Real.sqrt (A.z p^4) = A.z p^2 := by
    rw [show A.z p^4 = (A.z p^2)^2 by ring,Real.sqrt_sq (sq_nonneg _)]
  have hk : B.val.κ = A.κ p := C.inaffinity.self_of_nhds.symm
  have hl : B.val.l = A.l p := C.tr_inc.self_of_nhds.symm
  have hX : B.val.square = A.X p := C.optic.self_of_nhds.symm
  have hY : B.val.shear = A.Y p := C.shear.self_of_nhds.symm
  unfold Rates
  simp only [hq,key,Real.sqrt_sq zp.le]
  refine ⟨?_,?_,?_,?_⟩
  · exact (H.sharp_F hp).trans (mul_le_mul_of_nonneg_right
      (by linarith only [he,he']) (by positivity))
  · change A.r p * speed g D T (A.L p) ≤ _
    rw [← speed_scale _ rp,← show B.E 1 p = A.r p • A.L p from C.inc.self_of_nhds]
    unfold speed
    rw [C.incoming P hx rp md]
    exact (incoming_length B.val he' (hk.symm ▸ H.sharp_lapse hp) hi hg).trans
      (by linarith only [he,he'])
  · change A.r p * A.z p ^ 2 * speed g D T (A.R p) ≤ _
    rw [mul_comm (A.r p),mul_assoc,← speed_scale _ rp,
      ← show B.E 0 p = A.r p • A.R p from C.out.self_of_nhds]
    unfold speed
    rw [C.outgoing P hx rp md]
    have hv : Real.sqrt B.val.torsionSq ≤ 6*ε :=
      (Real.sqrt_le_left (by positivity)).mpr (by linarith only [hi,sq_nonneg ε])
    have h1 := zs.trans H.at_most
    have hu : A.z p^2 ≤ 1 := by simpa using pow_le_pow_left₀ zp.le h1 2
    exact ((mul_le_of_le_one_left (Real.sqrt_nonneg _) hu).trans hv).trans
      (by linarith only [he,he'])
  intro x h₁ h₀
  have e₀ : g.form p (B.E 0 p) x = 0 := by
    rw [C.out.self_of_nhds,Marking.out,map_smul,smul_apply,h₀,smul_zero]
  have e₁ : g.form p (B.E 1 p) x = 0 := by
    rw [C.inc.self_of_nhds,Marking.inc,map_smul,smul_apply,h₁,smul_zero]
  obtain ⟨u,v,rfl,hv⟩ := B.screen_coords rp x e₀ e₁
  change A.r p * A.z p * speed g D T _ ≤ _
  unfold speed
  have hh := C.screen_norm P hx rp md u v
  dsimp only at hh
  rw [hv,hh,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq rp.le,mul_assoc,
    mul_left_comm (c/16)]
  have ha := angular_length B.val he' H.size zp zs u v hi (hl.symm ▸ H.l_bounds hp)
    (hX.symm ▸ H.sharp_exterior hp) (hY.symm ▸ H.sharp_shear hp)
  exact mul_le_mul_of_nonneg_left (ha.trans (mul_le_mul_of_nonneg_right
    (by linarith only [he,he']) (by positivity))) rp.le

end Band

end TruthMines.Results.VacuumCharacteristicRigidity
