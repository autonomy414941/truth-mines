module
public import TruthMines.Results.VacuumCharacteristicRigidity.TorsionForce
public import TruthMines.Results.VacuumCharacteristicRigidity.Recovery
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Recovery of unweighted torsion along a parallel frame -/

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
variable (hs : ∀ W : Set M, IsOpen W → ContMDiffCovariantDerivativeOn V ∞ D.toFun W)
  (ht : D.torsion = 0) (hc : g.toPseudoRiemannianMetric.Compatible D)
  (hr : ∀ p, ricciTensor D hs ht p = 0)

namespace ParallelRay
variable {γ : ℝ → M} {c : Spin (M → ℝ)} (H : Band A S d ε)
  (G : Generator A S d γ) (L : ParallelRay g D T A ε γ c)

include H G L hs ht hr

private theorem two_rates {t : ℝ} (h : t ∈ Ico (0:ℝ) 1) :
    ∃ u v,
      HasDerivAt ((fun x => c.p x - c.w₃ x) ∘ γ) u t ∧
      HasDerivAt ((fun x => c.q x + c.w₂ x) ∘ γ) v t ∧
      |u| ≤ 6144*ε^4 ∧ |v| ≤ 6144*ε^4 := by
  obtain ⟨B,C,hc,hz,h₂,h₃⟩ := L.frame _ h
  subst c
  have h0 : B.val.w₀ = 0 := hz.self_of_nhds
  have hd (i : Fin 4) : (B.jet i).w₀ = 0 :=
    ((Rate.const (B.E i (γ t)) 0).replace hz).2
  have hR := B.contraction_zero hs ht (hr _)
  obtain ⟨ha,hb⟩ := B.val.torsion B.jet hR h0 (hd 2) (hd 3)
  obtain ⟨_,_,_,_,_,_,_,p,q,_,_,_,_,u,v⟩ := B.regular
  have r₁ : Rate (A.out (γ t)) (fun x => B.c.p x - B.c.w₃ x) B.val.force₁ := by
    rw [← C.out.self_of_nhds,← ha]
    exact (Rate.self _ p).sub (Rate.self _ v)
  have r₂ : Rate (A.out (γ t)) (fun x => B.c.q x + B.c.w₂ x) B.val.force₂ := by
    rw [← C.out.self_of_nhds,← hb]
    exact (Rate.self _ q).add (Rate.self _ u)
  refine ⟨_,_,G.along h r₁,G.along h r₂,?_⟩
  obtain ⟨z,zd⟩ := H.scales _ (G.stays h)
  have x : B.val.square = A.X (γ t) := C.optic.self_of_nhds.symm
  have he := B.val.force_bounds H.width z H.small (zd.trans H.small) H.at_most C.screen.1
    (by rw [x]; exact H.sharp_exterior (G.stays h)) h₂ h₃
  rw [G.location t h] at he
  exact he

theorem small {t : ℝ} (h : t ∈ Ico (0:ℝ) 1) :
    c.p (γ t)^2 + c.q (γ t)^2 ≤ 32*ε^2 := by
  have h₁ : |(c.p (γ t) - c.w₃ (γ t)) - (c.p (γ 0) - c.w₃ (γ 0))| ≤ 6144*ε^4*t := by
    conv_rhs => rhs;rw [← sub_zero t]
    refine two_sided (f := (fun x => c.p x - c.w₃ x) ∘ γ) h.1 ?_
    intro s e
    obtain ⟨_,_,hu,_,hv,_⟩ := L.two_rates hs ht hr H G
      (t := s) ⟨e.1,e.2.trans_lt h.2⟩
    exact ⟨_,hu,hv⟩
  have h₂ : |(c.q (γ t) + c.w₂ (γ t)) - (c.q (γ 0) + c.w₂ (γ 0))| ≤ 6144*ε^4*t := by
    conv_rhs => rhs;rw [← sub_zero t]
    refine two_sided (f := (fun x => c.q x + c.w₂ x) ∘ γ) h.1 ?_
    intro s e
    obtain ⟨_,_,_,hu,_,hv⟩ := L.two_rates hs ht hr H G
      (t := s) ⟨e.1,e.2.trans_lt h.2⟩
    exact ⟨_,hu,hv⟩
  obtain ⟨_,_,_,_,ht₁,ht₂⟩ := L.frame _ h
  obtain ⟨_,_,_,_,hb₁,hb₂⟩ := L.frame _ start
  have hi := L.initial
  have hp : |c.p (γ 0)| ≤ ε :=
    le_of_sq_le_sq (by rw [sq_abs];linarith only [hi,sq_nonneg (c.q (γ 0))]) H.pos.le
  have hq : |c.q (γ 0)| ≤ ε :=
    le_of_sq_le_sq (by rw [sq_abs];linarith only [hi,sq_nonneg (c.p (γ 0))]) H.pos.le
  have hx : 6144*ε^4*t ≤ ε := by
    linarith only [H.four,H.sq,mul_le_of_le_one_right (show 0 ≤ 6144*ε^4 by positivity) h.2.le,
      H.pos]
  have ha : |c.p (γ t)| ≤ 4*ε := by
    rw [abs_le];constructor <;>
      linarith only [abs_le.mp h₁,hx,abs_le.mp hp,abs_le.mp ht₂,abs_le.mp hb₂]
  have hb : |c.q (γ t)| ≤ 4*ε := by
    rw [abs_le];constructor <;>
      linarith only [abs_le.mp h₂,hx,abs_le.mp hq,abs_le.mp ht₁,abs_le.mp hb₁]
  have hp' := pow_le_pow_left₀ (abs_nonneg _) ha 2
  have hq' := pow_le_pow_left₀ (abs_nonneg _) hb 2
  rw [sq_abs] at hp' hq'
  linarith only [hp',hq']

end ParallelRay

namespace Layer
include hs ht hr

theorem frame_small (H : Band A S d ε) (K : Layer g D T A S d ε) (hp : p ∈ S) :
    ∃ B : Frame g D A.r p, Calibrated g D T A ε p B ∧
      B.val.torsionSq ≤ 32*ε^2 ∧ B.val.f^2 + B.val.g^2 ≤ ε^2 := by
  obtain ⟨γ,c,G,L,t,h,rfl⟩ := K.rays _ hp
  obtain ⟨B,C,hc,_⟩ := L.frame _ h
  subst c
  exact ⟨B,C,L.small hs ht hr H G h,L.gradient t h⟩

end Layer

end TruthMines.Results.VacuumCharacteristicRigidity
