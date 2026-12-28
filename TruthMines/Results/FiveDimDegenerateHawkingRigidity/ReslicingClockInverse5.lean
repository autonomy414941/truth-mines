/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.ReslicingAffineClock5

@[expose] public noncomputable section

open Filter Function Metric Real Set
open scoped ContDiff Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
namespace UnadaptedReslicing

lemma affineClock_joint_smooth {S : CompactT2HorizonShell3} {w : Vec4→ℝ}
    (hw : ContDiffOn ℝ (⊤ : ℕ∞) w (smallerNativeShell S)) (Ω₁ Ω₂ : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ×Vec4 => affineClock w Ω₁ Ω₂ p.1 p.2)
      (univ×ˢ smallerNativeShell S) := by
  have hθ (a : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ×Vec4 => -p.1*a) :=
    contDiff_fst.neg.mul contDiff_const
  have hc : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ×Vec4 => (-p.1*Ω₁,-p.1*Ω₂,p.2)) :=
    (hθ Ω₁).prodMk ((hθ Ω₂).prodMk contDiff_snd)
  have hrot : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ×Vec4 => rotT2_4 (-p.1*Ω₁) (-p.1*Ω₂) p.2) := by
    change ContDiff ℝ (⊤ : ℕ∞) ((fun p : ℝ×ℝ×Vec4 => rotT2_4 p.1 p.2.1 p.2.2) ∘
      (fun p : ℝ×Vec4 => (-p.1*Ω₁,-p.1*Ω₂,p.2)))
    exact contDiff_rotT2_4.comp hc
  have hm : MapsTo (fun p : ℝ×Vec4 => rotT2_4 (-p.1*Ω₁) (-p.1*Ω₂) p.2)
      (univ×ˢ smallerNativeShell S) (smallerNativeShell S) :=
    fun p hp => smallerNativeShell_rot S hp.2 _ _
  exact contDiffOn_fst.add (hw.comp hrot.contDiffOn hm)

def affineClockMap (w : Vec4→ℝ) (Ω₁ Ω₂ : ℝ) (p : ℝ×Vec4) : ℝ×Vec4 :=
  (affineClock w Ω₁ Ω₂ p.1 p.2,p.2)

/-- Invertible triangular differential of a horizon clock with positive
generator derivative, preserving the section point. -/
def triangularClockLinearEquiv (a : ℝ) (ha : a≠0) (b : Grad4) : (ℝ×Vec4)≃L[ℝ](ℝ×Vec4) where
  toLinearEquiv :=
    { toFun := fun p => (a*p.1+b p.2,p.2)
      invFun := fun p => ((p.1-b p.2)/a,p.2)
      left_inv := by intro p; ext <;> simp; field_simp
      right_inv := by intro p; ext <;> simp; field_simp; ring
      map_add' := by intro p q; ext <;> simp; ring
      map_smul' := by intro c p; ext <;> simp [smul_eq_mul]; ring }
  continuous_toFun := ((continuous_const.mul continuous_fst).add (b.continuous.comp continuous_snd)).prodMk continuous_snd
  continuous_invFun := ((continuous_fst.sub (b.continuous.comp continuous_snd)).div_const a).prodMk continuous_snd

lemma affineClockMap_deriv {S : CompactT2HorizonShell3} {g : Sym2Field5}
    {Ω₁ Ω₂ : ℝ} {w : Vec4→ℝ}
    (hw : ContDiffOn ℝ (⊤ : ℕ∞) w (smallerNativeShell S))
    (hwr : ∀ q∈smallerNativeShell S, w (retractSection S q)=w q)
    (hwd : ∀ q∈S.crossSectionSet3, ambientDrift Ω₁ Ω₂ w q=1-radialConstantA S g q)
    {p : ℝ×Vec4} (hp : p.2∈smallerNativeShell S) :
    ∃ L : (ℝ×Vec4)≃L[ℝ](ℝ×Vec4),
      HasFDerivAt (affineClockMap w Ω₁ Ω₂) (L : (ℝ×Vec4)→L[ℝ](ℝ×Vec4)) p := by
  let f := fun p : ℝ×Vec4 => affineClock w Ω₁ Ω₂ p.1 p.2
  let a := radialConstantA S g (rotT2_4 (-p.1*Ω₁) (-p.1*Ω₂) p.2)
  let b := (fderiv ℝ f p).comp (ContinuousLinearMap.inr ℝ ℝ Vec4)
  have ha : a≠0 := by unfold a radialConstantA ambientNormalizedA; positivity
  have hf := affineClock_joint_smooth hw Ω₁ Ω₂
  have hd : DifferentiableAt ℝ f p :=
    ((hf.contDiffAt ((isOpen_univ.prod (smallerNativeShell_open S)).mem_nhds ⟨mem_univ _,hp⟩)).differentiableAt (by simp))
  have hclock := affineClock_hasDerivAt hw hwr hwd hp p.1
  have hp' : HasDerivAt (fun u : ℝ => (u,p.2)) ((1:ℝ),(0:Vec4)) p.1 :=
    (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
  have h := hd.hasFDerivAt.comp_hasDerivAt p.1 hp'
  have he : fderiv ℝ f p ((1:ℝ),(0:Vec4))=a := by
    change HasDerivAt (fun u => affineClock w Ω₁ Ω₂ u p.2) _ p.1 at h
    exact h.unique hclock
  have hD (v : ℝ×Vec4) : fderiv ℝ f p v=a*v.1+b v.2 := by
    have hv : v=v.1 • ((1:ℝ),(0:Vec4))+(0,v.2) := by ext <;> simp
    conv_lhs => rw [hv,map_add,map_smul,he]
    change v.1*a+b v.2=_
    ring
  refine ⟨triangularClockLinearEquiv a ha b,?_⟩
  have hh := hd.hasFDerivAt.prodMk (ContinuousLinearMap.snd ℝ ℝ Vec4).hasFDerivAt
  change HasFDerivAt (affineClockMap w Ω₁ Ω₂) _ p at hh
  have hL : (triangularClockLinearEquiv a ha b : (ℝ×Vec4)→L[ℝ](ℝ×Vec4))=
      (fderiv ℝ f p).prod (ContinuousLinearMap.snd ℝ ℝ Vec4) := by
    apply ContinuousLinearMap.ext
    intro v
    change (a*v.1+b v.2,v.2)=(fderiv ℝ f p v,v.2)
    rw [hD]
  rw [hL]
  exact hh

lemma affineClockMap_bijectiveOn {S : CompactT2HorizonShell3} {g : Sym2Field5}
    {Ω₁ Ω₂ : ℝ} {w : Vec4→ℝ}
    (hw : ContDiffOn ℝ (⊤ : ℕ∞) w (smallerNativeShell S))
    (hwr : ∀ q∈smallerNativeShell S, w (retractSection S q)=w q)
    (hwd : ∀ q∈S.crossSectionSet3, ambientDrift Ω₁ Ω₂ w q=1-radialConstantA S g q) :
    BijOn (affineClockMap w Ω₁ Ω₂) (univ×ˢ smallerNativeShell S) (univ×ˢ smallerNativeShell S) := by
  refine ⟨fun p hp => ⟨mem_univ _,hp.2⟩,?_,?_⟩
  · intro p hp q hq he
    have hpq : p.2=q.2 := by
      have h := congr_arg Prod.snd he
      exact h
    have h1 : affineClock w Ω₁ Ω₂ p.1 p.2=affineClock w Ω₁ Ω₂ q.1 q.2 := congr_arg Prod.fst he
    rw [←hpq] at h1
    exact Prod.ext ((affineClock_orderIso hw hwr hwd hp.2).1.injective h1) hpq
  · intro p hp
    obtain ⟨u,hu⟩ := (affineClock_orderIso hw hwr hwd hp.2).2 p.1
    exact ⟨(u,p.2),⟨mem_univ _,hp.2⟩,Prod.ext hu rfl⟩

/-- The inverse of the affine horizon clock is smooth jointly in the horizon
coordinate and section point, on one native tubular neighborhood. -/
theorem affineClockMap_smooth_inverse {S : CompactT2HorizonShell3} {g : Sym2Field5}
    {Ω₁ Ω₂ : ℝ} {w : Vec4→ℝ}
    (hw : ContDiffOn ℝ (⊤ : ℕ∞) w (smallerNativeShell S))
    (hwr : ∀ q∈smallerNativeShell S, w (retractSection S q)=w q)
    (hwd : ∀ q∈S.crossSectionSet3, ambientDrift Ω₁ Ω₂ w q=1-radialConstantA S g q) :
    ∃ Φ : ℝ×Vec4→ℝ×Vec4,
      ContDiffOn ℝ (⊤ : ℕ∞) Φ (univ×ˢ smallerNativeShell S) ∧
      MapsTo Φ (univ×ˢ smallerNativeShell S) (univ×ˢ smallerNativeShell S) ∧
      (∀ p∈univ×ˢ smallerNativeShell S, Φ (affineClockMap w Ω₁ Ω₂ p)=p) ∧
      (∀ q∈univ×ˢ smallerNativeShell S, affineClockMap w Ω₁ Ω₂ (Φ q)=q) := by
  let U := (univ : Set ℝ)×ˢ smallerNativeShell S
  let F := affineClockMap w Ω₁ Ω₂
  have hBij := affineClockMap_bijectiveOn hw hwr hwd
  let Φ := Function.invFunOn F U
  have hleft := hBij.2.1.leftInvOn_invFunOn
  have hright : RightInvOn Φ F U := hBij.2.2.rightInvOn_invFunOn
  have hm : MapsTo Φ U U := hBij.2.2.mapsTo_invFunOn
  have hOpen : IsOpen U := isOpen_univ.prod (smallerNativeShell_open S)
  have hs : ContDiffOn ℝ (⊤ : ℕ∞) F U := (affineClock_joint_smooth hw Ω₁ Ω₂).prodMk contDiffOn_snd
  refine ⟨Φ,?_,hm,hleft,hright⟩
  intro q hq
  let p := Φ q
  have hp := hm hq
  obtain ⟨L,hL⟩ := affineClockMap_deriv hw hwr hwd hp.2
  obtain ⟨e,he,hep,hes,_,heinv⟩ := SpacelikeCollar.smoothInverseOn hOpen hs hp L hL
  have heq : e p=q := by rw [show e p=F p from congrFun he p]; exact hright hq
  have hqt : q∈e.target := heq ▸ e.map_source hep
  have hev : Φ=ᶠ[𝓝 q] e.symm := by
    filter_upwards [e.open_target.mem_nhds hqt,hOpen.mem_nhds hq] with y hy hyU
    apply hBij.2.1 (hm hyU) (hes (e.map_target hy))
    change F (Φ y)=F (e.symm y)
    rw [hright hyU,←congrFun he (e.symm y),e.right_inv hy]
  exact ((heinv.contDiffAt (e.open_target.mem_nhds hqt)).congr_of_eventuallyEq hev).contDiffWithinAt

end UnadaptedReslicing
end TruthMines.Results.FiveDimDegenerateHawkingRigidity
