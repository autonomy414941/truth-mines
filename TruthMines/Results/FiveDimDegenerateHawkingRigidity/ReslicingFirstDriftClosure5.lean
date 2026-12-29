/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Analysis.ParametricIntervalIntegral
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.ReslicingFirstPrimitive5

@[expose] public noncomputable section

open Filter Finset Function intervalIntegral Matrix MeasureTheory Metric Real Set
open scoped ContDiff Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
namespace UnadaptedReslicing

lemma boxAverage_const_mul (c : ℝ) (f : ℝ→ℝ→ℝ) :
    boxAverage (fun a b => c*f a b)=c*boxAverage f := by
  unfold boxAverage
  simp_rw [intervalIntegral.integral_const_mul]
  ring

lemma boxAverage_sub_smooth {F G : ℝ×ℝ→ℝ}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hG : ContDiff ℝ (⊤ : ℕ∞) G) :
    boxAverage (fun a b => F (a,b)-G (a,b))=
      boxAverage (fun a b => F (a,b))-boxAverage (fun a b => G (a,b)) := by
  let T := 2*Real.pi
  have hT : 0≤T := mul_nonneg (by norm_num) Real.pi_pos.le
  have hcont (f : ℝ×ℝ→ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (a : ℝ) :
      Continuous (fun b => f (a,b)) :=
    hf.continuous.comp (continuous_const.prodMk continuous_id)
  have hI (f : ℝ×ℝ→ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
      Continuous (fun a : ℝ => ∫ b in (0:ℝ)..T,f (a,b)) := by
    rw [←continuousOn_univ]
    exact (TruthMines.Core.Analysis.contDiffOn_intervalIntegral_finiteDim isOpen_univ hT (ε_s := 1) one_pos hf.contDiffOn).continuousOn
  unfold boxAverage
  change (T^2)⁻¹*(∫ a in (0:ℝ)..T,∫ b in (0:ℝ)..T,F (a,b)-G (a,b))=_
  have hi (a : ℝ) :
      (∫ b in (0:ℝ)..T,F (a,b)-G (a,b))=
        (∫ b in (0:ℝ)..T,F (a,b))-(∫ b in (0:ℝ)..T,G (a,b)) :=
    intervalIntegral.integral_sub ((hcont F hF a).intervalIntegrable 0 T)
      ((hcont G hG a).intervalIntegrable 0 T)
  simp_rw [hi]
  rw [intervalIntegral.integral_sub ((hI F hF).intervalIntegrable 0 T)
    ((hI G hG).intervalIntegrable 0 T)]
  change (T^2)⁻¹*((∫ a in (0:ℝ)..T,∫ b in (0:ℝ)..T,F (a,b))-
    (∫ a in (0:ℝ)..T,∫ b in (0:ℝ)..T,G (a,b)))=_
  ring

lemma smooth_shiftBelt_pair {x : Vec3} (hx : x∈beltDomain3) {f : Vec3→ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f beltDomain3) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ×ℝ => f (shiftBelt x p.1 p.2)) := by
  rw [←contDiffOn_univ]
  have hm : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ×ℝ => shiftBelt x p.1 p.2) := by
    unfold shiftBelt angularVector
    exact contDiff_const.add ((contDiff_fst.smul contDiff_const).add (contDiff_snd.smul contDiff_const))
  exact hf.comp hm.contDiffOn fun p _ => shiftBelt_mem hx p.1 p.2

lemma boxAverage_const_sub_shift {x : Vec3} (hx : x∈beltDomain3) {f : Vec3→ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f beltDomain3) (c : ℝ) :
    boxAverage (fun a b => c-f (shiftBelt x a b))=c-averageBelt f x := by
  have h := boxAverage_sub_smooth (F := fun _ : ℝ×ℝ => c)
    contDiff_const (smooth_shiftBelt_pair hx hf)
  rw [boxAverage_const] at h
  exact h

lemma firstPrimitiveBelt_drift {α β₁ β₂ : Vec3→ℝ} {Ω₁ Ω₂ : ℝ}
    (ha : ContDiffOn ℝ (⊤ : ℕ∞) α beltDomain3)
    (hb₁ : ContDiffOn ℝ (⊤ : ℕ∞) β₁ beltDomain3)
    (hb₂ : ContDiffOn ℝ (⊤ : ℕ∞) β₂ beltDomain3)
    (h₁ : ∀ x∈beltDomain3, pderiv3 1 α x =
      -(1/2:ℝ)*fderiv ℝ β₁ x (angularVector Ω₁ Ω₂))
    (h₂ : ∀ x∈beltDomain3, pderiv3 2 α x =
      -(1/2:ℝ)*fderiv ℝ β₂ x (angularVector Ω₁ Ω₂))
    {x : Vec3} (hx : x∈beltDomain3) :
    fderiv ℝ (firstPrimitiveBelt β₁ β₂) x (angularVector Ω₁ Ω₂)=α x-averageBelt α x := by
  rw [fderiv_firstPrimitiveBelt hb₁ hb₂ hx,←boxAverage_const_mul]
  have heq : (fun a b => (1/2:ℝ)*(∫ t in (0:ℝ)..1,
        a*fderiv ℝ β₁ (shiftBelt x (t*a) (t*b)) (angularVector Ω₁ Ω₂)+
          b*fderiv ℝ β₂ (shiftBelt x (t*a) (t*b)) (angularVector Ω₁ Ω₂))) =
      fun a b => α x-α (shiftBelt x a b) := by
    funext a b
    exact firstPrimitive_path_ftc ha hb₁ hb₂ h₁ h₂ hx a b
  rw [heq,boxAverage_const_sub_shift hx ha]

lemma firstPrimitiveBelt_periodic {β₁ β₂ : Vec3→ℝ}
    (hp₁ : beltPeriodic β₁) (hp₂ : beltPeriodic β₂) :
    beltPeriodic (firstPrimitiveBelt β₁ β₂) := by
  intro x hx
  have h (c d : ℝ) (hper : ∀ y∈beltDomain3, β₁ (shiftBelt y c d)=β₁ y ∧ β₂ (shiftBelt y c d)=β₂ y) :
      firstPrimitiveBelt β₁ β₂ (shiftBelt x c d)=firstPrimitiveBelt β₁ β₂ x := by
    unfold firstPrimitiveBelt
    congr 2
    funext a b
    unfold primitivePath
    apply intervalIntegral.integral_congr
    intro t _
    simp only [primitiveKernel]
    have heq : shiftBelt (shiftBelt x c d) (t*a) (t*b)=shiftBelt (shiftBelt x (t*a) (t*b)) c d := by
      rw [shiftBelt_add,shiftBelt_add,add_comm c,add_comm d]
    rw [heq,(hper _ (shiftBelt_mem hx _ _)).1,(hper _ (shiftBelt_mem hx _ _)).2]
  exact ⟨h (2*Real.pi) 0 (fun y hy => ⟨(hp₁ y hy).1,(hp₂ y hy).1⟩),
    h 0 (2*Real.pi) (fun y hy => ⟨(hp₁ y hy).2,(hp₂ y hy).2⟩)⟩

theorem vacuum_alpha_torus_average_constant {S : CompactT2HorizonShell3} {g : Sym2Field5}
    {Ω₁ Ω₂ : ℝ} (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂) :
    ∃ c : ℝ, ∀ x∈beltDomain3, averageBelt (beltAlpha S g) x=c := by
  let α := beltAlpha S g
  let w := angularVector Ω₁ Ω₂
  have hi (x : Vec3) (hx : x∈beltDomain3) (i : Fin 3) :
      fderiv ℝ (averageBelt α) x (basisVec3 i)=0 := by
    rw [fderiv_averageBelt (beltAlpha_smooth D) hx]
    have heq : (fun a b => fderiv ℝ α (shiftBelt x a b) (basisVec3 i))=
        fun a b => -(1/2:ℝ)*fderiv ℝ (beltBeta S g i) (shiftBelt x a b) w := by
      funext a b
      change pderiv3 i α (shiftBelt x a b)=_
      rw [fderiv_eval_angular]
      exact vacuum_twist_gradient_constraint D (shiftBelt_mem hx a b) i
    rw [heq,boxAverage_const_mul,averageBelt_angular_derivative_zero
      (beltBeta_smooth D i) (beltBeta_periodic D i) hx, mul_zero]
  have hconv : Convex ℝ beltDomain3 :=
    (convex_Ioo (-1:ℝ) 1).linear_preimage (proj3CLM 0).toLinearMap
  have hz : Set.EqOn (fderiv ℝ (averageBelt α)) 0 beltDomain3 := by
    intro x hx
    ext v
    change fderiv ℝ (averageBelt α) x v=0
    rw [fderiv_eval_vec3]
    have hh (i : Fin 3) : pderiv3 i (averageBelt α) x=0 := hi x hx i
    simp_rw [hh,mul_zero,Finset.sum_const_zero]
  exact isOpen_beltDomain3.exists_is_const_of_fderiv_eq_zero hconv.isPreconnected
    ((averageBelt_smooth (beltAlpha_smooth D)).differentiableOn (by simp)) hz

def firstBeltPrimitive (S : CompactT2HorizonShell3) (g : Sym2Field5) :=
  firstPrimitiveBelt (beltBeta S g 1) (beltBeta S g 2)

theorem firstBeltPrimitive_drift {S : CompactT2HorizonShell3} {g : Sym2Field5}
    {Ω₁ Ω₂ : ℝ} (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂)
    {x : Vec3} (hx : x∈beltDomain3) :
    fderiv ℝ (firstBeltPrimitive S g) x (angularVector Ω₁ Ω₂) =
      beltAlpha S g x-averageBelt (beltAlpha S g) x := by
  apply firstPrimitiveBelt_drift (beltAlpha_smooth D) (beltBeta_smooth D 1) (beltBeta_smooth D 2)
      _ _ hx
  · intro y hy
    rw [fderiv_eval_angular]
    exact vacuum_twist_gradient_constraint D hy 1
  · intro y hy
    rw [fderiv_eval_angular]
    exact vacuum_twist_gradient_constraint D hy 2

end UnadaptedReslicing
end TruthMines.Results.FiveDimDegenerateHawkingRigidity
