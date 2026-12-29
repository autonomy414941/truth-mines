/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.ReslicingMeanGravity5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.UnadaptedSpatialGeometry5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.KroneckerTorus

@[expose] public noncomputable section

open Filter Finset Function intervalIntegral Matrix MeasureTheory Metric Real Set
open scoped ContDiff Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
namespace UnadaptedReslicing

lemma boxAverage_pos {f : ℝ×ℝ→ℝ} (hf : Continuous f) (hp : ∀ p, 0<f p) :
    0<boxAverage (fun a b => f (a,b)) := by
  let W : ℝ×ℝ×ℝ→ℝ := fun p => f p.2
  have hpos := triple_intervalIntegral_pos_of_continuousOn
    (W := W) (hf.comp continuous_snd).continuousOn (fun p _ => hp p.2)
  change 0<∫ _y in (-1:ℝ)..1,∫ a in (0:ℝ)..(2*Real.pi),∫ b in (0:ℝ)..(2*Real.pi),f (a,b) at hpos
  rw [intervalIntegral.integral_const] at hpos
  simp only [smul_eq_mul] at hpos
  unfold boxAverage
  exact mul_pos (inv_pos.mpr (sq_pos_of_pos (mul_pos (by norm_num) Real.pi_pos))) (by linarith)

def beltExp (S : CompactT2HorizonShell3) (g : Sym2Field5) (x : Vec3) : ℝ :=
  Real.exp (-firstBeltPrimitive S g x)

def normalizedBeltF (S : CompactT2HorizonShell3) (g : Sym2Field5) (x : Vec3) : ℝ :=
  firstBeltPrimitive S g x + Real.log (averageBelt (beltExp S g) x)

def normalizedBeltA (S : CompactT2HorizonShell3) (g : Sym2Field5) (x : Vec3) : ℝ :=
  Real.exp (-normalizedBeltF S g x)

lemma beltExp_smooth {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂) :
    ContDiffOn ℝ (⊤ : ℕ∞) (beltExp S g) beltDomain3 :=
  (firstPrimitiveBelt_smooth (beltBeta_smooth D 1) (beltBeta_smooth D 2)).neg.exp

lemma beltExp_periodic {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂) :
    beltPeriodic (beltExp S g) := by
  intro x hx
  have h := firstPrimitiveBelt_periodic (beltBeta_periodic D 1) (beltBeta_periodic D 2) x hx
  exact ⟨by unfold beltExp firstBeltPrimitive; rw [h.1],
    by unfold beltExp firstBeltPrimitive; rw [h.2]⟩

lemma beltExp_average_pos {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂) {x : Vec3} (hx : x∈beltDomain3) :
    0<averageBelt (beltExp S g) x :=
  boxAverage_pos (smooth_shiftBelt_pair hx (beltExp_smooth D)).continuous
    (fun _p => Real.exp_pos _)

lemma normalizedBeltF_smooth {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂) :
    ContDiffOn ℝ (⊤ : ℕ∞) (normalizedBeltF S g) beltDomain3 :=
  (firstPrimitiveBelt_smooth (beltBeta_smooth D 1) (beltBeta_smooth D 2)).add
    ((averageBelt_smooth (beltExp_smooth D)).log fun _ hx => (beltExp_average_pos D hx).ne')

lemma normalizedBeltF_periodic {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂) :
    beltPeriodic (normalizedBeltF S g) := by
  intro x hx
  obtain ⟨h₁,h₂⟩ := firstPrimitiveBelt_periodic (beltBeta_periodic D 1) (beltBeta_periodic D 2) x hx
  constructor <;> unfold normalizedBeltF
  · change firstPrimitiveBelt _ _ _+_ = firstPrimitiveBelt _ _ _+_
    rw [h₁,averageBelt_shift (beltExp_periodic D) hx]
  · change firstPrimitiveBelt _ _ _+_ = firstPrimitiveBelt _ _ _+_
    rw [h₂,averageBelt_shift (beltExp_periodic D) hx]

lemma normalizedBeltA_average_eq_one {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂)
    {x : Vec3} (hx : x∈beltDomain3) :
    averageBelt (normalizedBeltA S g) x=1 := by
  let m := averageBelt (beltExp S g) x
  have hm : 0<m := beltExp_average_pos D hx
  have heq (a b : ℝ) : normalizedBeltA S g (shiftBelt x a b) =
      m⁻¹ * beltExp S g (shiftBelt x a b) := by
    unfold normalizedBeltA normalizedBeltF
    rw [averageBelt_shift (beltExp_periodic D) hx]
    change Real.exp (-(firstBeltPrimitive S g (shiftBelt x a b)+Real.log m))=m⁻¹*Real.exp (-firstBeltPrimitive S g (shiftBelt x a b))
    rw [neg_add,Real.exp_add,Real.exp_neg (Real.log m),Real.exp_log hm]
    ring
  unfold averageBelt
  simp_rw [heq,boxAverage_const_mul]
  exact inv_mul_cancel₀ hm.ne'

lemma normalizedBeltF_drift {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂)
    {x : Vec3} (hx : x∈beltDomain3) :
    fderiv ℝ (normalizedBeltF S g) x (angularVector Ω₁ Ω₂)=beltAlpha S g x := by
  let w := angularVector Ω₁ Ω₂
  let F := firstBeltPrimitive S g
  let m := averageBelt (beltExp S g)
  have hm := (averageBelt_smooth (beltExp_smooth D)).contDiffAt (isOpen_beltDomain3.mem_nhds hx)
  have hF := ((firstPrimitiveBelt_smooth (beltBeta_smooth D 1) (beltBeta_smooth D 2)).contDiffAt
    (isOpen_beltDomain3.mem_nhds hx)).differentiableAt (by simp)
  have hd := hm.differentiableAt (by simp)
  have hmzero : fderiv ℝ m x w=0 := by
    rw [fderiv_averageBelt (beltExp_smooth D) hx]
    exact averageBelt_angular_derivative_zero (beltExp_smooth D) (beltExp_periodic D) hx Ω₁ Ω₂
  have hlog := hd.hasFDerivAt.log (beltExp_average_pos D hx).ne'
  have hh := hF.hasFDerivAt.add hlog
  change HasFDerivAt (normalizedBeltF S g) _ x at hh
  rw [hh.fderiv]
  simp only [_root_.add_apply,_root_.smul_apply,smul_eq_mul]
  change fderiv ℝ F x w + _ * fderiv ℝ m x w=_
  rw [firstBeltPrimitive_drift D hx,vacuum_alpha_torus_average_zero D x hx,hmzero]
  ring

end UnadaptedReslicing
end TruthMines.Results.FiveDimDegenerateHawkingRigidity
