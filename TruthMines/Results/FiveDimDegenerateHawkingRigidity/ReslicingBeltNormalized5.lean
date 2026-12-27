/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.ReslicingMeanGravity5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.UnadaptedSpatialRicci5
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

lemma normalizedBeltA_smooth {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂) :
    ContDiffOn ℝ (⊤ : ℕ∞) (normalizedBeltA S g) beltDomain3 :=
  (normalizedBeltF_smooth D).neg.exp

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

lemma normalizedBeltA_drift {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂)
    {x : Vec3} (hx : x∈beltDomain3) :
    fderiv ℝ (normalizedBeltA S g) x (angularVector Ω₁ Ω₂)=
      -(normalizedBeltA S g x)*beltAlpha S g x := by
  let F := normalizedBeltF S g
  have hd := ((normalizedBeltF_smooth D).contDiffAt (isOpen_beltDomain3.mem_nhds hx)).differentiableAt (by simp)
  have hh := hd.hasFDerivAt.neg.exp
  change HasFDerivAt (normalizedBeltA S g) _ x at hh
  rw [hh.fderiv]
  simp [normalizedBeltA,normalizedBeltF_drift D hx,smul_eq_mul]

/-- The radial derivative of the original (unadapted) spatial metric. -/
def transverseJ (S : CompactT2HorizonShell3) (g : Sym2Field5) (x : Vec3) (a b : Fin 3) : ℝ :=
  (1/2:ℝ)*pderiv5 1 (fun w => collarBeltMetric5 S g w (spatialIdx5 b) (spatialIdx5 a))
    (embedBelt3_5CLM x)

lemma transverseJ_smooth {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂) (a b : Fin 3) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => transverseJ S g x a b) beltDomain3 :=
  contDiffOn_const.mul ((contDiffOn_pderiv5_of_isOpen (isOpen_collarBeltBox5 S)
    (contDiffOn_collarBeltMetric5 S D.vacuum.smooth (spatialIdx5 b) (spatialIdx5 a)) 1).comp
      embedBelt3_5CLM.contDiff.contDiffOn fun _ hx => (embedBelt3_5_mem_collarBeltRegSet5 D hx).1.1)

lemma vacuum_transverseJ_equation {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂)
    {x : Vec3} (hx : x∈beltDomain3) (a b : Fin 3) :
    fderiv ℝ (fun y => transverseJ S g y a b) x (angularVector Ω₁ Ω₂) -
      beltAlpha S g x*transverseJ S g x a b = -(1/2:ℝ)*nativeHorizonTensor S g x a b := by
  let z := embedBelt3_5CLM x
  obtain ⟨hz,hz1⟩ := embedBelt3_5_mem_collarBeltRegSet5 D hx
  have hz0 : z 0=0 := by simp [z,embedBelt3_5CLM_eq_mkVec5,mkVec5]
  let J := pderiv5 1 (fun w => collarBeltMetric5 S g w (spatialIdx5 b) (spatialIdx5 a))
  have hJ : ContDiffOn ℝ (⊤ : ℕ∞) J (collarBeltBox5 S) :=
    contDiffOn_pderiv5_of_isOpen (isOpen_collarBeltBox5 S) (contDiffOn_collarBeltMetric5 S D.vacuum.smooth _ _) 1
  have hr := ricci5_collarBeltMetric5_horizon_spatial_spatial D hz hz1 hz0 a b
  rw [ricci5_collarBeltMetric5_eq_zero D hz,projBelt5_3_embedBelt3_5] at hr
  have hs := helixDerivative_of_shiftInvariant S Ω₁ Ω₂ hJ
    (fun t w hw => radialJet_helixInvariant D t hw (spatialIdx5 b) (spatialIdx5 a)) hz.1
  have hd := ((hJ.comp embedBelt3_5CLM.contDiff.contDiffOn (fun _ h =>
    (embedBelt3_5_mem_collarBeltRegSet5 D h).1.1)).contDiffAt
    (isOpen_beltDomain3.mem_nhds hx)).differentiableAt (by simp)
  have hder : fderiv ℝ (fun y => transverseJ S g y a b) x (angularVector Ω₁ Ω₂)=
      (1/2:ℝ)*(Ω₁*pderiv5 3 J z+Ω₂*pderiv5 4 J z) := by
    change fderiv ℝ (fun y => (1/2:ℝ)*J (embedBelt3_5CLM y)) x _=_
    have hh := hd.hasFDerivAt.const_mul (1/2:ℝ)
    change HasFDerivAt (fun y => (1/2:ℝ)*J (embedBelt3_5CLM y)) _ x at hh
    rw [hh.fderiv]
    simp only [_root_.smul_apply,smul_eq_mul]
    rw [fderiv_eval_angular]
    change (1/2:ℝ)*(Ω₁*pderiv3 1 (fun y => J (embedBelt3_5CLM y)) x+
      Ω₂*pderiv3 2 (fun y => J (embedBelt3_5CLM y)) x)=_
    rw [pderiv3_comp_embedBelt (isOpen_collarBeltBox5 S) hJ hz.1,
      pderiv3_comp_embedBelt (isOpen_collarBeltBox5 S) hJ hz.1]
    rfl
  rw [hder]
  change pderiv5 0 J z= -Ω₁*pderiv5 3 J z-Ω₂*pderiv5 4 J z at hs
  change 0= -pderiv5 0 J z+nativeHorizonTensor S g x a b+
    (1/2:ℝ)*pderiv5 1 (fun w => collarBeltMetric5 S g w 0 0) z*J z at hr
  change (1/2:ℝ)*(Ω₁*pderiv5 3 J z+Ω₂*pderiv5 4 J z)-
    (-(1/2:ℝ)*pderiv5 1 (fun w => collarBeltMetric5 S g w 0 0) z)*((1/2:ℝ)*J z)=_
  linarith [hr,hs]

end UnadaptedReslicing
end TruthMines.Results.FiveDimDegenerateHawkingRigidity
