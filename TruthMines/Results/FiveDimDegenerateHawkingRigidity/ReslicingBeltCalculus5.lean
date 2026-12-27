/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.ReslicingVolumeWeight5

@[expose] public noncomputable section

open Filter Finset Function intervalIntegral Matrix MeasureTheory Metric Real Set
open scoped ContDiff Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
namespace UnadaptedReslicing

def angularVector (a b : ℝ) : Vec3 := a • basisVec3 1 + b • basisVec3 2

def shiftBelt (x : Vec3) (a b : ℝ) : Vec3 := x+angularVector a b

def averageBelt (f : Vec3→ℝ) (x : Vec3) : ℝ :=
  boxAverage fun a b => f (shiftBelt x a b)

lemma angularVector_eq (a b : ℝ) : angularVector a b=mkVec3 0 a b := by
  ext i
  fin_cases i <;> simp [angularVector,mkVec3,basisVec3,EuclideanSpace.single]

lemma shiftBelt_eq (x : Vec3) (a b : ℝ) :
    shiftBelt x a b=mkVec3 (x 0) (x 1+a) (x 2+b) := by
  rw [shiftBelt,angularVector_eq]
  ext i
  fin_cases i <;> simp [mkVec3]

lemma shiftBelt_mem {x : Vec3} (hx : x∈beltDomain3) (a b : ℝ) :
    shiftBelt x a b∈beltDomain3 := by
  rw [shiftBelt_eq]
  exact hx

lemma shiftBelt_add (x : Vec3) (a b c d : ℝ) :
    shiftBelt (shiftBelt x a b) c d=shiftBelt x (a+c) (b+d) := by
  rw [shiftBelt_eq,shiftBelt_eq,shiftBelt_eq]
  ext i
  fin_cases i <;> simp [mkVec3,add_assoc]

lemma shiftBelt_zero (x : Vec3) : shiftBelt x 0 0=x := by simp [shiftBelt,angularVector]

lemma angularVector_smul (t a b : ℝ) :
    angularVector (t*a) (t*b)=t • angularVector a b := by
  simp [angularVector,smul_add,mul_smul]

theorem fderiv_eval_vec3 (f : Vec3→ℝ) (x v : Vec3) :
    fderiv ℝ f x v=∑ i : Fin 3, v i*pderiv3 i f x := by
  conv_lhs => rw [vec3_eq_sum_basis v]
  simp [pderiv3,Coordinate.partialAlong,smul_eq_mul]

theorem fderiv_eval_angular (f : Vec3→ℝ) (x : Vec3) (a b : ℝ) :
    fderiv ℝ f x (angularVector a b)=a*pderiv3 1 f x+b*pderiv3 2 f x := by
  simp [angularVector,pderiv3,Coordinate.partialAlong,smul_eq_mul]

lemma smooth_shiftBelt :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : (Vec3×ℝ)×ℝ => shiftBelt p.1.1 p.1.2 p.2) := by
  unfold shiftBelt angularVector
  exact (contDiff_fst.comp contDiff_fst).add
    (((contDiff_snd.comp contDiff_fst).smul contDiff_const).add (contDiff_snd.smul contDiff_const))

lemma shiftBelt_derivative {f : Vec3→ℝ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f beltDomain3)
    {x : Vec3} (hx : x∈beltDomain3) (a b : ℝ) (v : Vec3) :
    fderiv ℝ (fun p : (Vec3×ℝ)×ℝ => f (shiftBelt p.1.1 p.1.2 p.2)) ((x,a),b) ((v,0),0)=
      fderiv ℝ f (shiftBelt x a b) v := by
  let p : (Vec3×ℝ)×ℝ := ((x,a),b)
  let L : ((Vec3×ℝ)×ℝ) →L[ℝ] Vec3 :=
    (ContinuousLinearMap.fst ℝ Vec3 ℝ).comp (ContinuousLinearMap.fst ℝ (Vec3×ℝ) ℝ) +
    (((ContinuousLinearMap.snd ℝ Vec3 ℝ).comp
      (ContinuousLinearMap.fst ℝ (Vec3×ℝ) ℝ)).smulRight (basisVec3 1) +
        (ContinuousLinearMap.snd ℝ (Vec3×ℝ) ℝ).smulRight (basisVec3 2))
  have hL : (fun p : (Vec3×ℝ)×ℝ => shiftBelt p.1.1 p.1.2 p.2)=L := by
    funext q
    simp [L,shiftBelt,angularVector]
  have hd := (hf.contDiffAt (isOpen_beltDomain3.mem_nhds (shiftBelt_mem hx a b))).differentiableAt (by simp)
  change fderiv ℝ (f ∘ fun q : (Vec3×ℝ)×ℝ => shiftBelt q.1.1 q.1.2 q.2) p ((v,0),0)=_
  rw [hL]
  have hh : DifferentiableAt ℝ f (L p) := by
    rw [← congr_fun hL p]
    exact hd
  rw [(hh.hasFDerivAt.comp p L.hasFDerivAt).fderiv,ContinuousLinearMap.comp_apply]
  have hv : L ((v,0),0)=v := by simp [L]
  rw [hv,← congr_fun hL p]

lemma averageBelt_smooth {f : Vec3→ℝ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f beltDomain3) :
    ContDiffOn ℝ (⊤ : ℕ∞) (averageBelt f) beltDomain3 :=
  contDiffOn_boxAverage isOpen_beltDomain3
    (hf.comp smooth_shiftBelt.contDiffOn fun _p hp => shiftBelt_mem hp.1.1 _ _)

lemma fderiv_averageBelt {f : Vec3→ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f beltDomain3)
    {x : Vec3} (hx : x∈beltDomain3) (v : Vec3) :
    fderiv ℝ (averageBelt f) x v=
      boxAverage fun a b => fderiv ℝ f (shiftBelt x a b) v := by
  unfold averageBelt
  rw [fderiv_boxAverage (F := fun p : (Vec3×ℝ)×ℝ => f (shiftBelt p.1.1 p.1.2 p.2)) isOpen_beltDomain3
    (hf.comp smooth_shiftBelt.contDiffOn fun _p hp => shiftBelt_mem hp.1.1 _ _) hx v]
  congr 1
  funext a b
  exact shiftBelt_derivative hf hx a b v

lemma beltAlpha_smooth {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂) :
    ContDiffOn ℝ (⊤ : ℕ∞) (beltAlpha S g) beltDomain3 := by
  unfold beltAlpha
  exact contDiffOn_const.mul ((contDiffOn_pderiv5_of_isOpen (isOpen_collarBeltBox5 S)
    (contDiffOn_collarBeltMetric5 S D.vacuum.smooth 0 0) 1).comp
      embedBelt3_5CLM.contDiff.contDiffOn fun _ hx => (embedBelt3_5_mem_collarBeltRegSet5 D hx).1.1)

lemma beltBeta_smooth {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂) (a : Fin 3) :
    ContDiffOn ℝ (⊤ : ℕ∞) (beltBeta S g a) beltDomain3 := by
  unfold beltBeta
  exact ((contDiffOn_pderiv5_of_isOpen (isOpen_collarBeltBox5 S)
    (contDiffOn_collarBeltMetric5 S D.vacuum.smooth (spatialIdx5 a) 0) 1).comp
      embedBelt3_5CLM.contDiff.contDiffOn fun _ hx => (embedBelt3_5_mem_collarBeltRegSet5 D hx).1.1).neg

lemma radialJet_periodic {S : CompactT2HorizonShell3} {g : Sym2Field5}
    (hg : SatisfiesEinsteinVacuum5 g S.collarDomain5) {w : Vec5}
    (hw : w∈collarBeltBox5 S) (μ ν : Fin 5) :
    (pderiv5 1 (fun z => collarBeltMetric5 S g z μ ν) (w+periodShift1_5)=
      pderiv5 1 (fun z => collarBeltMetric5 S g z μ ν) w) ∧
    (pderiv5 1 (fun z => collarBeltMetric5 S g z μ ν) (w+periodShift2_5)=
      pderiv5 1 (fun z => collarBeltMetric5 S g z μ ν) w) := by
  have hh (v : Vec5) (hv1 : v 1=0) (hv2 : v 2=0)
      (hinv : ∀ z∈collarBeltBox5 S, collarBeltMetric5 S g (z+v)=collarBeltMetric5 S g z) :
      pderiv5 1 (fun z => collarBeltMetric5 S g z μ ν) (w+v)=
        pderiv5 1 (fun z => collarBeltMetric5 S g z μ ν) w := by
    have hw' := (collarBeltBox5_add_shift hv1 hv2).mpr hw
    rw [←pderiv5_comp_translate (isOpen_collarBeltBox5 S) v
      (contDiffOn_collarBeltMetric5 S hg.smooth μ ν) hw' 1]
    apply pderiv5_congr_nhds
    filter_upwards [(isOpen_collarBeltBox5 S).mem_nhds hw] with z hz
    exact congr_fun (congr_fun (hinv z hz) μ) ν
  exact ⟨hh periodShift1_5 (by simp [periodShift1_5]) (by simp [periodShift1_5])
      (fun z hz => collarBeltMetric5_periodShift1 S g hz),
    hh periodShift2_5 (by simp [periodShift2_5]) (by simp [periodShift2_5])
      (fun z hz => collarBeltMetric5_periodShift2 S g hz)⟩

lemma embedBelt3_5_shift_period (x : Vec3) :
    embedBelt3_5CLM (shiftBelt x (2*Real.pi) 0)=embedBelt3_5CLM x+periodShift1_5 ∧
    embedBelt3_5CLM (shiftBelt x 0 (2*Real.pi))=embedBelt3_5CLM x+periodShift2_5 := by
  constructor <;> rw [shiftBelt_eq,embedBelt3_5CLM_eq_mkVec5,embedBelt3_5CLM_eq_mkVec5] <;>
    ext i <;> fin_cases i <;> simp [mkVec3,mkVec5,periodShift1_5,periodShift2_5]

def beltPeriodic (f : Vec3→ℝ) : Prop :=
  ∀ x∈beltDomain3, f (shiftBelt x (2*Real.pi) 0)=f x ∧ f (shiftBelt x 0 (2*Real.pi))=f x

lemma beltAlpha_periodic {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂) :
    beltPeriodic (beltAlpha S g) := by
  intro x hx
  have hz := (embedBelt3_5_mem_collarBeltRegSet5 D hx).1.1
  have h := radialJet_periodic D.vacuum hz 0 0
  obtain ⟨h₁,h₂⟩ := embedBelt3_5_shift_period x
  constructor <;> unfold beltAlpha
  · rw [h₁,h.1]
  · rw [h₂,h.2]

lemma beltBeta_periodic {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂) (a : Fin 3) :
    beltPeriodic (beltBeta S g a) := by
  intro x hx
  have hz := (embedBelt3_5_mem_collarBeltRegSet5 D hx).1.1
  have h := radialJet_periodic D.vacuum hz (spatialIdx5 a) 0
  obtain ⟨h₁,h₂⟩ := embedBelt3_5_shift_period x
  constructor <;> unfold beltBeta
  · rw [h₁,h.1]
  · rw [h₂,h.2]

lemma averageBelt_shift {f : Vec3→ℝ} (hp : beltPeriodic f) {x : Vec3}
    (hx : x∈beltDomain3) (c d : ℝ) :
    averageBelt f (shiftBelt x c d)=averageBelt f x := by
  unfold averageBelt
  have hper1 (b : ℝ) : Periodic (fun a => f (shiftBelt x a b)) (2*Real.pi) := by
    intro a
    simpa only [shiftBelt_add,add_zero] using (hp (shiftBelt x a b) (shiftBelt_mem hx a b)).1
  have hper2 (a : ℝ) : Periodic (fun b => f (shiftBelt x a b)) (2*Real.pi) := by
    intro b
    simpa only [shiftBelt_add,add_zero] using (hp (shiftBelt x a b) (shiftBelt_mem hx a b)).2
  simp_rw [shiftBelt_add,add_comm c,add_comm d]
  exact boxAverage_translate hper1 hper2 c d

lemma averageBelt_angular_derivative_zero {f : Vec3→ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f beltDomain3) (hp : beltPeriodic f)
    {x : Vec3} (hx : x∈beltDomain3) (a b : ℝ) :
    boxAverage (fun c d => fderiv ℝ f (shiftBelt x c d) (angularVector a b))=0 := by
  rw [← fderiv_averageBelt hf hx]
  have hγ : HasDerivAt (fun t : ℝ => x+t • angularVector a b) (angularVector a b) 0 := by
    have h := (hasDerivAt_id (0:ℝ)).smul_const (angularVector a b)
    rw [one_smul] at h
    exact h.const_add x
  have hd : DifferentiableAt ℝ (averageBelt f) (x+(0:ℝ) • angularVector a b) := by
    simpa using ((averageBelt_smooth hf).contDiffAt
      (isOpen_beltDomain3.mem_nhds hx)).differentiableAt (by simp)
  have hh := hd.hasFDerivAt.comp_hasDerivAt (0:ℝ) hγ
  have heq : (fun t : ℝ => averageBelt f (x+t • angularVector a b))=fun _ => averageBelt f x := by
    funext t
    rw [←angularVector_smul]
    exact averageBelt_shift hp hx (t*a) (t*b)
  change HasDerivAt (fun t : ℝ => averageBelt f (x+t • angularVector a b)) _ 0 at hh
  rw [heq] at hh
  simpa using hh.unique (hasDerivAt_const (0:ℝ) (averageBelt f x))

end UnadaptedReslicing
end TruthMines.Results.FiveDimDegenerateHawkingRigidity
