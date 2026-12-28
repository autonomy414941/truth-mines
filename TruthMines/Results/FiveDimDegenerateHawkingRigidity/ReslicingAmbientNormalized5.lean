/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.ReslicingAmbientPrimitive5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.ReslicingNearHorizon5

@[expose] public noncomputable section

open Filter Finset Function intervalIntegral Matrix MeasureTheory Metric Real Set
open scoped ContDiff Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
namespace UnadaptedReslicing

def ambientAverage (f : Vec4→ℝ) (q : Vec4) : ℝ :=
  boxAverage fun a b => f (rotT2_4 a b q)

def boxRotationCLM : ((Vec4×ℝ)×ℝ) →L[ℝ] (ℝ×ℝ×Vec4) :=
  ((ContinuousLinearMap.snd ℝ Vec4 ℝ).comp (ContinuousLinearMap.fst ℝ (Vec4×ℝ) ℝ)).prod
    ((ContinuousLinearMap.snd ℝ (Vec4×ℝ) ℝ).prod
      ((ContinuousLinearMap.fst ℝ Vec4 ℝ).comp (ContinuousLinearMap.fst ℝ (Vec4×ℝ) ℝ)))

lemma boxRotationCLM_apply (p : (Vec4×ℝ)×ℝ) :
    boxRotationCLM p=(p.1.2,p.2,p.1.1) := rfl

lemma boxRotation_smooth :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : (Vec4×ℝ)×ℝ => rotT2_4 p.1.2 p.2 p.1.1) := by
  have h := contDiff_rotT2_4.comp boxRotationCLM.contDiff
  change ContDiff ℝ (⊤ : ℕ∞)
    (fun p : (Vec4×ℝ)×ℝ => rotT2_4 (boxRotationCLM p).1 (boxRotationCLM p).2.1 (boxRotationCLM p).2.2) at h
  simpa only [boxRotationCLM_apply] using h

lemma ambientAverage_smooth {S : CompactT2HorizonShell3} {f : Vec4→ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f S.U_shell) :
    ContDiffOn ℝ (⊤ : ℕ∞) (ambientAverage f) S.U_shell := by
  have hm : MapsTo (fun p : (Vec4×ℝ)×ℝ => rotT2_4 p.1.2 p.2 p.1.1) ((S.U_shell×ˢ univ)×ˢ univ) S.U_shell :=
    fun p hp => S.rot_invariant_shell p.1.2 p.2 hp.1.1
  have hsm : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : (Vec4×ℝ)×ℝ => f (rotT2_4 p.1.2 p.2 p.1.1)) ((S.U_shell×ˢ univ)×ˢ univ) :=
    hf.comp boxRotation_smooth.contDiffOn hm
  unfold ambientAverage
  exact contDiffOn_boxAverage S.isOpen_shell hsm

lemma ambientAverage_rot (f : Vec4→ℝ) (q : Vec4) (c d : ℝ) :
    ambientAverage f (rotT2_4 c d q)=ambientAverage f q := by
  have hp₁ (b : ℝ) : Periodic (fun a => f (rotT2_4 a b q)) (2*Real.pi) := by
    intro a
    have h : rotT2_4 (a+2*Real.pi) b q=rotT2_4 a b q := by
      ext i
      fin_cases i <;> simp [rotT2_4,mkVec4,Real.cos_add,Real.sin_add]
    exact congr_arg f h
  have hp₂ (a : ℝ) : Periodic (fun b => f (rotT2_4 a b q)) (2*Real.pi) := by
    intro b
    have h : rotT2_4 a (b+2*Real.pi) q=rotT2_4 a b q := by
      ext i
      fin_cases i <;> simp [rotT2_4,mkVec4,Real.cos_add,Real.sin_add]
    exact congr_arg f h
  unfold ambientAverage
  simp_rw [←rotT2_4_add]
  exact boxAverage_translate hp₁ hp₂ c d

lemma rotation_pair_continuous (q : Vec4) :
    Continuous (fun p : ℝ×ℝ => rotT2_4 p.1 p.2 q) := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)
  have hpi : Continuous (fun p : ℝ×ℝ => fun i : Fin 4 => rotT2_4 p.1 p.2 q i) := by
    apply continuous_pi
    intro i
    have hc₁ : Continuous (fun p : ℝ×ℝ => Real.cos p.1) := Real.continuous_cos.comp continuous_fst
    have hs₁ : Continuous (fun p : ℝ×ℝ => Real.sin p.1) := Real.continuous_sin.comp continuous_fst
    have hc₂ : Continuous (fun p : ℝ×ℝ => Real.cos p.2) := Real.continuous_cos.comp continuous_snd
    have hs₂ : Continuous (fun p : ℝ×ℝ => Real.sin p.2) := Real.continuous_sin.comp continuous_snd
    fin_cases i
    · exact (hc₁.mul continuous_const).sub (hs₁.mul continuous_const)
    · exact (hs₁.mul continuous_const).add (hc₁.mul continuous_const)
    · exact (hc₂.mul continuous_const).sub (hs₂.mul continuous_const)
    · exact (hs₂.mul continuous_const).add (hc₂.mul continuous_const)
  exact e.symm.continuous.comp hpi

lemma ambientRotationProfile_continuous {S : CompactT2HorizonShell3} {f : Vec4→ℝ}
    (hf : ContinuousOn f S.U_shell) {q : Vec4} (hq : q∈S.U_shell) :
    Continuous (fun p : ℝ×ℝ => f (rotT2_4 p.1 p.2 q)) := by
  rw [←continuousOn_univ]
  exact hf.comp (rotation_pair_continuous q).continuousOn
    (fun p _ => S.rot_invariant_shell p.1 p.2 hq)

lemma ambientAverage_pos {S : CompactT2HorizonShell3} {f : Vec4→ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f S.U_shell) (hp : ∀ q∈S.U_shell, 0<f q)
    {q : Vec4} (hq : q∈S.U_shell) : 0<ambientAverage f q := by
  have h := ambientRotationProfile_continuous hf.continuousOn hq
  unfold ambientAverage
  exact boxAverage_pos (f := fun p : ℝ×ℝ => f (rotT2_4 p.1 p.2 q)) h
    (fun p => hp _ (S.rot_invariant_shell p.1 p.2 hq))
  
lemma ambientAverage_drift_zero {S : CompactT2HorizonShell3} {f : Vec4→ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f S.U_shell) {q : Vec4} (hq : q∈S.U_shell)
    (Ω₁ Ω₂ : ℝ) :
    fderiv ℝ (ambientAverage f) q (stationaryTorusGen4 Ω₁ Ω₂ q)=0 := by
  have hd := ((ambientAverage_smooth hf).contDiffAt (S.isOpen_shell.mem_nhds hq)).differentiableAt (by simp)
  have hd' : DifferentiableAt ℝ (ambientAverage f) (rotT2_4 ((0:ℝ)*Ω₁) ((0:ℝ)*Ω₂) q) := by
    simpa [rotT2_4_zero] using hd
  have h := hd'.hasFDerivAt.comp_hasDerivAt (0:ℝ) (hasDerivAt_rotT2_4_at_zero Ω₁ Ω₂ q)
  change HasDerivAt (fun t : ℝ => ambientAverage f (rotT2_4 (t*Ω₁) (t*Ω₂) q)) _ 0 at h
  have heq : (fun t : ℝ => ambientAverage f (rotT2_4 (t*Ω₁) (t*Ω₂) q))=
      fun _ => ambientAverage f q := funext fun t => ambientAverage_rot f q (t*Ω₁) (t*Ω₂)
  rw [heq] at h
  simpa [rotT2_4_zero] using h.unique (hasDerivAt_const (0:ℝ) (ambientAverage f q))

def ambientExp (S : CompactT2HorizonShell3) (g : Sym2Field5) (q : Vec4) : ℝ :=
  Real.exp (-ambientFirstPrimitive S g q)

def ambientNormalizedF (S : CompactT2HorizonShell3) (g : Sym2Field5) (q : Vec4) : ℝ :=
  ambientFirstPrimitive S g q+Real.log (ambientAverage (ambientExp S g) q)

def ambientNormalizedA (S : CompactT2HorizonShell3) (g : Sym2Field5) (q : Vec4) : ℝ :=
  Real.exp (-ambientNormalizedF S g q)

lemma ambientExp_smooth {S : CompactT2HorizonShell3} {g : Sym2Field5}
    (hg : SatisfiesEinsteinVacuum5 g S.collarDomain5) :
    ContDiffOn ℝ (⊤ : ℕ∞) (ambientExp S g) S.U_shell :=
  (ambientFirstPrimitive_smooth hg).neg.exp

lemma ambientNormalizedF_smooth {S : CompactT2HorizonShell3} {g : Sym2Field5}
    (hg : SatisfiesEinsteinVacuum5 g S.collarDomain5) :
    ContDiffOn ℝ (⊤ : ℕ∞) (ambientNormalizedF S g) S.U_shell :=
  (ambientFirstPrimitive_smooth hg).add ((ambientAverage_smooth (ambientExp_smooth hg)).log
    fun _ hq => (ambientAverage_pos (ambientExp_smooth hg) (fun _ _ => Real.exp_pos _) hq).ne')

lemma ambientNormalizedA_smooth {S : CompactT2HorizonShell3} {g : Sym2Field5}
    (hg : SatisfiesEinsteinVacuum5 g S.collarDomain5) :
    ContDiffOn ℝ (⊤ : ℕ∞) (ambientNormalizedA S g) S.U_shell :=
  (ambientNormalizedF_smooth hg).neg.exp

lemma ambientNormalizedF_drift {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂) {q : Vec4} (hq : q∈S.crossSectionSet3) :
    fderiv ℝ (ambientNormalizedF S g) q (stationaryTorusGen4 Ω₁ Ω₂ q)=ambientAlpha S g q := by
  have hF := ((ambientFirstPrimitive_smooth D.vacuum).contDiffAt (S.isOpen_shell.mem_nhds hq.1)).differentiableAt (by simp)
  have hm := ((ambientAverage_smooth (ambientExp_smooth D.vacuum)).contDiffAt
    (S.isOpen_shell.mem_nhds hq.1)).differentiableAt (by simp)
  have hh := hF.hasFDerivAt.add (hm.hasFDerivAt.log
    (ambientAverage_pos (ambientExp_smooth D.vacuum) (fun _ _ => Real.exp_pos _) hq.1).ne')
  change HasFDerivAt (ambientNormalizedF S g) _ q at hh
  rw [hh.fderiv]
  simp only [_root_.add_apply,_root_.smul_apply,smul_eq_mul]
  rw [ambientFirstPrimitive_drift D hq,ambientAverage_drift_zero (ambientExp_smooth D.vacuum) hq.1]
  ring

lemma ambientAverage_eq_belt {S : CompactT2HorizonShell3} {f : Vec4→ℝ} {h : Vec3→ℝ}
    (heq : ∀ x∈beltDomain3, f (S.chart (x 0) (x 1) (x 2))=h x)
    {x : Vec3} (hx : x∈beltDomain3) :
    ambientAverage f (S.chart (x 0) (x 1) (x 2))=averageBelt h x := by
  unfold ambientAverage averageBelt
  congr 1
  funext a b
  rw [S.chart_equivariant]
  have hh := heq (shiftBelt x a b) (shiftBelt_mem hx a b)
  rw [shiftBelt_eq] at hh ⊢
  simpa [mkVec3] using hh

lemma ambientNormalizedF_eq_belt {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂) {x : Vec3} (hx : x∈beltDomain3) :
    ambientNormalizedF S g (S.chart (x 0) (x 1) (x 2))=normalizedBeltF S g x := by
  have heq : ∀ y∈beltDomain3, ambientExp S g (S.chart (y 0) (y 1) (y 2))=beltExp S g y := by
    intro y hy
    unfold ambientExp beltExp
    rw [ambientFirstPrimitive_eq_belt D hy]
  unfold ambientNormalizedF normalizedBeltF
  rw [ambientFirstPrimitive_eq_belt D hx,ambientAverage_eq_belt heq hx]

lemma ambientNormalizedA_average_eq_one {S : CompactT2HorizonShell3} {g : Sym2Field5}
    (hg : SatisfiesEinsteinVacuum5 g S.collarDomain5) {q : Vec4} (hq : q∈S.U_shell) :
    ambientAverage (ambientNormalizedA S g) q=1 := by
  let m := ambientAverage (ambientExp S g) q
  have hm : 0<m := ambientAverage_pos (ambientExp_smooth hg) (fun _ _ => Real.exp_pos _) hq
  have heq (a b : ℝ) : ambientNormalizedA S g (rotT2_4 a b q)=m⁻¹*ambientExp S g (rotT2_4 a b q) := by
    unfold ambientNormalizedA ambientNormalizedF
    rw [ambientAverage_rot]
    change Real.exp (-(ambientFirstPrimitive S g (rotT2_4 a b q)+Real.log m))=m⁻¹*Real.exp (-ambientFirstPrimitive S g (rotT2_4 a b q))
    rw [neg_add,Real.exp_add,Real.exp_neg (Real.log m),Real.exp_log hm]
    ring
  unfold ambientAverage
  simp_rw [heq,boxAverage_const_mul]
  exact inv_mul_cancel₀ hm.ne'

def retractSection (S : CompactT2HorizonShell3) (q : Vec4) : Vec4 :=
  q-S.r_fn q • S.gradR4 q

lemma retractSection_smooth (S : CompactT2HorizonShell3) :
    ContDiffOn ℝ (⊤ : ℕ∞) (retractSection S) S.U_shell :=
  contDiffOn_id.sub (S.smooth_r.smul S.contDiffOn_gradR4)

lemma retractSection_mem (S : CompactT2HorizonShell3) {q : Vec4} (hq : q∈S.U_shell) :
    retractSection S q∈S.crossSectionSet3 := S.retract_mem q hq

lemma retractSection_eq_self (S : CompactT2HorizonShell3) {q : Vec4} (hq : q∈S.crossSectionSet3) :
    retractSection S q=q := by simp [retractSection,hq.2]

lemma retractSection_rot (S : CompactT2HorizonShell3) {q : Vec4} (hq : q∈S.U_shell)
    (a b : ℝ) :
    retractSection S (rotT2_4 a b q)=rotT2_4 a b (retractSection S q) := by
  unfold retractSection
  rw [S.rot_invariant_r a b q hq,S.gradR4_rotT2_4 a b hq]
  have h := rotT2_4_linear_add a b q (-(S.r_fn q • S.gradR4 q))
  simpa [sub_eq_add_neg,←neg_smul,rotT2_4_linear_smul] using h.symm

def radialConstantA (S : CompactT2HorizonShell3) (g : Sym2Field5) (q : Vec4) : ℝ :=
  ambientNormalizedA S g (retractSection S q)

lemma radialConstantA_smooth {S : CompactT2HorizonShell3} {g : Sym2Field5}
    (hg : SatisfiesEinsteinVacuum5 g S.collarDomain5) :
    ContDiffOn ℝ (⊤ : ℕ∞) (radialConstantA S g) S.U_shell :=
  (ambientNormalizedA_smooth hg).comp (retractSection_smooth S) fun _ hq => (retractSection_mem S hq).1

lemma radialConstantA_average_eq_one {S : CompactT2HorizonShell3} {g : Sym2Field5}
    (hg : SatisfiesEinsteinVacuum5 g S.collarDomain5) {q : Vec4} (hq : q∈S.U_shell) :
    ambientAverage (radialConstantA S g) q=1 := by
  unfold ambientAverage radialConstantA
  simp_rw [retractSection_rot S hq]
  exact ambientNormalizedA_average_eq_one hg (retractSection_mem S hq).1

end UnadaptedReslicing
end TruthMines.Results.FiveDimDegenerateHawkingRigidity
