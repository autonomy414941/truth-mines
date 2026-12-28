/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.ReslicingTimePrimitiveAmbient5

@[expose] public noncomputable section

open Filter Finset Function Matrix Metric Real Set
open scoped ContDiff Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
namespace UnadaptedReslicing

def ambientDrift (Ω₁ Ω₂ : ℝ) (f : Vec4→ℝ) (q : Vec4) : ℝ :=
  fderiv ℝ f q (stationaryTorusGen4 Ω₁ Ω₂ q)

lemma ambientDrift_smooth {S : CompactT2HorizonShell3} {f : Vec4→ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f S.U_shell) (Ω₁ Ω₂ : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (ambientDrift Ω₁ Ω₂ f) S.U_shell := by
  have hd : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ f) S.U_shell := hf.fderiv_of_isOpen S.isOpen_shell (by simp)
  have hs (i : Fin 4) : ContDiff ℝ (⊤ : ℕ∞) (fun q : Vec4 => stationaryTorusGen4 Ω₁ Ω₂ q i) := by
    fin_cases i
    · exact contDiff_const.mul (proj4CLM 1).contDiff
    · exact contDiff_const.mul (proj4CLM 0).contDiff
    · exact contDiff_const.mul (proj4CLM 3).contDiff
    · exact contDiff_const.mul (proj4CLM 2).contDiff
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)
  have hπ : ContDiff ℝ (⊤ : ℕ∞) (fun q : Vec4 => fun i : Fin 4 => stationaryTorusGen4 Ω₁ Ω₂ q i) :=
    contDiff_pi.mpr hs
  have hgen : ContDiff ℝ (⊤ : ℕ∞) (stationaryTorusGen4 Ω₁ Ω₂) :=
    e.symm.contDiff.comp hπ
  exact hd.clm_apply hgen.contDiffOn

lemma ambientDrift_belt {S : CompactT2HorizonShell3} {f : Vec4→ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f S.U_shell) {x : Vec3} (hx : x∈beltDomain3) (Ω₁ Ω₂ : ℝ) :
    ambientDrift Ω₁ Ω₂ f (sectionChartPoint S x)=beltLie Ω₁ Ω₂ (f ∘ sectionChartPoint S) x := by
  have hq := sectionChartPoint_mem S hx
  have hd := ((hf.contDiffAt (S.isOpen_shell.mem_nhds hq.1)).differentiableAt (by simp))
  have hrot := hasDerivAt_rotT2_4_at_zero Ω₁ Ω₂ (sectionChartPoint S x)
  have hd' : DifferentiableAt ℝ f (rotT2_4 ((0:ℝ)*Ω₁) ((0:ℝ)*Ω₂) (sectionChartPoint S x)) := by
    simpa [rotT2_4_zero] using hd
  have h1 := hd'.hasFDerivAt.comp_hasDerivAt (0:ℝ) hrot
  have he : (fun s : ℝ => f (rotT2_4 (s*Ω₁) (s*Ω₂) (sectionChartPoint S x)))=
      fun s => f (sectionChartPoint S (shiftBelt x (s*Ω₁) (s*Ω₂))) :=
    funext fun s => congr_arg f (sectionChartPoint_rot S x (s*Ω₁) (s*Ω₂))
  change HasDerivAt (fun s : ℝ => f (rotT2_4 (s*Ω₁) (s*Ω₂) (sectionChartPoint S x))) _ 0 at h1
  have h1' : HasDerivAt (fun s : ℝ => (f ∘ sectionChartPoint S) (shiftBelt x (s*Ω₁) (s*Ω₂)))
      (ambientDrift Ω₁ Ω₂ f (sectionChartPoint S x)) 0 := by
    rw [he] at h1
    simpa [ambientDrift,rotT2_4_zero] using h1
  have hs : ContDiffOn ℝ (⊤ : ℕ∞) (f ∘ sectionChartPoint S) beltDomain3 :=
    hf.comp (sectionChartPoint_smooth S) (fun _ h => (sectionChartPoint_mem S h).1)
  have hg : HasDerivAt (fun s : ℝ => shiftBelt x (s*Ω₁) (s*Ω₂)) (angularVector Ω₁ Ω₂) 0 := by
    have h := (hasDerivAt_id (0:ℝ)).smul_const (angularVector Ω₁ Ω₂)
    rw [one_smul] at h
    have he' : (fun s : ℝ => shiftBelt x (s*Ω₁) (s*Ω₂))=fun s => x+s • angularVector Ω₁ Ω₂ := by
      funext s
      unfold shiftBelt angularVector
      module
    rw [he']
    exact h.const_add x
  have hD : DifferentiableAt ℝ (f ∘ sectionChartPoint S) (shiftBelt x ((0:ℝ)*Ω₁) ((0:ℝ)*Ω₂)) := by
    simpa [shiftBelt_zero] using ((hs.contDiffAt (isOpen_beltDomain3.mem_nhds hx)).differentiableAt (by simp))
  have h2 := hD.hasFDerivAt.comp_hasDerivAt (0:ℝ) hg
  have h2' : HasDerivAt (fun s : ℝ => (f ∘ sectionChartPoint S) (shiftBelt x (s*Ω₁) (s*Ω₂)))
      (beltLie Ω₁ Ω₂ (f ∘ sectionChartPoint S) x) 0 := by
    change HasDerivAt (fun s : ℝ => (f ∘ sectionChartPoint S) (shiftBelt x (s*Ω₁) (s*Ω₂))) _ 0 at h2
    simpa [beltLie,shiftBelt_zero] using h2
  exact h1'.unique h2'

lemma timePrimitive4_drift {S : CompactT2HorizonShell3} {g : Sym2Field5}
    {Ω₁ Ω₂ : ℝ} (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂) (t : ℝ) :
    ∀ q∈S.crossSectionSet3, ambientDrift Ω₁ Ω₂ (timePrimitive4 S g Ω₁ Ω₂ t) q=
      radialConstantA S g (rotT2_4 (t*Ω₁) (t*Ω₂) q)-radialConstantA S g q := by
  have hf := timePrimitive4_smooth D.vacuum Ω₁ Ω₂ t
  have h1 := (ambientDrift_smooth hf Ω₁ Ω₂).continuousOn
  have hrot : Continuous (rotT2_4 (t*Ω₁) (t*Ω₂)) := by
    rw [←show (rotationCLM (t*Ω₁) (t*Ω₂) : Vec4→Vec4)=rotT2_4 (t*Ω₁) (t*Ω₂) from funext (rotationCLM_apply _ _)]
    exact (rotationCLM _ _).continuous
  have h2 := ((radialConstantA_smooth D.vacuum).continuousOn.comp hrot.continuousOn
    (S.rot_invariant_shell (t*Ω₁) (t*Ω₂))).sub (radialConstantA_smooth D.vacuum).continuousOn
  apply eqOn_section_of_belt h1 h2
  intro x hx
  rw [ambientDrift_belt hf hx]
  have hEq : (timePrimitive4 S g Ω₁ Ω₂ t ∘ sectionChartPoint S)=ᶠ[𝓝 x]
      beltTimePrimitive (normalizedBeltA S g) Ω₁ Ω₂ t := by
    filter_upwards [isOpen_beltDomain3.mem_nhds hx] with y hy
    exact timePrimitive4_belt D hy t
  unfold beltLie
  rw [hEq.fderiv_eq]
  change beltLie Ω₁ Ω₂ (beltTimePrimitive (normalizedBeltA S g) Ω₁ Ω₂ t) x=_
  rw [beltLie_timePrimitive (normalizedBeltA_smooth D) hx Ω₁ Ω₂ t]
  change _=radialConstantA S g (rotT2_4 (t*Ω₁) (t*Ω₂) (sectionChartPoint S x))-radialConstantA S g (sectionChartPoint S x)
  rw [sectionChartPoint_rot,radialConstantA_belt D hx,radialConstantA_belt D (shiftBelt_mem hx _ _)]

end UnadaptedReslicing
end TruthMines.Results.FiveDimDegenerateHawkingRigidity
