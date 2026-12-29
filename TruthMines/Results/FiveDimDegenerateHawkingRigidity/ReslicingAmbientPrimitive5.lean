/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Analysis.ParametricIntervalIntegral
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.ReslicingMeanGravity5

@[expose] public noncomputable section

open Filter Finset Function intervalIntegral Matrix MeasureTheory Metric Real Set
open scoped ContDiff Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
namespace UnadaptedReslicing

def ambientPrimitiveKernel (S : CompactT2HorizonShell3) (g : Sym2Field5)
    (p : ((Vec4×ℝ)×ℝ)×ℝ) : ℝ :=
  p.1.1.2*ambientBeta1 S g (rotT2_4 (p.2*p.1.1.2) (p.2*p.1.2) p.1.1.1)+
    p.1.2*ambientBeta2 S g (rotT2_4 (p.2*p.1.1.2) (p.2*p.1.2) p.1.1.1)

def ambientPrimitivePath (S : CompactT2HorizonShell3) (g : Sym2Field5) (p : (Vec4×ℝ)×ℝ) : ℝ :=
  ∫ t in (0:ℝ)..1, ambientPrimitiveKernel S g (p,t)

/-- A pole-free integrating factor logarithm on the entire actual
ambient shell, obtained by integrating the real horizon twist along
the angular paths and averaging. -/
def ambientFirstPrimitive (S : CompactT2HorizonShell3) (g : Sym2Field5) (q : Vec4) : ℝ :=
  (1/2:ℝ)*boxAverage fun a b => ambientPrimitivePath S g ((q,a),b)

lemma ambientPrimitiveKernel_smooth {S : CompactT2HorizonShell3} {g : Sym2Field5}
    (hg : SatisfiesEinsteinVacuum5 g S.collarDomain5) :
    ContDiffOn ℝ (⊤ : ℕ∞) (ambientPrimitiveKernel S g)
      (((S.U_shell×ˢ univ)×ˢ univ)×ˢ univ) := by
  have ha : ContDiff ℝ (⊤ : ℕ∞) (fun p : ((Vec4×ℝ)×ℝ)×ℝ => p.1.1.2) :=
    contDiff_snd.comp (contDiff_fst.comp contDiff_fst)
  have hb : ContDiff ℝ (⊤ : ℕ∞) (fun p : ((Vec4×ℝ)×ℝ)×ℝ => p.1.2) :=
    contDiff_snd.comp contDiff_fst
  have hq : ContDiff ℝ (⊤ : ℕ∞) (fun p : ((Vec4×ℝ)×ℝ)×ℝ => p.1.1.1) :=
    contDiff_fst.comp (contDiff_fst.comp contDiff_fst)
  have hs := contDiff_rotT2_4.comp ((contDiff_snd.mul ha).prodMk ((contDiff_snd.mul hb).prodMk hq))
  have hm : MapsTo (fun p : ((Vec4×ℝ)×ℝ)×ℝ =>
      rotT2_4 (p.2*p.1.1.2) (p.2*p.1.2) p.1.1.1)
      (((S.U_shell×ˢ univ)×ˢ univ)×ˢ univ) S.U_shell :=
    fun p hp => S.rot_invariant_shell (p.2*p.1.1.2) (p.2*p.1.2) hp.1.1.1
  unfold ambientPrimitiveKernel
  exact (ha.contDiffOn.mul ((ambientBeta1_smooth hg).comp hs.contDiffOn hm)).add
    (hb.contDiffOn.mul ((ambientBeta2_smooth hg).comp hs.contDiffOn hm))

lemma ambientFirstPrimitive_smooth {S : CompactT2HorizonShell3} {g : Sym2Field5}
    (hg : SatisfiesEinsteinVacuum5 g S.collarDomain5) :
    ContDiffOn ℝ (⊤ : ℕ∞) (ambientFirstPrimitive S g) S.U_shell :=
  contDiffOn_const.mul (contDiffOn_boxAverage S.isOpen_shell
    (TruthMines.Core.Analysis.contDiffOn_intervalIntegral_finiteDim ((S.isOpen_shell.prod isOpen_univ).prod isOpen_univ)
      zero_le_one (ε_s := 1) one_pos
      ((ambientPrimitiveKernel_smooth hg).mono (Set.prod_mono subset_rfl (Set.subset_univ _)))))

lemma ambientFirstPrimitive_eq_belt {S : CompactT2HorizonShell3} {g : Sym2Field5}
    {Ω₁ Ω₂ : ℝ} (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂)
    {x : Vec3} (hx : x∈beltDomain3) :
    ambientFirstPrimitive S g (S.chart (x 0) (x 1) (x 2))=firstBeltPrimitive S g x := by
  unfold ambientFirstPrimitive firstBeltPrimitive firstPrimitiveBelt
  congr 2
  funext a b
  unfold ambientPrimitivePath primitivePath
  apply intervalIntegral.integral_congr
  intro t _
  simp only [ambientPrimitiveKernel,primitiveKernel]
  have hs := shiftBelt_mem hx (t*a) (t*b)
  obtain ⟨h1,h2⟩ := beltBeta_angular_eq_ambient D hs
  rw [h1,h2,S.chart_equivariant,shiftBelt_eq]
  simp [mkVec3]

lemma hasDerivAt_rotT2_4_at_zero (Ω₁ Ω₂ : ℝ) (q : Vec4) :
    HasDerivAt (fun t : ℝ => rotT2_4 (t*Ω₁) (t*Ω₂) q) (stationaryTorusGen4 Ω₁ Ω₂ q) 0 := by
  apply hasDerivAt_vec4_of_coords
  intro i
  have hmul (a : ℝ) : HasDerivAt (fun t : ℝ=>t*a) a 0 := by
    simpa using (hasDerivAt_id (0:ℝ)).mul_const a
  have hc (a : ℝ) : HasDerivAt (fun t : ℝ=>Real.cos (t*a)) 0 0 := by
    have h := (Real.hasDerivAt_cos ((0:ℝ)*a)).comp 0 (hmul a)
    change HasDerivAt (fun t : ℝ=>Real.cos (t*a)) (-Real.sin ((0:ℝ)*a)*a) 0 at h
    rw [zero_mul,Real.sin_zero,neg_zero,zero_mul] at h
    exact h
  have hs (a : ℝ) : HasDerivAt (fun t : ℝ=>Real.sin (t*a)) a 0 := by
    have h := (Real.hasDerivAt_sin ((0:ℝ)*a)).comp 0 (hmul a)
    change HasDerivAt (fun t : ℝ=>Real.sin (t*a)) (Real.cos ((0:ℝ)*a)*a) 0 at h
    rw [zero_mul,Real.cos_zero,one_mul] at h
    exact h
  fin_cases i
  · have h := ((hc Ω₁).mul_const (q 0)).sub ((hs Ω₁).mul_const (q 1))
    change HasDerivAt (fun t : ℝ=>Real.cos (t*Ω₁)*q 0-Real.sin (t*Ω₁)*q 1) (0*q 0-Ω₁*q 1) 0 at h
    change HasDerivAt (fun t : ℝ=>Real.cos (t*Ω₁)*q 0-Real.sin (t*Ω₁)*q 1) (-Ω₁*q 1) 0
    convert h using 1
    ring
  · have h := ((hs Ω₁).mul_const (q 0)).add ((hc Ω₁).mul_const (q 1))
    change HasDerivAt (fun t : ℝ=>Real.sin (t*Ω₁)*q 0+Real.cos (t*Ω₁)*q 1) (Ω₁*q 0+0*q 1) 0 at h
    change HasDerivAt (fun t : ℝ=>Real.sin (t*Ω₁)*q 0+Real.cos (t*Ω₁)*q 1) (Ω₁*q 0) 0
    rw [zero_mul,add_zero] at h
    exact h
  · have h := ((hc Ω₂).mul_const (q 2)).sub ((hs Ω₂).mul_const (q 3))
    change HasDerivAt (fun t : ℝ=>Real.cos (t*Ω₂)*q 2-Real.sin (t*Ω₂)*q 3) (0*q 2-Ω₂*q 3) 0 at h
    change HasDerivAt (fun t : ℝ=>Real.cos (t*Ω₂)*q 2-Real.sin (t*Ω₂)*q 3) (-Ω₂*q 3) 0
    convert h using 1
    ring
  · have h := ((hs Ω₂).mul_const (q 2)).add ((hc Ω₂).mul_const (q 3))
    change HasDerivAt (fun t : ℝ=>Real.sin (t*Ω₂)*q 2+Real.cos (t*Ω₂)*q 3) (Ω₂*q 2+0*q 3) 0 at h
    change HasDerivAt (fun t : ℝ=>Real.sin (t*Ω₂)*q 2+Real.cos (t*Ω₂)*q 3) (Ω₂*q 2) 0
    rw [zero_mul,add_zero] at h
    exact h

end UnadaptedReslicing
end TruthMines.Results.FiveDimDegenerateHawkingRigidity
