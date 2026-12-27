/- SPDX-License-Identifier: MIT -/
module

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
    (contDiffOn_intervalIntegral_finiteDim ((S.isOpen_shell.prod isOpen_univ).prod isOpen_univ)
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

lemma ambientFirstPrimitive_drift_belt {S : CompactT2HorizonShell3} {g : Sym2Field5}
    {Ω₁ Ω₂ : ℝ} (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂)
    {x : Vec3} (hx : x∈beltDomain3) :
    fderiv ℝ (ambientFirstPrimitive S g) (S.chart (x 0) (x 1) (x 2))
        (stationaryTorusGen4 Ω₁ Ω₂ (S.chart (x 0) (x 1) (x 2)))=
      ambientAlpha S g (S.chart (x 0) (x 1) (x 2)) := by
  let F := ambientFirstPrimitive S g
  let f := firstBeltPrimitive S g
  let q := S.chart (x 0) (x 1) (x 2)
  let w := angularVector Ω₁ Ω₂
  have hy : x 0∈Ioo (-1:ℝ) 1 := hx
  have hq : q∈S.U_shell := (S.chart_mem_section _ ⟨hy.1.le,hy.2.le⟩ _ _).1
  have hA : HasDerivAt (fun t : ℝ => F (rotT2_4 (t*Ω₁) (t*Ω₂) q))
      (fderiv ℝ F q (stationaryTorusGen4 Ω₁ Ω₂ q)) 0 := by
    have hγ := hasDerivAt_rotT2_4_at_zero Ω₁ Ω₂ q
    have hd := ((ambientFirstPrimitive_smooth D.vacuum).contDiffAt (S.isOpen_shell.mem_nhds hq)).differentiableAt (by simp)
    have hd' : DifferentiableAt ℝ F (rotT2_4 ((0:ℝ)*Ω₁) ((0:ℝ)*Ω₂) q) := by simpa [rotT2_4_zero] using hd
    simpa [Function.comp_def,rotT2_4_zero] using hd'.hasFDerivAt.comp_hasDerivAt (0:ℝ) hγ
  have hB : HasDerivAt (fun t : ℝ => f (x+t • w)) (beltAlpha S g x) 0 := by
    have hγ : HasDerivAt (fun t : ℝ => x+t • w) w 0 := by
      have h := (hasDerivAt_id (0:ℝ)).smul_const w
      rw [one_smul] at h
      exact h.const_add x
    have hd : DifferentiableAt ℝ f (x+(0:ℝ) • w) := by
      rw [zero_smul,add_zero]
      unfold f firstBeltPrimitive
      exact ((firstPrimitiveBelt_smooth (beltBeta_smooth D 1) (beltBeta_smooth D 2)).contDiffAt
        (isOpen_beltDomain3.mem_nhds hx)).differentiableAt (by simp)
    have hh := hd.hasFDerivAt.comp_hasDerivAt (0:ℝ) hγ
    change HasDerivAt (fun t : ℝ => f (x+t • w)) _ 0 at hh
    simpa [f,w,firstBeltPrimitive_drift D hx,vacuum_alpha_torus_average_zero D x hx] using hh
  have heq : (fun t : ℝ => F (rotT2_4 (t*Ω₁) (t*Ω₂) q))=fun t : ℝ => f (x+t • w) := by
    funext t
    have hshift : x+t • w=shiftBelt x (t*Ω₁) (t*Ω₂) := by simp [w,shiftBelt,angularVector_smul]
    rw [hshift]
    unfold F q f
    rw [←ambientFirstPrimitive_eq_belt D (shiftBelt_mem hx _ _)]
    rw [S.chart_equivariant,shiftBelt_eq]
    simp [mkVec3]
  rw [heq] at hA
  exact (hA.unique hB).trans (beltAlpha_eq_ambient D hx)

/-- The first cohomological equation on the entire compact horizon,
including the axes, with no arithmetic assumption on the angular speeds. -/
theorem ambientFirstPrimitive_drift {S : CompactT2HorizonShell3} {g : Sym2Field5}
    {Ω₁ Ω₂ : ℝ} (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂)
    {q : Vec4} (hq : q∈S.crossSectionSet3) :
    fderiv ℝ (ambientFirstPrimitive S g) q (stationaryTorusGen4 Ω₁ Ω₂ q)=ambientAlpha S g q := by
  let H : Vec4→ℝ := fun q => fderiv ℝ (ambientFirstPrimitive S g) q (stationaryTorusGen4 Ω₁ Ω₂ q)-
    ambientAlpha S g q
  have hS : Continuous (stationaryTorusGen4 Ω₁ Ω₂) := by
    let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)
    have hh : Continuous (fun q : Vec4 => fun i : Fin 4 => stationaryTorusGen4 Ω₁ Ω₂ q i) := by
      apply continuous_pi
      intro i
      have hc (j : Fin 4) : Continuous (fun q : Vec4 => q j) := (EuclideanSpace.proj (𝕜:=ℝ) j).continuous
      fin_cases i
      · change Continuous (fun q : Vec4 => -Ω₁*q 1)
        exact continuous_const.mul (hc 1)
      · change Continuous (fun q : Vec4 => Ω₁*q 0)
        exact continuous_const.mul (hc 0)
      · change Continuous (fun q : Vec4 => -Ω₂*q 3)
        exact continuous_const.mul (hc 3)
      · change Continuous (fun q : Vec4 => Ω₂*q 2)
        exact continuous_const.mul (hc 2)
    exact e.symm.continuous.comp hh
  have hH : ContinuousOn H S.U_shell :=
    (((ambientFirstPrimitive_smooth D.vacuum).continuousOn_fderiv_of_isOpen S.isOpen_shell (by simp)).clm_apply
      hS.continuousOn).sub (ambientAlpha_smooth D.vacuum).continuousOn
  obtain ⟨y,hy,a,_,b,_,heq⟩ := S.chart_surj_section q hq.1 hq.2
  let γ : ℝ→Vec4 := fun t => S.chart ((1-t)*y) a b
  have hγ0 : γ 0=q := by simp [γ,heq]
  have hγ_cont : Continuous γ :=
    S.cont_chart.comp (((continuous_const.sub continuous_id).mul continuous_const).prodMk
      (continuous_const.prodMk continuous_const))
  have hlim : Tendsto (H ∘ γ) (𝓝[>] (0:ℝ)) (𝓝 (H q)) := by
    have hcAt : ContinuousAt H (γ 0) := by rw [hγ0]; exact hH.continuousAt (S.isOpen_shell.mem_nhds hq.1)
    simpa [hγ0] using (hcAt.comp hγ_cont.continuousAt).tendsto.mono_left nhdsWithin_le_nhds
  have hev : (H ∘ γ)=ᶠ[𝓝[>] (0:ℝ)] fun _ => 0 := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1)] with t ht
    have hyt : (1-t)*y∈Ioo (-1:ℝ) 1 := by
      have habs : |y|≤1 := abs_le.mpr hy
      refine abs_lt.mp ?_
      rw [abs_mul,abs_of_pos (by linarith [ht.2] : 0<1-t)]
      calc
        (1-t)*|y|≤(1-t)*1 := mul_le_mul_of_nonneg_left habs (by linarith [ht.2])
        _<1 := by linarith [ht.1]
    have h := ambientFirstPrimitive_drift_belt D (x := mkVec3 ((1-t)*y) a b) (show mkVec3 ((1-t)*y) a b∈beltDomain3 from hyt)
    simpa [H,γ,mkVec3] using sub_eq_zero.mpr h
  have hzero := tendsto_nhds_unique hlim (tendsto_const_nhds.congr' hev.symm)
  exact sub_eq_zero.mp hzero

end UnadaptedReslicing
end TruthMines.Results.FiveDimDegenerateHawkingRigidity
