/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicLogCarlemanLocal
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicLogCarlemanWave

/-!
# Smooth periodic extension of the actual log-cylinder coefficients

The coefficients are pasted only outside the support neighborhood.
The normalized full principal is recovered as the true radial
outer product plus the true tangential principal. This permits
the physical wave, including its actual density correction, to be
evaluated on the same global compact-test space.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter Finset Matrix
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

namespace NormalChart4
variable {S:HorizonShell4} (c:NormalChart4 S)

def chartLogSpatialDomain (Γ:E4→ℝ) (U:Set E) (R:ℝ):Set E4 :=
  {y|embed4 0 y∈c.chartLogDomain Γ U R}

lemma chartLogDomain_eq_proj4 {Γ:E4→ℝ} {U:Set E} {R:ℝ}
    (htrans:∀ s:ℝ,∀ x:E,x∈U↔HorizonShell4.vTranslationFlow s x∈U) :
    c.chartLogDomain Γ U R=proj4 ⁻¹' c.chartLogSpatialDomain Γ U R := by
  ext z
  have h0:embed4 0 (proj4 z)=z+(-z 0) • e 0:=by
    funext i
    refine Fin.cases ?_ (fun a=>?_) i
    · simp [e,embed4]
    · change z a.succ=z a.succ+(-z 0)*e 0 a.succ
      simp [e]
  have he:z=embed4 0 (proj4 z)+(z 0) • e 0:=by rw [h0,add_assoc,←add_smul,neg_add_cancel,zero_smul,add_zero]
  change z∈c.chartLogDomain Γ U R↔embed4 0 (proj4 z)∈c.chartLogDomain Γ U R
  constructor
  · intro hz
    rw [h0]
    exact c.chartLogDomain_time_shift htrans hz _
  · intro hz
    rw [he]
    exact c.chartLogDomain_time_shift htrans hz _

lemma chartLogPrincipal_periodic {Ω δ:ℝ} {g:MetricField} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0)
    {U:Set E} {R:ℝ} (hR:0<R) (hU:IsOpen U) (hsub:radialCylinder U R⊆c.spacetimeDomain)
    (htrans:∀ s:ℝ,∀ x:E,x∈U↔HorizonShell4.vTranslationFlow s x∈U)
    {sgn:ℝ} (hs:sgn=1∨sgn= -1) {z:E} (hz:z∈c.chartLogDomain Γ U R) :
    c.chartLogPrincipal g Γ sgn (z+HorizonShell4.period Ω • e 0)=c.chartLogPrincipal g Γ sgn z := by
  unfold chartLogPrincipal
  rw [c.chartLogMetric_periodic hg hΩ hR hU hsub htrans hs hz]

lemma chartLogDensityRatio_local_smooth {Ω δ:ℝ} {g:MetricField} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ)
    {U:Set E} {R:ℝ} (hR:0<R) (hU:IsOpen U) (hsub:radialCylinder U R⊆c.spacetimeDomain)
    (htrans:∀ s:ℝ,∀ x:E,x∈U↔HorizonShell4.vTranslationFlow s x∈U)
    (hp:∀ z∈radialCylinder U R,0<(c.chartScaledBlock g Γ z)⁻¹ 1 1)
    {sgn:ℝ} (hs:sgn=1∨sgn= -1) :
    ContDiffOn ℝ ∞ (c.chartLogDensityRatio g Γ sgn) (c.chartLogDomain Γ U R) := by
  have hG:=c.chartLogMetric_smooth hg hR hU hsub htrans hs
  have hd(y:E)(hy:y∈c.chartLogDomain Γ U R):(c.chartLogMetric g Γ sgn y).det≠0 :=
    (c.chartLogMetric_det_neg hg hR hsub htrans hs hy).ne
  have hr(y:E)(hy:y∈c.chartLogDomain Γ U R):0<(c.chartLogMetric g Γ sgn y)⁻¹ 1 1 :=
    c.chartLogMetric_radialInverse_pos hg hR hsub htrans hp hs hy
  have hμ:ContDiffOn ℝ ∞ (c.chartSectionDensity g) (c.chartLogDomain Γ U R) :=
    (c.chartSectionDensity_smooth hg.toGaussianNullVacuumData4).mono
      (fun _ hy=>c.chartLogDomain_horizonDomain hR hsub hy)
  have hμp(y:E)(hy:y∈c.chartLogDomain Γ U R):0<c.chartSectionDensity g y :=
    c.chartSectionDensity_pos hg.toGaussianNullVacuumData4 (c.chartLogDomain_horizonDomain hR hsub hy)
  unfold chartLogDensityRatio
  apply ContDiffOn.log
  · exact ((coordinateDensity_smooth hG hd).mul (TruthMines.Core.Geometry.Lorentzian.Coordinate.smooth_inv hG hd 1 1)).div hμ
      (fun y hy=>(hμp y hy).ne')
  · intro y hy
    exact div_ne_zero (mul_ne_zero (Real.sqrt_pos.mpr (abs_pos.mpr (hd y hy))).ne' (hr y hy).ne') (hμp y hy).ne'

/-- All six genuine local wave coefficient fields have global
smooth periodic representatives on a neighborhood of an arbitrary
compact spatial support. No claim is made about the artificial
coefficients outside that neighborhood. -/
theorem exists_chartLogWaveCoefficients {Ω δ:ℝ} {g:MetricField} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0)
    {U:Set E} {R:ℝ} (hR:0<R) (hU:IsOpen U) (hsub:radialCylinder U R⊆c.spacetimeDomain)
    (htrans:∀ s:ℝ,∀ x:E,x∈U↔HorizonShell4.vTranslationFlow s x∈U)
    (hp:∀ z∈radialCylinder U R,0<(c.chartScaledBlock g Γ z)⁻¹ 1 1)
    {sgn:ℝ} (hs:sgn=1∨sgn= -1) {K:Set E4} (hK:IsCompact K)
    (hKW:K⊆c.chartLogSpatialDomain Γ U R) :
    let P:=HorizonShell4.period Ω
    ∃ (V:Set E4) (μ':E→ℝ) (X' T':E→E) (J' Q':MetricField) (L':E→ℝ),
      IsOpen V ∧ K⊆V ∧ V⊆c.chartLogSpatialDomain Γ U R ∧
      CylCoeff P μ' ∧ (∀ z,0<μ' z) ∧ (∀ v:ℝ,∀ y:E4,μ' (embed4 v y)=μ' (embed4 0 y)) ∧
      (∀ i,CylCoeff P (fun z=>X' z i)) ∧ (∀ z,X' z 1=1) ∧
      (∀ i,CylCoeff P (fun z=>T' z i)) ∧
      (∀ i j,CylCoeff P (fun z=>J' z i j)) ∧ (∀ z,(J' z).IsSymm) ∧
      (∀ z i,J' z i 1=0) ∧ (∀ i j,CylCoeff P (fun z=>Q' z i j)) ∧ CylCoeff P L' ∧
      EqOn μ' (c.chartSectionDensity g) (proj4 ⁻¹' V) ∧
      EqOn X' (cylRadialColumn (c.chartLogPrincipal g Γ sgn)) (proj4 ⁻¹' V) ∧
      EqOn T' (c.chartLeadingDrift k) (proj4 ⁻¹' V) ∧
      EqOn J' (cylTangentialPrincipal (c.chartLogPrincipal g Γ sgn)) (proj4 ⁻¹' V) ∧
      EqOn Q' (c.chartLeadingAngularPrincipal g Γ) (proj4 ⁻¹' V) ∧
      EqOn L' (c.chartLogDensityRatio g Γ sgn) (proj4 ⁻¹' V) := by
  intro P
  let W:=c.chartLogSpatialDomain Γ U R
  let μ:=c.chartSectionDensity g
  let X:=cylRadialColumn (c.chartLogPrincipal g Γ sgn)
  let J:=cylTangentialPrincipal (c.chartLogPrincipal g Γ sgn)
  let T:=c.chartLeadingDrift k
  let Q:=c.chartLeadingAngularPrincipal g Γ
  let L:=c.chartLogDensityRatio g Γ sgn
  have hD:=c.chartLogDomain_eq_proj4 (Γ:=Γ) (R:=R) htrans
  have hWo:IsOpen W := (c.chartLogDomain_open hg.smooth_Γ hR hU hsub).preimage
    (contDiff_embed4.continuous.comp (continuous_const.prodMk continuous_id))
  have hd(y:E)(hy:proj4 y∈W):y∈c.chartLogDomain Γ U R:=by rwa [hD]
  have hdom(y:E)(hy:proj4 y∈W):y∈c.chartHorizonDomain:=c.chartLogDomain_horizonDomain hR hsub (hd y hy)
  have hshift(v s:ℝ)(y:E4):embed4 (v+s) y=embed4 v y+s • e 0:=by
    funext a
    refine Fin.cases ?_ (fun b=>?_) a
    · simp [e,embed4]
    · change y b=y b+s*e 0 b.succ
      simp [e]
  have hembed(v:ℝ)(y:E4)(hy:y∈W):embed4 v y∈c.chartLogDomain Γ U R :=
    hd _ (by simpa only [proj4_embed4] using hy)
  have hμs:ContDiffOn ℝ ∞ μ (proj4 ⁻¹' W):=
    (c.chartSectionDensity_smooth hg.toGaussianNullVacuumData4).mono (fun y hy=>hdom y hy)
  have hμstat(v:ℝ)(y:E4)(hy:y∈W):μ (embed4 v y)=μ (embed4 0 y):=by
    rw [show embed4 v y=embed4 0 y+v • e 0 by simpa using hshift 0 v y]
    exact c.chartSectionDensity_shift hg.toGaussianNullVacuumData4 hΩ (c.chartLogDomain_horizonDomain hR hsub (hembed 0 y hy)) v 0 (Or.inl rfl)
  have hμp(y:E)(hy:proj4 y∈W):0<μ y:=c.chartSectionDensity_pos hg.toGaussianNullVacuumData4 (hdom y hy)
  have hXs(i:I):ContDiffOn ℝ ∞ (fun z=>X z i) (proj4 ⁻¹' W):=by
    rw [←hD];exact c.chartLogPrincipal_smooth hg hR hU hsub htrans hp hs i 1
  have hJs(i j:I):ContDiffOn ℝ ∞ (fun z=>J z i j) (proj4 ⁻¹' W):=by
    change ContDiffOn ℝ ∞ (fun z=>c.chartLogPrincipal g Γ sgn z i j-X z i*X z j) _
    exact ((c.chartLogPrincipal_smooth hg hR hU hsub htrans hp hs i j).mono (fun y hy=>hd y hy)).sub ((hXs i).mul (hXs j))
  have hT(i:I):ContDiffOn ℝ ∞ (fun z=>T z i) (proj4 ⁻¹' W):=
    (c.chartLeadingDrift_smooth (contDiffOn_pi.mpr hg.smooth_k) i).mono (fun y hy=>hdom y hy)
  have hQ(i j:I):ContDiffOn ℝ ∞ (fun z=>Q z i j) (proj4 ⁻¹' W):=
    (c.chartLeadingAngularPrincipal_smooth hg i j).mono (fun y hy=>hdom y hy)
  have hper(v:ℝ)(y:E4)(hy:y∈W):c.chartLogPrincipal g Γ sgn (embed4 (v+P) y)=c.chartLogPrincipal g Γ sgn (embed4 v y):=by
    rw [hshift]
    exact c.chartLogPrincipal_periodic hg hΩ hR hU hsub htrans hs (hembed v y hy)
  have hXper(i:I)(v:ℝ)(y:E4)(hy:y∈W):X (embed4 (v+P) y) i=X (embed4 v y) i :=
    congrArg (fun M:Matrix I I ℝ=>M i 1) (hper v y hy)
  have hJper(i j:I)(v:ℝ)(y:E4)(hy:y∈W):J (embed4 (v+P) y) i j=J (embed4 v y) i j := by
    change c.chartLogPrincipal g Γ sgn (embed4 (v+P) y) i j-X (embed4 (v+P) y) i*X (embed4 (v+P) y) j=_
    rw [hper v y hy,hXper i v y hy,hXper j v y hy]
    rfl
  have hTper(i:I)(v:ℝ)(y:E4)(hy:y∈W):T (embed4 (v+P) y) i=T (embed4 v y) i:=by
    rw [hshift];exact congrFun (c.chartLeadingDrift_shift k P (embed4 v y) 0 (Or.inl rfl)) i
  have hQper(i j:I)(v:ℝ)(y:E4)(hy:y∈W):Q (embed4 (v+P) y) i j=Q (embed4 v y) i j:=by
    rw [hshift];exact congrArg (fun M:Matrix I I ℝ=>M i j)
      (c.chartLeadingAngularPrincipal_shift hg hΩ (c.chartLogDomain_horizonDomain hR hsub (hembed v y hy)) P 0 (Or.inl rfl))
  have hx(z:E)(hz:proj4 z∈W):X z 1=1:=c.chartLogPrincipal_radial_one hg hR hsub htrans hs (hd z hz)
    (hp _ (c.chartAffineFromLog_maps hg hR hsub htrans hs (hd z hz)))
  have hsym(z:E)(hz:proj4 z∈W):(c.chartLogPrincipal g Γ sgn z).IsSymm :=
    c.chartLogPrincipal_symm hg hR hU hsub htrans hs (hd z hz)
  obtain ⟨V,μ',X',T',J',Q',hV,hKV,hVW,hμ',hpos,hstat,hX',hx',hT',hJ',hJs',hj',hQ',hμeq,hXeq,hTeq,hJeq,hQeq⟩:=
    exists_cylLocalWaveCoefficients hWo hK hKW hμs hμstat hμp hXs hXper hx hT hTper hJs hJper
      (fun z hz=>cylTangentialPrincipal_symm (hsym z hz))
      (fun z hz i=>(cylTangentialPrincipal_radial_zero (hsym z hz) (hx z hz) i).1) hQ hQper
  obtain ⟨V',χ,hVo,hKV',hχ,hχV,hrange,h1⟩:=exists_cyl_spatial_cutoff hV hK hKV
  have hV'V:V'⊆V:=by
    intro y hy
    exact hχV (subset_closure (show y∈Function.support χ from by change χ y≠0;rw [h1 y hy];norm_num))
  have hL:ContDiffOn ℝ ∞ L (proj4 ⁻¹' V):=
    (c.chartLogDensityRatio_local_smooth hg hR hU hsub htrans hp hs).mono (fun y hy=>hd y (hVW hy))
  have hLper(v:ℝ)(y:E4)(hy:y∈V):L (embed4 (v+P) y)=L (embed4 v y):=by
    have hmet:c.chartLogMetric g Γ sgn (embed4 (v+P) y)=c.chartLogMetric g Γ sgn (embed4 v y):=by
      rw [hshift];exact c.chartLogMetric_periodic hg hΩ hR hU hsub htrans hs (hembed v y (hVW hy))
    unfold L chartLogDensityRatio cylMetricDensity
    have hμeq':c.chartSectionDensity g (embed4 (v+P) y)=c.chartSectionDensity g (embed4 v y):=
      (hμstat (v+P) y (hVW hy)).trans (hμstat v y (hVW hy)).symm
    rw [hmet,hμeq']
  let L':E→ℝ:=cylCoefficientPaste χ L 0
  refine ⟨V',μ',X',T',J',Q',L',hVo,hKV',hV'V.trans hVW,hμ',hpos,hstat,hX',hx',hT',hJ',hJs',hj',hQ',
    cylCoefficientPaste_coeff hV hχ hχV hL hLper 0,?_,?_,?_,?_,?_,?_⟩
  · exact hμeq.mono (fun _ hz=>hV'V hz)
  · exact hXeq.mono (fun _ hz=>hV'V hz)
  · exact hTeq.mono (fun _ hz=>hV'V hz)
  · exact hJeq.mono (fun _ hz=>hV'V hz)
  · exact hQeq.mono (fun _ hz=>hV'V hz)
  · intro z hz
    simp [L',cylCoefficientPaste,h1 _ hz,L]

end NormalChart4
end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
