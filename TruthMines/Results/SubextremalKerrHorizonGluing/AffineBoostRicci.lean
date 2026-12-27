module

public import TruthMines.Results.SubextremalKerrHorizonGluing.AffineStationary

/-!
# Curvature weights of the smooth affine stationary metric

The reciprocal-coordinate boost preserves the polynomial jet even for
negative affine parameters. This allows the zero-parameter neck to be
treated as an ordinary interior point of the transport interval.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Matrix Finset
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing

open TruthMines.BlackHoleUniqueness

lemma affineStationary_metric_boost_nonzero {μ : ℝ} (hμ : μ≠0) (κ : ℝ) (J : DoubleNullJetData4)
    (W : Vec4→ℝ) (z : Vec4) :
    pullbackSym2_4 (normalGauge μ (fun V=>V/μ)) (jetDoubleNullMetric4 (affineStationary κ J W)) z=
      jetDoubleNullMetric4 (affineStationary κ J W) z := by
  let Φ := normalGauge μ (fun V=>V/μ)
  let K := affineStationary κ J W
  have hD : HasDerivAt (fun V:ℝ=>V/μ) (1/μ) (z 1) := by
    simpa using (hasDerivAt_id (z 1)).div_const μ
  have hΦ0 : Φ z 0=μ*z 0 := by simp [Φ,normalGauge]
  have hΦ1 : Φ z 1=z 1/μ := by simp [Φ,normalGauge]
  have hC : affineCut (projH4 (Φ z))=affineCut (projH4 z) := by
    ext i; fin_cases i <;> simp [affineCut,Φ,normalGauge]
  have hΩ : jetOmega4 K (Φ z)=jetOmega4 K z := by
    simp only [jetOmega4,K,affineStationary,hC,projH4_one]
    have he : Φ z 0*K.w1 (projH4 (Φ z)) + 1/2*(Φ z 0)^2*K.w2 (projH4 (Φ z))=
        z 0*K.w1 (projH4 z)+1/2*(z 0)^2*K.w2 (projH4 z) := by
      simp only [K,affineStationary,hC,projH4_one,hΦ0,hΦ1]
      field_simp [hμ] <;> ring
    simp only [K,affineStationary,hC,projH4_one] at he
    rw [he]
  have h22 : jetGamma22 K (Φ z)=jetGamma22 K z := by
    simp only [K,jetGamma22,affineStationary,hC,projH4_one,hΦ0,hΦ1,mul_zero,add_zero]; field_simp [hμ] <;> ring
  have h23 : jetGamma23 K (Φ z)=jetGamma23 K z := by
    simp only [K,jetGamma23,affineStationary,hC,projH4_one,hΦ0,hΦ1,mul_zero,add_zero]; field_simp [hμ] <;> ring
  have h33 : jetGamma33 K (Φ z)=jetGamma33 K z := by
    simp only [K,jetGamma33,affineStationary,hC,projH4_one,hΦ0,hΦ1,mul_zero,add_zero]; field_simp [hμ] <;> ring
  have hb2 : jetBeta2 K (Φ z)=μ*jetBeta2 K z := by
    by_cases hk : κ=0
    · simp [K,jetBeta2,affineStationary,hk]
    · simp only [K,jetBeta2,affineStationary,hC,projH4_one,hΦ0,hΦ1,mul_zero,add_zero]
      field_simp [hμ,hk] <;> ring
  have hb3 : jetBeta3 K (Φ z)=μ*jetBeta3 K z := by
    by_cases hk : κ=0
    · simp [K,jetBeta3,affineStationary,hk]
    · simp only [K,jetBeta3,affineStationary,hC,projH4_one,hΦ0,hΦ1,mul_zero,add_zero]
      field_simp [hμ,hk] <;> ring
  change pullbackSym2_4 Φ (jetDoubleNullMetric4 K) z=jetDoubleNullMetric4 K z
  rw [pullbackSym2_4,show jacobianMat4 Φ z=Matrix.diagonal ![μ,1/μ,1,1] from
    (jacobian_normalGauge hD.differentiableAt).trans (by rw [hD.deriv])]
  rw [Matrix.diagonal_transpose]
  ext i j
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
  fin_cases i <;> fin_cases j <;>
    simp [jetDoubleNullMetric4,doubleNullMetric4,hΩ,h22,h23,h33,hb2,hb3] <;>
    field_simp [hμ] <;> ring

lemma normalGauge_linear_smooth (μ : ℝ) :
    ContDiff ℝ smoothOrder (normalGauge μ (fun V=>V/μ)) := by
  have h : normalGauge μ (fun V=>V/μ)=(fun z=>(μ*z 0)•basisVec4 0+
    (z 1/μ)•basisVec4 1+z 2•basisVec4 2+z 3•basisVec4 3) := by
    funext z; ext i; fin_cases i <;> simp [normalGauge,basisVec4_apply]
  rw [h]
  exact (((((contDiff_const.mul (coordCLM4 0).contDiff).smul contDiff_const).add
    (((coordCLM4 1).contDiff.div_const μ).smul contDiff_const)).add
    ((coordCLM4 2).contDiff.smul contDiff_const)).add
    ((coordCLM4 3).contDiff.smul contDiff_const))

theorem affineStationary_curvature_weights {κ lo hi : ℝ} {J : DoubleNullJetData4} {W : Vec4→ℝ}
    (hcd : JetDataContDiffOn4 3 lo hi (affineStationary κ J W))
    (hΩ : ∀ w∈cylH4 lo hi,0<(affineStationary κ J W).Ω₀ w)
    (hL : ∀ w∈cylH4 lo hi,0<(affineStationary κ J W).g22 w)
    (hdet : ∀ w∈cylH4 lo hi,0<(affineStationary κ J W).g22 w*(affineStationary κ J W).g33 w-
      ((affineStationary κ J W).g23 w)^2)
    (h1 : (1:ℝ)∈Ioo lo hi) {z : Vec4} (hz : z∈cylH4 lo hi) (hz0 : z 0=0) (hV : z 1≠0)
    (i j : Fin 4) :
    let g := jetDoubleNullMetric4 (affineStationary κ J W)
    let d : Fin 4→ℝ := ![z 1,1/(z 1),1,1]
    ricci4 g z i j=d i*d j*ricci4 g (affineCut z) i j ∧
      pderiv4 0 (fun w=>ricci4 g w i j) z=
        z 1*d i*d j*pderiv4 0 (fun w=>ricci4 g w i j) (affineCut z) := by
  let K := affineStationary κ J W
  let g := jetDoubleNullMetric4 K
  let μ := z 1
  let Φ := normalGauge μ (fun V=>V/μ)
  let V := jetDoubleNullDomain4 lo hi K
  let U := V∩Φ⁻¹' V
  let d : Fin 4→ℝ := ![μ,1/μ,1,1]
  have hΦ : ContDiff ℝ smoothOrder Φ := normalGauge_linear_smooth μ
  have ho : IsOpen V := isOpen_jetDoubleNullDomain4 hcd
  have hU : IsOpen U := ho.inter (ho.preimage hΦ.continuous)
  have hJ : ∀ w∈U,(jacobianMat4 Φ w).det=μ*(1/μ) := by
    intro w hw
    have h : HasDerivAt (fun V:ℝ=>V/μ) (1/μ) (w 1) := by simpa using (hasDerivAt_id (w 1)).div_const μ
    rw [det_normalGauge h.differentiableAt,h.deriv]
  have hD : ∀ w∈U,jacobianMat4 Φ w=Matrix.diagonal d := by
    intro w hw
    have h : HasDerivAt (fun V:ℝ=>V/μ) (1/μ) (w 1) := by simpa using (hasDerivAt_id (w 1)).div_const μ
    rw [jacobian_normalGauge h.differentiableAt,h.deriv]
  have hΦz : Φ z=affineCut z := by
    ext i; fin_cases i <;> simp [Φ,normalGauge,affineCut,μ,hz0,hV]
  have hzV : z∈V := mem_jetDoubleNullDomain4_of_zero hz hz0 (hL z hz) (hdet z hz)
  have hcut : affineCut z∈cylH4 lo hi := ⟨by simpa [affineCut] using h1,by simpa [affineCut] using hz.2⟩
  have hcutV : affineCut z∈V := mem_jetDoubleNullDomain4_of_zero hcut (by simp [affineCut])
    (hL _ hcut) (hdet _ hcut)
  have hzU : z∈U := ⟨hzV,by simpa [hΦz] using hcutV⟩
  have hg (a b : Fin 4) : ContDiffOn ℝ 3 (fun w=>g w a b) V :=
    (contDiffOn_jetDoubleNullMetric4 hcd a b).mono fun _ hw=>hw.1
  have hh (a b : Fin 4) : ContDiffOn ℝ 3 (fun w=>g w a b) U := (hg a b).mono inter_subset_left
  have hP : EqOn g (pullbackSym2_4 Φ g) U :=
    fun w _=>(affineStationary_metric_boost_nonzero hV κ J W w).symm
  have hG (w : Vec4) (hw : w∈V) : IsUnit (g w).det :=
    isUnit_iff_ne_zero.mpr (det_jetDoubleNullMetric4_ne_zero hΩ hw)
  have hsym (w : Vec4) (_ : w∈V) : (g w).IsSymm := isSymm_doubleNullMetric4 _ _ _ _ _ _ _
  have hmap : MapsTo Φ U V := fun _ hw=>hw.2
  have hdetJ (w : Vec4) (hw : w∈U) : IsUnit (jacobianMat4 Φ w).det := by
    rw [hJ w hw,mul_div_cancel₀ _ hV]
    exact isUnit_one
  have hΦcd : ContDiffOn ℝ 3 Φ U := (hΦ.of_le (by simp [smoothOrder])).contDiffOn
  have hR := ricci_diagonal_pullback hU ho hmap hΦcd (fun a b=>(hg a b).of_le (by norm_num))
    hsym hG hP (fun _=>d) hD hdetJ hzU i j
  have hdR := normal_ricci_diagonal_pullback hU ho hmap hΦcd hg hh hsym hG
    (fun w hw=>hG w hw.1) hP (fun _=>d) μ hD hdetJ hzU
    (normalGauge_line μ (fun V=>V/μ) z) (fun _=>rfl) i j
  rw [hΦz] at hR hdR
  exact ⟨hR,hdR⟩

end TruthMines.SubextremalKerrHorizonGluing
