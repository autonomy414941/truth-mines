/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskWeakMollification
public import TruthMines.Results.KerrDeSitterUniqueness.NativeMicroscopicQPeriodizationGeometry

/-! # True cylinder-window bounds and compact-kernel regularization

From the actual a.e. angular period and the true area-integral bound
on each unit window, cover a small disk centered in the principal
period by six translated unit windows. This gives uniform boundedness
of each smoothed field without a pointwise hypothesis on the original.
-/
@[expose] public noncomputable section
set_option autoImplicit false
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff ENNReal NNReal
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
namespace TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

def CylinderWindowBound (v:Plane→ℝ)(P M:ℝ):Prop :=
  ∀ s:ℝ,IntegrableOn (fun p:ℝ×ℝ=>v (microscopicEuclidean p)) (Icc s (s+1) ×ˢ Icc 0 P) ∧
    (∫ p in Icc s (s+1) ×ˢ Icc 0 P,|v (microscopicEuclidean p)|)≤M

def cylinderWindow (s a b:ℝ):Set Plane :=
  {z|z 0∈Icc s (s+1) ∧ z 1∈Icc a b}

theorem cylinderWindow_compact (s a b:ℝ):IsCompact (cylinderWindow s a b):=by
  have h:(cylinderWindow s a b)=microscopicEuclidean '' (Icc s (s+1) ×ˢ Icc a b):=by
    ext z
    constructor
    · intro hz
      refine ⟨euclideanPlane z,?_,microscopicEuclidean_leftInv z⟩
      exact hz
    · rintro ⟨p,hp,rfl⟩
      exact hp
  rw [h]
  exact (isCompact_Icc.prod isCompact_Icc).image microscopicEuclidean_smooth.continuous

private theorem window_abs_integral {v:Plane→ℝ}{P M:ℝ}(hw:CylinderWindowBound v P M)(s:ℝ):
    (∫ z in cylinderWindow s 0 P,|v z|)≤M:=by
  rw [microscopicEuclidean_integral]
  exact (hw s).2

private theorem cylinderWindow_shift_pos (s P:ℝ):
    (fun z:Plane=>z+P • stdBasis 1)⁻¹' cylinderWindow s P (2*P)=cylinderWindow s 0 P:=by
  ext z
  change ((z+P • stdBasis 1):Plane) 0∈Icc s (s+1) ∧
    ((z+P • stdBasis 1):Plane) 1∈Icc P (2*P) ↔ z 0∈Icc s (s+1) ∧ z 1∈Icc 0 P
  have h₀:((z+P • stdBasis 1):Plane) 0=z 0:=by simp [stdBasis]
  have h₁:((z+P • stdBasis 1):Plane) 1=z 1+P:=by simp [stdBasis]
  rw [h₀,h₁]
  constructor <;> rintro ⟨hx,hy⟩ <;> exact ⟨hx,⟨by linarith [hy.1],by linarith [hy.2]⟩⟩

private theorem cylinderWindow_shift_neg (s P:ℝ):
    (fun z:Plane=>z+P • stdBasis 1)⁻¹' cylinderWindow s 0 P=cylinderWindow s (-P) 0:=by
  ext z
  change ((z+P • stdBasis 1):Plane) 0∈Icc s (s+1) ∧
    ((z+P • stdBasis 1):Plane) 1∈Icc 0 P ↔ z 0∈Icc s (s+1) ∧ z 1∈Icc (-P) 0
  have h₀:((z+P • stdBasis 1):Plane) 0=z 0:=by simp [stdBasis]
  have h₁:((z+P • stdBasis 1):Plane) 1=z 1+P:=by simp [stdBasis]
  rw [h₀,h₁]
  constructor <;> rintro ⟨hx,hy⟩ <;> exact ⟨hx,⟨by linarith [hy.1],by linarith [hy.2]⟩⟩

private theorem window_shifted_abs_integral {v:Plane→ℝ}{P M:ℝ}
    (hw:CylinderWindowBound v P M)
    (hper:∀ᵐ z ∂volume,v (z+P • stdBasis 1)=v z)(s:ℝ):
    (∫ z in cylinderWindow s (-P) 0,|v z|)≤M ∧
      (∫ z in cylinderWindow s P (2*P),|v z|)≤M:=by
  let p:Plane:=P • stdBasis 1
  have hp:∀ᵐ z ∂volume,|v (z+p)|=|v z|:=hper.mono fun _ h=>congrArg abs h
  have hpos: (∫ z in cylinderWindow s 0 P,|v (z+p)|)=
    ∫ z in cylinderWindow s P (2*P),|v z|:=by
    have h:=(measurePreserving_add_right (volume:Measure Plane) p).setIntegral_preimage_emb
      (Homeomorph.addRight p).measurableEmbedding (fun z=>|v z|) (cylinderWindow s P (2*P))
    rw [show (fun z=>z+p)⁻¹' cylinderWindow s P (2*P)=cylinderWindow s 0 P from cylinderWindow_shift_pos s P] at h
    exact h
  have hneg: (∫ z in cylinderWindow s (-P) 0,|v (z+p)|)=
    ∫ z in cylinderWindow s 0 P,|v z|:=by
    have h:=(measurePreserving_add_right (volume:Measure Plane) p).setIntegral_preimage_emb
      (Homeomorph.addRight p).measurableEmbedding (fun z=>|v z|) (cylinderWindow s 0 P)
    rw [show (fun z=>z+p)⁻¹' cylinderWindow s 0 P=cylinderWindow s (-P) 0 from cylinderWindow_shift_neg s P] at h
    exact h
  rw [integral_congr_ae (hp.filter_mono ae_restrict_le)] at hpos hneg
  exact ⟨hneg.trans_le (window_abs_integral hw s),hpos.symm.trans_le (window_abs_integral hw s)⟩

private theorem window_lintegral_bound {v:Plane→ℝ}(hv:LocallyIntegrable v volume)
    (s a b M:ℝ)(h:(∫ z in cylinderWindow s a b,|v z|)≤M):
    (∫⁻ z in cylinderWindow s a b,ENNReal.ofReal |v z|)≤ENNReal.ofReal M:=by
  have hi:IntegrableOn (fun z=>|v z|) (cylinderWindow s a b):=
    (hv.integrableOn_isCompact (cylinderWindow_compact s a b)).abs
  rw [←ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun _=>abs_nonneg _)]
  exact ENNReal.ofReal_le_ofReal h

/-- The true local ball mass is bounded by the six unit windows
for any center in the principal angular interval. -/
theorem cylinder_ball_abs_bound {v:Plane→ℝ}(hv:LocallyIntegrable v volume)
    {P M R:ℝ}(_hP:0<P)(_hR:0<R)(hR₁:R≤1)(hRP:R≤P)
    (hw:CylinderWindowBound v P M)
    (hper:∀ᵐ z ∂volume,v (z+P • stdBasis 1)=v z)
    (z:Plane)(hz:z 1∈Icc 0 P):
    (∫ y in ball z R,|v y|)≤6*M:=by
  let t:=z 0
  let A (s:ℝ):Set Plane:=cylinderWindow s (-P) 0 ∪ cylinderWindow s 0 P ∪ cylinderWindow s P (2*P)
  let g:Plane→ℝ≥0∞:=fun z=>ENNReal.ofReal |v z|
  have hM:0≤M:=(integral_nonneg fun _=>abs_nonneg _).trans (window_abs_integral hw t)
  have hA (s:ℝ): (∫⁻ y in A s,g y)≤3*ENNReal.ofReal M:=by
    obtain ⟨hm,hp⟩:=window_shifted_abs_integral hw hper s
    have h₁:=window_lintegral_bound hv s (-P) 0 M hm
    have h₂:=window_lintegral_bound hv s 0 P M (window_abs_integral hw s)
    have h₃:=window_lintegral_bound hv s P (2*P) M hp
    calc
      _≤(∫⁻ y in cylinderWindow s (-P) 0 ∪ cylinderWindow s 0 P,g y)+
          (∫⁻ y in cylinderWindow s P (2*P),g y):=lintegral_union_le g _ _
      _≤((∫⁻ y in cylinderWindow s (-P) 0,g y)+(∫⁻ y in cylinderWindow s 0 P,g y))+
          (∫⁻ y in cylinderWindow s P (2*P),g y):=add_le_add (lintegral_union_le g _ _) le_rfl
      _≤_:=by
        have H:=add_le_add (add_le_add h₁ h₂) h₃
        simpa [g,show (3:ℝ≥0∞)=1+1+1 by norm_num,add_mul] using H
  have hsub:ball z R⊆A (t-1)∪A t:=by
    intro y hy
    have hd:‖y-z‖<R:=by simpa [mem_ball,dist_eq_norm] using hy
    have hx:=abs_lt.mp ((microscopic_coordinate_abs_le (y-z) 0).trans_lt hd)
    have hy':=abs_lt.mp ((microscopic_coordinate_abs_le (y-z) 1).trans_lt hd)
    change -R<y 0-t ∧ y 0-t<R at hx
    change -R<y 1-z 1 ∧ y 1-z 1<R at hy'
    have ht₁:y 0∈Icc (t-1) (t+1):=⟨by linarith [hx.1],by linarith [hx.2]⟩
    have hy₂:y 1∈Icc (-P) (2*P):=⟨by linarith [hy'.1,hz.1],by linarith [hy'.2,hz.2]⟩
    have hcover (s:ℝ)(hs:y 0∈Icc s (s+1)):y∈A s:=by
      by_cases h₀:y 1≤0
      · exact Or.inl (Or.inl ⟨hs,hy₂.1,h₀⟩)
      · by_cases h₁:y 1≤P
        · exact Or.inl (Or.inr ⟨hs,(le_of_not_ge h₀),h₁⟩)
        · exact Or.inr ⟨hs,le_of_not_ge h₁,hy₂.2⟩
    by_cases hx₀:y 0≤t
    · exact Or.inl (hcover (t-1) ⟨ht₁.1,by linarith⟩)
    · exact Or.inr (hcover t ⟨le_of_not_ge hx₀,ht₁.2⟩)
  have hlin : (∫⁻ y in ball z R,g y)≤ENNReal.ofReal (6*M):=by
    calc
      _≤∫⁻ y in A (t-1)∪A t,g y:=lintegral_mono_set hsub
      _≤(∫⁻ y in A (t-1),g y)+(∫⁻ y in A t,g y):=lintegral_union_le g _ _
      _≤3*ENNReal.ofReal M+3*ENNReal.ofReal M:=add_le_add (hA _) (hA _)
      _=6*ENNReal.ofReal M:=by ring
      _=ENNReal.ofReal (6*M):=by rw [ENNReal.ofReal_mul (by norm_num)]; norm_num
  have hi:IntegrableOn (fun y=>|v y|) (ball z R):=
    ((hv.integrableOn_isCompact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall).abs
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity : 0≤6*M)).1
  rwa [ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun _=>abs_nonneg _)]

/-- A compact actual normalized bump convolution is bounded at
principal-period centers by the true ball mass. -/
theorem cylinderMollifier_principal_bound {v:Plane→ℝ}(hv:LocallyIntegrable v volume)
    {P M:ℝ}(hP:0<P)(hw:CylinderWindowBound v P M)
    (hper:∀ᵐ z ∂volume,v (z+P • stdBasis 1)=v z)(n:ℕ):
    ∃ B≥0,∀ z:Plane,z 1∈Icc 0 P→|diskConvolution v ((cylinderMollifier P hP n).normed volume) z|≤B:=by
  let b:=cylinderMollifier P hP n
  let g:=b.normed (volume:Measure Plane)
  have hc:HasCompactSupport g:=b.hasCompactSupport_normed (μ:=volume)
  have hgS:ContDiff ℝ ∞ g:=b.contDiff_normed
  have hg:Continuous g:=hgS.continuous
  obtain ⟨C,hC⟩:=hc.exists_bound_of_continuous hg
  have hC0:0≤C:=(norm_nonneg (g 0)).trans (hC 0)
  have hM:0≤M:=(integral_nonneg fun _=>abs_nonneg _).trans (window_abs_integral hw 0)
  refine ⟨C*(6*M),by positivity,?_⟩
  intro z hz
  have hR:=cylinderMollifier_radius_pos_le P hP n
  have hi:=diskConvolution_integrable_locallyIntegrable hv hg hc z
  have he:diskConvolution v g z=∫ y in ball z b.rOut,v y • g (z-y):=by
    unfold diskConvolution
    rw [←integral_indicator measurableSet_ball]
    apply integral_congr_ae
    filter_upwards with y
    by_cases hy:y∈ball z b.rOut
    · simp [indicator,hy]
    · have hzero:g (z-y)=0:=by
        by_contra h
        have ha:Function.support g=ball 0 b.rOut:=b.support_normed_eq (μ:=volume)
        have hb: z-y∈ball (0:Plane) b.rOut:=by
          rw [←ha]
          exact h
        exact hy (by simpa [mem_ball,dist_eq_norm,norm_sub_rev] using hb)
      simp [indicator,hy,hzero]
  change |diskConvolution v g z|≤_
  rw [he]
  calc
    _≤∫ y in ball z b.rOut,‖v y • g (z-y)‖:=by
      simpa [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (μ:=volume.restrict (ball z b.rOut)) (fun y=>v y • g (z-y))
    _≤C*∫ y in ball z b.rOut,|v y|:=by
      rw [←integral_const_mul]
      apply setIntegral_mono_on hi.norm.integrableOn
        (((hv.integrableOn_isCompact (isCompact_closedBall z b.rOut)).mono_set ball_subset_closedBall).abs.const_mul C)
        measurableSet_ball
      intro y _
      rw [norm_smul,Real.norm_eq_abs,mul_comm C]
      exact mul_le_mul_of_nonneg_left (hC _) (abs_nonneg _)
    _≤_:=mul_le_mul_of_nonneg_left (cylinder_ball_abs_bound hv hP hR.1 hR.2.1 hR.2.2 hw hper z hz) hC0

/-- Exact pointwise periodicity of the smoothed function reduces
all centers to the principal period. -/
theorem cylinderMollifier_global_bound {v:Plane→ℝ}(hv:LocallyIntegrable v volume)
    {P M:ℝ}(hP:0<P)(hw:CylinderWindowBound v P M)
    (hper:∀ᵐ z ∂volume,v (z+P • stdBasis 1)=v z)(n:ℕ):
    ∃ B≥0,∀ z:Plane,|diskConvolution v ((cylinderMollifier P hP n).normed volume) z|≤B:=by
  let w:=diskConvolution v ((cylinderMollifier P hP n).normed volume)
  obtain ⟨B,hB,hmain⟩:=cylinderMollifier_principal_bound hv hP hw hper n
  refine ⟨B,hB,?_⟩
  intro z
  have hp:Function.Periodic (fun y:ℝ=>w (microscopicEuclidean (z 0,y))) P:=by
    intro y
    change w (microscopicEuclidean (z 0,y+P))=w (microscopicEuclidean (z 0,y))
    rw [show microscopicEuclidean (z 0,y+P)=microscopicEuclidean (z 0,y)+P • stdBasis 1 by
      ext i
      fin_cases i <;> simp [microscopicEuclidean,stdBasis]]
    exact diskConvolution_periodic_of_ae _ hper _
  let k:=⌊z 1/P⌋
  let y:=z 1-(k:ℝ)*P
  have hk₁:(k:ℝ)≤z 1/P:=Int.floor_le _
  have hk₂:z 1/P<(k:ℝ)+1:=Int.lt_floor_add_one _
  have hy: y∈Icc 0 P:=by
    have h₁: (k:ℝ)*P≤z 1:=(le_div_iff₀ hP).1 hk₁
    have h₂:z 1<((k:ℝ)+1)*P:=(div_lt_iff₀ hP).1 hk₂
    dsimp [y]
    exact ⟨by linarith,by linarith⟩
  have hred:w (microscopicEuclidean (z 0,y))=w z:=by
    have h:=hp.sub_zsmul_eq (x:=z 1) k
    have he:microscopicEuclidean (z 0,z 1)=z:=microscopicEuclidean_leftInv z
    simpa [y,zsmul_eq_mul,he] using h
  change |w z|≤B
  rw [←hred]
  exact hmain _ hy

end TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
end
