module

public import TruthMines.Results.SubextremalKerrHorizonGluing.AffineKerrReference
public import TruthMines.Results.SubextremalKerrHorizonGluing.AffineBoostRicci
public import TruthMines.Results.SubextremalKerrHorizonGluing.GeneratorCurvatureCompare

/-!
# Actual vacuum constraints of the regular affine Kerr reference

All zero-order Ricci components and the tangential first normal
components come from the native Kerr vacuum. They hold across the
zero of the affine parameter. The remaining first normal lapse
constraint is solved by its independent scalar transport.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Matrix
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing

open TruthMines.BlackHoleUniqueness Pulse Correction Collar Superposition

variable (b : ℝ) (hb : |b|<1) (c : Bool)

def affineKerr5 : DoubleNullJetData4 :=
  affineStationary (unitKerrKappa b) (unitKerrVacJet b hb c) (fun _=>0)

lemma affineKerr5_cd (r : ℕ) (lo hi : ℝ) :
    JetDataContDiffOn4 r lo hi (affineKerr5 b hb c) :=
  affineStationary_cd ((unitKerrVacJet_forall_nat_cd b hb c r).of_le (by omega)) contDiffOn_const

lemma affineKerr_positive (W : Vec4→ℝ) (z : Vec4) :
    let K := affineStationary (unitKerrKappa b) (unitKerrVacJet b hb c) W
    0<K.Ω₀ z ∧ 0<K.g22 z ∧ 0<K.g22 z*K.g33 z-(K.g23 z)^2 := by
  let J := unitKerrVacJet b hb c
  obtain ⟨hl,hm,hn⟩ := unitKerrVacJet_g_eq b hb c (affineCut z)
  simp only [affineStationary,hl,hm,hn,unitKerrHor_det_eq,unitKerrVacJet_Ω₀_eq]
  exact ⟨div_pos (Real.exp_pos _) (Real.sqrt_pos.mpr (unitKerrKappa_pos hb)),
    unitKerrHorG22_pos b _,unitKerrHorDet_pos b _⟩

lemma affineTime_cd (κ : ℝ) {n : WithTop ℕ∞} :
    ContDiffOn ℝ n (affineTime κ) (Ioi 0) := by
  exact contDiffOn_const.add ((Real.contDiffOn_log.mono
    (fun v hv=>show v∈({0}ᶜ:Set ℝ) from hv.ne')).div_const κ)

lemma isOpen_affineReferenceRegion (κ : ℝ) : IsOpen (affineReferenceRegion κ) := by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  have h1 : ContinuousAt (fun w:Vec4=>w 1) z := (coordCLM4 1).continuous.continuousAt
  have hp : ∀ᶠ w in 𝓝 z,0<w 1 := h1.eventually (Ioi_mem_nhds hz.1)
  have h2 : ContinuousAt (fun w:Vec4=>affineTime κ (w 1)) z :=
    ContinuousAt.comp' (f:=fun w:Vec4=>w 1) ((affineTime_cd κ (n:=1)).contDiffAt (Ioi_mem_nhds hz.1)).continuousAt h1
  have ht := h2.eventually (isOpen_Ioo.mem_nhds hz.2.1)
  have h3 : Continuous (fun w:Vec4=>w 2^2+w 3^2) :=
    ((coordCLM4 2).continuous.pow 2).add ((coordCLM4 3).continuous.pow 2)
  have hq := h3.continuousAt.eventually (Iio_mem_nhds hz.2.2)
  filter_upwards [hp,ht,hq] with w hw₁ hw₂ hw₃
  exact ⟨hw₁,hw₂,hw₃⟩

lemma ricci_stage5_eq {lo hi : ℝ} {J : DoubleNullJetData4}
    (hcd : JetDataContDiffOn4 2 lo hi J)
    (hΩ : ∀ z∈cylH4 lo hi,0<J.Ω₀ z)
    (hL : ∀ z∈cylH4 lo hi,0<J.g22 z)
    (hd : ∀ z∈cylH4 lo hi,0<J.g22 z*J.g33 z-(J.g23 z)^2)
    {z : Vec4} (hz : z∈cylH4 lo hi) (hz0 : z 0=0) (i j : Fin 4) :
    ricci4 (jetDoubleNullMetric4 J.toStage5) z i j=ricci4 (jetDoubleNullMetric4 J) z i j := by
  have h₁ := ricci4_jet_sub_toStage3 hcd hΩ hL hd hz hz0 i j
  have h₂ := ricci4_jet_sub_toStage3 hcd.toStage5 hΩ hL hd hz hz0 i j
  change ricci4 (jetDoubleNullMetric4 J.toStage5) z i j-ricci4 (jetDoubleNullMetric4 J.toStage3) z i j=_ at h₂
  exact sub_left_inj.mp (h₂.trans h₁.symm)

lemma affineKerr5_pullback_eq :
    EqOn (jetDoubleNullMetric4 (affineKerr5 b hb c))
      (pullbackSym2_4 (generatorChange (affineTime (unitKerrKappa b)))
        (jetDoubleNullMetric4 (referenceFlow b hb c).toStage5))
      (affineReferenceRegion (unitKerrKappa b)) := by
  let κ := unitKerrKappa b
  let U := affineReferenceRegion κ
  have hκ := unitKerrKappa_pos hb
  let A := affineKerr5 b hb c
  let B := referenceFlow b hb c
  have he : JetDataEqOn4 U A (generatorJet (affineTime κ) B.toStage5) := by
    intro z hz
    obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14⟩ :=
      affineKerr_stage5 b hb c (fun _=>0) z hz
    exact ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,
      by simp [A,affineKerr5,affineStationary,generatorJet,DoubleNullJetData4.toStage5],
      by simp [A,affineKerr5,affineStationary,generatorJet,DoubleNullJetData4.toStage5],
      by simp [A,affineKerr5,affineStationary,generatorJet,DoubleNullJetData4.toStage5],
      by simp [A,affineKerr5,affineStationary,generatorJet,DoubleNullJetData4.toStage5]⟩
  intro z hz
  have h := hasDerivAt_affineTime (κ:=κ) hz.1
  have hp : 0≤deriv (affineTime κ) (z 1) := by rw [h.deriv]; exact (div_pos zero_lt_one (mul_pos hκ hz.1)).le
  rw [pullback_generatorJet _ _ h.differentiableAt hp]
  exact jetDoubleNullMetric4_eq_on_of_jetDataEqOn4 (fun w hw=>affineRegion_proj hw) he z hz

theorem affineKerr5_curvature_near_one {z : Vec4}
    (hz : z∈affineReferenceRegion (unitKerrKappa b)) (hz0 : z 0=0)
    (i j : Fin 4) :
    ricci4 (jetDoubleNullMetric4 (affineKerr5 b hb c)) z i j=0 ∧
      (i≠0→j≠0→pderiv4 0 (fun w=>ricci4 (jetDoubleNullMetric4 (affineKerr5 b hb c)) w i j) z=0) := by
  let κ := unitKerrKappa b
  let A := affineKerr5 b hb c
  let B := (referenceFlow b hb c).toStage5
  let Φ := generatorChange (affineTime κ)
  let U := affineReferenceRegion κ
  have hκ := unitKerrKappa_pos hb
  have hB := referenceFlow_realizes b hb c
  have hAcd := affineKerr5_cd b hb c 3 (-1) (z 1+1)
  have hΩ (w : Vec4) (_ : w∈cylH4 (-1) (z 1+1)) : 0<A.Ω₀ w :=
    (affineKerr_positive b hb c (fun _=>0) w).1
  have hφcd : ContDiffOn ℝ 3 Φ U := contDiffOn_generatorChange
    ((affineTime_cd κ).mono (by rintro _ ⟨w,hw,rfl⟩; exact hw.1))
  have hz₀ : z∈cylH4 (-1) (z 1+1) :=
    ⟨⟨by linarith [hz.1],by linarith⟩,hz.2.2⟩
  have hΦz : Φ z∈strip := ⟨⟨lt_trans (by norm_num) hz.2.1.1,
    lt_trans hz.2.1.2 (by norm_num)⟩,hz.2.2⟩
  have hzΦ0 : Φ z 0=0 := hz0
  obtain ⟨_,hL,hd⟩ := affineKerr_positive b hb c (fun _=>0) z
  have hzA : z∈jetDoubleNullDomain4 (-1) (z 1+1) A :=
    mem_jetDoubleNullDomain4_of_zero hz₀ hz0 hL hd
  have hzB : Φ z∈jetDoubleNullDomain4 (1/2) (3/2) B :=
    mem_jetDoubleNullDomain4_of_zero hΦz hzΦ0 (hB.xx _ hΦz) (hB.det _ hΦz)
  have he := generator_jet_curvature_compare (A:=A) (B:=B) (df:=fun v=>1/(κ*v))
    (isOpen_affineReferenceRegion κ) hφcd
    (fun w hw=>hasDerivAt_affineTime hw.1) (fun w hw=>div_pos zero_lt_one (mul_pos hκ hw.1))
    hAcd hB.cd.toStage5 hΩ hB.lapse (affineKerr5_pullback_eq b hb c) hz hzA hzB i j
  constructor
  · rw [he.1,ricci_stage5_eq (hB.cd.of_le (by decide)) hB.lapse hB.xx hB.det hΦz hzΦ0,
      hB.ricci _ hΦz hzΦ0,mul_zero]
  · intro hi hj
    have hv : Vacuum (referenceFlow b hb c) := ⟨hB.cd,hB.lapse,hB.xx,hB.det,hB.ricci,hB.normal⟩
    have hnorm : pderiv4 0 (fun w=>ricci4 (jetDoubleNullMetric4 B) w i j) (Φ z)=0 := hv.stage5 hΦz hzΦ0 hi hj
    rw [he.2]
    exact mul_eq_zero_of_right _ hnorm

end TruthMines.SubextremalKerrHorizonGluing
