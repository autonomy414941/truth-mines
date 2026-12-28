module

public import TruthMines.Results.SubextremalKerrHorizonGluing.AffineBoostRicci
public import TruthMines.Results.SubextremalKerrHorizonGluing.GeneratorCurvatureCompare
public import TruthMines.Results.SubextremalKerrHorizonGluing.KerrReferenceFlow

/-!
# The affine Kerr reference and its vacuum constraints
-/

@[expose] public section
noncomputable section

open Filter Set Topology Matrix
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing

/-!
## Identification of the polynomial stationary jet with actual Kerr

The existing cylindrical computation gives all fifteen relevant
Killing weights. Continuity extends the computation to the poles;
the affine coefficient powers thus come from the actual Kerr collar,
not from an assumed stationary proxy.
-/

section AffineKerrReference

open TruthMines.BlackHoleUniqueness Pulse Correction Superposition
variable (b : ℝ) (hb : |b|<1) (c : Bool)

theorem unitKerr_shift_cut {p : Pt2} (hp : normSq2 p<4) {t : ℝ} (ht : t∈spanT) :
    Shifted (unitKerrKappa b) t (slicePt4 p) (unitKerrVacJet b hb c) := by
  let J := unitKerrVacJet b hb c
  let κ := unitKerrKappa b
  have hAway (q : Pt2) (hq : 0<normSq2 q) (hq' : normSq2 q<4) :
      Shifted κ t (slicePt4 q) J := by
    have ho : Center (slicePt4 q) :=
      ⟨by simp,by norm_num,by simpa [normSq2] using hq',by simpa [normSq2] using hq⟩
    exact ((ho.kerr b hb c).self_of_nhds) t ht
  have hcut : slicePt4 p∈cylH4 0 2 := (slicePt4_mem_cylH4_of_disk4 hp).1
  have hboost : boost κ t (slicePt4 p)∈cylH4 0 2 := by
    have ho : slicePt4 p∈cylH4 (3/4) (5/4) :=
      ⟨by norm_num,by simpa [normSq2] using hp⟩
    exact strip_subset (orbit_mem κ ho ht)
  have hExt (F : Vec4→ℝ) (d : ℝ) (hF : ContDiffOn ℝ 1 F (cylH4 0 2))
      (hQ : ∀ q,0<normSq2 q→normSq2 q<4→F (boost κ t (slicePt4 q))=Real.exp (d*t)*F (slicePt4 q)) :
      F (boost κ t (slicePt4 p))=Real.exp (d*t)*F (slicePt4 p) := by
    apply off_axis hQ hp
    · have hc : ContinuousAt (fun q:Pt2=>boost κ t (slicePt4 q)) p :=
        ((boost_deriv κ t (slicePt4 p)).continuousAt.comp
          contDiff_slicePt4.continuous.continuousAt)
      exact ContinuousAt.comp' (f:=fun q:Pt2=>boost κ t (slicePt4 q))
        (hF.contDiffAt ((isOpen_cylH4 _ _).mem_nhds hboost)).continuousAt hc
    · exact continuousAt_const.mul ((hF.contDiffAt ((isOpen_cylH4 _ _).mem_nhds hcut)).continuousAt.comp
        contDiff_slicePt4.continuous.continuousAt)
  have hcd : JetDataContDiffOn4 1 0 2 J := (unitKerrVacJet_forall_nat_cd b hb c 1).of_le (by omega)
  exact ⟨hExt _ _ hcd.hΩ₀ (fun q hq hq'=>(hAway q hq hq').lapse),
    hExt _ _ hcd.hg22 (fun q hq hq'=>(hAway q hq hq').g22),
    hExt _ _ hcd.hg23 (fun q hq hq'=>(hAway q hq hq').g23),
    hExt _ _ hcd.hg33 (fun q hq hq'=>(hAway q hq hq').g33),
    hExt _ _ hcd.hb12 (fun q hq hq'=>(hAway q hq hq').b12),
    hExt _ _ hcd.hb13 (fun q hq hq'=>(hAway q hq hq').b13),
    hExt _ _ hcd.hk22 (fun q hq hq'=>(hAway q hq hq').k22),
    hExt _ _ hcd.hk23 (fun q hq hq'=>(hAway q hq hq').k23),
    hExt _ _ hcd.hk33 (fun q hq hq'=>(hAway q hq hq').k33),
    hExt _ _ hcd.hw1 (fun q hq hq'=>(hAway q hq hq').w1),
    hExt _ _ hcd.hb22 (fun q hq hq'=>(hAway q hq hq').b22),
    hExt _ _ hcd.hb23 (fun q hq hq'=>(hAway q hq hq').b23),
    hExt _ _ hcd.hh22 (fun q hq hq'=>(hAway q hq hq').h22),
    hExt _ _ hcd.hh23 (fun q hq hq'=>(hAway q hq hq').h23),
    hExt _ _ hcd.hh33 (fun q hq hq'=>(hAway q hq hq').h33)⟩

def affineReferenceRegion (κ : ℝ) : Set Vec4 :=
  {z | 0<z 1 ∧ affineTime κ (z 1)∈Ioo (3/4:ℝ) (5/4) ∧
    z 2^2+z 3^2<4}

lemma affineRegion_proj {κ : ℝ} {z : Vec4} (hz : z∈affineReferenceRegion κ) :
    projH4 z∈affineReferenceRegion κ := by simpa [affineReferenceRegion] using hz

theorem affineKerr_stage5 (W : Vec4→ℝ) :
    JetDataEqOnStage5_4 (affineReferenceRegion (unitKerrKappa b))
      (affineStationary (unitKerrKappa b) (unitKerrVacJet b hb c) W)
      (generatorJet (affineTime (unitKerrKappa b)) (referenceFlow b hb c)) := by
  intro z hz
  let κ := unitKerrKappa b
  let V:=z 1
  let t:=affineTime κ V-1
  let p:Pt2:=(z 2,z 3)
  let J:=unitKerrVacJet b hb c
  let B:=referenceFlow b hb c
  let w:=generatorChange (affineTime κ) z
  have hκ : 0<κ := unitKerrKappa_pos hb
  have hV : 0<V := hz.1
  have ht : t∈spanT := by
    have h := hz.2.1
    simp only [spanT,uIcc_of_le (by norm_num : -(1/4:ℝ)≤1/4),mem_Icc]
    dsimp [t,V]
    exact ⟨by linarith [h.1],by linarith [h.2]⟩
  have hp : normSq2 p<4 := hz.2.2
  have hcut : affineCut z=slicePt4 p := rfl
  have hw : w∈strip := ⟨⟨lt_trans (by norm_num) hz.2.1.1,lt_trans hz.2.1.2 (by norm_num)⟩,hz.2.2⟩
  have hw' : projH4 w∈strip := projH4_mem_cylH4.mpr hw
  have hwp : boost κ t (slicePt4 p)=projH4 w := by
    ext i; fin_cases i <;> simp [boost_apply,w,t,p,V]
  have hS := unitKerr_shift_cut b hb c hp ht
  obtain ⟨s0,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13,s14⟩ := hS
  rw [hwp,← hcut] at s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14
  obtain ⟨e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,_⟩ := referenceFlow_stage6 b hb c _ hw'
  obtain ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,_⟩ := (referenceFlow_realizes b hb c).proj w hw
  have hE : Real.exp (κ*t)=V := killing_affine hκ.ne' hV
  have hE2 : Real.exp ((2*κ)*t)=V^2 := by
    rw [show (2*κ)*t=κ*t+κ*t by ring,Real.exp_add,hE,pow_two]
  have hEs : (Real.exp ((κ/2)*t))^2=V := by
    rw [pow_two,← Real.exp_add,show κ/2*t+κ/2*t=κ*t by ring,hE]
  have hsq : Real.sqrt (1/(κ*V))*Real.exp ((κ/2)*t)=1/Real.sqrt κ := by
    rw [← Real.sqrt_sq (Real.exp_pos ((κ/2)*t)).le,hEs,← Real.sqrt_mul (by positivity)]
    rw [show 1/(κ*V)*V=1/κ by field_simp,Real.sqrt_div (by norm_num : (0:ℝ)≤1),Real.sqrt_one]
  have hD : deriv (affineTime κ) (z 1)=1/(κ*V) := (hasDerivAt_affineTime hV).deriv
  dsimp only [affineStationary,generatorJet]
  change J.Ω₀ (affineCut z)/Real.sqrt κ=Real.sqrt (deriv (affineTime κ) (z 1))*B.Ω₀ w ∧ _
  rw [hD,← a0,e0,s0,← mul_assoc,hsq]
  constructor
  · ring
  · have h1 : B.g22 w=J.g22 (affineCut z) := by rw [← a1,e1,s1,zero_mul,Real.exp_zero,one_mul]
    have h2 : B.g23 w=J.g23 (affineCut z) := by rw [← a2,e2,s2,zero_mul,Real.exp_zero,one_mul]
    have h3 : B.g33 w=J.g33 (affineCut z) := by rw [← a3,e3,s3,zero_mul,Real.exp_zero,one_mul]
    have h4 : B.b12 w=V*J.b12 (affineCut z) := by rw [← a4,e4,s4,hE]
    have h5 : B.b13 w=V*J.b13 (affineCut z) := by rw [← a5,e5,s5,hE]
    have h6 : B.k22 w=V*J.k22 (affineCut z) := by rw [← a6,e6,s6,hE]
    have h7 : B.k23 w=V*J.k23 (affineCut z) := by rw [← a7,e7,s7,hE]
    have h8 : B.k33 w=V*J.k33 (affineCut z) := by rw [← a8,e8,s8,hE]
    have h9 : B.w1 w=V*J.w1 (affineCut z) := by rw [← a9,e9,s9,hE]
    have h10 : B.b22 w=V^2*J.b22 (affineCut z) := by rw [← a10,e10,s10,hE2]
    have h11 : B.b23 w=V^2*J.b23 (affineCut z) := by rw [← a11,e11,s11,hE2]
    have h12 : B.h22 w=V^2*J.h22 (affineCut z) := by rw [← a12,e12,s12,hE2]
    have h13 : B.h23 w=V^2*J.h23 (affineCut z) := by rw [← a13,e13,s13,hE2]
    have h14 : B.h33 w=V^2*J.h33 (affineCut z) := by rw [← a14,e14,s14,hE2]
    change J.g22 (affineCut z)=B.g22 w ∧ J.g23 (affineCut z)=B.g23 w ∧
      J.g33 (affineCut z)=B.g33 w ∧ _
    refine ⟨h1.symm,h2.symm,h3.symm,?_,?_,h6.symm,h7.symm,h8.symm,h9.symm,?_,?_,h12.symm,h13.symm,h14.symm⟩
    · change J.b12 (affineCut z)/κ=1/(κ*V)*B.b12 w
      rw [h4]; field_simp [hκ.ne',hV.ne']
    · change J.b13 (affineCut z)/κ=1/(κ*V)*B.b13 w
      rw [h5]; field_simp [hκ.ne',hV.ne']
    · change V*J.b22 (affineCut z)/κ=1/(κ*V)*B.b22 w
      rw [h10]; field_simp [hκ.ne',hV.ne']
    · change V*J.b23 (affineCut z)/κ=1/(κ*V)*B.b23 w
      rw [h11]; field_simp [hκ.ne',hV.ne']

end AffineKerrReference

/-!
## Actual vacuum constraints of the regular affine Kerr reference

All zero-order Ricci components and the tangential first normal
components come from the native Kerr vacuum. They hold across the
zero of the affine parameter. The remaining first normal lapse
constraint is solved by its independent scalar transport.
-/

section AffineKerrVacuum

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

end AffineKerrVacuum

/-!
## Completing the affine Kerr vacuum transport at V = 0

The polynomial stage-five reference satisfies its vacuum constraints on
the entire affine interval, including its zero. The last lapse
coefficient is integrated exactly with zero initial value there.
-/

open TruthMines.BlackHoleUniqueness Pulse Correction Collar Superposition
variable (b : ℝ) (hb : |b|<1) (c : Bool)

private lemma affineKerr5_cont {lo hi : ℝ} (i j : Fin 4) :
    let J := affineKerr5 b hb c
    ContinuousOn (fun z=>ricci4 (jetDoubleNullMetric4 J) (projH4 z) i j) (cylH4 lo hi) ∧
    ContinuousOn (fun z=>pderiv4 0 (fun w=>ricci4 (jetDoubleNullMetric4 J) w i j) (projH4 z)) (cylH4 lo hi) := by
  let J := affineKerr5 b hb c
  have hΩ (w : Vec4) (_ : w∈cylH4 lo hi) : 0<J.Ω₀ w :=
    (affineKerr_positive b hb c (fun _=>0) w).1
  have hL (w : Vec4) (_ : w∈cylH4 lo hi) : 0<J.g22 w :=
    (affineKerr_positive b hb c (fun _=>0) w).2.1
  have hd (w : Vec4) (_ : w∈cylH4 lo hi) : 0<J.g22 w*J.g33 w-(J.g23 w)^2 :=
    (affineKerr_positive b hb c (fun _=>0) w).2.2
  exact ⟨(contDiffOn_ricci4_jet_projH4 0 (affineKerr5_cd b hb c 2 lo hi) hΩ hL hd i j).continuousOn,
    (contDiffOn_pderiv4_zero_ricci4_jet_projH4 0 (affineKerr5_cd b hb c 3 lo hi) hΩ hL hd i j).continuousOn⟩

lemma affineKerr5_curvature_nonzero {lo hi : ℝ} (h1 : (1:ℝ)∈Ioo lo hi)
    {z : Vec4} (hz : z∈cylH4 lo hi) (hz0 : z 0=0) (hz1 : z 1≠0) :
    let J := affineKerr5 b hb c
    let g := jetDoubleNullMetric4 J
    (∀ i j,ricci4 g z i j=0) ∧
    (∀ i j,i≠0→j≠0→pderiv4 0 (fun w=>ricci4 g w i j) z=0) ∧
    pderiv4 0 (fun w=>ricci4 g w 0 1) z=
      z 1*pderiv4 0 (fun w=>ricci4 g w 0 1) (affineCut z) := by
  let κ := unitKerrKappa b
  let J := affineKerr5 b hb c
  let g := jetDoubleNullMetric4 J
  have hcut : affineCut z∈affineReferenceRegion κ :=
    ⟨by norm_num [affineCut],by norm_num [affineCut,affineTime],by simpa [affineCut] using hz.2⟩
  have hΩ (w : Vec4) (_ : w∈cylH4 lo hi) : 0<J.Ω₀ w :=
    (affineKerr_positive b hb c (fun _=>0) w).1
  have hL (w : Vec4) (_ : w∈cylH4 lo hi) : 0<J.g22 w :=
    (affineKerr_positive b hb c (fun _=>0) w).2.1
  have hd (w : Vec4) (_ : w∈cylH4 lo hi) : 0<J.g22 w*J.g33 w-(J.g23 w)^2 :=
    (affineKerr_positive b hb c (fun _=>0) w).2.2
  have hweight (i j : Fin 4) :
      let d : Fin 4→ℝ := ![z 1,1/(z 1),1,1]
      ricci4 g z i j=d i*d j*ricci4 g (affineCut z) i j ∧
      pderiv4 0 (fun w=>ricci4 g w i j) z=
        z 1*d i*d j*pderiv4 0 (fun w=>ricci4 g w i j) (affineCut z) :=
    affineStationary_curvature_weights
    (affineKerr5_cd b hb c 3 lo hi) hΩ hL hd h1 hz hz0 hz1 i j
  have hR (i j : Fin 4) := affineKerr5_curvature_near_one b hb c hcut (by simp [affineCut]) i j
  refine ⟨fun i j=>?_,fun i j hi hj=>?_,?_⟩
  · rw [(hweight i j).1,(hR i j).1,mul_zero]
  · rw [(hweight i j).2,(hR i j).2 hi hj,mul_zero]
  · rw [(hweight 0 1).2]
    simp only [Matrix.cons_val_zero,Matrix.cons_val_one]
    field_simp [hz1]; rfl

private lemma faceZero_extend {lo hi : ℝ} {F G : Vec4→ℝ}
    (hF : ContinuousOn F (cylH4 lo hi)) (hG : ContinuousOn G (cylH4 lo hi))
    (he : ∀ w∈cylH4 lo hi,w 0=0→w 1≠0→F w=G w)
    {z : Vec4} (hz : z∈cylH4 lo hi) (hz0 : z 0=0) : F z=G z := by
  by_cases h1 : z 1=0
  · let γ (t : ℝ) := mkVec4 0 t (z 2) (z 3)
    have hγ0 : γ 0=z := by ext i; fin_cases i <;> simp [γ,hz0,h1]
    have hγ : Continuous γ := by
      have h : γ=(fun t=>mkVec4 0 0 (z 2) (z 3)+t•basisVec4 1) := by
        funext t; ext i; fin_cases i <;> simp [γ,basisVec4_apply]
      rw [h]; exact continuous_const.add (continuous_id.smul continuous_const)
    have hF' : ContinuousAt (fun t=>F (γ t)) 0 :=
      (hF.continuousAt ((isOpen_cylH4 _ _).mem_nhds (hγ0.symm ▸ hz))).comp hγ.continuousAt
    have hG' : ContinuousAt (fun t=>G (γ t)) 0 :=
      (hG.continuousAt ((isOpen_cylH4 _ _).mem_nhds (hγ0.symm ▸ hz))).comp hγ.continuousAt
    have hm : ∀ᶠ t in 𝓝 (0:ℝ),γ t∈cylH4 lo hi :=
      hγ.continuousAt.eventually ((isOpen_cylH4 _ _).mem_nhds (hγ0.symm ▸ hz))
    rw [← hγ0]
    apply tendsto_nhds_unique_of_eventuallyEq (hF'.continuousWithinAt (s:={0}ᶜ))
      (hG'.continuousWithinAt (s:={0}ᶜ))
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds hm] with t ht ht'
    exact he _ ht' (by simp [γ]) (by simpa [γ] using ht)
  · exact he _ hz hz0 h1

theorem affineKerr5_curvature {lo hi : ℝ} (h1 : (1:ℝ)∈Ioo lo hi)
    {z : Vec4} (hz : z∈cylH4 lo hi) (hz0 : z 0=0) :
    let J := affineKerr5 b hb c
    let g := jetDoubleNullMetric4 J
    (∀ i j,ricci4 g z i j=0) ∧
    (∀ i j,i≠0→j≠0→pderiv4 0 (fun w=>ricci4 g w i j) z=0) ∧
    pderiv4 0 (fun w=>ricci4 g w 0 1) z=
      z 1*pderiv4 0 (fun w=>ricci4 g w 0 1) (affineCut z) := by
  let J := affineKerr5 b hb c
  let g := jetDoubleNullMetric4 J
  have hR (i j : Fin 4) := (affineKerr5_cont b hb c (lo:=lo) (hi:=hi) i j).1
  have hN (i j : Fin 4) := (affineKerr5_cont b hb c (lo:=lo) (hi:=hi) i j).2
  refine ⟨fun i j=>?_,fun i j hi hj=>?_,?_⟩
  · have he := faceZero_extend (hR i j) (continuousOn_const (c:=(0:ℝ)))
      (fun w hw hw0 hw1=>by
        rw [projH4_eq_self hw0]
        exact (affineKerr5_curvature_nonzero b hb c h1 hw hw0 hw1).1 i j) hz hz0
    simpa [projH4_eq_self hz0] using he
  · have he := faceZero_extend (hN i j) (continuousOn_const (c:=(0:ℝ)))
      (fun w hw hw0 hw1=>by
        rw [projH4_eq_self hw0]
        exact (affineKerr5_curvature_nonzero b hb c h1 hw hw0 hw1).2.1 i j hi hj) hz hz0
    simpa [projH4_eq_self hz0] using he
  · have hc : MapsTo affineCut (cylH4 lo hi) (cylH4 lo hi) := fun w hw=>
      ⟨by simpa [affineCut] using h1,by simpa [affineCut] using hw.2⟩
    have hh := (hN 0 1).comp (affineCut_smooth (n:=1)).continuous.continuousOn hc
    have hG : ContinuousOn (fun w=>w 1*pderiv4 0 (fun v=>ricci4 g v 0 1) (affineCut w))
        (cylH4 lo hi) := by
      have he (w : Vec4) : projH4 (affineCut w)=affineCut w := projH4_eq_self (by simp [affineCut])
      have hh' : ContinuousOn (fun w=>pderiv4 0 (fun v=>ricci4 g v 0 1) (affineCut w)) (cylH4 lo hi) := by
        simpa [Function.comp_def,he] using hh
      exact ((show Continuous (fun w:Vec4=>w 1) from (coordCLM4 1).continuous).continuousOn.mul hh')
    have he := faceZero_extend (hN 0 1) hG (fun w hw hw0 hw1=>by
      rw [projH4_eq_self hw0]
      exact (affineKerr5_curvature_nonzero b hb c h1 hw hw0 hw1).2.2) hz hz0
    simpa [projH4_eq_self hz0] using he

def affineKerrW2 : Vec4→ℝ :=
  fun z=>1/4*pderiv4 0 (fun w=>ricci4 (jetDoubleNullMetric4 (affineKerr5 b hb c)) w 0 1) (projH4 z)

def affineKerr6 : DoubleNullJetData4 :=
  affineStationary (unitKerrKappa b) (unitKerrVacJet b hb c) (affineKerrW2 b hb c)

lemma affineKerr6_cd (r : ℕ) (lo hi : ℝ) :
    JetDataContDiffOn4 r lo hi (affineKerr6 b hb c) := by
  apply affineStationary_cd ((unitKerrVacJet_forall_nat_cd b hb c r).of_le (by omega))
  exact contDiffOn_const.mul (contDiffOn_pderiv4_zero_ricci4_jet_projH4 r
    (affineKerr5_cd b hb c (r+3) 0 2)
    (fun w _=>(affineKerr_positive b hb c (fun _=>0) w).1)
    (fun w _=>(affineKerr_positive b hb c (fun _=>0) w).2.1)
    (fun w _=>(affineKerr_positive b hb c (fun _=>0) w).2.2) 0 1)

theorem affineKerr6_vacuum {lo hi : ℝ} (h1 : (1:ℝ)∈Ioo lo hi)
    {z : Vec4} (hz : z∈cylH4 lo hi) (hz0 : z 0=0) :
    let J := affineKerr6 b hb c
    let g := jetDoubleNullMetric4 J
    (∀ i j,ricci4 g z i j=0) ∧
    (∀ i j,i≠0→j≠0→pderiv4 0 (fun w=>ricci4 g w i j) z=0) ∧
    pderiv4 0 (fun w=>ricci4 g w 0 1) z=0 := by
  let J := affineKerr6 b hb c
  let g := jetDoubleNullMetric4 J
  have hcd := affineKerr6_cd b hb c 3 lo hi
  have hΩ (w : Vec4) (_ : w∈cylH4 lo hi) : 0<J.Ω₀ w :=
    (affineKerr_positive b hb c (affineKerrW2 b hb c) w).1
  have hL (w : Vec4) (_ : w∈cylH4 lo hi) : 0<J.g22 w :=
    (affineKerr_positive b hb c (affineKerrW2 b hb c) w).2.1
  have hd (w : Vec4) (_ : w∈cylH4 lo hi) : 0<J.g22 w*J.g33 w-(J.g23 w)^2 :=
    (affineKerr_positive b hb c (affineKerrW2 b hb c) w).2.2
  have h5 : J.toStage5=affineKerr5 b hb c := by
    apply doubleNullJetData4_ext_fields <;> funext w <;> simp [J,affineKerr6,affineKerr5,affineStationary,DoubleNullJetData4.toStage5]
  have h6 : J.toStage6=J := rfl
  have hcurv := affineKerr5_curvature b hb c h1 hz hz0
  have hder : pderiv4 1 J.w2 z=2*z 1*affineKerrW2 b hb c (affineCut z) := by
    have hDiff := (hcd.hw2.contDiffAt ((isOpen_cylH4 _ _).mem_nhds hz)).differentiableAt (by norm_num)
    apply pderiv4_eq_of_hasDerivAt hDiff
    have he : (fun t:ℝ=>J.w2 (z+t•basisVec4 1))=
        (fun t=>(z 1+t)^2*affineKerrW2 b hb c (affineCut z)) := by
      funext t
      have hcut : affineCut (z+t•basisVec4 1)=affineCut z := by
        ext i; fin_cases i <;> simp [affineCut,basisVec4_apply]
      simp [J,affineKerr6,affineStationary,hcut,basisVec4_apply]
    rw [he]
    simpa using (((hasDerivAt_id (0:ℝ)).const_add (z 1)).pow 2).mul_const
      (affineKerrW2 b hb c (affineCut z))
  obtain ⟨htan,h01⟩ := pderiv4_zero_ricci4_jet_toStage6_sub_toStage5 hcd hΩ hL hd hz hz0
  rw [h5,h6] at htan h01
  refine ⟨fun i j=>?_,fun i j hi hj=>?_,?_⟩
  · rw [← ricci_stage5_eq (hcd.of_le (by decide)) hΩ hL hd hz hz0,h5]
    exact hcurv.1 i j
  · have heq := htan hi hj
    rw [hcurv.2.1 i j hi hj,sub_zero] at heq
    exact heq
  · rw [hcurv.2.2,hder] at h01
    simp only [affineKerrW2,projH4_eq_self (show affineCut z 0=0 by simp [affineCut])] at h01
    linarith

end TruthMines.SubextremalKerrHorizonGluing
