module

public import TruthMines.Results.SubextremalKerrHorizonGluing.AffineStationary
public import TruthMines.Results.SubextremalKerrHorizonGluing.AxisEvaluation

/-!
# Identification of the polynomial stationary jet with actual Kerr

The existing cylindrical computation gives all fifteen relevant
Killing weights. Continuity extends the computation to the poles;
the affine coefficient powers thus come from the actual Kerr collar,
not from an assumed stationary proxy.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Matrix
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing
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
    all_goals change _=(1/(κ*V))*_
    · change J.b12 (affineCut z)/κ=1/(κ*V)*B.b12 w
      rw [h4]; field_simp [hκ.ne',hV.ne']
    · change J.b13 (affineCut z)/κ=1/(κ*V)*B.b13 w
      rw [h5]; field_simp [hκ.ne',hV.ne']
    · change V*J.b22 (affineCut z)/κ=1/(κ*V)*B.b22 w
      rw [h10]; field_simp [hκ.ne',hV.ne'] <;> ring
    · change V*J.b23 (affineCut z)/κ=1/(κ*V)*B.b23 w
      rw [h11]; field_simp [hκ.ne',hV.ne'] <;> ring

end TruthMines.SubextremalKerrHorizonGluing
