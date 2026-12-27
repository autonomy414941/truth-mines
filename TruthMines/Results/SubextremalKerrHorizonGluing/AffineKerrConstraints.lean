module

public import TruthMines.Results.SubextremalKerrHorizonGluing.AffineKerrVacuum

/-!
# Completing the affine Kerr vacuum transport at V = 0

The polynomial stage-five reference satisfies its vacuum constraints on
the entire affine interval, including its zero. The last lapse
coefficient is integrated exactly with zero initial value there.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Matrix
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing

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
    simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.head_cons,Matrix.tail_cons]
    field_simp [hz1] <;> rfl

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
