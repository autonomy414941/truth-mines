module
public import TruthMines.Results.SubextremalKerrHorizonGluing.AxisEvaluation
public import TruthMines.Results.SubextremalKerrHorizonGluing.KerrStationarity

/-! Exact Kerr stationarity on the full native pulse interval, including both poles. -/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing

open TruthMines.BlackHoleUniqueness Pulse Correction Superposition

private lemma shifted_cylinder_all (b t : ℝ) (w : Vec4) :
    Shifted (unitKerrKappa b) t w (cylUnitKerrVacJet b) := by
  have he (a : ℝ) : kerrExpWeight b a (boost (unitKerrKappa b) t w)=
      Real.exp (a*unitKerrKappa b*t)*kerrExpWeight b a w := by
    simp only [kerrExpWeight,boost_apply,mkVec4_one,←Real.exp_add]
    congr 1;ring
  have hs : boost (unitKerrKappa b) t w 2=w 2 := by simp [boost_apply]
  constructor <;> simp only [cylUnitKerrVacJet,he,hs,zero_mul,Real.exp_zero,one_mul,mul_assoc]
  all_goals congr 2;ring

theorem unitKerr_shift_cut_full (b : ℝ) (hb : |b|<1) (c : Bool) {p : Pt2}
    (hp : normSq2 p<4) {t : ℝ} (ht : 1+t∈Ioo (1/2:ℝ) (3/2)) :
    Shifted (unitKerrKappa b) t (slicePt4 p) (unitKerrVacJet b hb c) := by
  let J:=unitKerrVacJet b hb c
  let κ:=unitKerrKappa b
  have hAway (q : Pt2) (hq : 0<normSq2 q) (hq' : normSq2 q<4) :
      Shifted κ t (slicePt4 q) J := by
    have hq0 : slicePt4 q∈cylH4 (3/4) (5/4) := ⟨by norm_num [slicePt4],by simpa [slicePt4,normSq2] using hq'⟩
    obtain ⟨w,hw,hw',_⟩:=lift_disk c κ hq0 (by simpa [slicePt4,normSq2] using hq)
    have hw1 : w 1=1 := by
      have h := congrArg (fun z:Vec4=>z 1) hw
      simpa [cylToStereo4,slicePt4] using h
    have hw'' : boost κ t w∈cylSlab4 c := by
      cases c <;> simp only [cylSlab4,Bool.false_eq_true,ite_false,ite_true,mem_ofPred_eq,boost_apply,
        mkVec4_one,mkVec4_two,hw1] at hw' ⊢ <;> exact ⟨ht.1,ht.2,hw'.2.2⟩
    rw [←hw]
    exact ((shifted_cylinder_all b t w).congr hw' hw''
      (cylPullback_unitKerrVacJet_eq_on b hb c)).descend hw'
  have hcut : slicePt4 p∈cylH4 0 2 := (slicePt4_mem_cylH4_of_disk4 hp).1
  have hboost : boost κ t (slicePt4 p)∈cylH4 0 2 := by
    refine ⟨⟨?_,?_⟩,?_⟩
    · simp only [boost_apply,slicePt4,mkVec4_one];linarith [ht.1]
    · simp only [boost_apply,slicePt4,mkVec4_one];linarith [ht.2]
    · simpa [boost_apply,slicePt4,normSq2] using hp
  have hExt (F : Vec4→ℝ) (d : ℝ) (hF : ContDiffOn ℝ 1 F (cylH4 0 2))
      (hQ : ∀ q,0<normSq2 q→normSq2 q<4→F (boost κ t (slicePt4 q))=Real.exp (d*t)*F (slicePt4 q)) :
      F (boost κ t (slicePt4 p))=Real.exp (d*t)*F (slicePt4 p) := by
    apply off_axis hQ hp
    · have hc : ContinuousAt (fun q:Pt2=>boost κ t (slicePt4 q)) p :=
        ((boost_deriv κ t (slicePt4 p)).continuousAt.comp contDiff_slicePt4.continuous.continuousAt)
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

end TruthMines.SubextremalKerrHorizonGluing
