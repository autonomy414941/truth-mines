module

public import TruthMines.Results.SubextremalKerrHorizonGluing.CylindricalCollar

@[expose] public section

noncomputable section

open Filter Finset Function Matrix MeasureTheory Real Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing

open TruthMines.BlackHoleUniqueness

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option backward.isDefEq.respectTransparency false

/-! #### 6B.2c. Global Chart-Independent Cylindrical PDE Reduction on `(-1, 1) × ℝ` -/

def cylPullH22 (H : Sym2KillingL) (c : Bool) (w : Vec4) : ℝ :=
  cylPullSym22 c
    (fun q => planar22OfKilling c (fun a d => (H a d).chart c) (q 2, q 3))
    (fun q => planar23OfKilling c (fun a d => (H a d).chart c) (q 2, q 3))
    (fun q => planar33OfKilling c (fun a d => (H a d).chart c) (q 2, q 3)) w

def cylPullH23 (H : Sym2KillingL) (c : Bool) (w : Vec4) : ℝ :=
  cylPullSym23 c
    (fun q => planar22OfKilling c (fun a d => (H a d).chart c) (q 2, q 3))
    (fun q => planar23OfKilling c (fun a d => (H a d).chart c) (q 2, q 3))
    (fun q => planar33OfKilling c (fun a d => (H a d).chart c) (q 2, q 3)) w

def cylPullH33 (H : Sym2KillingL) (c : Bool) (w : Vec4) : ℝ :=
  cylPullSym33 c
    (fun q => planar22OfKilling c (fun a d => (H a d).chart c) (q 2, q 3))
    (fun q => planar23OfKilling c (fun a d => (H a d).chart c) (q 2, q 3))
    (fun q => planar33OfKilling c (fun a d => (H a d).chart c) (q 2, q 3)) w

def cylPullOmega (ω_in : SmoothSphereFn) (c : Bool) (w : Vec4) : ℝ :=
  ω_in.chart c ((cylToStereo4 c w) 2, (cylToStereo4 c w) 3)

/-- Exact chain-rule relation between the South (`c = false`) and North (`c = true`) cylindrical
Jacobians via `(stereoJac2D11, stereoJac2D12)` across `cylBand4 = {|x 2| < 1}`. -/
private lemma cylJac_false_eq_stereoJac_true {x : Vec4} (hx : |x 2| < 1) :
    let p : Pt2 := ((cylToStereo4 true x) 2, (cylToStereo4 true x) 3)
    let p' : Pt2 := ((cylToStereo4 false x) 2, (cylToStereo4 false x) 3)
    normSq2 p ≠ 0 ∧
    stereoTransition2 p = p' ∧
    cylJac22 false x = stereoJac2D11 p * cylJac22 true x + stereoJac2D12 p * cylJac32 true x ∧
    cylJac32 false x = stereoJac2D12 p * cylJac22 true x - stereoJac2D11 p * cylJac32 true x ∧
    cylJac23 false x = stereoJac2D11 p * cylJac23 true x + stereoJac2D12 p * cylJac33 true x ∧
    cylJac33 false x = stereoJac2D12 p * cylJac23 true x - stereoJac2D11 p * cylJac33 true x := by
  intro p p'
  have hlt := abs_lt.mp hx
  have h1my : 0 < 1 - x 2 := by linarith
  have h1py : 0 < 1 + x 2 := by linarith
  have hqS : 0 < (1 + x 2) / (1 - x 2) := div_pos h1py h1my
  have hqN : 0 < (1 - x 2) / (1 + x 2) := div_pos h1my h1py
  set ρS := cylRho false (x 2) with hρS_def
  set ρN := cylRho true (x 2) with hρN_def
  have hρS_pos : 0 < ρS := (cylRho_pos_and_drho_ne false hx).1
  have hρN_pos : 0 < ρN := (cylRho_pos_and_drho_ne true hx).1
  have hρS_sq : ρS ^ 2 = (1 + x 2) / (1 - x 2) := by
    simp only [hρS_def, cylRho, poleSign, Bool.false_eq_true, ↓reduceIte, neg_one_mul,
      sub_neg_eq_add]
    have heq : 1 + -(x 2) = 1 - x 2 := by ring
    rw [heq]; exact Real.sq_sqrt hqS.le
  have hρN_sq : ρN ^ 2 = (1 - x 2) / (1 + x 2) := by
    simp only [hρN_def, cylRho, poleSign, ↓reduceIte, one_mul]
    exact Real.sq_sqrt hqN.le
  have hprod : ρS * ρN = 1 := by
    have hsq : (ρS * ρN) ^ 2 = 1 := by
      calc (ρS * ρN) ^ 2 = ρS ^ 2 * ρN ^ 2 := by ring
        _ = ((1 + x 2) / (1 - x 2)) * ((1 - x 2) / (1 + x 2)) := by rw [hρS_sq, hρN_sq]
        _ = 1 := by field_simp [h1my.ne', h1py.ne']
    nlinarith [mul_pos hρS_pos hρN_pos]
  have hcs := Real.cos_sq_add_sin_sq (x 3)
  have hp_eq : p = (ρN * Real.cos (x 3), ρN * Real.sin (x 3)) := rfl
  have hp'_eq : p' = (ρS * Real.cos (x 3), ρS * Real.sin (x 3)) := rfl
  have hnorm_p : normSq2 p = ρN ^ 2 := by
    rw [hp_eq]; unfold normSq2; dsimp only
    linear_combination (ρN ^ 2) * hcs
  have hnorm_ne : normSq2 p ≠ 0 := by
    rw [hnorm_p]; exact pow_ne_zero 2 hρN_pos.ne'
  have htr : stereoTransition2 p = p' := by
    unfold stereoTransition2
    rw [hnorm_p, hp_eq, hp'_eq]
    ext
    · dsimp only
      field_simp [hρN_pos.ne']
      linear_combination -(Real.cos (x 3)) * hprod
    · dsimp only
      field_simp [hρN_pos.ne']
      linear_combination -(Real.sin (x 3)) * hprod
  have hdr_rel : cylDrho false (x 2) = -ρS ^ 2 * cylDrho true (x 2) := by
    have hrel : (1 - x 2) * ρS ^ 2 = 1 + x 2 := by
      rw [hρS_sq]; field_simp [h1my.ne']
    have hden_eq : (1 - x 2) ^ 2 * ρS = (1 - x 2) * (1 + x 2) * ρN := by
      calc (1 - x 2) ^ 2 * ρS
          = (1 - x 2) * ((1 - x 2) * ρS ^ 2) * ρN := by
              linear_combination -((1 - x 2) ^ 2 * ρS) * hprod
        _ = (1 - x 2) * (1 + x 2) * ρN := by rw [hrel]
    unfold cylDrho
    rw [← hρS_def, ← hρN_def]
    simp only [poleSign, Bool.false_eq_true, ↓reduceIte, neg_neg, one_mul, neg_one_mul]
    have h1m : 1 + -x 2 = 1 - x 2 := by ring
    rw [h1m, hden_eq, hρS_sq]
    field_simp [h1my.ne', h1py.ne', hρN_pos.ne']
  have hρ_rel : ρS = ρS ^ 2 * ρN := by
    linear_combination -ρS * hprod
  have hp2 : ρS ^ 2 * ρN ^ 2 = 1 := by
    calc ρS ^ 2 * ρN ^ 2 = (ρS * ρN) ^ 2 := by ring
      _ = 1 := by rw [hprod]; norm_num
  have hj11 : stereoJac2D11 p = ρS ^ 2 * (Real.sin (x 3) ^ 2 - Real.cos (x 3) ^ 2) := by
    unfold stereoJac2D11
    rw [hnorm_p, hp_eq]; dsimp only
    field_simp [hρN_pos.ne']
    linear_combination -(Real.sin (x 3) ^ 2 - Real.cos (x 3) ^ 2) * hp2
  have hj12 : stereoJac2D12 p = -2 * ρS ^ 2 * Real.cos (x 3) * Real.sin (x 3) := by
    unfold stereoJac2D12
    rw [hnorm_p, hp_eq]; dsimp only
    field_simp [hρN_pos.ne']
    linear_combination (Real.cos (x 3) * Real.sin (x 3)) * hp2
  refine ⟨hnorm_ne, htr, ?_, ?_, ?_, ?_⟩
  · unfold cylJac22 cylJac32
    rw [hdr_rel, hj11, hj12]
    linear_combination (ρS ^ 2 * cylDrho true (x 2) * Real.cos (x 3)) * hcs
  · unfold cylJac22 cylJac32
    rw [hdr_rel, hj11, hj12]
    linear_combination (ρS ^ 2 * cylDrho true (x 2) * Real.sin (x 3)) * hcs
  · unfold cylJac23 cylJac33
    change -ρS * Real.sin (x 3) =
      stereoJac2D11 p * (-ρN * Real.sin (x 3)) + stereoJac2D12 p * (ρN * Real.cos (x 3))
    rw [hρ_rel, hj11, hj12]
    linear_combination (ρS ^ 2 * ρN * Real.sin (x 3)) * hcs
  · unfold cylJac23 cylJac33
    change ρS * Real.cos (x 3) =
      stereoJac2D12 p * (-ρN * Real.sin (x 3)) - stereoJac2D11 p * (ρN * Real.cos (x 3))
    rw [hρ_rel, hj11, hj12]
    linear_combination (-ρS ^ 2 * ρN * Real.cos (x 3)) * hcs

/-- Chart-independence of `(cylPullH22, cylPullH23, cylPullH33)` and `cylPullOmega` across
`cylBand4 = {|x 2| < 1}`: South (`c = false`) and North (`c = true`) cylindrical pullbacks
agree identically on the overlap cylinder. -/
private lemma cylPullH_and_omega_false_eq_true (H : Sym2KillingL) (ω_in : SmoothSphereFn)
    {x : Vec4} (hx : |x 2| < 1) :
    cylPullH22 H false x = cylPullH22 H true x ∧
    cylPullH23 H false x = cylPullH23 H true x ∧
    cylPullH33 H false x = cylPullH33 H true x ∧
    cylPullOmega ω_in false x = cylPullOmega ω_in true x := by
  obtain ⟨hp_ne, htr, hj22, hj32, hj23, hj33⟩ := cylJac_false_eq_stereoJac_true hx
  let p : Pt2 := ((cylToStereo4 true x) 2, (cylToStereo4 true x) 3)
  obtain ⟨ht22, ht23, ht33⟩ := planarOfKilling_stereoTransition2 H hp_ne
  have hω : cylPullOmega ω_in false x = cylPullOmega ω_in true x := by
    unfold cylPullOmega
    rw [← htr]
    exact ω_in.transition p hp_ne
  refine ⟨?_, ?_, ?_, hω⟩
  · unfold cylPullH22 cylPullSym22
    dsimp only
    rw [← htr, hj22, hj32, ← ht22, ← ht23, ← ht33]
    ring
  · unfold cylPullH23 cylPullSym23
    dsimp only
    rw [← htr, hj22, hj32, hj23, hj33, ← ht22, ← ht23, ← ht33]
    ring
  · unfold cylPullH33 cylPullSym33
    dsimp only
    rw [← htr, hj23, hj33, ← ht22, ← ht23, ← ht33]
    ring

lemma cylPullH_eq_true_on_band (H : Sym2KillingL) (ω_in : SmoothSphereFn)
    (c : Bool) {x : Vec4} (hx : |x 2| < 1) :
    cylPullH22 H c x = cylPullH22 H true x ∧
    cylPullH23 H c x = cylPullH23 H true x ∧
    cylPullH33 H c x = cylPullH33 H true x ∧
    cylPullOmega ω_in c x = cylPullOmega ω_in true x := by
  cases c
  · exact cylPullH_and_omega_false_eq_true H ω_in hx
  · exact ⟨rfl, rfl, rfl, rfl⟩

lemma cylPullH_and_omega_depend_23 (H : Sym2KillingL) (ω_in : SmoothSphereFn)
    (c : Bool) {x y : Vec4} (h2 : x 2 = y 2) (h3 : x 3 = y 3) :
    cylPullH22 H c x = cylPullH22 H c y ∧
    cylPullH23 H c x = cylPullH23 H c y ∧
    cylPullH33 H c x = cylPullH33 H c y ∧
    cylPullOmega ω_in c x = cylPullOmega ω_in c y := by
  have hs2 : (cylToStereo4 c x) 2 = (cylToStereo4 c y) 2 := by simp [cylToStereo4, h2, h3]
  have hs3 : (cylToStereo4 c x) 3 = (cylToStereo4 c y) 3 := by simp [cylToStereo4, h2, h3]
  have hj22 : cylJac22 c x = cylJac22 c y := by simp [cylJac22, h2, h3]
  have hj23 : cylJac23 c x = cylJac23 c y := by simp [cylJac23, h2, h3]
  have hj32 : cylJac32 c x = cylJac32 c y := by simp [cylJac32, h2, h3]
  have hj33 : cylJac33 c x = cylJac33 c y := by simp [cylJac33, h2, h3]
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold cylPullH22 cylPullSym22; dsimp only; rw [hs2, hs3, hj22, hj32]
  · unfold cylPullH23 cylPullSym23; dsimp only; rw [hs2, hs3, hj22, hj23, hj32, hj33]
  · unfold cylPullH33 cylPullSym33; dsimp only; rw [hs2, hs3, hj23, hj33]
  · unfold cylPullOmega; rw [hs2, hs3]

lemma contDiffOn_cylPullH_and_omega {n : WithTop ℕ∞}
    (hn : n ≤ smoothOrder) (H : Sym2KillingL) (ω_in : SmoothSphereFn) (c : Bool) :
    ContDiffOn ℝ n (cylPullH22 H c) cylBand4 ∧
    ContDiffOn ℝ n (cylPullH23 H c) cylBand4 ∧
    ContDiffOn ℝ n (cylPullH33 H c) cylBand4 ∧
    ContDiffOn ℝ n (cylPullOmega ω_in c) cylBand4 := by
  have hH_cd :
      ContDiff ℝ smoothOrder (planar22OfKilling c (fun a d => (H a d).chart c)) ∧
      ContDiff ℝ smoothOrder (planar23OfKilling c (fun a d => (H a d).chart c)) ∧
      ContDiff ℝ smoothOrder (planar33OfKilling c (fun a d => (H a d).chart c)) := by
    have hcd := fun a d => (H a d).smooth c
    have hw : ContDiff ℝ smoothOrder (fun p : Pt2 => 16 / (1 + normSq2 p) ^ 4) :=
      contDiff_const.div ((contDiff_const.add contDiff_normSq2_smooth).pow 4)
        fun p => pow_ne_zero 4 (one_add_normSq2_ne_zero p)
    refine ⟨hw.mul (ContDiff.sum fun a _ => ContDiff.sum fun d _ =>
        ((contDiff_killVecX c a).mul (contDiff_killVecX c d)).mul (hcd a d)),
      hw.mul (ContDiff.sum fun a _ => ContDiff.sum fun d _ =>
        (contDiff_const.mul (((contDiff_killVecX c a).mul (contDiff_killVecY c d)).add
          ((contDiff_killVecY c a).mul (contDiff_killVecX c d)))).mul (hcd a d)),
      hw.mul (ContDiff.sum fun a _ => ContDiff.sum fun d _ =>
        ((contDiff_killVecY c a).mul (contDiff_killVecY c d)).mul (hcd a d))⟩
  obtain ⟨_, _, hj22, hj23, hj32, hj33⟩ := contDiffOn_cylRho_and_drho (n := n) c
  have hT := contDiffOn_cylToStereo4 (n := n) c
  have hpt : ContDiffOn ℝ n (fun w : Vec4 => ((cylToStereo4 c w) 2, (cylToStereo4 c w) 3)) cylBand4 :=
    ((coordCLM4 2).contDiff.comp_contDiffOn hT).prodMk ((coordCLM4 3).contDiff.comp_contDiffOn hT)
  have hp22 := (hH_cd.1.of_le hn).comp_contDiffOn hpt
  have hp23 := (hH_cd.2.1.of_le hn).comp_contDiffOn hpt
  have hp33 := (hH_cd.2.2.of_le hn).comp_contDiffOn hpt
  have hpω := ((ω_in.smooth c).of_le hn).comp_contDiffOn hpt
  exact ⟨(((hj22.pow 2).mul hp22).add (((contDiffOn_const.mul hj22).mul hj32).mul hp23)).add
      ((hj32.pow 2).mul hp33),
    (((hj22.mul hj23).mul hp22).add (((hj22.mul hj33).add (hj23.mul hj32)).mul hp23)).add
      ((hj32.mul hj33).mul hp33),
    (((hj23.pow 2).mul hp22).add (((contDiffOn_const.mul hj23).mul hj33).mul hp23)).add
      ((hj33.pow 2).mul hp33),
    hpω⟩

private lemma cylPullH_and_omega_add_pi (H : Sym2KillingL) (ω_in : SmoothSphereFn) (c : Bool)
    (hH_ht : ∀ p : Pt2,
      planar22OfKilling c (fun a d => (H a d).chart c) (halfTurn2 p) =
        planar22OfKilling c (fun a d => (H a d).chart c) p ∧
      planar23OfKilling c (fun a d => (H a d).chart c) (halfTurn2 p) =
        planar23OfKilling c (fun a d => (H a d).chart c) p ∧
      planar33OfKilling c (fun a d => (H a d).chart c) (halfTurn2 p) =
        planar33OfKilling c (fun a d => (H a d).chart c) p)
    (hω_ht : ∀ p : Pt2, ω_in.chart c (halfTurn2 p) = ω_in.chart c p)
    (w : Vec4) :
    let w' := w + Real.pi • basisVec4 3
    cylPullH22 H c w' = cylPullH22 H c w ∧
    cylPullH23 H c w' = cylPullH23 H c w ∧
    cylPullH33 H c w' = cylPullH33 H c w ∧
    cylPullOmega ω_in c w' = cylPullOmega ω_in c w := by
  intro w'
  have hw2 : w' 2 = w 2 := by simp [w', basisVec4_apply]
  have hw3 : w' 3 = w 3 + Real.pi := by simp [w', basisVec4_apply]
  have hpt : ((cylToStereo4 c w') 2, (cylToStereo4 c w') 3) =
      halfTurn2 ((cylToStereo4 c w) 2, (cylToStereo4 c w) 3) := by
    ext <;> simp [cylToStereo4, halfTurn2, hw2, hw3, Real.cos_add_pi, Real.sin_add_pi]
  have hj22 : cylJac22 c w' = -cylJac22 c w := by
    simp [cylJac22, hw2, hw3, Real.cos_add_pi]
  have hj23 : cylJac23 c w' = -cylJac23 c w := by
    simp [cylJac23, hw2, hw3, Real.sin_add_pi]
  have hj32 : cylJac32 c w' = -cylJac32 c w := by
    simp [cylJac32, hw2, hw3, Real.sin_add_pi]
  have hj33 : cylJac33 c w' = -cylJac33 c w := by
    simp [cylJac33, hw2, hw3, Real.cos_add_pi]
  let p := ((cylToStereo4 c w) 2, (cylToStereo4 c w) 3)
  obtain ⟨e22, e23, e33⟩ := hH_ht p
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold cylPullH22 cylPullSym22; dsimp only
    rw [hpt, hj22, hj32, e22, e23, e33]; ring
  · unfold cylPullH23 cylPullSym23; dsimp only
    rw [hpt, hj22, hj23, hj32, hj33, e22, e23, e33]; ring
  · unfold cylPullH33 cylPullSym33; dsimp only
    rw [hpt, hj23, hj33, e22, e23, e33]; ring
  · unfold cylPullOmega; rw [hpt, hω_ht p]

private lemma cylPullH_tracefree_on_band (b : ℝ) (hb : |b| < 1) (H : Sym2KillingL) (c : Bool)
    (hH_tr : ∀ p : Pt2,
      unitKerrHorInv22 b p * planar22OfKilling c (fun a d => (H a d).chart c) p +
        2 * unitKerrHorInv23 b p * planar23OfKilling c (fun a d => (H a d).chart c) p +
        unitKerrHorInv33 b p * planar33OfKilling c (fun a d => (H a d).chart c) p = 0)
    {w : Vec4} (hw : |w 2| < 1) :
    cylKerrG33_1D b (w 2) * cylPullH22 H c w +
      cylKerrG22_1D b (w 2) * cylPullH33 H c w = 0 := by
  let q := mkVec4 0 1 (w 2) (w 3)
  have hq_band : |q 2| < 1 := by simpa [q] using hw
  have hdep := cylPullH_and_omega_depend_23 H (thetaConfInvSmooth b) c
    (x := w) (y := q) (by simp [q]) (by simp [q])
  rw [hdep.1, hdep.2.2.1]
  obtain ⟨_, eg22, eg23, eg33⟩ := cylPullback_unitKerrVacJet_stage0_on b hb c hq_band
  let p : Pt2 := ((cylToStereo4 c q) 2, (cylToStereo4 c q) 3)
  have hsq : cylToStereo4 c q = slicePt4 p := by
    ext i; fin_cases i <;> simp [cylToStereo4, slicePt4, p, q]
  obtain ⟨ug22, ug23, ug33⟩ := unitKerrSlice_collarG_eq b (le_of_lt hb) c (slicePt4 p)
  have hJS_g22 : (unitKerrVacJet b hb c).g22 (cylToStereo4 c q) = unitKerrHorG22 b p := by
    rw [hsq]; exact ug22
  have hJS_g23 : (unitKerrVacJet b hb c).g23 (cylToStereo4 c q) = unitKerrHorG23 b p := by
    rw [hsq]; exact ug23
  have hJS_g33 : (unitKerrVacJet b hb c).g33 (cylToStereo4 c q) = unitKerrHorG33 b p := by
    rw [hsq]; exact ug33
  have hΔS : unitKerrHorG22 b p * unitKerrHorG33 b p - (unitKerrHorG23 b p) ^ 2 =
      unitKerrHorDet b p := unitKerrHor_det_eq b p
  have hΔS_ne : unitKerrHorG22 b p * unitKerrHorG33 b p - (unitKerrHorG23 b p) ^ 2 ≠ 0 := by
    rw [hΔS]; exact ne_of_gt (unitKerrHorDet_pos b p)
  obtain ⟨m1, m2, m3, m4⟩ := cylJac_inv_identities c hq_band
  generalize ht0 : planar22OfKilling c (fun a d => (H a d).chart c) p = t0
  generalize ht1 : planar23OfKilling c (fun a d => (H a d).chart c) p = t1
  generalize ht2 : planar33OfKilling c (fun a d => (H a d).chart c) p = t2
  have htr_id := (linStages_alg_pull2D_gen m1 m2 m3 m4 hΔS_ne).1 t0 t1 t2
  have hq2 : q 2 = w 2 := by simp [q]
  have hgN0 : (cylJac22 c q) ^ 2 * unitKerrHorG22 b p +
      2 * cylJac22 c q * cylJac32 c q * unitKerrHorG23 b p +
      (cylJac32 c q) ^ 2 * unitKerrHorG33 b p = cylKerrG22_1D b (w 2) := by
    have h := eg22.symm
    change cylPullSym22 c (unitKerrVacJet b hb c).g22 (unitKerrVacJet b hb c).g23
      (unitKerrVacJet b hb c).g33 q = cylKerrG22_1D b (q 2) at h
    unfold cylPullSym22 at h; dsimp only at h
    rwa [hJS_g22, hJS_g23, hJS_g33, hq2] at h
  have hgN1 : cylJac22 c q * cylJac23 c q * unitKerrHorG22 b p +
      (cylJac22 c q * cylJac33 c q + cylJac23 c q * cylJac32 c q) * unitKerrHorG23 b p +
      cylJac32 c q * cylJac33 c q * unitKerrHorG33 b p = 0 := by
    have h := eg23.symm
    change cylPullSym23 c (unitKerrVacJet b hb c).g22 (unitKerrVacJet b hb c).g23
      (unitKerrVacJet b hb c).g33 q = 0 at h
    unfold cylPullSym23 at h; dsimp only at h
    rwa [hJS_g22, hJS_g23, hJS_g33] at h
  have hgN2 : (cylJac23 c q) ^ 2 * unitKerrHorG22 b p +
      2 * cylJac23 c q * cylJac33 c q * unitKerrHorG23 b p +
      (cylJac33 c q) ^ 2 * unitKerrHorG33 b p = cylKerrG33_1D b (w 2) := by
    have h := eg33.symm
    change cylPullSym33 c (unitKerrVacJet b hb c).g22 (unitKerrVacJet b hb c).g23
      (unitKerrVacJet b hb c).g33 q = cylKerrG33_1D b (q 2) at h
    unfold cylPullSym33 at h; dsimp only at h
    rwa [hJS_g22, hJS_g23, hJS_g33, hq2] at h
  dsimp only at htr_id
  rw [hgN0, hgN1, hgN2] at htr_id
  have hlt := abs_lt.mp hw
  have h1mz2 : 0 < 1 - (w 2) ^ 2 := by
    have hfac : 1 - (w 2) ^ 2 = (1 - w 2) * (1 + w 2) := by ring
    rw [hfac]; exact mul_pos (by linarith) (by linarith)
  have hg22_pos : 0 < cylKerrG22_1D b (w 2) := by unfold cylKerrG22_1D; positivity
  have hg33_pos : 0 < cylKerrG33_1D b (w 2) := by unfold cylKerrG33_1D; positivity
  have hΔN_ne : 2 * (cylKerrG22_1D b (w 2) * cylKerrG33_1D b (w 2) - 0 ^ 2) ≠ 0 := by
    have h0 : cylKerrG22_1D b (w 2) * cylKerrG33_1D b (w 2) - 0 ^ 2 =
        cylKerrG22_1D b (w 2) * cylKerrG33_1D b (w 2) := by ring
    rw [h0]
    exact mul_ne_zero two_ne_zero (mul_ne_zero hg22_pos.ne' hg33_pos.ne')
  have hrhs_zero :
      (unitKerrHorG33 b p * t0 + unitKerrHorG22 b p * t2 - 2 * unitKerrHorG23 b p * t1) /
      (2 * (unitKerrHorG22 b p * unitKerrHorG33 b p - (unitKerrHorG23 b p) ^ 2)) = 0 := by
    have h0 := hH_tr p
    rw [ht0, ht1, ht2] at h0
    unfold unitKerrHorInv22 unitKerrHorInv23 unitKerrHorInv33 at h0
    rw [hΔS]
    have hdet_ne : unitKerrHorDet b p ≠ 0 := ne_of_gt (unitKerrHorDet_pos b p)
    have hrew :
        (unitKerrHorG33 b p * t0 + unitKerrHorG22 b p * t2 - 2 * unitKerrHorG23 b p * t1) /
        (2 * unitKerrHorDet b p) =
        (1 / 2 : ℝ) *
          (unitKerrHorG33 b p / unitKerrHorDet b p * t0 +
            2 * (-unitKerrHorG23 b p / unitKerrHorDet b p) * t1 +
            unitKerrHorG22 b p / unitKerrHorDet b p * t2) := by
      field_simp [hdet_ne]; ring
    rw [hrew, h0, mul_zero]
  rw [hrhs_zero, div_eq_zero_iff] at htr_id
  have hnum := htr_id.resolve_right hΔN_ne
  unfold cylPullH22 cylPullH33 cylPullSym22 cylPullSym33
  dsimp only
  change cylKerrG33_1D b (w 2) *
      ((cylJac22 c q) ^ 2 * planar22OfKilling c (fun a d => (H a d).chart c) p +
        2 * cylJac22 c q * cylJac32 c q * planar23OfKilling c (fun a d => (H a d).chart c) p +
        (cylJac32 c q) ^ 2 * planar33OfKilling c (fun a d => (H a d).chart c) p) +
    cylKerrG22_1D b (w 2) *
      ((cylJac23 c q) ^ 2 * planar22OfKilling c (fun a d => (H a d).chart c) p +
        2 * cylJac23 c q * cylJac33 c q * planar23OfKilling c (fun a d => (H a d).chart c) p +
        (cylJac33 c q) ^ 2 * planar33OfKilling c (fun a d => (H a d).chart c) p) = 0
  rw [ht0, ht1, ht2]
  linear_combination hnum

/-- Cylindrical vanishing on `(-1, 1) × ℝ` forces global vanishing on `Pt2` (and in particular
on `stereoDisk2 4`) in both stereographic charts `c ∈ {true, false}`. -/
private lemma disk4_zero_of_cylPullH_zero (H : Sym2KillingL)
    (h22 : ∀ z ∈ Set.Ioo (-1 : ℝ) 1, ∀ φ : ℝ, cylPullH22 H true (mkVec4 0 1 z φ) = 0)
    (h23 : ∀ z ∈ Set.Ioo (-1 : ℝ) 1, ∀ φ : ℝ, cylPullH23 H true (mkVec4 0 1 z φ) = 0)
    (h33 : ∀ z ∈ Set.Ioo (-1 : ℝ) 1, ∀ φ : ℝ, cylPullH33 H true (mkVec4 0 1 z φ) = 0) :
    ∀ (c : Bool), ∀ p ∈ stereoDisk2 4,
      planar22OfKilling c (fun a d => (H a d).chart c) p = 0 ∧
      planar23OfKilling c (fun a d => (H a d).chart c) p = 0 ∧
      planar33OfKilling c (fun a d => (H a d).chart c) p = 0 := by
  intro c
  let F22 := planar22OfKilling c (fun a d => (H a d).chart c)
  let F23 := planar23OfKilling c (fun a d => (H a d).chart c)
  let F33 := planar33OfKilling c (fun a d => (H a d).chart c)
  have hne_zero_pt : ∀ p : Pt2, normSq2 p ≠ 0 → F22 p = 0 ∧ F23 p = 0 ∧ F33 p = 0 := by
    intro p hp_ne
    have hu_pos : 0 < normSq2 p := lt_of_le_of_ne (normSq2_nonneg p) (Ne.symm hp_ne)
    set u := normSq2 p with hu_def
    set r := Real.sqrt u with hr_def
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hu_pos
    have hr_ne : r ≠ 0 := hr_pos.ne'
    have hr_sq : r ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
      rw [hr_def, Real.sq_sqrt hu_pos.le, hu_def, normSq2]
    have hxr_le : |p.1 / r| ≤ 1 := by
      rw [abs_div, abs_of_pos hr_pos, div_le_one hr_pos, hr_def]
      refine Real.abs_le_sqrt ?_
      rw [hu_def, normSq2]; nlinarith [sq_nonneg p.2]
    have hxr_bounds := abs_le.mp hxr_le
    let θ := Real.arccos (p.1 / r)
    let φ := if 0 ≤ p.2 then θ else -θ
    have hcos_φ : Real.cos φ = p.1 / r := by
      dsimp [φ]; split_ifs <;> simp [θ, Real.cos_arccos hxr_bounds.1 hxr_bounds.2]
    have hsin_θ : Real.sin θ = |p.2| / r := by
      dsimp [θ]
      rw [Real.sin_arccos]
      have h1 : 1 - (p.1 / r) ^ 2 = (p.2 / r) ^ 2 := by
        field_simp [hr_ne]; linarith [hr_sq]
      rw [h1, Real.sqrt_sq_eq_abs, abs_div, abs_of_pos hr_pos]
    have hsin_φ : Real.sin φ = p.2 / r := by
      dsimp [φ]
      split_ifs with hy
      · rw [hsin_θ, abs_of_nonneg hy]
      · push Not at hy
        rw [Real.sin_neg, hsin_θ, abs_of_neg hy]; ring
    let z := poleSign c * (1 - u) / (1 + u)
    have h1pu_pos : 0 < 1 + u := by linarith
    have hz_abs : |z| < 1 := by
      dsimp [z]
      have hε : |poleSign c| = 1 := by cases c <;> simp [poleSign]
      rw [abs_div, abs_mul, hε, one_mul, abs_of_pos h1pu_pos, div_lt_one h1pu_pos, abs_lt]
      exact ⟨by linarith, by linarith⟩
    have hz_mem : z ∈ Set.Ioo (-1 : ℝ) 1 := abs_lt.mp hz_abs
    have hρ_eq : cylRho c z = r := by
      unfold cylRho
      have hε2 : poleSign c ^ 2 = 1 := by cases c <;> simp [poleSign]
      have hquot : (1 - poleSign c * z) / (1 + poleSign c * z) = u := by
        dsimp [z]
        field_simp [h1pu_pos.ne']
        rw [hε2]; ring
      rw [hquot]
    let w := mkVec4 0 1 z φ
    have hw_band : |w 2| < 1 := by simpa [w] using hz_abs
    have hsx_pt : ((cylToStereo4 c w) 2, (cylToStereo4 c w) 3) = p := by
      ext
      · change cylRho c z * Real.cos φ = p.1
        rw [hρ_eq, hcos_φ]; field_simp [hr_ne]
      · change cylRho c z * Real.sin φ = p.2
        rw [hρ_eq, hsin_φ]; field_simp [hr_ne]
    obtain ⟨ec22, ec23, ec33, _⟩ := cylPullH_eq_true_on_band H (thetaConfInvSmooth 0) c hw_band
    have z22 : cylPullH22 H c w = 0 := ec22.trans (h22 z hz_mem φ)
    have z23 : cylPullH23 H c w = 0 := ec23.trans (h23 z hz_mem φ)
    have z33 : cylPullH33 H c w = 0 := ec33.trans (h33 z hz_mem φ)
    unfold cylPullH22 cylPullSym22 at z22
    unfold cylPullH23 cylPullSym23 at z23
    unfold cylPullH33 cylPullSym33 at z33
    dsimp only at z22 z23 z33
    rw [hsx_pt] at z22 z23 z33
    change (cylJac22 c w) ^ 2 * F22 p + 2 * cylJac22 c w * cylJac32 c w * F23 p +
      (cylJac32 c w) ^ 2 * F33 p = 0 at z22
    change cylJac22 c w * cylJac23 c w * F22 p +
      (cylJac22 c w * cylJac33 c w + cylJac23 c w * cylJac32 c w) * F23 p +
      cylJac32 c w * cylJac33 c w * F33 p = 0 at z23
    change (cylJac23 c w) ^ 2 * F22 p + 2 * cylJac23 c w * cylJac33 c w * F23 p +
      (cylJac33 c w) ^ 2 * F33 p = 0 at z33
    generalize hv22 : F22 p = v22 at z22 z23 z33 ⊢
    generalize hv23 : F23 p = v23 at z22 z23 z33 ⊢
    generalize hv33 : F33 p = v33 at z22 z23 z33 ⊢
    obtain ⟨m1, m2, m3, m4⟩ := cylJac_inv_identities c hw_band
    refine ⟨?_, ?_, ?_⟩
    · calc v22 = (cylJac22 c w * cylInvJac22 c w + cylJac23 c w * cylInvJac32 c w) ^ 2 * v22 +
            2 * (cylJac22 c w * cylInvJac22 c w + cylJac23 c w * cylInvJac32 c w) *
              (cylJac32 c w * cylInvJac22 c w + cylJac33 c w * cylInvJac32 c w) * v23 +
            (cylJac32 c w * cylInvJac22 c w + cylJac33 c w * cylInvJac32 c w) ^ 2 * v33 := by
              rw [m1, m3]; ring
        _ = (cylInvJac22 c w) ^ 2 * ((cylJac22 c w) ^ 2 * v22 +
              2 * cylJac22 c w * cylJac32 c w * v23 + (cylJac32 c w) ^ 2 * v33) +
            2 * cylInvJac22 c w * cylInvJac32 c w * (cylJac22 c w * cylJac23 c w * v22 +
              (cylJac22 c w * cylJac33 c w + cylJac23 c w * cylJac32 c w) * v23 +
              cylJac32 c w * cylJac33 c w * v33) +
            (cylInvJac32 c w) ^ 2 * ((cylJac23 c w) ^ 2 * v22 +
              2 * cylJac23 c w * cylJac33 c w * v23 + (cylJac33 c w) ^ 2 * v33) := by ring
        _ = 0 := by rw [z22, z23, z33]; ring
    · calc v23 = ((cylJac22 c w * cylInvJac22 c w + cylJac23 c w * cylInvJac32 c w) *
              (cylJac32 c w * cylInvJac23 c w + cylJac33 c w * cylInvJac33 c w) +
            (cylJac22 c w * cylInvJac23 c w + cylJac23 c w * cylInvJac33 c w) *
              (cylJac32 c w * cylInvJac22 c w + cylJac33 c w * cylInvJac32 c w)) * v23 +
            (cylJac22 c w * cylInvJac22 c w + cylJac23 c w * cylInvJac32 c w) *
              (cylJac22 c w * cylInvJac23 c w + cylJac23 c w * cylInvJac33 c w) * v22 +
            (cylJac32 c w * cylInvJac22 c w + cylJac33 c w * cylInvJac32 c w) *
              (cylJac32 c w * cylInvJac23 c w + cylJac33 c w * cylInvJac33 c w) * v33 := by
              rw [m1, m2, m3, m4]; ring
        _ = cylInvJac22 c w * cylInvJac23 c w * ((cylJac22 c w) ^ 2 * v22 +
              2 * cylJac22 c w * cylJac32 c w * v23 + (cylJac32 c w) ^ 2 * v33) +
            (cylInvJac22 c w * cylInvJac33 c w + cylInvJac23 c w * cylInvJac32 c w) *
              (cylJac22 c w * cylJac23 c w * v22 +
                (cylJac22 c w * cylJac33 c w + cylJac23 c w * cylJac32 c w) * v23 +
                cylJac32 c w * cylJac33 c w * v33) +
            cylInvJac32 c w * cylInvJac33 c w * ((cylJac23 c w) ^ 2 * v22 +
              2 * cylJac23 c w * cylJac33 c w * v23 + (cylJac33 c w) ^ 2 * v33) := by ring
        _ = 0 := by rw [z22, z23, z33]; ring
    · calc v33 = (cylJac22 c w * cylInvJac23 c w + cylJac23 c w * cylInvJac33 c w) ^ 2 * v22 +
            2 * (cylJac22 c w * cylInvJac23 c w + cylJac23 c w * cylInvJac33 c w) *
              (cylJac32 c w * cylInvJac23 c w + cylJac33 c w * cylInvJac33 c w) * v23 +
            (cylJac32 c w * cylInvJac23 c w + cylJac33 c w * cylInvJac33 c w) ^ 2 * v33 := by
              rw [m2, m4]; ring
        _ = (cylInvJac23 c w) ^ 2 * ((cylJac22 c w) ^ 2 * v22 +
              2 * cylJac22 c w * cylJac32 c w * v23 + (cylJac32 c w) ^ 2 * v33) +
            2 * cylInvJac23 c w * cylInvJac33 c w * (cylJac22 c w * cylJac23 c w * v22 +
              (cylJac22 c w * cylJac33 c w + cylJac23 c w * cylJac32 c w) * v23 +
              cylJac32 c w * cylJac33 c w * v33) +
            (cylInvJac33 c w) ^ 2 * ((cylJac23 c w) ^ 2 * v22 +
              2 * cylJac23 c w * cylJac33 c w * v23 + (cylJac33 c w) ^ 2 * v33) := by ring
        _ = 0 := by rw [z22, z23, z33]; ring
  intro p _
  by_cases hp : normSq2 p = 0
  · have hp_eq : p = (0, 0) := by
      rcases p with ⟨x, y⟩; unfold normSq2 at hp
      ext <;> dsimp <;> nlinarith [sq_nonneg x, sq_nonneg y]
    subst hp_eq
    have hcd : ContDiff ℝ smoothOrder F22 ∧ ContDiff ℝ smoothOrder F23 ∧
        ContDiff ℝ smoothOrder F33 := by
      have hcdH := fun a d => (H a d).smooth c
      have hw : ContDiff ℝ smoothOrder (fun q : Pt2 => 16 / (1 + normSq2 q) ^ 4) :=
        contDiff_const.div ((contDiff_const.add contDiff_normSq2_smooth).pow 4)
          fun q => pow_ne_zero 4 (one_add_normSq2_ne_zero q)
      exact ⟨hw.mul (ContDiff.sum fun a _ => ContDiff.sum fun d _ =>
          ((contDiff_killVecX c a).mul (contDiff_killVecX c d)).mul (hcdH a d)),
        hw.mul (ContDiff.sum fun a _ => ContDiff.sum fun d _ =>
          (contDiff_const.mul (((contDiff_killVecX c a).mul (contDiff_killVecY c d)).add
            ((contDiff_killVecY c a).mul (contDiff_killVecX c d)))).mul (hcdH a d)),
        hw.mul (ContDiff.sum fun a _ => ContDiff.sum fun d _ =>
          ((contDiff_killVecY c a).mul (contDiff_killVecY c d)).mul (hcdH a d))⟩
    let seq : ℕ → Pt2 := fun n => (1 / ((n : ℝ) + 1), 0)
    have hseq_ne : ∀ n : ℕ, normSq2 (seq n) ≠ 0 := fun n => by
      dsimp [seq, normSq2]
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      positivity
    have htend : Tendsto seq atTop (𝓝 ((0 : ℝ), (0 : ℝ))) :=
      Tendsto.prodMk_nhds tendsto_one_div_add_atTop_nhds_zero_nat tendsto_const_nhds
    have hz_seq : ∀ n : ℕ, F22 (seq n) = 0 ∧ F23 (seq n) = 0 ∧ F33 (seq n) = 0 :=
      fun n => hne_zero_pt (seq n) (hseq_ne n)
    have h0_22 : F22 ∘ seq = fun _ : ℕ => (0 : ℝ) := funext fun n => (hz_seq n).1
    have h0_23 : F23 ∘ seq = fun _ : ℕ => (0 : ℝ) := funext fun n => (hz_seq n).2.1
    have h0_33 : F33 ∘ seq = fun _ : ℕ => (0 : ℝ) := funext fun n => (hz_seq n).2.2
    refine ⟨?_, ?_, ?_⟩
    · exact tendsto_nhds_unique (hcd.1.continuous.continuousAt.tendsto.comp htend)
        (h0_22.symm ▸ (tendsto_const_nhds (f := atTop) (x := (0 : ℝ))))
    · exact tendsto_nhds_unique (hcd.2.1.continuous.continuousAt.tendsto.comp htend)
        (h0_23.symm ▸ (tendsto_const_nhds (f := atTop) (x := (0 : ℝ))))
    · exact tendsto_nhds_unique (hcd.2.2.continuous.continuousAt.tendsto.comp htend)
        (h0_33.symm ▸ (tendsto_const_nhds (f := atTop) (x := (0 : ℝ))))
  · exact hne_zero_pt p hp

private lemma disk4_zero_of_cylPullOmega_zero (ω_in : SmoothSphereFn)
    (hω : ∀ z ∈ Set.Ioo (-1 : ℝ) 1, ∀ φ : ℝ, cylPullOmega ω_in true (mkVec4 0 1 z φ) = 0) :
    ∀ (c : Bool), ∀ p ∈ stereoDisk2 4, ω_in.chart c p = 0 := by
  intro c
  have hne_zero_pt : ∀ p : Pt2, normSq2 p ≠ 0 → ω_in.chart c p = 0 := by
    intro p hp_ne
    have hu_pos : 0 < normSq2 p := lt_of_le_of_ne (normSq2_nonneg p) (Ne.symm hp_ne)
    set u := normSq2 p with hu_def
    set r := Real.sqrt u with hr_def
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hu_pos
    have hr_ne : r ≠ 0 := hr_pos.ne'
    have hr_sq : r ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
      rw [hr_def, Real.sq_sqrt hu_pos.le, hu_def, normSq2]
    have hxr_le : |p.1 / r| ≤ 1 := by
      rw [abs_div, abs_of_pos hr_pos, div_le_one hr_pos, hr_def]
      refine Real.abs_le_sqrt ?_
      rw [hu_def, normSq2]; nlinarith [sq_nonneg p.2]
    have hxr_bounds := abs_le.mp hxr_le
    let θ := Real.arccos (p.1 / r)
    let φ := if 0 ≤ p.2 then θ else -θ
    have hcos_φ : Real.cos φ = p.1 / r := by
      dsimp [φ]; split_ifs <;> simp [θ, Real.cos_arccos hxr_bounds.1 hxr_bounds.2]
    have hsin_θ : Real.sin θ = |p.2| / r := by
      dsimp [θ]; rw [Real.sin_arccos]
      have h1 : 1 - (p.1 / r) ^ 2 = (p.2 / r) ^ 2 := by field_simp [hr_ne]; linarith [hr_sq]
      rw [h1, Real.sqrt_sq_eq_abs, abs_div, abs_of_pos hr_pos]
    have hsin_φ : Real.sin φ = p.2 / r := by
      dsimp [φ]; split_ifs with hy
      · rw [hsin_θ, abs_of_nonneg hy]
      · push Not at hy; rw [Real.sin_neg, hsin_θ, abs_of_neg hy]; ring
    let z := poleSign c * (1 - u) / (1 + u)
    have h1pu_pos : 0 < 1 + u := by linarith
    have hz_abs : |z| < 1 := by
      dsimp [z]
      have hε : |poleSign c| = 1 := by cases c <;> simp [poleSign]
      rw [abs_div, abs_mul, hε, one_mul, abs_of_pos h1pu_pos, div_lt_one h1pu_pos, abs_lt]
      exact ⟨by linarith, by linarith⟩
    have hρ_eq : cylRho c z = r := by
      unfold cylRho
      have hε2 : poleSign c ^ 2 = 1 := by cases c <;> simp [poleSign]
      have hquot : (1 - poleSign c * z) / (1 + poleSign c * z) = u := by
        dsimp [z]; field_simp [h1pu_pos.ne']; rw [hε2]; ring
      rw [hquot]
    let w := mkVec4 0 1 z φ
    have hw_band : |w 2| < 1 := by simpa [w] using hz_abs
    have hsx_pt : ((cylToStereo4 c w) 2, (cylToStereo4 c w) 3) = p := by
      ext
      · change cylRho c z * Real.cos φ = p.1; rw [hρ_eq, hcos_φ]; field_simp [hr_ne]
      · change cylRho c z * Real.sin φ = p.2; rw [hρ_eq, hsin_φ]; field_simp [hr_ne]
    have hpt_ne : normSq2 ((cylToStereo4 true w) 2, (cylToStereo4 true w) 3) ≠ 0 :=
      (cylJac_false_eq_stereoJac_true hw_band).1
    have htr_pt := (cylJac_false_eq_stereoJac_true hw_band).2.1
    have ecω : cylPullOmega ω_in c w = cylPullOmega ω_in true w := by
      cases c
      · unfold cylPullOmega; rw [← htr_pt]; exact ω_in.transition _ hpt_ne
      · rfl
    have zω : cylPullOmega ω_in c w = 0 := ecω.trans (hω z (abs_lt.mp hz_abs) φ)
    unfold cylPullOmega at zω
    rwa [hsx_pt] at zω
  intro p _
  by_cases hp : normSq2 p = 0
  · have hp_eq : p = (0, 0) := by
      rcases p with ⟨x, y⟩; unfold normSq2 at hp
      ext <;> dsimp <;> nlinarith [sq_nonneg x, sq_nonneg y]
    subst hp_eq
    let seq : ℕ → Pt2 := fun n => (1 / ((n : ℝ) + 1), 0)
    have hseq_ne : ∀ n : ℕ, normSq2 (seq n) ≠ 0 := fun n => by
      dsimp [seq, normSq2]
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      positivity
    have htend : Tendsto seq atTop (𝓝 ((0 : ℝ), (0 : ℝ))) :=
      Tendsto.prodMk_nhds tendsto_one_div_add_atTop_nhds_zero_nat tendsto_const_nhds
    have h0_ω : (ω_in.chart c) ∘ seq = fun _ : ℕ => (0 : ℝ) :=
      funext fun n => hne_zero_pt (seq n) (hseq_ne n)
    exact tendsto_nhds_unique (((ω_in.smooth c).continuous.continuousAt).tendsto.comp htend)
      (h0_ω.symm ▸ (tendsto_const_nhds (f := atTop) (x := (0 : ℝ))))
  · exact hne_zero_pt p hp

/-- Purely algebraic helper avoiding unfolding large jet expressions inside `ring`/`field_simp`. -/
private lemma cylPullSym_tracefree_alg
    {j22 j23 j32 j33 g0 g1 g2 ng0 ng2 f0 f1 f2 tr r0 r1 r2 : ℝ}
    (hg0 : j22 ^ 2 * g0 + 2 * j22 * j32 * g1 + j32 ^ 2 * g2 = ng0)
    (hg1 : j22 * j23 * g0 + (j22 * j33 + j23 * j32) * g1 + j32 * j33 * g2 = 0)
    (hg2 : j23 ^ 2 * g0 + 2 * j23 * j33 * g1 + j33 ^ 2 * g2 = ng2)
    (hng0 : ng0 ≠ 0) (hng2 : ng2 ≠ 0)
    (hf0 : f0 - (1 / 2 : ℝ) * tr * g0 = 0)
    (hf1 : f1 - (1 / 2 : ℝ) * tr * g1 = 0)
    (hf2 : f2 - (1 / 2 : ℝ) * tr * g2 = 0)
    (hr0 : r0 = j22 ^ 2 * f0 + 2 * j22 * j32 * f1 + j32 ^ 2 * f2)
    (hr1 : r1 = j22 * j23 * f0 + (j22 * j33 + j23 * j32) * f1 + j32 * j33 * f2)
    (hr2 : r2 = j23 ^ 2 * f0 + 2 * j23 * j33 * f1 + j33 ^ 2 * f2) :
    ng0⁻¹ * r0 - ng2⁻¹ * r2 = 0 ∧ r1 = 0 := by
  have e0 : f0 = (1 / 2 : ℝ) * tr * g0 := sub_eq_zero.mp hf0
  have e1 : f1 = (1 / 2 : ℝ) * tr * g1 := sub_eq_zero.mp hf1
  have e2 : f2 = (1 / 2 : ℝ) * tr * g2 := sub_eq_zero.mp hf2
  have s0 : r0 = (1 / 2 : ℝ) * tr * ng0 := by
    rw [hr0, e0, e1, e2, ← hg0]; ring
  have s1 : r1 = 0 := by
    rw [hr1, e0, e1, e2]; linear_combination ((1 / 2 : ℝ) * tr) * hg1
  have s2 : r2 = (1 / 2 : ℝ) * tr * ng2 := by
    rw [hr2, e0, e1, e2, ← hg2]; ring
  refine ⟨?_, s1⟩
  rw [s0, s2]; field_simp [hng0, hng2]; ring

/-- Cylindrical initial Stage-0 perturbations and Stage-2/Stage-5 RHS extractors on `cylUnitKerrVacJet b`. -/
def cylPSubInitJet (b : ℝ) (Hc22 Hc23 Hc33 : Vec4 → ℝ) : DoubleNullJetData4 :=
  { zeroJetData4 with
    g22 := fun z => unitKerrKappa b * kerrExpWeight b (-2) z * Hc22 z
    g23 := fun z => unitKerrKappa b * kerrExpWeight b (-2) z * Hc23 z
    g33 := fun z => unitKerrKappa b * kerrExpWeight b (-2) z * Hc33 z }

def cylQShearSym2InitJet (b : ℝ) (Hc22 Hc23 Hc33 : Vec4 → ℝ) : DoubleNullJetData4 :=
  { zeroJetData4 with
    g22 := fun z => kerrExpWeight b (-1) z * Hc22 z
    g23 := fun z => kerrExpWeight b (-1) z * Hc23 z
    g33 := fun z => kerrExpWeight b (-1) z * Hc33 z }

def cylQShearOmegaInitJet (b : ℝ) (ωc : Vec4 → ℝ) : DoubleNullJetData4 :=
  { zeroJetData4 with
    Ω₀ := fun z => (1 / 2 : ℝ) * kerrExpWeight b (-1 / 2) z * ωc z }

def cylF5RHS (b : ℝ) (δJ₀ : DoubleNullJetData4) (z : Vec4) (i : Fin 3) : ℝ :=
  let J_C := cylUnitKerrVacJet b
  genLinStage5SymRHS J_C
    (genLinStage4Step J_C
      (genLinStage3Step (-unitKerrKappa b) J_C
        (genLinStage2Step (-unitKerrKappa b) J_C
          (genLinStage1Step (-2 * unitKerrKappa b) J_C δJ₀)))) z i

def cylF2RHS (b : ℝ) (δJ₀ : DoubleNullJetData4) (z : Vec4) (i : Fin 3) : ℝ :=
  let J_C := cylUnitKerrVacJet b
  genLinStage2RHS J_C (genLinStage1Step (-unitKerrKappa b) J_C δJ₀) z i

/-- **Global Chart-Independent Cylindrical PDE Reduction of `ker (subextremalPSubCLM)`**:
Every `x ∈ ker (subextremalPSubCLM b hb s)` lifts to smooth `halfTurn2`-even potentials `f₁, f₂`
(`⊥ {1, ω₂}`) whose global cylindrical horizon shear `(Hc22, Hc23, Hc33)` is `π`-periodic in `φ`,
`cylKerrG`-tracefree, and satisfies the tracefree cylindrical Stage-5 equation across all
`(z, φ) ∈ (-1, 1) × ℝ`; and vanishing of `(Hc22, Hc23)` on `(-1, 1) × ℝ` implies `x = 0`. -/
theorem ker_subextremalPSubCLM_cylindrical (b : ℝ) (hb : |b| < 1) (s : ℕ)
    (x : SphereEvenL2H (s + 8) × SphereEvenL2H (s + 8))
    (hx : subextremalPSubCLM b hb s x = 0) :
    ∃ (f₁ f₂ : SmoothSphereFn),
      SmoothSphereFn.halfTurnLinear f₁ = f₁ ∧
      SmoothSphereFn.halfTurnLinear f₂ = f₂ ∧
      l2PairOneCLM 0 (smoothToSphereH 0 f₁) = 0 ∧
      l2PairOmega2CLM 0 (smoothToSphereH 0 f₁) = 0 ∧
      l2PairOneCLM 0 (smoothToSphereH 0 f₂) = 0 ∧
      l2PairOmega2CLM 0 (smoothToSphereH 0 f₂) = 0 ∧
      let H₂ := unifPullSym2Smooth b (roundSpin2SynthSmooth f₁ f₂)
      let Hc22 := cylPullH22 H₂ true
      let Hc23 := cylPullH23 H₂ true
      let Hc33 := cylPullH33 H₂ true
      let δJ₀ := cylPSubInitJet b Hc22 Hc23 Hc33
      (∀ w : Vec4,
        Hc22 (w + Real.pi • basisVec4 3) = Hc22 w ∧
        Hc23 (w + Real.pi • basisVec4 3) = Hc23 w ∧
        Hc33 (w + Real.pi • basisVec4 3) = Hc33 w) ∧
      (∀ w : Vec4, |w 2| < 1 →
        cylKerrG33_1D b (w 2) * Hc22 w + cylKerrG22_1D b (w 2) * Hc33 w = 0) ∧
      (∀ z ∈ Set.Ioo (-1 : ℝ) 1, ∀ φ : ℝ,
        let w := mkVec4 0 1 z φ
        (cylKerrG22_1D b z)⁻¹ * cylF5RHS b δJ₀ w 0 -
          (cylKerrG33_1D b z)⁻¹ * cylF5RHS b δJ₀ w 2 = 0 ∧
        cylF5RHS b δJ₀ w 1 = 0) ∧
      ((∀ z ∈ Set.Ioo (-1 : ℝ) 1, ∀ φ : ℝ,
          Hc22 (mkVec4 0 1 z φ) = 0 ∧ Hc23 (mkVec4 0 1 z φ) = 0) → x = 0) := by
  obtain ⟨f₁, f₂, hf₁, hf₂, ho1, hw1, ho2, hw2, _, _, hH_ht, hH_tr, hpt, hinj⟩ :=
    ker_subextremalPSubCLM_pointwise b hb s x hx
  let H₂ := unifPullSym2Smooth b (roundSpin2SynthSmooth f₁ f₂)
  let H22 := fun c => planar22OfKilling c (fun a d => (H₂ a d).chart c)
  let H23 := fun c => planar23OfKilling c (fun a d => (H₂ a d).chart c)
  let H33 := fun c => planar33OfKilling c (fun a d => (H₂ a d).chart c)
  let Hc22 := cylPullH22 H₂ true
  let Hc23 := cylPullH23 H₂ true
  let Hc33 := cylPullH33 H₂ true
  let δJ₀ := cylPSubInitJet b Hc22 Hc23 Hc33
  refine ⟨f₁, f₂, hf₁, hf₂, ho1, hw1, ho2, hw2, ?_, ?_, ?_, ?_⟩
  · intro w
    obtain ⟨e1, e2, e3, _⟩ := cylPullH_and_omega_add_pi H₂ (thetaConfInvSmooth b) true
      (hH_ht true)
      (fun p => by
        change (thetaConfFactor b (halfTurn2 p))⁻¹ = (thetaConfFactor b p)⁻¹
        have hn : normSq2 (halfTurn2 p) = normSq2 p := by unfold halfTurn2 normSq2; dsimp; ring
        have htf : normSq2 (thetaFwd b (halfTurn2 p)) = normSq2 (thetaFwd b p) := by
          rw [thetaFwd_halfTurn2]; unfold halfTurn2 normSq2; dsimp; ring
        have hW : unitKerrW b (halfTurn2 p) = unitKerrW b p := by
          unfold unitKerrW; rw [hn]
        unfold thetaConfFactor; rw [hn, htf, hW]) w
    exact ⟨e1, e2, e3⟩
  · intro w hw; exact cylPullH_tracefree_on_band b hb H₂ true (hH_tr true) hw
  · intro z hz φ
    let c : Bool := decide (0 < z)
    let w := mkVec4 0 1 z φ
    have hw_slab : w ∈ cylSlab4 c := by
      unfold cylSlab4
      by_cases hpos : 0 < z
      · simp only [c, hpos, decide_true, ↓reduceIte, Set.mem_ofPred, w, mkVec4_one, mkVec4_two]
        exact ⟨by norm_num, by norm_num, by linarith, hz.2⟩
      · simp only [c, hpos, decide_false, Bool.false_eq_true, ↓reduceIte, Set.mem_ofPred,
          w, mkVec4_one, mkVec4_two]
        exact ⟨by norm_num, by norm_num, hz.1, by linarith⟩
    have hw_band : |w 2| < 1 := cylSlab4_sub_band c hw_slab
    have hbg := cylPullback_unitKerrVacJet_eq_on b hb c
    have hH_cd_c :
        ContDiff ℝ smoothOrder (H22 c) ∧
        ContDiff ℝ smoothOrder (H23 c) ∧
        ContDiff ℝ smoothOrder (H33 c) := by
      have hcd := fun a d => (H₂ a d).smooth c
      have hwt : ContDiff ℝ smoothOrder (fun q : Pt2 => 16 / (1 + normSq2 q) ^ 4) :=
        contDiff_const.div ((contDiff_const.add contDiff_normSq2_smooth).pow 4)
          fun q => pow_ne_zero 4 (one_add_normSq2_ne_zero q)
      exact ⟨hwt.mul (ContDiff.sum fun a _ => ContDiff.sum fun d _ =>
          ((contDiff_killVecX c a).mul (contDiff_killVecX c d)).mul (hcd a d)),
        hwt.mul (ContDiff.sum fun a _ => ContDiff.sum fun d _ =>
          (contDiff_const.mul (((contDiff_killVecX c a).mul (contDiff_killVecY c d)).add
            ((contDiff_killVecY c a).mul (contDiff_killVecX c d)))).mul (hcd a d)),
        hwt.mul (ContDiff.sum fun a _ => ContDiff.sum fun d _ =>
          ((contDiff_killVecY c a).mul (contDiff_killVecY c d)).mul (hcd a d))⟩
    let δJS₀ := pSubInitJet b (H22 c) (H23 c) (H33 c)
    have hS0 : JetSmoothOn4 δJS₀ :=
      jetFamilySmoothOn4_pSub b
        (F22 := fun _ => H22 c) (F23 := fun _ => H23 c) (F33 := fun _ => H33 c)
        (hH_cd_c.1.comp contDiff_snd) (hH_cd_c.2.1.comp contDiff_snd)
        (hH_cd_c.2.2.comp contDiff_snd)
    have heq0 : JetDataEqOn4 (cylSlab4 c) δJ₀ (cylPullbackJetData4 c δJS₀) := by
      intro u hu
      have hub : |u 2| < 1 := cylSlab4_sub_band c hu
      obtain ⟨ec22, ec23, ec33, _⟩ := cylPullH_eq_true_on_band H₂ (thetaConfInvSmooth b) c hub
      have hk_eq : kerrExpWeight b (-2) (cylToStereo4 c u) = kerrExpWeight b (-2) u := by
        simp [kerrExpWeight, cylToStereo4]
      have hz0 : cylPullVec2 c (fun _ => 0) (fun _ => 0) u = 0 := by simp [cylPullVec2]
      have hz1 : cylPullVec3 c (fun _ => 0) (fun _ => 0) u = 0 := by simp [cylPullVec3]
      have hs0 : cylPullSym22 c (fun _ => 0) (fun _ => 0) (fun _ => 0) u = 0 := by simp [cylPullSym22]
      have hs1 : cylPullSym23 c (fun _ => 0) (fun _ => 0) (fun _ => 0) u = 0 := by simp [cylPullSym23]
      have hs2 : cylPullSym33 c (fun _ => 0) (fun _ => 0) (fun _ => 0) u = 0 := by simp [cylPullSym33]
      refine ⟨rfl, ?_, ?_, ?_, hz0.symm, hz1.symm, hs0.symm, hs1.symm, hs2.symm, rfl,
        hz0.symm, hz1.symm, hs0.symm, hs1.symm, hs2.symm, rfl, hz0.symm, hz1.symm, rfl⟩
      · change unitKerrKappa b * kerrExpWeight b (-2) u * cylPullH22 H₂ true u =
          cylPullSym22 c δJS₀.g22 δJS₀.g23 δJS₀.g33 u
        rw [← ec22]
        unfold cylPullH22 cylPullSym22; dsimp only [δJS₀, pSubInitJet, H22, H23, H33]
        rw [hk_eq]; ring
      · change unitKerrKappa b * kerrExpWeight b (-2) u * cylPullH23 H₂ true u =
          cylPullSym23 c δJS₀.g22 δJS₀.g23 δJS₀.g33 u
        rw [← ec23]
        unfold cylPullH23 cylPullSym23; dsimp only [δJS₀, pSubInitJet, H22, H23, H33]
        rw [hk_eq]; ring
      · change unitKerrKappa b * kerrExpWeight b (-2) u * cylPullH33 H₂ true u =
          cylPullSym33 c δJS₀.g22 δJS₀.g23 δJS₀.g33 u
        rw [← ec33]
        unfold cylPullH33 cylPullSym33; dsimp only [δJS₀, pSubInitJet, H22, H23, H33]
        rw [hk_eq]; ring
    have heq1 := (linStages_cylPullback_on (-2 * unitKerrKappa b) b hb c hS0 hbg heq0).1
    have hS1 := jetSmoothOn4_linStage1Step (-2 * unitKerrKappa b) b hb c hS0
    have heq2 := (linStages_cylPullback_on (-unitKerrKappa b) b hb c hS1 hbg heq1).2.2.1
    have hS2 := jetSmoothOn4_linStage2Step b hb c hS1
    have heq3 := (linStages_cylPullback_on (-unitKerrKappa b) b hb c hS2 hbg heq2).2.2.2.1
    have hS3 := jetSmoothOn4_linStage3Step b hb c hS2
    have heq4 := (linStages_cylPullback_on (-unitKerrKappa b) b hb c hS3 hbg heq3).2.2.2.2.1
    have hS4 := jetSmoothOn4_linStage4Step b hb c hS3
    obtain ⟨r5_0, r5_1, r5_2⟩ :=
      (linStages_cylPullback_on (-unitKerrKappa b) b hb c hS4 hbg heq4).2.2.2.2.2 w hw_slab
    let p : Pt2 := ((cylToStereo4 c w) 2, (cylToStereo4 c w) 3)
    have hsw : cylToStereo4 c w = slicePt4 p := by
      ext i; fin_cases i <;> simp [cylToStereo4, slicePt4, p, w]
    have hp_disk : p ∈ stereoDisk2 4 := (mapsTo_cylToStereo4_cylSlab4 c hw_slab).2
    obtain ⟨hF0, hF1, hF2⟩ := hpt c p hp_disk
    obtain ⟨_, eg22, eg23, eg33⟩ := cylPullback_unitKerrVacJet_stage0_on b hb c hw_band
    obtain ⟨ug22, ug23, ug33⟩ := unitKerrSlice_collarG_eq b (le_of_lt hb) c (slicePt4 p)
    have hJS_g22 : (unitKerrVacJet b hb c).g22 (cylToStereo4 c w) = unitKerrHorG22 b p := by
      rw [hsw]; exact ug22
    have hJS_g23 : (unitKerrVacJet b hb c).g23 (cylToStereo4 c w) = unitKerrHorG23 b p := by
      rw [hsw]; exact ug23
    have hJS_g33 : (unitKerrVacJet b hb c).g33 (cylToStereo4 c w) = unitKerrHorG33 b p := by
      rw [hsw]; exact ug33
    have hw2_eq : w 2 = z := by simp [w]
    have hgN0 : (cylJac22 c w) ^ 2 * unitKerrHorG22 b p +
        2 * cylJac22 c w * cylJac32 c w * unitKerrHorG23 b p +
        (cylJac32 c w) ^ 2 * unitKerrHorG33 b p = cylKerrG22_1D b z := by
      have h := eg22.symm
      change cylPullSym22 c (unitKerrVacJet b hb c).g22 (unitKerrVacJet b hb c).g23
        (unitKerrVacJet b hb c).g33 w = cylKerrG22_1D b (w 2) at h
      unfold cylPullSym22 at h; dsimp only at h
      rwa [hJS_g22, hJS_g23, hJS_g33, hw2_eq] at h
    have hgN1 : cylJac22 c w * cylJac23 c w * unitKerrHorG22 b p +
        (cylJac22 c w * cylJac33 c w + cylJac23 c w * cylJac32 c w) * unitKerrHorG23 b p +
        cylJac32 c w * cylJac33 c w * unitKerrHorG33 b p = 0 := by
      have h := eg23.symm
      change cylPullSym23 c (unitKerrVacJet b hb c).g22 (unitKerrVacJet b hb c).g23
        (unitKerrVacJet b hb c).g33 w = 0 at h
      unfold cylPullSym23 at h; dsimp only at h
      rwa [hJS_g22, hJS_g23, hJS_g33] at h
    have hgN2 : (cylJac23 c w) ^ 2 * unitKerrHorG22 b p +
        2 * cylJac23 c w * cylJac33 c w * unitKerrHorG23 b p +
        (cylJac33 c w) ^ 2 * unitKerrHorG33 b p = cylKerrG33_1D b z := by
      have h := eg33.symm
      change cylPullSym33 c (unitKerrVacJet b hb c).g22 (unitKerrVacJet b hb c).g23
        (unitKerrVacJet b hb c).g33 w = cylKerrG33_1D b (w 2) at h
      unfold cylPullSym33 at h; dsimp only at h
      rwa [hJS_g22, hJS_g23, hJS_g33, hw2_eq] at h
    have h1mz2 : 0 < 1 - z ^ 2 := by nlinarith [hz.1, hz.2]
    have hg22_ne : cylKerrG22_1D b z ≠ 0 := ne_of_gt (by unfold cylKerrG22_1D; positivity)
    have hg33_ne : cylKerrG33_1D b z ≠ 0 := ne_of_gt (by unfold cylKerrG33_1D; positivity)
    have hr0 : cylF5RHS b δJ₀ w 0 =
        (cylJac22 c w) ^ 2 * kerrF5Pointwise b hb c (H22 c) (H23 c) (H33 c) 0 p +
          2 * cylJac22 c w * cylJac32 c w * kerrF5Pointwise b hb c (H22 c) (H23 c) (H33 c) 1 p +
          (cylJac32 c w) ^ 2 * kerrF5Pointwise b hb c (H22 c) (H23 c) (H33 c) 2 p := by
      unfold cylF5RHS; rw [r5_0]; unfold cylPullSym22; dsimp only; rw [hsw]; rfl
    have hr1 : cylF5RHS b δJ₀ w 1 =
        cylJac22 c w * cylJac23 c w * kerrF5Pointwise b hb c (H22 c) (H23 c) (H33 c) 0 p +
          (cylJac22 c w * cylJac33 c w + cylJac23 c w * cylJac32 c w) *
            kerrF5Pointwise b hb c (H22 c) (H23 c) (H33 c) 1 p +
          cylJac32 c w * cylJac33 c w * kerrF5Pointwise b hb c (H22 c) (H23 c) (H33 c) 2 p := by
      unfold cylF5RHS; rw [r5_1]; unfold cylPullSym23; dsimp only; rw [hsw]; rfl
    have hr2 : cylF5RHS b δJ₀ w 2 =
        (cylJac23 c w) ^ 2 * kerrF5Pointwise b hb c (H22 c) (H23 c) (H33 c) 0 p +
          2 * cylJac23 c w * cylJac33 c w * kerrF5Pointwise b hb c (H22 c) (H23 c) (H33 c) 1 p +
          (cylJac33 c w) ^ 2 * kerrF5Pointwise b hb c (H22 c) (H23 c) (H33 c) 2 p := by
      unfold cylF5RHS; rw [r5_2]; unfold cylPullSym33; dsimp only; rw [hsw]; rfl
    exact cylPullSym_tracefree_alg hgN0 hgN1 hgN2 hg22_ne hg33_ne hF0 hF1 hF2 hr0 hr1 hr2
  · intro hzero
    refine hinj (disk4_zero_of_cylPullH_zero H₂
      (fun z hz φ => (hzero z hz φ).1)
      (fun z hz φ => (hzero z hz φ).2)
      (fun z hz φ => ?_))
    have hw_band : |(mkVec4 0 1 z φ) 2| < 1 := by
      simpa [mkVec4_two, abs_lt] using hz
    have htr_z := cylPullH_tracefree_on_band b hb H₂ true (hH_tr true) hw_band
    simp only [mkVec4_two] at htr_z
    rw [(hzero z hz φ).1, mul_zero, zero_add] at htr_z
    have h1mz2 : 0 < 1 - z ^ 2 := by nlinarith [hz.1, hz.2]
    have hg22_ne : cylKerrG22_1D b z ≠ 0 := ne_of_gt (by unfold cylKerrG22_1D; positivity)
    exact (mul_eq_zero.mp htr_z).resolve_left hg22_ne

/-- **Global Chart-Independent Cylindrical PDE Reduction of `ker (subextremalQShearCLM)`**:
Every `x ∈ ker (subextremalQShearCLM b hb s)` lifts to smooth `halfTurn2`-even potentials
`f₁, f₂, g₀` (`f₁, f₂ ⊥ {1, ω₂}`) whose global cylindrical horizon data `(Hc22, Hc23, Hc33, ωc)`
is `π`-periodic in `φ`, `cylKerrG`-tracefree, and satisfies `cylF2Sym2 + cylF2Omega = 0` across all
`(z, φ) ∈ (-1, 1) × ℝ`; and vanishing of `(Hc22, Hc23, ωc)` on `(-1, 1) × ℝ` implies `x = 0`. -/
theorem ker_subextremalQShearCLM_cylindrical (b : ℝ) (hb : |b| < 1) (s : ℕ)
    (x : (SphereEvenL2H (s + 6) × SphereEvenL2H (s + 6)) × SphereEvenH (s + 4))
    (hx : subextremalQShearCLM b hb s x = 0) :
    ∃ (f₁ f₂ g₀ : SmoothSphereFn),
      SmoothSphereFn.halfTurnLinear f₁ = f₁ ∧
      SmoothSphereFn.halfTurnLinear f₂ = f₂ ∧
      SmoothSphereFn.halfTurnLinear g₀ = g₀ ∧
      l2PairOneCLM 0 (smoothToSphereH 0 f₁) = 0 ∧
      l2PairOmega2CLM 0 (smoothToSphereH 0 f₁) = 0 ∧
      l2PairOneCLM 0 (smoothToSphereH 0 f₂) = 0 ∧
      l2PairOmega2CLM 0 (smoothToSphereH 0 f₂) = 0 ∧
      let H₁ := unifPullSym2Smooth b (roundSpin2SynthSmooth f₁ f₂)
      let ω_in := (2 : ℝ) • unifPullScalarSmooth b g₀
      let Hc22 := cylPullH22 H₁ true
      let Hc23 := cylPullH23 H₁ true
      let Hc33 := cylPullH33 H₁ true
      let ωc := cylPullOmega ω_in true
      (∀ w : Vec4,
        Hc22 (w + Real.pi • basisVec4 3) = Hc22 w ∧
        Hc23 (w + Real.pi • basisVec4 3) = Hc23 w ∧
        Hc33 (w + Real.pi • basisVec4 3) = Hc33 w ∧
        ωc (w + Real.pi • basisVec4 3) = ωc w) ∧
      (∀ w : Vec4, |w 2| < 1 →
        cylKerrG33_1D b (w 2) * Hc22 w + cylKerrG22_1D b (w 2) * Hc33 w = 0) ∧
      (∀ z ∈ Set.Ioo (-1 : ℝ) 1, ∀ (φ : ℝ) (i : Fin 3),
        let w := mkVec4 0 1 z φ
        cylF2RHS b (cylQShearSym2InitJet b Hc22 Hc23 Hc33) w i +
          cylF2RHS b (cylQShearOmegaInitJet b ωc) w i = 0) ∧
      ((∀ z ∈ Set.Ioo (-1 : ℝ) 1, ∀ φ : ℝ,
          Hc22 (mkVec4 0 1 z φ) = 0 ∧ Hc23 (mkVec4 0 1 z φ) = 0 ∧
            ωc (mkVec4 0 1 z φ) = 0) → x = 0) := by
  obtain ⟨f₁, f₂, g₀, hf₁, hf₂, hg₀, ho1, hw1, ho2, hw2, _, _, _, hH_ht, hH_tr, hpt, hinj⟩ :=
    ker_subextremalQShearCLM_pointwise b hb s x hx
  let H₁ := unifPullSym2Smooth b (roundSpin2SynthSmooth f₁ f₂)
  let ω_in := (2 : ℝ) • unifPullScalarSmooth b g₀
  let H22 := fun c => planar22OfKilling c (fun a d => (H₁ a d).chart c)
  let H23 := fun c => planar23OfKilling c (fun a d => (H₁ a d).chart c)
  let H33 := fun c => planar33OfKilling c (fun a d => (H₁ a d).chart c)
  let Hc22 := cylPullH22 H₁ true
  let Hc23 := cylPullH23 H₁ true
  let Hc33 := cylPullH33 H₁ true
  let ωc := cylPullOmega ω_in true
  refine ⟨f₁, f₂, g₀, hf₁, hf₂, hg₀, ho1, hw1, ho2, hw2, ?_, ?_, ?_, ?_⟩
  · intro w
    exact cylPullH_and_omega_add_pi H₁ ω_in true
      (fun p => ⟨(hH_ht true p).1, (hH_ht true p).2.1, (hH_ht true p).2.2.1⟩)
      (fun p => (hH_ht true p).2.2.2) w
  · intro w hw; exact cylPullH_tracefree_on_band b hb H₁ true (hH_tr true) hw
  · intro z hz φ i
    let c : Bool := decide (0 < z)
    let w := mkVec4 0 1 z φ
    have hw_slab : w ∈ cylSlab4 c := by
      unfold cylSlab4
      by_cases hpos : 0 < z
      · simp only [c, hpos, decide_true, ↓reduceIte, Set.mem_ofPred, w, mkVec4_one, mkVec4_two]
        exact ⟨by norm_num, by norm_num, by linarith, hz.2⟩
      · simp only [c, hpos, decide_false, Bool.false_eq_true, ↓reduceIte, Set.mem_ofPred,
          w, mkVec4_one, mkVec4_two]
        exact ⟨by norm_num, by norm_num, hz.1, by linarith⟩
    have hbg := cylPullback_unitKerrVacJet_eq_on b hb c
    have hH_cd_c :
        ContDiff ℝ smoothOrder (H22 c) ∧
        ContDiff ℝ smoothOrder (H23 c) ∧
        ContDiff ℝ smoothOrder (H33 c) := by
      have hcd := fun a d => (H₁ a d).smooth c
      have hwt : ContDiff ℝ smoothOrder (fun q : Pt2 => 16 / (1 + normSq2 q) ^ 4) :=
        contDiff_const.div ((contDiff_const.add contDiff_normSq2_smooth).pow 4)
          fun q => pow_ne_zero 4 (one_add_normSq2_ne_zero q)
      exact ⟨hwt.mul (ContDiff.sum fun a _ => ContDiff.sum fun d _ =>
          ((contDiff_killVecX c a).mul (contDiff_killVecX c d)).mul (hcd a d)),
        hwt.mul (ContDiff.sum fun a _ => ContDiff.sum fun d _ =>
          (contDiff_const.mul (((contDiff_killVecX c a).mul (contDiff_killVecY c d)).add
            ((contDiff_killVecY c a).mul (contDiff_killVecX c d)))).mul (hcd a d)),
        hwt.mul (ContDiff.sum fun a _ => ContDiff.sum fun d _ =>
          ((contDiff_killVecY c a).mul (contDiff_killVecY c d)).mul (hcd a d))⟩
    let δJS_s := qShearSym2InitJet b (H22 c) (H23 c) (H33 c)
    let δJS_o := qShearOmegaInitJet b (ω_in.chart c)
    have hSs0 : JetSmoothOn4 δJS_s :=
      jetFamilySmoothOn4_qShearSym2 b
        (F22 := fun _ => H22 c) (F23 := fun _ => H23 c) (F33 := fun _ => H33 c)
        (hH_cd_c.1.comp contDiff_snd) (hH_cd_c.2.1.comp contDiff_snd)
        (hH_cd_c.2.2.comp contDiff_snd)
    have hSo0 : JetSmoothOn4 δJS_o :=
      jetFamilySmoothOn4_qShearOmega b (Fω := fun _ => ω_in.chart c)
        ((ω_in.smooth c).comp contDiff_snd)
    have heq_s0 : JetDataEqOn4 (cylSlab4 c)
        (cylQShearSym2InitJet b Hc22 Hc23 Hc33) (cylPullbackJetData4 c δJS_s) := by
      intro u hu
      have hub : |u 2| < 1 := cylSlab4_sub_band c hu
      obtain ⟨ec22, ec23, ec33, _⟩ := cylPullH_eq_true_on_band H₁ ω_in c hub
      have hk_eq : kerrExpWeight b (-1) (cylToStereo4 c u) = kerrExpWeight b (-1) u := by
        simp [kerrExpWeight, cylToStereo4]
      have hz0 : cylPullVec2 c (fun _ => 0) (fun _ => 0) u = 0 := by simp [cylPullVec2]
      have hz1 : cylPullVec3 c (fun _ => 0) (fun _ => 0) u = 0 := by simp [cylPullVec3]
      have hs0 : cylPullSym22 c (fun _ => 0) (fun _ => 0) (fun _ => 0) u = 0 := by simp [cylPullSym22]
      have hs1 : cylPullSym23 c (fun _ => 0) (fun _ => 0) (fun _ => 0) u = 0 := by simp [cylPullSym23]
      have hs2 : cylPullSym33 c (fun _ => 0) (fun _ => 0) (fun _ => 0) u = 0 := by simp [cylPullSym33]
      refine ⟨rfl, ?_, ?_, ?_, hz0.symm, hz1.symm, hs0.symm, hs1.symm, hs2.symm, rfl,
        hz0.symm, hz1.symm, hs0.symm, hs1.symm, hs2.symm, rfl, hz0.symm, hz1.symm, rfl⟩
      · change kerrExpWeight b (-1) u * cylPullH22 H₁ true u =
          cylPullSym22 c δJS_s.g22 δJS_s.g23 δJS_s.g33 u
        rw [← ec22]
        unfold cylPullH22 cylPullSym22; dsimp only [δJS_s, qShearSym2InitJet, H22, H23, H33]
        rw [hk_eq]; ring
      · change kerrExpWeight b (-1) u * cylPullH23 H₁ true u =
          cylPullSym23 c δJS_s.g22 δJS_s.g23 δJS_s.g33 u
        rw [← ec23]
        unfold cylPullH23 cylPullSym23; dsimp only [δJS_s, qShearSym2InitJet, H22, H23, H33]
        rw [hk_eq]; ring
      · change kerrExpWeight b (-1) u * cylPullH33 H₁ true u =
          cylPullSym33 c δJS_s.g22 δJS_s.g23 δJS_s.g33 u
        rw [← ec33]
        unfold cylPullH33 cylPullSym33; dsimp only [δJS_s, qShearSym2InitJet, H22, H23, H33]
        rw [hk_eq]; ring
    have heq_o0 : JetDataEqOn4 (cylSlab4 c)
        (cylQShearOmegaInitJet b ωc) (cylPullbackJetData4 c δJS_o) := by
      intro u hu
      have hub : |u 2| < 1 := cylSlab4_sub_band c hu
      obtain ⟨_, _, _, ecω⟩ := cylPullH_eq_true_on_band H₁ ω_in c hub
      have hk_eq : kerrExpWeight b (-1 / 2) (cylToStereo4 c u) = kerrExpWeight b (-1 / 2) u := by
        simp [kerrExpWeight, cylToStereo4]
      have hz0 : cylPullVec2 c (fun _ => 0) (fun _ => 0) u = 0 := by simp [cylPullVec2]
      have hz1 : cylPullVec3 c (fun _ => 0) (fun _ => 0) u = 0 := by simp [cylPullVec3]
      have hs0 : cylPullSym22 c (fun _ => 0) (fun _ => 0) (fun _ => 0) u = 0 := by simp [cylPullSym22]
      have hs1 : cylPullSym23 c (fun _ => 0) (fun _ => 0) (fun _ => 0) u = 0 := by simp [cylPullSym23]
      have hs2 : cylPullSym33 c (fun _ => 0) (fun _ => 0) (fun _ => 0) u = 0 := by simp [cylPullSym33]
      refine ⟨?_, hs0.symm, hs1.symm, hs2.symm, hz0.symm, hz1.symm, hs0.symm, hs1.symm, hs2.symm,
        rfl, hz0.symm, hz1.symm, hs0.symm, hs1.symm, hs2.symm, rfl, hz0.symm, hz1.symm, rfl⟩
      change (1 / 2 : ℝ) * kerrExpWeight b (-1 / 2) u * cylPullOmega ω_in true u =
        δJS_o.Ω₀ (cylToStereo4 c u)
      rw [← ecω]
      unfold cylPullOmega; dsimp only [δJS_o, qShearOmegaInitJet]
      rw [hk_eq]
    have heq_s1 := (linStages_cylPullback_on (-unitKerrKappa b) b hb c hSs0 hbg heq_s0).1
    have hSs1 := jetSmoothOn4_linStage1Step (-unitKerrKappa b) b hb c hSs0
    obtain ⟨rs0, rs1, rs2⟩ :=
      (linStages_cylPullback_on (-unitKerrKappa b) b hb c hSs1 hbg heq_s1).2.1 w hw_slab
    have heq_o1 := (linStages_cylPullback_on (-unitKerrKappa b) b hb c hSo0 hbg heq_o0).1
    have hSo1 := jetSmoothOn4_linStage1Step (-unitKerrKappa b) b hb c hSo0
    obtain ⟨ro0, ro1, ro2⟩ :=
      (linStages_cylPullback_on (-unitKerrKappa b) b hb c hSo1 hbg heq_o1).2.1 w hw_slab
    let p : Pt2 := ((cylToStereo4 c w) 2, (cylToStereo4 c w) 3)
    have hsw : cylToStereo4 c w = slicePt4 p := by
      ext j; fin_cases j <;> simp [cylToStereo4, slicePt4, p, w]
    have hp_disk : p ∈ stereoDisk2 4 := (mapsTo_cylToStereo4_cylSlab4 c hw_slab).2
    have hpt0 := hpt c 0 p hp_disk
    have hpt1 := hpt c 1 p hp_disk
    have hpt2 := hpt c 2 p hp_disk
    generalize hs0_g : kerrF2Sym2Pointwise b hb c (H22 c) (H23 c) (H33 c) 0 p = fs0 at hpt0 ⊢
    generalize hs1_g : kerrF2Sym2Pointwise b hb c (H22 c) (H23 c) (H33 c) 1 p = fs1 at hpt1 ⊢
    generalize hs2_g : kerrF2Sym2Pointwise b hb c (H22 c) (H23 c) (H33 c) 2 p = fs2 at hpt2 ⊢
    generalize ho0_g : kerrF2OmegaPointwise b hb c (ω_in.chart c) 0 p = fo0 at hpt0 ⊢
    generalize ho1_g : kerrF2OmegaPointwise b hb c (ω_in.chart c) 1 p = fo1 at hpt1 ⊢
    generalize ho2_g : kerrF2OmegaPointwise b hb c (ω_in.chart c) 2 p = fo2 at hpt2 ⊢
    fin_cases i
    · unfold cylF2RHS; dsimp only [Fin.zero_eta, Fin.isValue]
      rw [rs0, ro0]; unfold cylPullSym22; dsimp only; rw [hsw]
      change ((cylJac22 c w) ^ 2 * kerrF2Sym2Pointwise b hb c (H22 c) (H23 c) (H33 c) 0 p +
          2 * cylJac22 c w * cylJac32 c w * kerrF2Sym2Pointwise b hb c (H22 c) (H23 c) (H33 c) 1 p +
          (cylJac32 c w) ^ 2 * kerrF2Sym2Pointwise b hb c (H22 c) (H23 c) (H33 c) 2 p) +
        ((cylJac22 c w) ^ 2 * kerrF2OmegaPointwise b hb c (ω_in.chart c) 0 p +
          2 * cylJac22 c w * cylJac32 c w * kerrF2OmegaPointwise b hb c (ω_in.chart c) 1 p +
          (cylJac32 c w) ^ 2 * kerrF2OmegaPointwise b hb c (ω_in.chart c) 2 p) = 0
      rw [hs0_g, hs1_g, hs2_g, ho0_g, ho1_g, ho2_g]
      linear_combination
        ((cylJac22 c w) ^ 2) * hpt0 +
        (2 * cylJac22 c w * cylJac32 c w) * hpt1 +
        ((cylJac32 c w) ^ 2) * hpt2
    · unfold cylF2RHS; dsimp only [Fin.mk_one, Fin.isValue]
      rw [rs1, ro1]; unfold cylPullSym23; dsimp only; rw [hsw]
      change (cylJac22 c w * cylJac23 c w * kerrF2Sym2Pointwise b hb c (H22 c) (H23 c) (H33 c) 0 p +
          (cylJac22 c w * cylJac33 c w + cylJac23 c w * cylJac32 c w) *
            kerrF2Sym2Pointwise b hb c (H22 c) (H23 c) (H33 c) 1 p +
          cylJac32 c w * cylJac33 c w * kerrF2Sym2Pointwise b hb c (H22 c) (H23 c) (H33 c) 2 p) +
        (cylJac22 c w * cylJac23 c w * kerrF2OmegaPointwise b hb c (ω_in.chart c) 0 p +
          (cylJac22 c w * cylJac33 c w + cylJac23 c w * cylJac32 c w) *
            kerrF2OmegaPointwise b hb c (ω_in.chart c) 1 p +
          cylJac32 c w * cylJac33 c w * kerrF2OmegaPointwise b hb c (ω_in.chart c) 2 p) = 0
      rw [hs0_g, hs1_g, hs2_g, ho0_g, ho1_g, ho2_g]
      linear_combination
        (cylJac22 c w * cylJac23 c w) * hpt0 +
        (cylJac22 c w * cylJac33 c w + cylJac23 c w * cylJac32 c w) * hpt1 +
        (cylJac32 c w * cylJac33 c w) * hpt2
    · unfold cylF2RHS; dsimp only [Fin.reduceFinMk, Fin.isValue]
      rw [rs2, ro2]; unfold cylPullSym33; dsimp only; rw [hsw]
      change ((cylJac23 c w) ^ 2 * kerrF2Sym2Pointwise b hb c (H22 c) (H23 c) (H33 c) 0 p +
          2 * cylJac23 c w * cylJac33 c w * kerrF2Sym2Pointwise b hb c (H22 c) (H23 c) (H33 c) 1 p +
          (cylJac33 c w) ^ 2 * kerrF2Sym2Pointwise b hb c (H22 c) (H23 c) (H33 c) 2 p) +
        ((cylJac23 c w) ^ 2 * kerrF2OmegaPointwise b hb c (ω_in.chart c) 0 p +
          2 * cylJac23 c w * cylJac33 c w * kerrF2OmegaPointwise b hb c (ω_in.chart c) 1 p +
          (cylJac33 c w) ^ 2 * kerrF2OmegaPointwise b hb c (ω_in.chart c) 2 p) = 0
      rw [hs0_g, hs1_g, hs2_g, ho0_g, ho1_g, ho2_g]
      linear_combination
        ((cylJac23 c w) ^ 2) * hpt0 +
        (2 * cylJac23 c w * cylJac33 c w) * hpt1 +
        ((cylJac33 c w) ^ 2) * hpt2
  · intro hzero
    have hH_disk := disk4_zero_of_cylPullH_zero H₁
      (fun z hz φ => (hzero z hz φ).1)
      (fun z hz φ => (hzero z hz φ).2.1)
      (fun z hz φ => by
        have hw_band : |(mkVec4 0 1 z φ) 2| < 1 := by
          simpa [mkVec4_two, abs_lt] using hz
        have htr_z := cylPullH_tracefree_on_band b hb H₁ true (hH_tr true) hw_band
        simp only [mkVec4_two] at htr_z
        rw [(hzero z hz φ).1, mul_zero, zero_add] at htr_z
        have h1mz2 : 0 < 1 - z ^ 2 := by nlinarith [hz.1, hz.2]
        have hg22_ne : cylKerrG22_1D b z ≠ 0 := ne_of_gt (by unfold cylKerrG22_1D; positivity)
        exact (mul_eq_zero.mp htr_z).resolve_left hg22_ne)
    have hω_disk := disk4_zero_of_cylPullOmega_zero ω_in fun z hz φ => (hzero z hz φ).2.2
    exact hinj fun c p hp =>
      ⟨(hH_disk c p hp).1, (hH_disk c p hp).2.1, (hH_disk c p hp).2.2, hω_disk c p hp⟩

end TruthMines.SubextremalKerrHorizonGluing
