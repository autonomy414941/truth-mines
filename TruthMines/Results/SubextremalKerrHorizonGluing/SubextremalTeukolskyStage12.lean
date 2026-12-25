module

public import TruthMines.Results.SubextremalKerrHorizonGluing.SubextremalTeukolskyPrincipal

/-!
# Stage 1–2 Top Symbols, Uniformized Round-Sphere Principal Comparison, and Compact Perturbation

Completes the `+1` Sobolev smoothing and Rellich `IsCompactOperator` reduction of
`subextremalQShearCLM b hb s - (qShearPrincipalEquiv s).toContinuousLinearMap` and
`subextremalPSubCLM b hb s - (pSubPrincipalEquiv s).toContinuousLinearMap` across the entire
subextremal spin range `b ∈ (-1, 1)`.
-/

@[expose] public section

noncomputable section

open Filter Finset Function Matrix MeasureTheory Real Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing

open TruthMines.BlackHoleUniqueness

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option backward.isDefEq.respectTransparency false

/-! ### 1. Exact Stage 1–2 Top-Order (`l ∈ {3, 4, 5}`) Planar Symbols -/

lemma kerrExpWeight_zero (b : ℝ) (z : Vec4) : kerrExpWeight b 0 z = 1 := by
  simp [kerrExpWeight]

lemma kerrExpWeight_mul (b α₁ α₂ : ℝ) (z : Vec4) :
    kerrExpWeight b α₁ z * kerrExpWeight b α₂ z = kerrExpWeight b (α₁ + α₂) z := by
  unfold kerrExpWeight
  rw [← Real.exp_add]
  congr 1; ring

lemma kerrExpWeight_sq (b α : ℝ) (z : Vec4) :
    (kerrExpWeight b α z) ^ 2 = kerrExpWeight b (2 * α) z := by
  rw [sq, kerrExpWeight_mul]
  congr 1; ring

lemma unitKerrVacJet_Ω₀_eq (b : ℝ) (hb : |b| < 1) (c : Bool) (z : Vec4) :
    (unitKerrVacJet b hb c).Ω₀ z = kerrExpWeight b (1 / 2) z := by
  change collarOmega0 1 (kerrSurfaceGravity 1 (unitKerrSpin b)) (projH4 z) =
    Real.exp ((1 / 2) * unitKerrKappa b * (z 1 - 1))
  rw [kerrSurfaceGravity_unit_eq (le_of_lt hb)]
  simp [collarOmega0, projH4_one]

private lemma contDiffOn_stage_linRicci_projH4_of_jetSmoothOn4
    (b : ℝ) (hb : |b| < 1) (c : Bool)
    (J : DoubleNullJetData4)
    (hJ_m : ∀ m : ℕ, JetDataContDiffOn4 (m + 4) 0 2 J)
    (hJ_st0 : J.toStage0 = (unitKerrVacJet b hb c).toStage0)
    (hJ_fam : JetFamilySmoothOn4 (fun _ => J))
    {δJ : DoubleNullJetData4} (hδJ : JetSmoothOn4 δJ) :
    (∀ μ ν : Fin 4,
      ContDiffOn ℝ smoothOrder
        (fun z : Vec4 =>
          linRicci4 (jetDoubleNullMetric4 J) (linJetMetric4 J δJ) (projH4 z) μ ν)
        (cylH4 0 2)) ∧
    (∀ μ ν : Fin 4,
      ContDiffOn ℝ smoothOrder
        (fun z : Vec4 => ricci4 (jetDoubleNullMetric4 J) (projH4 z) μ ν)
        (cylH4 0 2)) := by
  obtain ⟨hU_open, hH_mem, hM_cd, hM_det, _⟩ := unitKerrStage_domain_and_smooth b hb c J hJ_m hJ_st0
  let W_dom : Set (Pt2 × Vec4) := Set.univ ×ˢ jetDoubleNullDomain4 0 2 J
  have hW_open : IsOpen W_dom := isOpen_univ.prod hU_open
  have hW_sub : W_dom ⊆ Set.univ ×ˢ cylH4 0 2 := fun _ hq => ⟨trivial, hq.2.1⟩
  have hg₀_W : ∀ r s : Fin 4,
      ContDiffOn ℝ smoothOrder (fun q : Pt2 × Vec4 => jetDoubleNullMetric4 J q.2 r s) W_dom :=
    fun r s => (hM_cd r s).comp contDiff_snd.contDiffOn fun _ hq => hq.2.1
  have hdet₀_W : ∀ q ∈ W_dom, (jetDoubleNullMetric4 J q.2).det ≠ 0 :=
    fun _ hq => hM_det _ hq.2
  have hg₁_W : ∀ r s : Fin 4,
      ContDiffOn ℝ smoothOrder (fun q : Pt2 × Vec4 => linJetMetric4 J δJ q.2 r s) W_dom :=
    fun r s => (contDiffOn_uncurry_linJetMetric4 (δJ := fun _ => δJ) hJ_fam hδJ r s).mono hW_sub
  obtain ⟨hlin, _⟩ :=
    contDiffOn_uncurry_linRicci4 (g₁ := fun (_ : Pt2) => linJetMetric4 J δJ)
      hW_open hg₀_W hdet₀_W hg₁_W
  have hmaps_z : MapsTo (fun z : Vec4 => (((0 : ℝ), (0 : ℝ)), projH4 z)) (cylH4 0 2) W_dom :=
    fun z hz => ⟨trivial, hH_mem (projH4 z) (projH4_mem_cylH4.mpr hz) (projH4_zero z)⟩
  have hΩ : ∀ w ∈ cylH4 0 2, 0 < J.Ω₀ w := fun w _ => by
    have hΩ_eq : J.Ω₀ = (unitKerrVacJet b hb c).Ω₀ := by
      simpa [DoubleNullJetData4.toStage0] using congrArg DoubleNullJetData4.Ω₀ hJ_st0
    rw [hΩ_eq]; exact collarOmega0_pos _ _ _
  have hg22 : ∀ w ∈ cylH4 0 2, 0 < J.g22 w := fun w _ => by
    have hg_eq : J.g22 = (unitKerrVacJet b hb c).g22 := by
      simpa [DoubleNullJetData4.toStage0] using congrArg DoubleNullJetData4.g22 hJ_st0
    rw [hg_eq]; dsimp [unitKerrVacJet, doubleNullCubicCollarJet4]
    rw [(unitKerrSlice_collarG_eq b (le_of_lt hb) c w).1]
    exact unitKerrHorG22_pos b _
  have hdet0 : ∀ w ∈ cylH4 0 2, 0 < J.g22 w * J.g33 w - (J.g23 w) ^ 2 := fun w _ => by
    have h22 : J.g22 = (unitKerrVacJet b hb c).g22 := by
      simpa [DoubleNullJetData4.toStage0] using congrArg DoubleNullJetData4.g22 hJ_st0
    have h23 : J.g23 = (unitKerrVacJet b hb c).g23 := by
      simpa [DoubleNullJetData4.toStage0] using congrArg DoubleNullJetData4.g23 hJ_st0
    have h33 : J.g33 = (unitKerrVacJet b hb c).g33 := by
      simpa [DoubleNullJetData4.toStage0] using congrArg DoubleNullJetData4.g33 hJ_st0
    obtain ⟨e1, e2, e3⟩ := unitKerrSlice_collarG_eq b (le_of_lt hb) c w
    rw [h22, h23, h33]; dsimp [unitKerrVacJet, doubleNullCubicCollarJet4]
    rw [e1, e2, e3, unitKerrHor_det_eq]
    exact unitKerrHorDet_pos b _
  refine ⟨fun μ ν => (hlin μ ν).comp
      ((contDiff_const (c := ((0 : ℝ), (0 : ℝ)))).prodMk contDiff_projH4).contDiffOn hmaps_z,
    fun μ ν => contDiffOn_smooth_of_forall_nat fun m =>
      contDiffOn_ricci4_jet_projH4 m ((hJ_m m).of_le (by omega)) hΩ hg22 hdet0 μ ν⟩

lemma stage0_unitKerr_metric_eq (b : ℝ) (hb : |b| < 1) (c : Bool) (z : Vec4) :
    jetDoubleNullMetric4 (unitKerrVacJet b hb c).toStage0 z =
      !![0, -2 * kerrExpWeight b 1 z, 0, 0;
         -2 * kerrExpWeight b 1 z, 0, 0, 0;
         0, 0, liftPt2_4 (unitKerrHorG22 b) z, liftPt2_4 (unitKerrHorG23 b) z;
         0, 0, liftPt2_4 (unitKerrHorG23 b) z, liftPt2_4 (unitKerrHorG33 b) z] := by
  have hΩ : (unitKerrVacJet b hb c).Ω₀ (projH4 z) ^ 2 = kerrExpWeight b 1 z := by
    rw [unitKerrVacJet_Ω₀_eq, kerrExpWeight_projH4, kerrExpWeight_sq]; norm_num
  obtain ⟨e22, e23, e33⟩ := unitKerrVacJet_g_eq b hb c (projH4 z)
  simp only [projH4_two, projH4_three] at e22 e23 e33
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [jetDoubleNullMetric4, doubleNullMetric4, DoubleNullJetData4.toStage0,
      jetOmega4, jetBeta2, jetBeta3, jetGamma22, jetGamma23, jetGamma33,
      hΩ, e22, e23, e33, liftPt2_4]

lemma stage0_unitKerr_christoffel (b : ℝ) (hb : |b| < 1) (c : Bool) (z : Vec4) :
    let g₀ := jetDoubleNullMetric4 (unitKerrVacJet b hb c).toStage0
    (∀ μ ν : Fin 4,
      christoffelB4 g₀ z 0 μ ν =
        if μ = 1 ∧ ν = 1 then -4 * unitKerrKappa b * kerrExpWeight b 1 z else 0) ∧
    (∀ μ ν : Fin 4, christoffelB4 g₀ z 1 μ ν = 0) ∧
    (∀ C : Fin 4, (C = 2 ∨ C = 3) → ∀ μ ν : Fin 4, (μ = 0 ∨ μ = 1 ∨ ν = 0 ∨ ν = 1) →
      christoffelB4 g₀ z C μ ν = 0) ∧
    (∀ μ ν : Fin 4, christoffel4 g₀ z 0 μ ν = 0) ∧
    (∀ μ ν : Fin 4,
      christoffel4 g₀ z 1 μ ν = if μ = 1 ∧ ν = 1 then unitKerrKappa b else 0) ∧
    (∀ C : Fin 4, (C = 2 ∨ C = 3) → ∀ μ ν : Fin 4, (μ = 0 ∨ μ = 1 ∨ ν = 0 ∨ ν = 1) →
      christoffel4 g₀ z C μ ν = 0) := by
  intro g₀
  have hg_fn : ∀ r s : Fin 4,
      (fun w => g₀ w r s) =
        fun w => (!![0, -2 * kerrExpWeight b 1 w, 0, 0;
                     -2 * kerrExpWeight b 1 w, 0, 0, 0;
                     0, 0, liftPt2_4 (unitKerrHorG22 b) w, liftPt2_4 (unitKerrHorG23 b) w;
                     0, 0, liftPt2_4 (unitKerrHorG23 b) w, liftPt2_4 (unitKerrHorG33 b) w] :
                  Matrix (Fin 4) (Fin 4) ℝ) r s := by
    intro r s; ext w; dsimp only [g₀]; rw [stage0_unitKerr_metric_eq]
  have hd_ew0 : pderiv4 0 (fun w => -2 * kerrExpWeight b 1 w) z = 0 := by
    have hfn : (fun w => -2 * kerrExpWeight b 1 w) =
        fun w => (-2 * kerrExpWeight b 1 (projH4 w)) := by ext w; simp
    exact (congrArg (fun f => pderiv4 0 f z) hfn).trans
      (pderiv4_comp_projH4_zero (fun u => -2 * kerrExpWeight b 1 u) z)
  have hd_ew1 : pderiv4 1 (fun w => -2 * kerrExpWeight b 1 w) z =
      -2 * unitKerrKappa b * kerrExpWeight b 1 z := by
    rw [pderiv4_const_mul ((contDiff_kerrExpWeight b 1).differentiable (by simp [smoothOrder]) z) (-2) 1,
        pderiv4_one_kerrExpWeight]
    ring
  have hd_ew2 : pderiv4 2 (fun w => -2 * kerrExpWeight b 1 w) z = 0 := by
    have hline : HasDerivAt (fun s : ℝ => -2 * kerrExpWeight b 1 (z + s • basisVec4 2)) 0 0 := by
      have hc : (fun s : ℝ => -2 * kerrExpWeight b 1 (z + s • basisVec4 2)) =
          fun _ => -2 * kerrExpWeight b 1 z := by
        ext s; simp [kerrExpWeight, basisVec4_apply]
      rw [hc]; exact hasDerivAt_const 0 _
    exact pderiv4_eq_of_hasDerivAt
      ((contDiff_const.mul (contDiff_kerrExpWeight b 1)).differentiable (by simp [smoothOrder]) z) hline
  have hd_ew3 : pderiv4 3 (fun w => -2 * kerrExpWeight b 1 w) z = 0 := by
    have hline : HasDerivAt (fun s : ℝ => -2 * kerrExpWeight b 1 (z + s • basisVec4 3)) 0 0 := by
      have hc : (fun s : ℝ => -2 * kerrExpWeight b 1 (z + s • basisVec4 3)) =
          fun _ => -2 * kerrExpWeight b 1 z := by
        ext s; simp [kerrExpWeight, basisVec4_apply]
      rw [hc]; exact hasDerivAt_const 0 _
    exact pderiv4_eq_of_hasDerivAt
      ((contDiff_const.mul (contDiff_kerrExpWeight b 1)).differentiable (by simp [smoothOrder]) z) hline
  have hB0 : ∀ μ ν : Fin 4,
      christoffelB4 g₀ z 0 μ ν =
        if μ = 1 ∧ ν = 1 then -4 * unitKerrKappa b * kerrExpWeight b 1 z else 0 := by
    intro μ ν
    unfold christoffelB4
    rw [hg_fn ν 0, hg_fn μ 0, hg_fn μ ν]
    fin_cases μ <;> fin_cases ν <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
        and_self, and_true, and_false, ↓reduceIte,
        pderiv4_zero_fn, pderiv4_zero_liftPt2_4, hd_ew0, hd_ew1, hd_ew2, hd_ew3] <;> ring
  have hB1 : ∀ μ ν : Fin 4, christoffelB4 g₀ z 1 μ ν = 0 := by
    intro μ ν
    unfold christoffelB4
    rw [hg_fn ν 1, hg_fn μ 1, hg_fn μ ν]
    fin_cases μ <;> fin_cases ν <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
        pderiv4_zero_fn, pderiv4_one_liftPt2_4, hd_ew0, hd_ew1, hd_ew2, hd_ew3] <;> ring
  have hBC : ∀ C : Fin 4, (C = 2 ∨ C = 3) → ∀ μ ν : Fin 4, (μ = 0 ∨ μ = 1 ∨ ν = 0 ∨ ν = 1) →
      christoffelB4 g₀ z C μ ν = 0 := by
    intro C hC μ ν hμν
    unfold christoffelB4
    rw [hg_fn ν C, hg_fn μ C, hg_fn μ ν]
    rcases hC with rfl | rfl <;>
      (fin_cases μ <;> fin_cases ν <;>
        (try simp at hμν) <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
          pderiv4_zero_fn, pderiv4_zero_liftPt2_4, pderiv4_one_liftPt2_4,
          hd_ew2, hd_ew3] <;> ring)
  have hΩ_ne : (unitKerrVacJet b hb c).toStage0.Ω₀ (projH4 z) ≠ 0 := by
    dsimp [DoubleNullJetData4.toStage0]; rw [unitKerrVacJet_Ω₀_eq]; exact ne_of_gt (Real.exp_pos _)
  have hΔ_ne : (unitKerrVacJet b hb c).toStage0.g22 (projH4 z) *
      (unitKerrVacJet b hb c).toStage0.g33 (projH4 z) -
      ((unitKerrVacJet b hb c).toStage0.g23 (projH4 z)) ^ 2 ≠ 0 := by
    obtain ⟨e1, e2, e3⟩ := unitKerrVacJet_g_eq b hb c (projH4 z)
    dsimp [DoubleNullJetData4.toStage0]
    rw [e1, e2, e3, unitKerrHor_det_eq]; exact ne_of_gt (unitKerrHorDet_pos b _)
  have hinv : (g₀ z)⁻¹ = invStage0Mat4 (unitKerrVacJet b hb c) z := by
    rw [inv_jetDoubleNullMetric4_eq_invStage0Mat4 _ z hΩ_ne hΔ_ne (Or.inr rfl)]
    rfl
  have hΩ_sq : ((unitKerrVacJet b hb c).Ω₀ (projH4 z)) ^ 2 = kerrExpWeight b 1 z := by
    rw [unitKerrVacJet_Ω₀_eq, kerrExpWeight_projH4, kerrExpWeight_sq]; norm_num
  have hew_ne : kerrExpWeight b 1 z ≠ 0 := ne_of_gt (Real.exp_pos _)
  refine ⟨hB0, hB1, hBC, fun μ ν => ?_, fun μ ν => ?_, fun C hC μ ν hμν => ?_⟩
  · rw [christoffel4_eq_sum_christoffelB4, hinv]
    simp only [Fin.sum_univ_four, invStage0Mat4, Fin.isValue,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      hB1, zero_mul, mul_zero, add_zero]
  · rw [christoffel4_eq_sum_christoffelB4, hinv]
    simp only [Fin.sum_univ_four, invStage0Mat4, Fin.isValue,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      hB0, zero_mul, add_zero, hΩ_sq]
    split_ifs <;> [field_simp [hew_ne]; skip] <;> ring
  · rw [christoffel4_eq_sum_christoffelB4, hinv]
    rcases hC with rfl | rfl <;>
      simp only [Fin.sum_univ_four, invStage0Mat4, Fin.isValue,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
        hBC 2 (Or.inl rfl) μ ν hμν, hBC 3 (Or.inr rfl) μ ν hμν,
        zero_mul, mul_zero, add_zero]

private lemma pderiv4_kerrExpWeight_ne_one (b α : ℝ) (μ : Fin 4) (hμ : μ ≠ 1) :
    pderiv4 μ (kerrExpWeight b α) = fun _ => 0 := by
  ext z
  have hline : HasDerivAt (fun s : ℝ => kerrExpWeight b α (z + s • basisVec4 μ)) 0 0 := by
    have hc : (fun s : ℝ => kerrExpWeight b α (z + s • basisVec4 μ)) =
        fun _ => kerrExpWeight b α z := by
      ext s
      have h1 : (basisVec4 μ) 1 = 0 := by fin_cases μ <;> [rfl; exact absurd rfl hμ; rfl; rfl]
      simp [kerrExpWeight, h1]
    rw [hc]; exact hasDerivAt_const 0 _
  exact pderiv4_eq_of_hasDerivAt
    ((contDiff_kerrExpWeight b α).differentiable (by simp [smoothOrder]) z) hline

private lemma pderiv4_two_mul_zero_right {U : Set Vec4} (hU : IsOpen U) {z₀ : Vec4} (hz₀ : z₀ ∈ U)
    {a g : Vec4 → ℝ}
    (ha : ContDiffOn ℝ smoothOrder a U) (hg : ContDiffOn ℝ smoothOrder g U)
    (hg_j1 : Jet4ZeroAt 1 z₀ g) (α β : Fin 4) :
    pderiv4 α (pderiv4 β (fun z => a z * g z)) z₀ =
      a z₀ * pderiv4 α (pderiv4 β g) z₀ := by
  have hd_w : ∀ {w : Vec4}, w ∈ U → ∀ {f : Vec4 → ℝ},
      ContDiffOn ℝ smoothOrder f U → DifferentiableAt ℝ f w :=
    fun {_} hw {_} hf => (hf.contDiffAt (hU.mem_nhds hw)).differentiableAt (by simp [smoothOrder])
  have heq : EqOn (pderiv4 β (fun z => a z * g z))
      (fun w => pderiv4 β a w * g w + a w * pderiv4 β g w) U :=
    fun w hw => pderiv4_mul (hd_w hw ha) (hd_w hw hg) β
  have hda := contDiffOn_smooth_pderiv4 hU β ha
  have hdg := contDiffOn_smooth_pderiv4 hU β hg
  rw [pderiv4_eq_of_eventuallyEq (Filter.eventually_of_mem (hU.mem_nhds hz₀) heq) α,
      pderiv4_add ((hd_w hz₀ hda).fun_mul (hd_w hz₀ hg)) ((hd_w hz₀ ha).fun_mul (hd_w hz₀ hdg)) α,
      pderiv4_mul (hd_w hz₀ hda) (hd_w hz₀ hg) α,
      pderiv4_mul (hd_w hz₀ ha) (hd_w hz₀ hdg) α,
      hg_j1.1, hg_j1.2 α, hg_j1.2 β]
  ring
private lemma stage0_unitKerr_inv_eq (b : ℝ) (hb : |b| < 1) (c : Bool) (w : Vec4) :
    (jetDoubleNullMetric4 (unitKerrVacJet b hb c).toStage0 w)⁻¹ =
      invStage0Mat4 (unitKerrVacJet b hb c) w := by
  have hΩw : (unitKerrVacJet b hb c).toStage0.Ω₀ (projH4 w) ≠ 0 := by
    dsimp [DoubleNullJetData4.toStage0]; rw [unitKerrVacJet_Ω₀_eq]; exact ne_of_gt (Real.exp_pos _)
  have hΔw : (unitKerrVacJet b hb c).toStage0.g22 (projH4 w) *
      (unitKerrVacJet b hb c).toStage0.g33 (projH4 w) -
      ((unitKerrVacJet b hb c).toStage0.g23 (projH4 w)) ^ 2 ≠ 0 := by
    obtain ⟨e1, e2, e3⟩ := unitKerrVacJet_g_eq b hb c (projH4 w)
    dsimp [DoubleNullJetData4.toStage0]
    rw [e1, e2, e3, unitKerrHor_det_eq]; exact ne_of_gt (unitKerrHorDet_pos b _)
  rw [inv_jetDoubleNullMetric4_eq_invStage0Mat4 _ w hΩw hΔw (Or.inr rfl)]; rfl

private def stage1TopPertJet (b c_g α_g : ℝ) (ω_in H22 H23 H33 : Pt2 → ℝ) : DoubleNullJetData4 :=
  { zeroJetData4 with
    Ω₀  := fun z => (1 / 2 : ℝ) * kerrExpWeight b (-1 / 2) z * ω_in (z 2, z 3)
    g22 := fun z => c_g * kerrExpWeight b α_g z * H22 (z 2, z 3)
    g23 := fun z => c_g * kerrExpWeight b α_g z * H23 (z 2, z 3)
    g33 := fun z => c_g * kerrExpWeight b α_g z * H33 (z 2, z 3) }

private def stage1TopGammaC (b : ℝ) (hb : |b| < 1) (c : Bool) (c_g α_g : ℝ)
    (H22 H23 H33 : Pt2 → ℝ) (C B : Fin 4) (w : Vec4) : ℝ :=
  (1 / 2 : ℝ) * (α_g * unitKerrKappa b * c_g) * kerrExpWeight b α_g w *
    (invStage0Mat4 (unitKerrVacJet b hb c) w C 2 *
      (if B = 2 then liftPt2_4 H22 w else liftPt2_4 H23 w) +
     invStage0Mat4 (unitKerrVacJet b hb c) w C 3 *
      (if B = 2 then liftPt2_4 H23 w else liftPt2_4 H33 w))

private def stage1TopDrift (b : ℝ) (hb : |b| < 1) (c : Bool) (c_g α_g : ℝ)
    (ω_in H22 H23 H33 : Pt2 → ℝ) (z : Vec4) : ℝ :=
  let J_bg := unitKerrVacJet b hb c
  let δJ₀ := stage1TopPertJet b c_g α_g ω_in H22 H23 H33
  let p := projH4 z
  pderiv4 1 (fun w => 2 * δJ₀.Ω₀ w / J_bg.Ω₀ w) p -
    (J_bg.g33 p * pderiv4 1 δJ₀.g22 p + J_bg.g22 p * pderiv4 1 δJ₀.g33 p -
      2 * J_bg.g23 p * pderiv4 1 δJ₀.g23 p) /
    (2 * (J_bg.g22 p * J_bg.g33 p - (J_bg.g23 p) ^ 2))

private def stage1TopQ (b : ℝ) (hb : |b| < 1) (c : Bool) (c_g α_g : ℝ)
    (ω_in H22 H23 H33 : Pt2 → ℝ) (A : Fin 4) (z : Vec4) : ℝ :=
  let J_bg := unitKerrVacJet b hb c
  let J₀ := J_bg.toStage0
  let g₀ := jetDoubleNullMetric4 J₀
  let δJ₀ := stage1TopPertJet b c_g α_g ω_in H22 H23 H33
  let μ_div := α_g * unitKerrKappa b
  let p := projH4 z
  let P_bg := if A = 2 then -(J_bg.g22 p * J_bg.b12 p + J_bg.g23 p * J_bg.b13 p)
    else -(J_bg.g23 p * J_bg.b12 p + J_bg.g33 p * J_bg.b13 p)
  (stage1TopDrift b hb c c_g α_g ω_in H22 H23 H33 z * P_bg -
    4 * (J_bg.Ω₀ p) ^ 2 * linRicci4 g₀ (linJetMetric4 J₀ δJ₀) p 1 A -
    8 * J_bg.Ω₀ p * δJ₀.Ω₀ p * ricci4 g₀ p 1 A) / μ_div +
  (if A = 2 then δJ₀.g22 p * J_bg.b12 p + δJ₀.g23 p * J_bg.b13 p
   else δJ₀.g23 p * J_bg.b12 p + δJ₀.g33 p * J_bg.b13 p)

private def stage2TopMod (b : ℝ) (hb : |b| < 1) (c : Bool) (c_g α_g : ℝ)
    (ω_in H22 H23 H33 : Pt2 → ℝ) : Sym2Field4 := fun z =>
  let q2 := stage1TopQ b hb c c_g α_g ω_in H22 H23 H33 2
  let q3 := stage1TopQ b hb c c_g α_g ω_in H22 H23 H33 3
  !![0, -2 * liftPt2_4 ω_in z, 0, 0;
     -2 * liftPt2_4 ω_in z, 0, z 0 * q2 (projH4 z), z 0 * q3 (projH4 z);
     0, z 0 * q2 (projH4 z), c_g * liftPt2_4 H22 z, c_g * liftPt2_4 H23 z;
     0, z 0 * q3 (projH4 z), c_g * liftPt2_4 H23 z, c_g * liftPt2_4 H33 z]

private lemma stage1Top_linChristoffel_1 (b : ℝ) (hb : |b| < 1) (c : Bool)
    (c_g α_g : ℝ) {ω_in H22 H23 H33 : Pt2 → ℝ}
    (hω_cd : ContDiff ℝ smoothOrder ω_in) (hH22_cd : ContDiff ℝ smoothOrder H22)
    (hH23_cd : ContDiff ℝ smoothOrder H23) (hH33_cd : ContDiff ℝ smoothOrder H33) :
    let J_bg := unitKerrVacJet b hb c
    let J₀ := J_bg.toStage0
    let g₀ := jetDoubleNullMetric4 J₀
    let δJ₀ := stage1TopPertJet b c_g α_g ω_in H22 H23 H33
    JetSmoothOn4 δJ₀ ∧
    ∀ (w : Vec4) (σ μ : Fin 4),
      linChristoffel4 g₀ (linJetMetric4 J₀ δJ₀) w σ μ 1 =
        if σ = 1 ∧ μ = 1 then
          -unitKerrKappa b * kerrExpWeight b (-1) w * liftPt2_4 ω_in w
        else if σ = 1 ∧ (μ = 2 ∨ μ = 3) then
          (1 / 2 : ℝ) * kerrExpWeight b (-1) w * pderiv4 μ (liftPt2_4 ω_in) w
        else if (σ = 2 ∨ σ = 3) ∧ (μ = 2 ∨ μ = 3) then
          stage1TopGammaC b hb c c_g α_g H22 H23 H33 σ μ w
        else if (σ = 2 ∨ σ = 3) ∧ μ = 0 then
          invStage0Mat4 J_bg w σ 2 * pderiv4 2 (liftPt2_4 ω_in) w +
            invStage0Mat4 J_bg w σ 3 * pderiv4 3 (liftPt2_4 ω_in) w
        else 0 := by
    intro J_bg J₀ g₀ δJ₀
    have hinv0_all : ∀ w : Vec4, (g₀ w)⁻¹ = invStage0Mat4 J_bg w := stage0_unitKerr_inv_eq b hb c
    have hδJ₀_sm : JetSmoothOn4 δJ₀ := by
      have lift_f : ∀ (c₀ β : ℝ) {g : Pt2 → ℝ}, ContDiff ℝ smoothOrder g →
          ContDiffOn ℝ smoothOrder (fun q : Pt2 × Vec4 => c₀ * kerrExpWeight b β q.2 * g (q.2 2, q.2 3))
            (Set.univ ×ˢ cylH4 0 2) := fun c₀ β {_} hg =>
        (contDiffOn_const.mul ((contDiff_kerrExpWeight b β).comp contDiff_snd).contDiffOn).mul
          ((contDiff_liftPt2_4 hg).comp contDiff_snd).contDiffOn
      exact ⟨lift_f (1 / 2) (-1 / 2) hω_cd, lift_f c_g α_g hH22_cd,
        lift_f c_g α_g hH23_cd, lift_f c_g α_g hH33_cd,
        contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const,
        contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const,
        contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const⟩
    -- Exact closed form of `g₁_0 := linJetMetric4 J₀ δJ₀`:
    have hg₁_0_eq : ∀ w : Vec4,
        linJetMetric4 J₀ δJ₀ w =
          !![0, -2 * liftPt2_4 ω_in w, 0, 0;
             -2 * liftPt2_4 ω_in w, 0, 0, 0;
             0, 0, c_g * kerrExpWeight b α_g w * liftPt2_4 H22 w,
               c_g * kerrExpWeight b α_g w * liftPt2_4 H23 w;
             0, 0, c_g * kerrExpWeight b α_g w * liftPt2_4 H23 w,
               c_g * kerrExpWeight b α_g w * liftPt2_4 H33 w] := by
      intro w
      have hΩ_cancel : J_bg.Ω₀ (projH4 w) * kerrExpWeight b (-1 / 2) w = 1 := by
        rw [unitKerrVacJet_Ω₀_eq, kerrExpWeight_projH4, kerrExpWeight_mul,
            show (1 / 2 : ℝ) + (-1 / 2) = 0 by ring, kerrExpWeight_zero]
      have hΩ_eq : J_bg.Ω₀ (projH4 w) = (kerrExpWeight b (-1 / 2) w)⁻¹ :=
        eq_inv_of_mul_eq_one_left hΩ_cancel
      have hewh_ne : kerrExpWeight b (-1 / 2) w ≠ 0 := ne_of_gt (Real.exp_pos _)
      ext r s
      fin_cases r <;> fin_cases s <;>
        simp [linJetMetric4, jetBeta2, jetBeta3, jetGamma22, jetGamma23, jetGamma33,
          J₀, DoubleNullJetData4.toStage0, δJ₀, stage1TopPertJet, zeroJetData4, liftPt2_4,
          kerrExpWeight_projH4]
      · rw [hΩ_eq]; simp only [neg_div] at hewh_ne ⊢; field_simp [hewh_ne]; ring
      · rw [hΩ_eq]; simp only [neg_div] at hewh_ne ⊢; field_simp [hewh_ne]; ring
    -- Closed-form evaluation of `linRicci4 g₀ (linJetMetric4 J₀ δJ₀) w 1 A` (`A ∈ {2, 3}`):
    have hB1_0 : ∀ (w : Vec4) (ρ μ : Fin 4),
        christoffelB4 (linJetMetric4 J₀ δJ₀) w ρ μ 1 =
          if ρ = 0 ∧ (μ = 2 ∨ μ = 3) then -2 * pderiv4 μ (liftPt2_4 ω_in) w
          else if (ρ = 2 ∨ ρ = 3) ∧ (μ = 2 ∨ μ = 3) then
            (α_g * unitKerrKappa b * c_g) * kerrExpWeight b α_g w *
              (if μ = 2 ∧ ρ = 2 then liftPt2_4 H22 w
               else if (μ = 2 ∧ ρ = 3) ∨ (μ = 3 ∧ ρ = 2) then liftPt2_4 H23 w
               else liftPt2_4 H33 w)
          else if (ρ = 2 ∨ ρ = 3) ∧ μ = 0 then 2 * pderiv4 ρ (liftPt2_4 ω_in) w
          else 0 := by
      intro w ρ μ
      have hfn : ∀ r s : Fin 4,
          (fun x => linJetMetric4 J₀ δJ₀ x r s) =
            fun x => (!![0, -2 * liftPt2_4 ω_in x, 0, 0;
                         -2 * liftPt2_4 ω_in x, 0, 0, 0;
                         0, 0, c_g * kerrExpWeight b α_g x * liftPt2_4 H22 x,
                           c_g * kerrExpWeight b α_g x * liftPt2_4 H23 x;
                         0, 0, c_g * kerrExpWeight b α_g x * liftPt2_4 H23 x,
                           c_g * kerrExpWeight b α_g x * liftPt2_4 H33 x] :
                      Matrix (Fin 4) (Fin 4) ℝ) r s := by
        intro r s; ext x; rw [hg₁_0_eq]
      have hd_om : ∀ k : Fin 4,
          pderiv4 k (fun x => -2 * liftPt2_4 ω_in x) w = -2 * pderiv4 k (liftPt2_4 ω_in) w :=
        fun k => pderiv4_const_mul
          ((contDiff_liftPt2_4 hω_cd).differentiable (by simp [smoothOrder]) w) (-2) k
      have hd_H : ∀ {H : Pt2 → ℝ}, ContDiff ℝ smoothOrder H →
          pderiv4 1 (fun x => c_g * kerrExpWeight b α_g x * liftPt2_4 H x) w =
            (α_g * unitKerrKappa b * c_g) * kerrExpWeight b α_g w * liftPt2_4 H w := by
        intro H hH
        have hrew : (fun x => c_g * kerrExpWeight b α_g x * liftPt2_4 H x) =
            fun x => kerrExpWeight b α_g x * (c_g * liftPt2_4 H x) := by ext x; ring
        rw [hrew, pderiv4_mul
              ((contDiff_kerrExpWeight b α_g).differentiable (by simp [smoothOrder]) w)
              ((contDiff_const.mul (contDiff_liftPt2_4 hH)).differentiable (by simp [smoothOrder]) w) 1,
            pderiv4_one_kerrExpWeight,
            pderiv4_const_mul ((contDiff_liftPt2_4 hH).differentiable (by simp [smoothOrder]) w) c_g 1,
            pderiv4_one_liftPt2_4]
        simp; ring
      unfold christoffelB4
      rw [hfn 1 ρ, hfn μ ρ, hfn μ 1]
      fin_cases ρ <;> fin_cases μ <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
          or_self, or_true, or_false, and_self, and_true, and_false, ↓reduceIte,
          pderiv4_zero_fn, hd_om, pderiv4_zero_liftPt2_4, pderiv4_one_liftPt2_4,
          hd_H hH22_cd, hd_H hH23_cd, hd_H hH33_cd] <;> ring
    have hlinInv_10 : ∀ w : Vec4,
        (∀ σ : Fin 4, σ ≠ 1 → linInv4 g₀ (linJetMetric4 J₀ δJ₀) w σ 0 = 0) ∧
        linInv4 g₀ (linJetMetric4 J₀ δJ₀) w 1 0 =
          (1 / 2 : ℝ) * (kerrExpWeight b (-1) w) ^ 2 * liftPt2_4 ω_in w := by
      intro w
      have hΩ_sq : (J_bg.Ω₀ (projH4 w)) ^ 2 = kerrExpWeight b 1 w := by
        rw [unitKerrVacJet_Ω₀_eq, kerrExpWeight_projH4, kerrExpWeight_sq]; norm_num
      have hew1_mul : kerrExpWeight b 1 w * kerrExpWeight b (-1) w = 1 := by
        rw [kerrExpWeight_mul, show (1 : ℝ) + (-1) = 0 by ring, kerrExpWeight_zero]
      have hew_ne : kerrExpWeight b 1 w ≠ 0 := ne_of_gt (Real.exp_pos _)
      unfold linInv4
      rw [hinv0_all w, hg₁_0_eq w]
      constructor
      · intro σ hσ
        fin_cases σ <;> [skip; exact absurd rfl hσ; skip; skip] <;>
          simp [invStage0Mat4, Matrix.mul_apply, Fin.sum_univ_four]
      · simp only [invStage0Mat4, Matrix.neg_apply, Matrix.mul_apply, Fin.sum_univ_four,
          Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, hΩ_sq]
        apply eq_of_sub_eq_zero
        field_simp [hew_ne]
        linear_combination (-(liftPt2_4 ω_in w) * (1 + kerrExpWeight b 1 w * kerrExpWeight b (-1) w)) * hew1_mul
    have hlinGam_1 : ∀ (w : Vec4) (σ μ : Fin 4),
        linChristoffel4 g₀ (linJetMetric4 J₀ δJ₀) w σ μ 1 =
          if σ = 1 ∧ μ = 1 then
            -unitKerrKappa b * kerrExpWeight b (-1) w * liftPt2_4 ω_in w
          else if σ = 1 ∧ (μ = 2 ∨ μ = 3) then
            (1 / 2 : ℝ) * kerrExpWeight b (-1) w * pderiv4 μ (liftPt2_4 ω_in) w
          else if (σ = 2 ∨ σ = 3) ∧ (μ = 2 ∨ μ = 3) then
            (1 / 2 : ℝ) * (α_g * unitKerrKappa b * c_g) * kerrExpWeight b α_g w *
              (invStage0Mat4 J_bg w σ 2 * (if μ = 2 then liftPt2_4 H22 w else liftPt2_4 H23 w) +
               invStage0Mat4 J_bg w σ 3 * (if μ = 2 then liftPt2_4 H23 w else liftPt2_4 H33 w))
          else if (σ = 2 ∨ σ = 3) ∧ μ = 0 then
            invStage0Mat4 J_bg w σ 2 * pderiv4 2 (liftPt2_4 ω_in) w +
              invStage0Mat4 J_bg w σ 3 * pderiv4 3 (liftPt2_4 ω_in) w
          else 0 := by
      intro w σ μ
      obtain ⟨hB0_g0, hB1_g0, hBC_g0, _⟩ := stage0_unitKerr_christoffel b hb c w
      obtain ⟨hli_ne, hli_10⟩ := hlinInv_10 w
      have hΩ_sq : (J_bg.Ω₀ (projH4 w)) ^ 2 = kerrExpWeight b 1 w := by
        rw [unitKerrVacJet_Ω₀_eq, kerrExpWeight_projH4, kerrExpWeight_sq]; norm_num
      have hew1_mul : kerrExpWeight b 1 w * kerrExpWeight b (-1) w = 1 := by
        rw [kerrExpWeight_mul, show (1 : ℝ) + (-1) = 0 by ring, kerrExpWeight_zero]
      have hew1_eq : kerrExpWeight b 1 w = (kerrExpWeight b (-1) w)⁻¹ :=
        eq_inv_of_mul_eq_one_left hew1_mul
      have hewm1_ne : kerrExpWeight b (-1) w ≠ 0 := ne_of_gt (Real.exp_pos _)
      have hinv_z :
          invStage0Mat4 (unitKerrVacJet b hb c) w 0 0 = 0 ∧
          invStage0Mat4 (unitKerrVacJet b hb c) w 0 2 = 0 ∧
          invStage0Mat4 (unitKerrVacJet b hb c) w 0 3 = 0 ∧
          invStage0Mat4 (unitKerrVacJet b hb c) w 1 0 =
            -(2 * ((unitKerrVacJet b hb c).Ω₀ (projH4 w)) ^ 2)⁻¹ ∧
          invStage0Mat4 (unitKerrVacJet b hb c) w 1 1 = 0 ∧
          invStage0Mat4 (unitKerrVacJet b hb c) w 1 2 = 0 ∧
          invStage0Mat4 (unitKerrVacJet b hb c) w 1 3 = 0 ∧
          invStage0Mat4 (unitKerrVacJet b hb c) w 2 0 = 0 ∧
          invStage0Mat4 (unitKerrVacJet b hb c) w 2 1 = 0 ∧
          invStage0Mat4 (unitKerrVacJet b hb c) w 3 0 = 0 ∧
          invStage0Mat4 (unitKerrVacJet b hb c) w 3 1 = 0 :=
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      dsimp only [J_bg] at hΩ_sq
      unfold linChristoffel4
      simp only [Fin.sum_univ_four, hinv0_all w, hB1_0 w]
      dsimp only [g₀, J₀, J_bg, stage1TopGammaC] at hli_ne hli_10 ⊢
      simp only [hB0_g0 μ 1, hB1_g0 μ 1,
        hBC_g0 2 (Or.inl rfl) μ 1 (Or.inr (Or.inr (Or.inr rfl))),
        hBC_g0 3 (Or.inr rfl) μ 1 (Or.inr (Or.inr (Or.inr rfl))),
        mul_zero, add_zero]
      fin_cases σ <;> fin_cases μ <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
          or_self, or_true, or_false, and_self, and_true, and_false, ↓reduceIte,
          hli_ne 0 (by decide), hli_ne 2 (by decide), hli_ne 3 (by decide), hli_10,
          hinv_z.1, hinv_z.2.1, hinv_z.2.2.1, hinv_z.2.2.2.1, hinv_z.2.2.2.2.1,
          hinv_z.2.2.2.2.2.1, hinv_z.2.2.2.2.2.2.1, hinv_z.2.2.2.2.2.2.2.1,
          hinv_z.2.2.2.2.2.2.2.2.1, hinv_z.2.2.2.2.2.2.2.2.2.1, hinv_z.2.2.2.2.2.2.2.2.2.2,
          hΩ_sq, hew1_eq, _root_.mul_inv_rev, inv_inv, zero_mul, mul_zero, add_zero, zero_add]
      all_goals (field_simp [hewm1_ne]; try ring)
    exact ⟨hδJ₀_sm, hlinGam_1⟩

private lemma stage1Top_ric1A_eval (b : ℝ) (hb : |b| < 1) (c : Bool)
    {p₀ : Pt2} (hp₀ : p₀ ∈ stereoDisk2 4)
    (l : Fin 6) (hl : l = 3 ∨ l = 4 ∨ l = 5)
    (c_g α_g : ℝ) {Sω S22 S23 S33 : Pt2 → ℝ}
    (hSω : ContDiff ℝ smoothOrder Sω) (hS22 : ContDiff ℝ smoothOrder S22)
    (hS23 : ContDiff ℝ smoothOrder S23) (hS33 : ContDiff ℝ smoothOrder S33) :
    let z₀ := slicePt4 p₀
    let J_bg := unitKerrVacJet b hb c
    let J₀ := J_bg.toStage0
    let g₀ := jetDoubleNullMetric4 J₀
    let ω_in := fun q => Sω q * taylorMon2 l p₀ q
    let H22 := fun q => S22 q * taylorMon2 l p₀ q
    let H23 := fun q => S23 q * taylorMon2 l p₀ q
    let H33 := fun q => S33 q * taylorMon2 l p₀ q
    let δJ₀ := stage1TopPertJet b c_g α_g ω_in H22 H23 H33
    let γC := stage1TopGammaC b hb c c_g α_g H22 H23 H33
    (∀ (A : Fin 4), (A = 2 ∨ A = 3) → ∀ w : Vec4,
      linRicci4 g₀ (linJetMetric4 J₀ δJ₀) w 1 A =
        (1 / 2 : ℝ) * unitKerrKappa b * kerrExpWeight b (-1) w * pderiv4 A (liftPt2_4 ω_in) w +
        (pderiv4 2 (γC 2 A) w - pderiv4 A (γC 2 2) w) +
        (pderiv4 3 (γC 3 A) w - pderiv4 A (γC 3 3) w) +
        ∑ C ∈ ({2, 3} : Finset (Fin 4)), ∑ D ∈ ({2, 3} : Finset (Fin 4)),
          (christoffel4 g₀ w C C D * γC D A w - christoffel4 g₀ w C A D * γC D C w)) ∧
    (∀ (A : Fin 4), (A = 2 ∨ A = 3) →
      linRicci4 g₀ (linJetMetric4 J₀ δJ₀) z₀ 1 A = 0) ∧
    (∀ (E D C B : Fin 4), (E = 2 ∨ E = 3) → (D = 2 ∨ D = 3) →
      (C = 2 ∨ C = 3) → (B = 2 ∨ B = 3) →
      pderiv4 E (pderiv4 D (γC C B)) z₀ =
        (1 / 2 : ℝ) * (α_g * unitKerrKappa b * c_g) *
          (invStage0Mat4 J_bg z₀ C 2 *
            pderiv4 E (pderiv4 D (if B = 2 then liftPt2_4 H22 else liftPt2_4 H23)) z₀ +
           invStage0Mat4 J_bg z₀ C 3 *
            pderiv4 E (pderiv4 D (if B = 2 then liftPt2_4 H23 else liftPt2_4 H33)) z₀)) ∧
    (∀ (E A : Fin 4), (E = 2 ∨ E = 3) → (A = 2 ∨ A = 3) →
      pderiv4 E (fun w => linRicci4 g₀ (linJetMetric4 J₀ δJ₀) w 1 A) z₀ =
        (1 / 2 : ℝ) * unitKerrKappa b * pderiv4 E (pderiv4 A (liftPt2_4 ω_in)) z₀ +
        (pderiv4 E (pderiv4 2 (γC 2 A)) z₀ - pderiv4 E (pderiv4 A (γC 2 2)) z₀) +
        (pderiv4 E (pderiv4 3 (γC 3 A)) z₀ - pderiv4 E (pderiv4 A (γC 3 3)) z₀)) ∧
    (∀ C D : Fin 4, (C = 2 ∨ C = 3) → (D = 2 ∨ D = 3) →
      ContDiffOn ℝ smoothOrder (fun w => invStage0Mat4 J_bg w C D) (cylH4 0 2)) ∧
    (∀ A : Fin 4, (A = 2 ∨ A = 3) →
      ContDiffOn ℝ smoothOrder (fun w => linRicci4 g₀ (linJetMetric4 J₀ δJ₀) w 1 A) (cylH4 0 2)) := by
    intro z₀ J_bg J₀ g₀ ω_in H22 H23 H33 δJ₀ γC
    have hopen := isOpen_cylH4 0 2
    have hdiff_cyl : ∀ {f : Vec4 → ℝ}, ContDiffOn ℝ smoothOrder f (cylH4 0 2) →
        ∀ w ∈ cylH4 0 2, DifferentiableAt ℝ f w :=
      fun hf w hw => (hf.contDiffAt (hopen.mem_nhds hw)).differentiableAt (by simp [smoothOrder])
    have hz₀_cyl : z₀ ∈ cylH4 0 2 := (slicePt4_mem_cylH4_of_disk4 hp₀).1
    have hv1 : (1 : ℝ) ∈ Ioo (0 : ℝ) 2 := by norm_num
    obtain ⟨hbg_Ω, hbg_22, hbg_23, hbg_33, _⟩ := contDiffOn_unitKerrVacJet_fields b hb c
    obtain ⟨_, _, hg0_cd, _, _⟩ := unitKerrStage_domain_and_smooth b hb c J₀
      (fun k => (unitKerrVacJet_forall_nat_cd b hb c k).toStage0) rfl
    have hp : ∀ {f : Vec4 → ℝ}, ContDiffOn ℝ smoothOrder f (cylH4 0 2) →
        ContDiffOn ℝ smoothOrder (fun z => f (projH4 z)) (cylH4 0 2) :=
      fun hf => hf.comp contDiff_projH4.contDiffOn fun _ hw => projH4_mem_cylH4.mpr hw
    have hinv0_all : ∀ w : Vec4, (g₀ w)⁻¹ = invStage0Mat4 J_bg w := stage0_unitKerr_inv_eq b hb c
    have hω_cd : ContDiff ℝ smoothOrder ω_in := hSω.mul (contDiff_taylorMon2 l p₀)
    have hH22_cd : ContDiff ℝ smoothOrder H22 := hS22.mul (contDiff_taylorMon2 l p₀)
    have hH23_cd : ContDiff ℝ smoothOrder H23 := hS23.mul (contDiff_taylorMon2 l p₀)
    have hH33_cd : ContDiff ℝ smoothOrder H33 := hS33.mul (contDiff_taylorMon2 l p₀)
    obtain ⟨_, hωX, hωY, _, _, _, _, _⟩ := mul_taylorMon2_top_derivs l hl p₀ hSω
    obtain ⟨_, _, _, _, _, _, _, h22_xy⟩ := mul_taylorMon2_top_derivs l hl p₀ hS22
    obtain ⟨_, _, _, _, _, _, _, h23_xy⟩ := mul_taylorMon2_top_derivs l hl p₀ hS23
    obtain ⟨_, _, _, _, _, _, _, h33_xy⟩ := mul_taylorMon2_top_derivs l hl p₀ hS33
    have ew_α : ContDiffOn ℝ smoothOrder (kerrExpWeight b α_g) (cylH4 0 2) :=
      (contDiff_kerrExpWeight b α_g).contDiffOn
    obtain ⟨_, hlinGam_1⟩ := stage1Top_linChristoffel_1 b hb c c_g α_g hω_cd hH22_cd hH23_cd hH33_cd
    -- Evaluate `linRicci4 g₀ (linJetMetric4 J₀ δJ₀) z₀ 1 A` and `pderiv4 E (linRicci4 ... 1 A) z₀`:
    have hinv_C_cd : ∀ C D : Fin 4, (C = 2 ∨ C = 3) → (D = 2 ∨ D = 3) →
        ContDiffOn ℝ smoothOrder (fun w => invStage0Mat4 J_bg w C D) (cylH4 0 2) := by
      intro C D hC hD
      have hΔ_cd : ContDiffOn ℝ smoothOrder
          (fun w => J_bg.g22 (projH4 w) * J_bg.g33 (projH4 w) - (J_bg.g23 (projH4 w)) ^ 2) (cylH4 0 2) :=
        ((hp hbg_22).mul (hp hbg_33)).sub ((hp hbg_23).pow 2)
      have hΔ_ne_on : ∀ w ∈ cylH4 0 2,
          J_bg.g22 (projH4 w) * J_bg.g33 (projH4 w) - (J_bg.g23 (projH4 w)) ^ 2 ≠ 0 := by
        intro w _; obtain ⟨e1, e2, e3⟩ := unitKerrVacJet_g_eq b hb c (projH4 w)
        rw [e1, e2, e3, unitKerrHor_det_eq]; exact ne_of_gt (unitKerrHorDet_pos b _)
      rcases hC with rfl | rfl <;> rcases hD with rfl | rfl <;>
        (simp only [invStage0Mat4, Fin.isValue, Matrix.of_apply, Matrix.cons_val_two,
           Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
         first | exact (hp hbg_33).div hΔ_cd hΔ_ne_on
               | exact (hp hbg_23).neg.div hΔ_cd hΔ_ne_on
               | exact (hp hbg_22).div hΔ_cd hΔ_ne_on)
    have hH_j1 : ∀ {H : Pt2 → ℝ}, ContDiff ℝ smoothOrder H → XYJetZeroAt 1 p₀ (liftPt2_4 H) →
        Jet4ZeroAt 1 z₀ (liftPt2_4 H) := fun {H} hH hxy => by
      have := Jet4ZeroAt.of_xyJetZeroAt_projH4 hp₀ hv1 (contDiff_liftPt2_4 hH).contDiffOn hxy
      simpa [z₀, slicePt4, liftPt2_4_comp_projH4] using this
    have hγC_cd_j1 : ∀ C B : Fin 4, (C = 2 ∨ C = 3) → (B = 2 ∨ B = 3) →
        ContDiffOn ℝ smoothOrder (γC C B) (cylH4 0 2) ∧ Jet4ZeroAt 1 z₀ (γC C B) := by
      intro C B hC hB
      have h1_cd : ContDiffOn ℝ smoothOrder
          (fun w => if B = 2 then liftPt2_4 H22 w else liftPt2_4 H23 w) (cylH4 0 2) := by
        rcases hB with rfl | rfl <;> simp [(contDiff_liftPt2_4 hH22_cd).contDiffOn, (contDiff_liftPt2_4 hH23_cd).contDiffOn]
      have h2_cd : ContDiffOn ℝ smoothOrder
          (fun w => if B = 2 then liftPt2_4 H23 w else liftPt2_4 H33 w) (cylH4 0 2) := by
        rcases hB with rfl | rfl <;> simp [(contDiff_liftPt2_4 hH23_cd).contDiffOn, (contDiff_liftPt2_4 hH33_cd).contDiffOn]
      have h1_j1 : Jet4ZeroAt 1 z₀ (fun w => if B = 2 then liftPt2_4 H22 w else liftPt2_4 H23 w) := by
        rcases hB with rfl | rfl <;> simp [hH_j1 hH22_cd h22_xy, hH_j1 hH23_cd h23_xy]
      have h2_j1 : Jet4ZeroAt 1 z₀ (fun w => if B = 2 then liftPt2_4 H23 w else liftPt2_4 H33 w) := by
        rcases hB with rfl | rfl <;> simp [hH_j1 hH23_cd h23_xy, hH_j1 hH33_cd h33_xy]
      have i2 := hinv_C_cd C 2 hC (Or.inl rfl)
      have i3 := hinv_C_cd C 3 hC (Or.inr rfl)
      have hfac : ContDiffOn ℝ smoothOrder
          (fun w => (1 / 2 : ℝ) * (α_g * unitKerrKappa b * c_g) * kerrExpWeight b α_g w) (cylH4 0 2) :=
        contDiffOn_const.mul ew_α
      have hsum_cd := (i2.mul h1_cd).add (i3.mul h2_cd)
      have hsum_j1 := (Jet4ZeroAt.mul hopen hz₀_cyl i2 h1_cd h1_j1).add hopen hz₀_cyl
        (i2.mul h1_cd) (i3.mul h2_cd) (Jet4ZeroAt.mul hopen hz₀_cyl i3 h2_cd h2_j1)
      exact ⟨hfac.mul hsum_cd, Jet4ZeroAt.mul hopen hz₀_cyl hfac hsum_cd hsum_j1⟩
    have hRic1A_formula : ∀ (A : Fin 4), (A = 2 ∨ A = 3) → ∀ w : Vec4,
        linRicci4 g₀ (linJetMetric4 J₀ δJ₀) w 1 A =
          (1 / 2 : ℝ) * unitKerrKappa b * kerrExpWeight b (-1) w * pderiv4 A (liftPt2_4 ω_in) w +
          (pderiv4 2 (γC 2 A) w - pderiv4 A (γC 2 2) w) +
          (pderiv4 3 (γC 3 A) w - pderiv4 A (γC 3 3) w) +
          ∑ C ∈ ({2, 3} : Finset (Fin 4)), ∑ D ∈ ({2, 3} : Finset (Fin 4)),
            (christoffel4 g₀ w C C D * γC D A w - christoffel4 g₀ w C A D * γC D C w) := by
      intro A hA w
      obtain ⟨_, _, _, hG0, hG1, hGC⟩ := stage0_unitKerr_christoffel b hb c w
      have hfn_11 : (fun x => linChristoffel4 g₀ (linJetMetric4 J₀ δJ₀) x 1 1 1) =
          fun x => -unitKerrKappa b * kerrExpWeight b (-1) x * liftPt2_4 ω_in x := by
        ext x; rw [hlinGam_1]; simp
      have hfn_1A : (fun x => linChristoffel4 g₀ (linJetMetric4 J₀ δJ₀) x 1 A 1) =
          fun x => (1 / 2 : ℝ) * kerrExpWeight b (-1) x * pderiv4 A (liftPt2_4 ω_in) x := by
        ext x; rw [hlinGam_1]; rcases hA with rfl | rfl <;> simp
      have hfn_0 : ∀ μ : Fin 4,
          (fun x => linChristoffel4 g₀ (linJetMetric4 J₀ δJ₀) x 0 μ 1) = fun _ => 0 := by
        intro μ; ext x; rw [hlinGam_1]; fin_cases μ <;> simp
      have hfn_CB : ∀ C B : Fin 4, (C = 2 ∨ C = 3) → (B = 2 ∨ B = 3) →
          (fun x => linChristoffel4 g₀ (linJetMetric4 J₀ δJ₀) x C B 1) = γC C B := by
        intro C B hC hB; ext x; rw [hlinGam_1]
        rcases hC with rfl | rfl <;> rcases hB with rfl | rfl <;> simp [γC]
      have hd1_1A : pderiv4 1 (fun x => (1 / 2 : ℝ) * kerrExpWeight b (-1) x * pderiv4 A (liftPt2_4 ω_in) x) w =
          -(1 / 2 : ℝ) * unitKerrKappa b * kerrExpWeight b (-1) w * pderiv4 A (liftPt2_4 ω_in) w := by
        have hd_pA : ContDiff ℝ smoothOrder (pderiv4 A (liftPt2_4 ω_in)) := by
          rcases hA with rfl | rfl
          · rw [pderiv4_two_liftPt2_4 hω_cd]; exact contDiff_liftPt2_4 (contDiff_smooth_pderivX hω_cd)
          · rw [pderiv4_three_liftPt2_4 hω_cd]; exact contDiff_liftPt2_4 (contDiff_smooth_pderivY hω_cd)
        have hp1_pA : pderiv4 1 (pderiv4 A (liftPt2_4 ω_in)) w = 0 := by
          rcases hA with rfl | rfl
          · rw [pderiv4_two_liftPt2_4 hω_cd, pderiv4_one_liftPt2_4]
          · rw [pderiv4_three_liftPt2_4 hω_cd, pderiv4_one_liftPt2_4]
        have hrew : (fun x => (1 / 2 : ℝ) * kerrExpWeight b (-1) x * pderiv4 A (liftPt2_4 ω_in) x) =
            fun x => ((1 / 2 : ℝ) * kerrExpWeight b (-1) x) * pderiv4 A (liftPt2_4 ω_in) x := by ext x; ring
        rw [hrew, pderiv4_mul
              ((contDiff_const.mul (contDiff_kerrExpWeight b (-1))).differentiable (by simp [smoothOrder]) w)
              (hd_pA.differentiable (by simp [smoothOrder]) w) 1,
            pderiv4_const_mul ((contDiff_kerrExpWeight b (-1)).differentiable (by simp [smoothOrder]) w) (1 / 2) 1,
            pderiv4_one_kerrExpWeight, hp1_pA]
        ring
      have hdA_11 : pderiv4 A (fun x => -unitKerrKappa b * kerrExpWeight b (-1) x * liftPt2_4 ω_in x) w =
          -unitKerrKappa b * kerrExpWeight b (-1) w * pderiv4 A (liftPt2_4 ω_in) w := by
        have hA1 : A ≠ 1 := by rcases hA with rfl | rfl <;> decide
        have hrew : (fun x => -unitKerrKappa b * kerrExpWeight b (-1) x * liftPt2_4 ω_in x) =
            fun x => (-unitKerrKappa b) * (kerrExpWeight b (-1) x * liftPt2_4 ω_in x) := by ext x; ring
        rw [hrew, pderiv4_const_mul
              (((contDiff_kerrExpWeight b (-1)).mul (contDiff_liftPt2_4 hω_cd)).differentiable (by simp [smoothOrder]) w)
              (-unitKerrKappa b) A,
            pderiv4_mul ((contDiff_kerrExpWeight b (-1)).differentiable (by simp [smoothOrder]) w)
              ((contDiff_liftPt2_4 hω_cd).differentiable (by simp [smoothOrder]) w) A,
            pderiv4_kerrExpWeight_ne_one b (-1) A hA1]
        simp; ring
      unfold linRicci4 linRiemann4
      simp only [Fin.sum_univ_four, Fin.isValue,
        hfn_0 A, hfn_0 0, hfn_1A, hfn_11,
        hfn_CB 2 A (Or.inl rfl) hA, hfn_CB 2 2 (Or.inl rfl) (Or.inl rfl),
        hfn_CB 3 A (Or.inr rfl) hA, hfn_CB 3 3 (Or.inr rfl) (Or.inr rfl),
        pderiv4_zero_fn, hd1_1A, hdA_11]
      have hA_ne1 : ¬ (A = 1 ∧ (1 : Fin 4) = 1) := by rcases hA with rfl | rfl <;> decide
      have hA_01 : ∀ C : Fin 4, (C = 2 ∨ C = 3) → christoffel4 g₀ w C A 1 = 0 ∧
          christoffel4 g₀ w C A 0 = 0 ∧ christoffel4 g₀ w C 2 1 = 0 ∧ christoffel4 g₀ w C 3 1 = 0 ∧
          christoffel4 g₀ w C 2 0 = 0 ∧ christoffel4 g₀ w C 3 0 = 0 ∧
          christoffel4 g₀ w C 1 2 = 0 ∧ christoffel4 g₀ w C 1 3 = 0 ∧
          christoffel4 g₀ w C 1 1 = 0 ∧ christoffel4 g₀ w C 1 0 = 0 ∧
          christoffel4 g₀ w C 0 2 = 0 ∧ christoffel4 g₀ w C 0 3 = 0 ∧
          christoffel4 g₀ w C 0 1 = 0 ∧ christoffel4 g₀ w C 0 0 = 0 := fun C hC =>
        ⟨hGC C hC A 1 (Or.inr (Or.inr (Or.inr rfl))),
         hGC C hC A 0 (Or.inr (Or.inr (Or.inl rfl))),
         hGC C hC 2 1 (Or.inr (Or.inr (Or.inr rfl))),
         hGC C hC 3 1 (Or.inr (Or.inr (Or.inr rfl))),
         hGC C hC 2 0 (Or.inr (Or.inr (Or.inl rfl))),
         hGC C hC 3 0 (Or.inr (Or.inr (Or.inl rfl))),
         hGC C hC 1 2 (Or.inr (Or.inl rfl)),
         hGC C hC 1 3 (Or.inr (Or.inl rfl)),
         hGC C hC 1 1 (Or.inr (Or.inl rfl)),
         hGC C hC 1 0 (Or.inr (Or.inl rfl)),
         hGC C hC 0 2 (Or.inl rfl),
         hGC C hC 0 3 (Or.inl rfl),
         hGC C hC 0 1 (Or.inl rfl),
         hGC C hC 0 0 (Or.inl rfl)⟩
      have hlinGam_w := hlinGam_1 w
      dsimp only [g₀, J₀, J_bg, δJ₀, γC, stage1TopGammaC] at hlinGam_w hA_01 ⊢
      rcases hA with rfl | rfl <;>
        (simp only [hG0, hG1, hlinGam_w,
           (hA_01 2 (Or.inl rfl)).1, (hA_01 2 (Or.inl rfl)).2.1, (hA_01 2 (Or.inl rfl)).2.2.1,
           (hA_01 2 (Or.inl rfl)).2.2.2.1, (hA_01 2 (Or.inl rfl)).2.2.2.2.1,
           (hA_01 2 (Or.inl rfl)).2.2.2.2.2.1, (hA_01 2 (Or.inl rfl)).2.2.2.2.2.2.1,
           (hA_01 2 (Or.inl rfl)).2.2.2.2.2.2.2.1, (hA_01 2 (Or.inl rfl)).2.2.2.2.2.2.2.2.1,
           (hA_01 2 (Or.inl rfl)).2.2.2.2.2.2.2.2.2.1, (hA_01 2 (Or.inl rfl)).2.2.2.2.2.2.2.2.2.2.1,
           (hA_01 2 (Or.inl rfl)).2.2.2.2.2.2.2.2.2.2.2.1, (hA_01 2 (Or.inl rfl)).2.2.2.2.2.2.2.2.2.2.2.2.1,
           (hA_01 2 (Or.inl rfl)).2.2.2.2.2.2.2.2.2.2.2.2.2,
           (hA_01 3 (Or.inr rfl)).1, (hA_01 3 (Or.inr rfl)).2.1, (hA_01 3 (Or.inr rfl)).2.2.1,
           (hA_01 3 (Or.inr rfl)).2.2.2.1, (hA_01 3 (Or.inr rfl)).2.2.2.2.1,
           (hA_01 3 (Or.inr rfl)).2.2.2.2.2.1, (hA_01 3 (Or.inr rfl)).2.2.2.2.2.2.1,
           (hA_01 3 (Or.inr rfl)).2.2.2.2.2.2.2.1, (hA_01 3 (Or.inr rfl)).2.2.2.2.2.2.2.2.1,
           (hA_01 3 (Or.inr rfl)).2.2.2.2.2.2.2.2.2.1, (hA_01 3 (Or.inr rfl)).2.2.2.2.2.2.2.2.2.2.1,
           (hA_01 3 (Or.inr rfl)).2.2.2.2.2.2.2.2.2.2.2.1, (hA_01 3 (Or.inr rfl)).2.2.2.2.2.2.2.2.2.2.2.2.1,
           (hA_01 3 (Or.inr rfl)).2.2.2.2.2.2.2.2.2.2.2.2.2,
           Fin.isValue, Fin.reduceEq, or_self, or_true, or_false, and_self, and_true, and_false, ↓reduceIte,
           Finset.sum_insert (by decide : (2 : Fin 4) ∉ ({3} : Finset (Fin 4))), Finset.sum_singleton]
         ring)
    -- Smoothness of `christoffel4 g₀ · C μ D` on `cylH4 0 2`:
    have hGam0_cd : ∀ σ r s : Fin 4,
        ContDiffOn ℝ smoothOrder (fun w => christoffel4 g₀ w σ r s) (cylH4 0 2) := by
      have hΔ_cd : ContDiffOn ℝ smoothOrder
          (fun w => J_bg.g22 (projH4 w) * J_bg.g33 (projH4 w) - (J_bg.g23 (projH4 w)) ^ 2) (cylH4 0 2) :=
        ((hp hbg_22).mul (hp hbg_33)).sub ((hp hbg_23).pow 2)
      have hΔ_ne_on : ∀ w ∈ cylH4 0 2,
          J_bg.g22 (projH4 w) * J_bg.g33 (projH4 w) - (J_bg.g23 (projH4 w)) ^ 2 ≠ 0 := by
        intro w _; obtain ⟨e1, e2, e3⟩ := unitKerrVacJet_g_eq b hb c (projH4 w)
        rw [e1, e2, e3, unitKerrHor_det_eq]; exact ne_of_gt (unitKerrHorDet_pos b _)
      have hΩ_ne_on : ∀ w ∈ cylH4 0 2, 2 * (J_bg.Ω₀ (projH4 w)) ^ 2 ≠ 0 := by
        intro w _; dsimp only [J_bg]; rw [unitKerrVacJet_Ω₀_eq]
        exact mul_ne_zero two_ne_zero (pow_ne_zero 2 (ne_of_gt (Real.exp_pos _)))
      have hinv_cd : ∀ i j : Fin 4, ContDiffOn ℝ smoothOrder (fun w => (g₀ w)⁻¹ i j) (cylH4 0 2) := by
        intro i j
        have hfn : (fun w => (g₀ w)⁻¹ i j) = fun w => invStage0Mat4 J_bg w i j := by
          ext w; rw [hinv0_all w]
        rw [hfn]
        fin_cases i <;> fin_cases j <;>
          simp only [invStage0Mat4, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
            Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
        all_goals
          first
          | exact contDiffOn_const
          | exact ((contDiffOn_const (c := (2 : ℝ))).mul ((hp hbg_Ω).pow 2)).inv hΩ_ne_on |>.neg
          | exact (hp hbg_33).div hΔ_cd hΔ_ne_on
          | exact (hp hbg_23).neg.div hΔ_cd hΔ_ne_on
          | exact (hp hbg_22).div hΔ_cd hΔ_ne_on
      intro σ r s
      exact contDiffOn_const.mul (ContDiffOn.sum fun ρ _ =>
        (hinv_cd σ ρ).mul
          (((contDiffOn_smooth_pderiv4 hopen r (hg0_cd s ρ)).add
            (contDiffOn_smooth_pderiv4 hopen s (hg0_cd r ρ))).sub
            (contDiffOn_smooth_pderiv4 hopen ρ (hg0_cd r s))))
    -- Evaluate `linRicci4 g₀ (linJetMetric4 J₀ δJ₀) z₀ 1 A = 0` and `pderiv4 E (linRicci4 ... 1 A) z₀`:
    have hpA_ω_j1 : ∀ A : Fin 4, (A = 2 ∨ A = 3) →
        ContDiffOn ℝ smoothOrder (pderiv4 A (liftPt2_4 ω_in)) (cylH4 0 2) ∧
        pderiv4 A (liftPt2_4 ω_in) z₀ = 0 := by
      intro A hA
      rcases hA with rfl | rfl
      · rw [pderiv4_two_liftPt2_4 hω_cd]
        exact ⟨(contDiff_liftPt2_4 (contDiff_smooth_pderivX hω_cd)).contDiffOn,
          by simpa [z₀] using hωX⟩
      · rw [pderiv4_three_liftPt2_4 hω_cd]
        exact ⟨(contDiff_liftPt2_4 (contDiff_smooth_pderivY hω_cd)).contDiffOn,
          by simpa [z₀] using hωY⟩
    have hRic1A_z0 : ∀ A : Fin 4, (A = 2 ∨ A = 3) →
        linRicci4 g₀ (linJetMetric4 J₀ δJ₀) z₀ 1 A = 0 := by
      intro A hA
      have hγ0 : ∀ C B : Fin 4, (C = 2 ∨ C = 3) → (B = 2 ∨ B = 3) → γC C B z₀ = 0 :=
        fun C B hC hB => (hγC_cd_j1 C B hC hB).2.1
      rw [hRic1A_formula A hA z₀, (hpA_ω_j1 A hA).2,
          (hγC_cd_j1 2 A (Or.inl rfl) hA).2.2 2,
          (hγC_cd_j1 2 2 (Or.inl rfl) (Or.inl rfl)).2.2 A,
          (hγC_cd_j1 3 A (Or.inr rfl) hA).2.2 3,
          (hγC_cd_j1 3 3 (Or.inr rfl) (Or.inr rfl)).2.2 A]
      simp only [Finset.sum_insert (by decide : (2 : Fin 4) ∉ ({3} : Finset (Fin 4))),
        Finset.sum_singleton,
        hγ0 2 A (Or.inl rfl) hA, hγ0 3 A (Or.inr rfl) hA,
        hγ0 2 2 (Or.inl rfl) (Or.inl rfl),
        hγ0 3 2 (Or.inr rfl) (Or.inl rfl),
        hγ0 2 3 (Or.inl rfl) (Or.inr rfl),
        hγ0 3 3 (Or.inr rfl) (Or.inr rfl)]
      ring
    have hd2_γC : ∀ (E D C B : Fin 4), (E = 2 ∨ E = 3) → (D = 2 ∨ D = 3) →
        (C = 2 ∨ C = 3) → (B = 2 ∨ B = 3) →
        pderiv4 E (pderiv4 D (γC C B)) z₀ =
          (1 / 2 : ℝ) * (α_g * unitKerrKappa b * c_g) *
            (invStage0Mat4 J_bg z₀ C 2 *
              pderiv4 E (pderiv4 D (if B = 2 then liftPt2_4 H22 else liftPt2_4 H23)) z₀ +
             invStage0Mat4 J_bg z₀ C 3 *
              pderiv4 E (pderiv4 D (if B = 2 then liftPt2_4 H23 else liftPt2_4 H33)) z₀) := by
      intro E D C B _ _ hC hB
      have h1_cd : ContDiffOn ℝ smoothOrder
          (if B = 2 then liftPt2_4 H22 else liftPt2_4 H23) (cylH4 0 2) := by
        rcases hB with rfl | rfl <;> simp [(contDiff_liftPt2_4 hH22_cd).contDiffOn, (contDiff_liftPt2_4 hH23_cd).contDiffOn]
      have h2_cd : ContDiffOn ℝ smoothOrder
          (if B = 2 then liftPt2_4 H23 else liftPt2_4 H33) (cylH4 0 2) := by
        rcases hB with rfl | rfl <;> simp [(contDiff_liftPt2_4 hH23_cd).contDiffOn, (contDiff_liftPt2_4 hH33_cd).contDiffOn]
      have h1_j1 : Jet4ZeroAt 1 z₀ (if B = 2 then liftPt2_4 H22 else liftPt2_4 H23) := by
        rcases hB with rfl | rfl <;> simp [hH_j1 hH22_cd h22_xy, hH_j1 hH23_cd h23_xy]
      have h2_j1 : Jet4ZeroAt 1 z₀ (if B = 2 then liftPt2_4 H23 else liftPt2_4 H33) := by
        rcases hB with rfl | rfl <;> simp [hH_j1 hH23_cd h23_xy, hH_j1 hH33_cd h33_xy]
      let a2 := fun w => (1 / 2 : ℝ) * (α_g * unitKerrKappa b * c_g) * kerrExpWeight b α_g w *
        invStage0Mat4 J_bg w C 2
      let a3 := fun w => (1 / 2 : ℝ) * (α_g * unitKerrKappa b * c_g) * kerrExpWeight b α_g w *
        invStage0Mat4 J_bg w C 3
      have ha2_cd : ContDiffOn ℝ smoothOrder a2 (cylH4 0 2) :=
        (contDiffOn_const.mul ew_α).mul (hinv_C_cd C 2 hC (Or.inl rfl))
      have ha3_cd : ContDiffOn ℝ smoothOrder a3 (cylH4 0 2) :=
        (contDiffOn_const.mul ew_α).mul (hinv_C_cd C 3 hC (Or.inr rfl))
      have hγ_eq : γC C B = fun w =>
          a2 w * (if B = 2 then liftPt2_4 H22 else liftPt2_4 H23) w +
          a3 w * (if B = 2 then liftPt2_4 H23 else liftPt2_4 H33) w := by
        ext w; dsimp only [γC, stage1TopGammaC, a2, a3]; split_ifs <;> ring
      have hd1_sum : EqOn (pderiv4 D (γC C B))
          (fun w => pderiv4 D (fun x => a2 x * (if B = 2 then liftPt2_4 H22 else liftPt2_4 H23) x) w +
            pderiv4 D (fun x => a3 x * (if B = 2 then liftPt2_4 H23 else liftPt2_4 H33) x) w)
          (cylH4 0 2) := by
        intro w hw
        rw [hγ_eq]
        exact pderiv4_add (hdiff_cyl (ha2_cd.mul h1_cd) w hw) (hdiff_cyl (ha3_cd.mul h2_cd) w hw) D
      rw [pderiv4_eq_of_eventuallyEq (Filter.eventually_of_mem (hopen.mem_nhds hz₀_cyl) hd1_sum) E,
          pderiv4_add (hdiff_cyl (contDiffOn_smooth_pderiv4 hopen D (ha2_cd.mul h1_cd)) z₀ hz₀_cyl)
            (hdiff_cyl (contDiffOn_smooth_pderiv4 hopen D (ha3_cd.mul h2_cd)) z₀ hz₀_cyl) E,
          pderiv4_two_mul_zero_right hopen hz₀_cyl ha2_cd h1_cd h1_j1 E D,
          pderiv4_two_mul_zero_right hopen hz₀_cyl ha3_cd h2_cd h2_j1 E D]
      dsimp only [a2, a3, z₀]
      rw [kerrExpWeight_slicePt4]
      ring
    have hpE_Ric1A : ∀ (E A : Fin 4), (E = 2 ∨ E = 3) → (A = 2 ∨ A = 3) →
        pderiv4 E (fun w => linRicci4 g₀ (linJetMetric4 J₀ δJ₀) w 1 A) z₀ =
          (1 / 2 : ℝ) * unitKerrKappa b * pderiv4 E (pderiv4 A (liftPt2_4 ω_in)) z₀ +
          (pderiv4 E (pderiv4 2 (γC 2 A)) z₀ - pderiv4 E (pderiv4 A (γC 2 2)) z₀) +
          (pderiv4 E (pderiv4 3 (γC 3 A)) z₀ - pderiv4 E (pderiv4 A (γC 3 3)) z₀) := by
      intro E A _ hA
      have hquad_j1 : Jet4ZeroAt 1 z₀
          (fun w => ∑ C ∈ ({2, 3} : Finset (Fin 4)), ∑ D ∈ ({2, 3} : Finset (Fin 4)),
            (christoffel4 g₀ w C C D * γC D A w - christoffel4 g₀ w C A D * γC D C w)) := by
        have hpair : ∀ (C D : Fin 4), (C = 2 ∨ C = 3) → (D = 2 ∨ D = 3) →
            ContDiffOn ℝ smoothOrder
              (fun w => christoffel4 g₀ w C C D * γC D A w - christoffel4 g₀ w C A D * γC D C w)
              (cylH4 0 2) ∧
            Jet4ZeroAt 1 z₀
              (fun w => christoffel4 g₀ w C C D * γC D A w - christoffel4 g₀ w C A D * γC D C w) := by
          intro C D hC hD
          have c1 := (hGam0_cd C C D).mul (hγC_cd_j1 D A hD hA).1
          have c2 := (hGam0_cd C A D).mul (hγC_cd_j1 D C hD hC).1
          have j1 := Jet4ZeroAt.mul hopen hz₀_cyl (hGam0_cd C C D) (hγC_cd_j1 D A hD hA).1
            (hγC_cd_j1 D A hD hA).2
          have j2 := Jet4ZeroAt.mul hopen hz₀_cyl (hGam0_cd C A D) (hγC_cd_j1 D C hD hC).1
            (hγC_cd_j1 D C hD hC).2
          exact ⟨c1.sub c2, j1.sub hopen hz₀_cyl c1 c2 j2⟩
        have hrew : (fun w => ∑ C ∈ ({2, 3} : Finset (Fin 4)), ∑ D ∈ ({2, 3} : Finset (Fin 4)),
              (christoffel4 g₀ w C C D * γC D A w - christoffel4 g₀ w C A D * γC D C w)) =
            fun w => ((christoffel4 g₀ w 2 2 2 * γC 2 A w - christoffel4 g₀ w 2 A 2 * γC 2 2 w) +
              (christoffel4 g₀ w 2 2 3 * γC 3 A w - christoffel4 g₀ w 2 A 3 * γC 3 2 w)) +
              ((christoffel4 g₀ w 3 3 2 * γC 2 A w - christoffel4 g₀ w 3 A 2 * γC 2 3 w) +
              (christoffel4 g₀ w 3 3 3 * γC 3 A w - christoffel4 g₀ w 3 A 3 * γC 3 3 w)) := by
          ext w
          simp only [Finset.sum_insert (by decide : (2 : Fin 4) ∉ ({3} : Finset (Fin 4))),
            Finset.sum_singleton]
        rw [hrew]
        have p22 := hpair 2 2 (Or.inl rfl) (Or.inl rfl)
        have p23 := hpair 2 3 (Or.inl rfl) (Or.inr rfl)
        have p32 := hpair 3 2 (Or.inr rfl) (Or.inl rfl)
        have p33 := hpair 3 3 (Or.inr rfl) (Or.inr rfl)
        exact (p22.2.add hopen hz₀_cyl p22.1 p23.1 p23.2).add hopen hz₀_cyl
          (p22.1.add p23.1) (p32.1.add p33.1) (p32.2.add hopen hz₀_cyl p32.1 p33.1 p33.2)
      have hquad_cd : ContDiffOn ℝ smoothOrder
          (fun w => ∑ C ∈ ({2, 3} : Finset (Fin 4)), ∑ D ∈ ({2, 3} : Finset (Fin 4)),
            (christoffel4 g₀ w C C D * γC D A w - christoffel4 g₀ w C A D * γC D C w)) (cylH4 0 2) :=
        ContDiffOn.sum fun C hC => ContDiffOn.sum fun D hD => by
          have hC' : C = 2 ∨ C = 3 := by fin_cases C <;> simp at hC ⊢
          have hD' : D = 2 ∨ D = 3 := by fin_cases D <;> simp at hD ⊢
          exact ((hGam0_cd C C D).mul (hγC_cd_j1 D A hD' hA).1).sub
            ((hGam0_cd C A D).mul (hγC_cd_j1 D C hD' hC').1)
      have hom_cd : ContDiffOn ℝ smoothOrder
          (fun w => (1 / 2 : ℝ) * unitKerrKappa b * kerrExpWeight b (-1) w *
            pderiv4 A (liftPt2_4 ω_in) w) (cylH4 0 2) :=
        (contDiffOn_const.mul (contDiff_kerrExpWeight b (-1)).contDiffOn).mul (hpA_ω_j1 A hA).1
      have ht2_cd : ContDiffOn ℝ smoothOrder
          (fun w => pderiv4 2 (γC 2 A) w - pderiv4 A (γC 2 2) w) (cylH4 0 2) :=
        (contDiffOn_smooth_pderiv4 hopen 2 (hγC_cd_j1 2 A (Or.inl rfl) hA).1).sub
          (contDiffOn_smooth_pderiv4 hopen A (hγC_cd_j1 2 2 (Or.inl rfl) (Or.inl rfl)).1)
      have ht3_cd : ContDiffOn ℝ smoothOrder
          (fun w => pderiv4 3 (γC 3 A) w - pderiv4 A (γC 3 3) w) (cylH4 0 2) :=
        (contDiffOn_smooth_pderiv4 hopen 3 (hγC_cd_j1 3 A (Or.inr rfl) hA).1).sub
          (contDiffOn_smooth_pderiv4 hopen A (hγC_cd_j1 3 3 (Or.inr rfl) (Or.inr rfl)).1)
      have hfn_eq : (fun w => linRicci4 g₀ (linJetMetric4 J₀ δJ₀) w 1 A) =
          fun w => (((1 / 2 : ℝ) * unitKerrKappa b * kerrExpWeight b (-1) w *
              pderiv4 A (liftPt2_4 ω_in) w +
            (pderiv4 2 (γC 2 A) w - pderiv4 A (γC 2 2) w)) +
            (pderiv4 3 (γC 3 A) w - pderiv4 A (γC 3 3) w)) +
            ∑ C ∈ ({2, 3} : Finset (Fin 4)), ∑ D ∈ ({2, 3} : Finset (Fin 4)),
              (christoffel4 g₀ w C C D * γC D A w - christoffel4 g₀ w C A D * γC D C w) := by
        ext w; rw [hRic1A_formula A hA w]
      rw [hfn_eq,
          pderiv4_add (hdiff_cyl ((hom_cd.add ht2_cd).add ht3_cd) z₀ hz₀_cyl)
            (hdiff_cyl hquad_cd z₀ hz₀_cyl) E,
          hquad_j1.2 E, add_zero,
          pderiv4_add (hdiff_cyl (hom_cd.add ht2_cd) z₀ hz₀_cyl) (hdiff_cyl ht3_cd z₀ hz₀_cyl) E,
          pderiv4_add (hdiff_cyl hom_cd z₀ hz₀_cyl) (hdiff_cyl ht2_cd z₀ hz₀_cyl) E,
          pderiv4_sub (hdiff_cyl (contDiffOn_smooth_pderiv4 hopen 2 (hγC_cd_j1 2 A (Or.inl rfl) hA).1) z₀ hz₀_cyl)
            (hdiff_cyl (contDiffOn_smooth_pderiv4 hopen A (hγC_cd_j1 2 2 (Or.inl rfl) (Or.inl rfl)).1) z₀ hz₀_cyl) E,
          pderiv4_sub (hdiff_cyl (contDiffOn_smooth_pderiv4 hopen 3 (hγC_cd_j1 3 A (Or.inr rfl) hA).1) z₀ hz₀_cyl)
            (hdiff_cyl (contDiffOn_smooth_pderiv4 hopen A (hγC_cd_j1 3 3 (Or.inr rfl) (Or.inr rfl)).1) z₀ hz₀_cyl) E]
      have hom_d : pderiv4 E (fun w => ((1 / 2 : ℝ) * unitKerrKappa b * kerrExpWeight b (-1) w) *
          pderiv4 A (liftPt2_4 ω_in) w) z₀ =
          (1 / 2 : ℝ) * unitKerrKappa b * pderiv4 E (pderiv4 A (liftPt2_4 ω_in)) z₀ := by
        rw [pderiv4_mul
              (hdiff_cyl (contDiffOn_const.mul (contDiff_kerrExpWeight b (-1)).contDiffOn) z₀ hz₀_cyl)
              (hdiff_cyl (hpA_ω_j1 A hA).1 z₀ hz₀_cyl) E,
            (hpA_ω_j1 A hA).2]
        dsimp only [z₀]; rw [kerrExpWeight_slicePt4]; ring
      change pderiv4 E (fun w => ((1 / 2 : ℝ) * unitKerrKappa b * kerrExpWeight b (-1) w) *
        pderiv4 A (liftPt2_4 ω_in) w) z₀ + _ + _ = _
      rw [hom_d]
    have hRic_unproj_cd : ∀ A : Fin 4, (A = 2 ∨ A = 3) →
        ContDiffOn ℝ smoothOrder (fun w => linRicci4 g₀ (linJetMetric4 J₀ δJ₀) w 1 A) (cylH4 0 2) := by
      intro A hA
      have hquad_cd : ContDiffOn ℝ smoothOrder
          (fun w => ∑ C ∈ ({2, 3} : Finset (Fin 4)), ∑ D ∈ ({2, 3} : Finset (Fin 4)),
            (christoffel4 g₀ w C C D * γC D A w - christoffel4 g₀ w C A D * γC D C w)) (cylH4 0 2) :=
        ContDiffOn.sum fun C hC => ContDiffOn.sum fun D hD => by
          have hC' : C = 2 ∨ C = 3 := by fin_cases C <;> simp at hC ⊢
          have hD' : D = 2 ∨ D = 3 := by fin_cases D <;> simp at hD ⊢
          exact ((hGam0_cd C C D).mul (hγC_cd_j1 D A hD' hA).1).sub
            ((hGam0_cd C A D).mul (hγC_cd_j1 D C hD' hC').1)
      have hom_cd : ContDiffOn ℝ smoothOrder
          (fun w => (1 / 2 : ℝ) * unitKerrKappa b * kerrExpWeight b (-1) w *
            pderiv4 A (liftPt2_4 ω_in) w) (cylH4 0 2) :=
        (contDiffOn_const.mul (contDiff_kerrExpWeight b (-1)).contDiffOn).mul (hpA_ω_j1 A hA).1
      have ht2_cd : ContDiffOn ℝ smoothOrder
          (fun w => pderiv4 2 (γC 2 A) w - pderiv4 A (γC 2 2) w) (cylH4 0 2) :=
        (contDiffOn_smooth_pderiv4 hopen 2 (hγC_cd_j1 2 A (Or.inl rfl) hA).1).sub
          (contDiffOn_smooth_pderiv4 hopen A (hγC_cd_j1 2 2 (Or.inl rfl) (Or.inl rfl)).1)
      have ht3_cd : ContDiffOn ℝ smoothOrder
          (fun w => pderiv4 3 (γC 3 A) w - pderiv4 A (γC 3 3) w) (cylH4 0 2) :=
        (contDiffOn_smooth_pderiv4 hopen 3 (hγC_cd_j1 3 A (Or.inr rfl) hA).1).sub
          (contDiffOn_smooth_pderiv4 hopen A (hγC_cd_j1 3 3 (Or.inr rfl) (Or.inr rfl)).1)
      have hr : (fun w => linRicci4 g₀ (linJetMetric4 J₀ δJ₀) w 1 A) =
          fun w => (((1 / 2 : ℝ) * unitKerrKappa b * kerrExpWeight b (-1) w *
              pderiv4 A (liftPt2_4 ω_in) w +
            (pderiv4 2 (γC 2 A) w - pderiv4 A (γC 2 2) w)) +
            (pderiv4 3 (γC 3 A) w - pderiv4 A (γC 3 3) w)) +
            ∑ C ∈ ({2, 3} : Finset (Fin 4)), ∑ D ∈ ({2, 3} : Finset (Fin 4)),
              (christoffel4 g₀ w C C D * γC D A w - christoffel4 g₀ w C A D * γC D C w) := by
        ext w; rw [hRic1A_formula A hA w]
      rw [hr]; exact ((hom_cd.add ht2_cd).add ht3_cd).add hquad_cd
    exact ⟨hRic1A_formula, hRic1A_z0, hd2_γC, hpE_Ric1A, hinv_C_cd, hRic_unproj_cd⟩

private lemma stage1Top_qA_props (b : ℝ) (hb : |b| < 1) (c : Bool)
    {p₀ : Pt2} (hp₀ : p₀ ∈ stereoDisk2 4)
    (l : Fin 6) (hl : l = 3 ∨ l = 4 ∨ l = 5)
    (c_g α_g : ℝ) {Sω S22 S23 S33 : Pt2 → ℝ}
    (hSω : ContDiff ℝ smoothOrder Sω) (hS22 : ContDiff ℝ smoothOrder S22)
    (hS23 : ContDiff ℝ smoothOrder S23) (hS33 : ContDiff ℝ smoothOrder S33) :
    let z₀ := slicePt4 p₀
    let J_bg := unitKerrVacJet b hb c
    let J₀ := J_bg.toStage0
    let g₀ := jetDoubleNullMetric4 J₀
    let ω_in := fun q => Sω q * taylorMon2 l p₀ q
    let H22 := fun q => S22 q * taylorMon2 l p₀ q
    let H23 := fun q => S23 q * taylorMon2 l p₀ q
    let H33 := fun q => S33 q * taylorMon2 l p₀ q
    let δJ₀ := stage1TopPertJet b c_g α_g ω_in H22 H23 H33
    let μ_div := α_g * unitKerrKappa b
    let qA := stage1TopQ b hb c c_g α_g ω_in H22 H23 H33
    ∀ A : Fin 4, (A = 2 ∨ A = 3) →
      ContDiffOn ℝ smoothOrder (qA A) (cylH4 0 2) ∧
      qA A z₀ = 0 ∧
      (∀ E : Fin 4, (E = 2 ∨ E = 3) →
        pderiv4 E (qA A) z₀ =
          (-4 / μ_div) * pderiv4 E (fun w => linRicci4 g₀ (linJetMetric4 J₀ δJ₀) w 1 A) z₀) := by
    intro z₀ J_bg J₀ g₀ ω_in H22 H23 H33 δJ₀ μ_div qA A hA
    have hopen := isOpen_cylH4 0 2
    have hdiff_cyl : ∀ {f : Vec4 → ℝ}, ContDiffOn ℝ smoothOrder f (cylH4 0 2) →
        ∀ w ∈ cylH4 0 2, DifferentiableAt ℝ f w :=
      fun hf w hw => (hf.contDiffAt (hopen.mem_nhds hw)).differentiableAt (by simp [smoothOrder])
    have hz₀_cyl : z₀ ∈ cylH4 0 2 := (slicePt4_mem_cylH4_of_disk4 hp₀).1
    have hv1 : (1 : ℝ) ∈ Ioo (0 : ℝ) 2 := by norm_num
    obtain ⟨_, hst0_f, _⟩ := jetFamilySmoothOn4_unitKerrVacJet b hb c
    obtain ⟨hbg_Ω, hbg_22, hbg_23, hbg_33, hbg_b12, hbg_b13, _⟩ :=
      contDiffOn_unitKerrVacJet_fields b hb c
    have hp : ∀ {f : Vec4 → ℝ}, ContDiffOn ℝ smoothOrder f (cylH4 0 2) →
        ContDiffOn ℝ smoothOrder (fun z => f (projH4 z)) (cylH4 0 2) :=
      fun hf => hf.comp contDiff_projH4.contDiffOn fun _ hw => projH4_mem_cylH4.mpr hw
    have hbg_Ω_z0 : J_bg.Ω₀ z₀ = 1 := unitKerrVacJet_Ω₀_slicePt4 b hb c p₀
    have hω_cd : ContDiff ℝ smoothOrder ω_in := hSω.mul (contDiff_taylorMon2 l p₀)
    have hH22_cd : ContDiff ℝ smoothOrder H22 := hS22.mul (contDiff_taylorMon2 l p₀)
    have hH23_cd : ContDiff ℝ smoothOrder H23 := hS23.mul (contDiff_taylorMon2 l p₀)
    have hH33_cd : ContDiff ℝ smoothOrder H33 := hS33.mul (contDiff_taylorMon2 l p₀)
    obtain ⟨_, _, _, _, _, _, _, hω_xy⟩ := mul_taylorMon2_top_derivs l hl p₀ hSω
    obtain ⟨_, _, _, _, _, _, _, h22_xy⟩ := mul_taylorMon2_top_derivs l hl p₀ hS22
    obtain ⟨_, _, _, _, _, _, _, h23_xy⟩ := mul_taylorMon2_top_derivs l hl p₀ hS23
    obtain ⟨_, _, _, _, _, _, _, h33_xy⟩ := mul_taylorMon2_top_derivs l hl p₀ hS33
    have ew_half : ContDiffOn ℝ smoothOrder (kerrExpWeight b (-1 / 2)) (cylH4 0 2) :=
      (contDiff_kerrExpWeight b (-1 / 2)).contDiffOn
    have ew_α : ContDiffOn ℝ smoothOrder (kerrExpWeight b α_g) (cylH4 0 2) :=
      (contDiff_kerrExpWeight b α_g).contDiffOn
    have hH_j1 : ∀ {H : Pt2 → ℝ}, ContDiff ℝ smoothOrder H → XYJetZeroAt 1 p₀ (liftPt2_4 H) →
        Jet4ZeroAt 1 z₀ (liftPt2_4 H) := fun {H} hH hxy => by
      have := Jet4ZeroAt.of_xyJetZeroAt_projH4 hp₀ hv1 (contDiff_liftPt2_4 hH).contDiffOn hxy
      simpa [z₀, slicePt4, liftPt2_4_comp_projH4] using this
    obtain ⟨hδJ₀_sm, _⟩ := stage1Top_linChristoffel_1 b hb c c_g α_g hω_cd hH22_cd hH23_cd hH33_cd
    obtain ⟨_, hRic1A_z0, _, _, _, hRic_unproj_cd_all⟩ :=
      stage1Top_ric1A_eval b hb c hp₀ l hl c_g α_g hSω hS22 hS23 hS33
    let δdrift := stage1TopDrift b hb c c_g α_g ω_in H22 H23 H33
    obtain ⟨hlin0_p_cd, hric0_p_cd⟩ := contDiffOn_stage_linRicci_projH4_of_jetSmoothOn4 b hb c J₀
      (fun k => (unitKerrVacJet_forall_nat_cd b hb c k).toStage0) rfl hst0_f hδJ₀_sm
    have hquot_eq : (fun w => 2 * δJ₀.Ω₀ w / J_bg.Ω₀ w) =
        fun w => kerrExpWeight b (-1) w * liftPt2_4 ω_in w := by
      ext w
      dsimp only [δJ₀, stage1TopPertJet, zeroJetData4, liftPt2_4]
      rw [unitKerrVacJet_Ω₀_eq]
      have he1 : kerrExpWeight b (1 / 2) w ≠ 0 := ne_of_gt (Real.exp_pos _)
      have hm : kerrExpWeight b (-1) w * kerrExpWeight b (1 / 2) w = kerrExpWeight b (-1 / 2) w := by
        rw [kerrExpWeight_mul]; congr 1; ring
      rw [div_eq_iff he1]
      linear_combination (ω_in (w 2, w 3)) * hm.symm
    have hd1_quot_eq : (fun z => pderiv4 1 (fun w => 2 * δJ₀.Ω₀ w / J_bg.Ω₀ w) (projH4 z)) =
        fun z => (-unitKerrKappa b * kerrExpWeight b (-1) z) * liftPt2_4 ω_in z := by
      ext z; rw [hquot_eq]
      rw [pderiv4_mul
            ((contDiff_kerrExpWeight b (-1)).differentiable (by simp [smoothOrder]) (projH4 z))
            ((contDiff_liftPt2_4 hω_cd).differentiable (by simp [smoothOrder]) (projH4 z)) 1,
          pderiv4_one_kerrExpWeight, pderiv4_one_liftPt2_4]
      simp [liftPt2_4, kerrExpWeight_projH4]; try ring
    have hd1_g_eq : ∀ {H : Pt2 → ℝ}, ContDiff ℝ smoothOrder H →
        (fun z => pderiv4 1 (fun w => c_g * kerrExpWeight b α_g w * H (w 2, w 3)) (projH4 z)) =
        fun z => ((α_g * unitKerrKappa b * c_g) * kerrExpWeight b α_g z) * liftPt2_4 H z := by
      intro H hH; ext z
      have hr : (fun w : Vec4 => c_g * kerrExpWeight b α_g w * H (w 2, w 3)) =
          fun w => kerrExpWeight b α_g w * (c_g * liftPt2_4 H w) := by ext w; dsimp [liftPt2_4]; ring
      rw [hr, pderiv4_mul
            ((contDiff_kerrExpWeight b α_g).differentiable (by simp [smoothOrder]) (projH4 z))
            ((contDiff_const.mul (contDiff_liftPt2_4 hH)).differentiable (by simp [smoothOrder]) (projH4 z)) 1,
          pderiv4_one_kerrExpWeight,
          pderiv4_const_mul ((contDiff_liftPt2_4 hH).differentiable (by simp [smoothOrder]) (projH4 z)) c_g 1,
          pderiv4_one_liftPt2_4]
      simp [liftPt2_4, kerrExpWeight_projH4]; try ring
    have hΔ2_cd : ContDiffOn ℝ smoothOrder
        (fun z => (2 * (J_bg.g22 (projH4 z) * J_bg.g33 (projH4 z) - (J_bg.g23 (projH4 z)) ^ 2))⁻¹)
        (cylH4 0 2) :=
      ((contDiffOn_const (c := (2 : ℝ))).mul
        (((hp hbg_22).mul (hp hbg_33)).sub ((hp hbg_23).pow 2))).inv fun z _ => by
        obtain ⟨e1, e2, e3⟩ := unitKerrVacJet_g_eq b hb c (projH4 z)
        rw [e1, e2, e3, unitKerrHor_det_eq]
        exact mul_ne_zero two_ne_zero (ne_of_gt (unitKerrHorDet_pos b _))
    have ew_m1 : ContDiffOn ℝ smoothOrder (kerrExpWeight b (-1)) (cylH4 0 2) :=
      (contDiff_kerrExpWeight b (-1)).contDiffOn
    have hdrift_cd_j1 : ContDiffOn ℝ smoothOrder δdrift (cylH4 0 2) ∧ Jet4ZeroAt 1 z₀ δdrift := by
      have c0_cd := (contDiffOn_const (c := -unitKerrKappa b)).mul ew_m1
      have t0_cd := c0_cd.mul (contDiff_liftPt2_4 hω_cd).contDiffOn
      have t0_j1 := Jet4ZeroAt.mul hopen hz₀_cyl c0_cd (contDiff_liftPt2_4 hω_cd).contDiffOn
        (hH_j1 hω_cd hω_xy)
      have ca_cd := contDiffOn_const (c := α_g * unitKerrKappa b * c_g).mul ew_α
      have d22_cd := ((hp hbg_33).mul ca_cd).mul (contDiff_liftPt2_4 hH22_cd).contDiffOn
      have d33_cd := ((hp hbg_22).mul ca_cd).mul (contDiff_liftPt2_4 hH33_cd).contDiffOn
      have d23_cd := (((contDiffOn_const (c := (2 : ℝ))).mul (hp hbg_23)).mul ca_cd).mul
        (contDiff_liftPt2_4 hH23_cd).contDiffOn
      have d22_j1 := Jet4ZeroAt.mul hopen hz₀_cyl ((hp hbg_33).mul ca_cd)
        (contDiff_liftPt2_4 hH22_cd).contDiffOn (hH_j1 hH22_cd h22_xy)
      have d33_j1 := Jet4ZeroAt.mul hopen hz₀_cyl ((hp hbg_22).mul ca_cd)
        (contDiff_liftPt2_4 hH33_cd).contDiffOn (hH_j1 hH33_cd h33_xy)
      have d23_j1 := Jet4ZeroAt.mul hopen hz₀_cyl
        (((contDiffOn_const (c := (2 : ℝ))).mul (hp hbg_23)).mul ca_cd)
        (contDiff_liftPt2_4 hH23_cd).contDiffOn (hH_j1 hH23_cd h23_xy)
      have num_cd := (d22_cd.add d33_cd).sub d23_cd
      have num_j1 := (d22_j1.add hopen hz₀_cyl d22_cd d33_cd d33_j1).sub hopen hz₀_cyl
        (d22_cd.add d33_cd) d23_cd d23_j1
      have hrew : δdrift = fun z =>
          ((-unitKerrKappa b * kerrExpWeight b (-1) z) * liftPt2_4 ω_in z) -
          (2 * (J_bg.g22 (projH4 z) * J_bg.g33 (projH4 z) - (J_bg.g23 (projH4 z)) ^ 2))⁻¹ *
            (((J_bg.g33 (projH4 z) * ((α_g * unitKerrKappa b * c_g) * kerrExpWeight b α_g z)) * liftPt2_4 H22 z +
              (J_bg.g22 (projH4 z) * ((α_g * unitKerrKappa b * c_g) * kerrExpWeight b α_g z)) * liftPt2_4 H33 z) -
             ((2 * J_bg.g23 (projH4 z) * ((α_g * unitKerrKappa b * c_g) * kerrExpWeight b α_g z)) * liftPt2_4 H23 z)) := by
        ext z; dsimp only [δdrift, stage1TopDrift, δJ₀, stage1TopPertJet, zeroJetData4]
        have e0 := congrFun hd1_quot_eq z
        have e22 := congrFun (hd1_g_eq hH22_cd) z
        have e23 := congrFun (hd1_g_eq hH23_cd) z
        have e33 := congrFun (hd1_g_eq hH33_cd) z
        dsimp only [δJ₀, stage1TopPertJet, zeroJetData4] at e0
        rw [e0, e22, e23, e33]; ring
      rw [hrew]
      exact ⟨t0_cd.sub (hΔ2_cd.mul num_cd),
        t0_j1.sub hopen hz₀_cyl t0_cd (hΔ2_cd.mul num_cd)
          (Jet4ZeroAt.mul hopen hz₀_cyl hΔ2_cd num_cd num_j1)⟩
    have hPbg_cd : ContDiffOn ℝ smoothOrder
        (fun z => if A = 2 then -(J_bg.g22 (projH4 z) * J_bg.b12 (projH4 z) + J_bg.g23 (projH4 z) * J_bg.b13 (projH4 z))
          else -(J_bg.g23 (projH4 z) * J_bg.b12 (projH4 z) + J_bg.g33 (projH4 z) * J_bg.b13 (projH4 z)))
        (cylH4 0 2) := by
      rcases hA with rfl | rfl <;> simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]
      · exact (((hp hbg_22).mul (hp hbg_b12)).add ((hp hbg_23).mul (hp hbg_b13))).neg
      · exact (((hp hbg_23).mul (hp hbg_b12)).add ((hp hbg_33).mul (hp hbg_b13))).neg
    let remA : Vec4 → ℝ := fun z =>
      μ_div⁻¹ * (
        (if A = 2 then -(J_bg.g22 (projH4 z) * J_bg.b12 (projH4 z) + J_bg.g23 (projH4 z) * J_bg.b13 (projH4 z))
         else -(J_bg.g23 (projH4 z) * J_bg.b12 (projH4 z) + J_bg.g33 (projH4 z) * J_bg.b13 (projH4 z))) * δdrift z -
        (8 * J_bg.Ω₀ (projH4 z) * ricci4 g₀ (projH4 z) 1 A * (1 / 2 : ℝ) * kerrExpWeight b (-1 / 2) z) *
          liftPt2_4 ω_in z) +
        (if A = 2 then (J_bg.b12 (projH4 z) * c_g * kerrExpWeight b α_g z) * liftPt2_4 H22 z +
           (J_bg.b13 (projH4 z) * c_g * kerrExpWeight b α_g z) * liftPt2_4 H23 z
         else (J_bg.b12 (projH4 z) * c_g * kerrExpWeight b α_g z) * liftPt2_4 H23 z +
           (J_bg.b13 (projH4 z) * c_g * kerrExpWeight b α_g z) * liftPt2_4 H33 z)
    have hrem_cd_j1 : ContDiffOn ℝ smoothOrder remA (cylH4 0 2) ∧ Jet4ZeroAt 1 z₀ remA := by
      have s1_cd := hPbg_cd.mul hdrift_cd_j1.1
      have s1_j1 := Jet4ZeroAt.mul hopen hz₀_cyl hPbg_cd hdrift_cd_j1.1 hdrift_cd_j1.2
      have c8_cd := ((((contDiffOn_const (c := (8 : ℝ))).mul (hp hbg_Ω)).mul (hric0_p_cd 1 A)).mul
        (contDiffOn_const (c := (1 / 2 : ℝ)))).mul ew_half
      have s2_cd := c8_cd.mul (contDiff_liftPt2_4 hω_cd).contDiffOn
      have s2_j1 := Jet4ZeroAt.mul hopen hz₀_cyl c8_cd (contDiff_liftPt2_4 hω_cd).contDiffOn
        (hH_j1 hω_cd hω_xy)
      have sm_cd := (contDiffOn_const (c := μ_div⁻¹)).mul (s1_cd.sub s2_cd)
      have sm_j1 := (s1_j1.sub hopen hz₀_cyl s1_cd s2_cd s2_j1).const_mul hopen hz₀_cyl μ_div⁻¹
        (s1_cd.sub s2_cd)
      have cb12 := ((hp hbg_b12).mul (contDiffOn_const (c := c_g))).mul ew_α
      have cb13 := ((hp hbg_b13).mul (contDiffOn_const (c := c_g))).mul ew_α
      have st_cd : ContDiffOn ℝ smoothOrder
          (fun z => if A = 2 then (J_bg.b12 (projH4 z) * c_g * kerrExpWeight b α_g z) * liftPt2_4 H22 z +
             (J_bg.b13 (projH4 z) * c_g * kerrExpWeight b α_g z) * liftPt2_4 H23 z
           else (J_bg.b12 (projH4 z) * c_g * kerrExpWeight b α_g z) * liftPt2_4 H23 z +
             (J_bg.b13 (projH4 z) * c_g * kerrExpWeight b α_g z) * liftPt2_4 H33 z) (cylH4 0 2) := by
        rcases hA with rfl | rfl <;> simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]
        · exact (cb12.mul (contDiff_liftPt2_4 hH22_cd).contDiffOn).add
            (cb13.mul (contDiff_liftPt2_4 hH23_cd).contDiffOn)
        · exact (cb12.mul (contDiff_liftPt2_4 hH23_cd).contDiffOn).add
            (cb13.mul (contDiff_liftPt2_4 hH33_cd).contDiffOn)
      have st_j1 : Jet4ZeroAt 1 z₀
          (fun z => if A = 2 then (J_bg.b12 (projH4 z) * c_g * kerrExpWeight b α_g z) * liftPt2_4 H22 z +
             (J_bg.b13 (projH4 z) * c_g * kerrExpWeight b α_g z) * liftPt2_4 H23 z
           else (J_bg.b12 (projH4 z) * c_g * kerrExpWeight b α_g z) * liftPt2_4 H23 z +
             (J_bg.b13 (projH4 z) * c_g * kerrExpWeight b α_g z) * liftPt2_4 H33 z) := by
        rcases hA with rfl | rfl <;> simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]
        · exact (Jet4ZeroAt.mul hopen hz₀_cyl cb12 (contDiff_liftPt2_4 hH22_cd).contDiffOn
            (hH_j1 hH22_cd h22_xy)).add hopen hz₀_cyl
            (cb12.mul (contDiff_liftPt2_4 hH22_cd).contDiffOn)
            (cb13.mul (contDiff_liftPt2_4 hH23_cd).contDiffOn)
            (Jet4ZeroAt.mul hopen hz₀_cyl cb13 (contDiff_liftPt2_4 hH23_cd).contDiffOn
              (hH_j1 hH23_cd h23_xy))
        · exact (Jet4ZeroAt.mul hopen hz₀_cyl cb12 (contDiff_liftPt2_4 hH23_cd).contDiffOn
            (hH_j1 hH23_cd h23_xy)).add hopen hz₀_cyl
            (cb12.mul (contDiff_liftPt2_4 hH23_cd).contDiffOn)
            (cb13.mul (contDiff_liftPt2_4 hH33_cd).contDiffOn)
            (Jet4ZeroAt.mul hopen hz₀_cyl cb13 (contDiff_liftPt2_4 hH33_cd).contDiffOn
              (hH_j1 hH33_cd h33_xy))
      exact ⟨sm_cd.add st_cd, sm_j1.add hopen hz₀_cyl sm_cd st_cd st_j1⟩
    have hmain_cd : ContDiffOn ℝ smoothOrder
        (fun z => ((-4 / μ_div) * (J_bg.Ω₀ (projH4 z)) ^ 2) *
          linRicci4 g₀ (linJetMetric4 J₀ δJ₀) (projH4 z) 1 A) (cylH4 0 2) :=
      (contDiffOn_const.mul ((hp hbg_Ω).pow 2)).mul (hlin0_p_cd 1 A)
    have hqA_split : qA A = fun z =>
        ((-4 / μ_div) * (J_bg.Ω₀ (projH4 z)) ^ 2) *
          linRicci4 g₀ (linJetMetric4 J₀ δJ₀) (projH4 z) 1 A + remA z := by
      ext z
      dsimp only [qA, stage1TopQ, δdrift, stage1TopDrift, remA, δJ₀, stage1TopPertJet, zeroJetData4, liftPt2_4]
      simp only [kerrExpWeight_projH4, projH4_two, projH4_three]
      split_ifs <;> ring
    refine ⟨hqA_split ▸ hmain_cd.add hrem_cd_j1.1, ?_, fun E hE => ?_⟩
    · rw [hqA_split]
      have hrem0 : remA z₀ = 0 := hrem_cd_j1.2.1
      change ((-4 / μ_div) * (J_bg.Ω₀ (projH4 z₀)) ^ 2) *
        linRicci4 g₀ (linJetMetric4 J₀ δJ₀) (projH4 z₀) 1 A + remA z₀ = 0
      rw [hrem0]
      have hpz : projH4 z₀ = z₀ := projH4_slicePt4 p₀
      rw [hpz, hRic1A_z0 A hA]; ring
    · rw [hqA_split,
          pderiv4_add (hdiff_cyl hmain_cd z₀ hz₀_cyl) (hdiff_cyl hrem_cd_j1.1 z₀ hz₀_cyl) E,
          hrem_cd_j1.2.2 E, add_zero,
          pderiv4_mul (hdiff_cyl (contDiffOn_const.mul ((hp hbg_Ω).pow 2)) z₀ hz₀_cyl)
            (hdiff_cyl (hlin0_p_cd 1 A) z₀ hz₀_cyl) E]
      have hRic_unproj_cd := hRic_unproj_cd_all A hA
      have hE0 : E ≠ 0 := by rcases hE with rfl | rfl <;> decide
      have hpz : projH4 z₀ = z₀ := projH4_slicePt4 p₀
      have hp_ric_E : pderiv4 E (fun z => linRicci4 g₀ (linJetMetric4 J₀ δJ₀) (projH4 z) 1 A) z₀ =
          pderiv4 E (fun w => linRicci4 g₀ (linJetMetric4 J₀ δJ₀) w 1 A) z₀ := by
        have hd_p : DifferentiableAt ℝ (fun w => linRicci4 g₀ (linJetMetric4 J₀ δJ₀) w 1 A) (projH4 z₀) := by
          rw [hpz]; exact hdiff_cyl hRic_unproj_cd z₀ hz₀_cyl
        rw [pderiv4_comp_projH4_ne_zero hd_p hE0, hpz]
      rw [hpz, hRic1A_z0 A hA, hbg_Ω_z0, hp_ric_E]
      ring

private lemma stage2TopMod_jet2 (b : ℝ) (hb : |b| < 1) (c : Bool)
    {p₀ : Pt2} (hp₀ : p₀ ∈ stereoDisk2 4)
    (l : Fin 6) (hl : l = 3 ∨ l = 4 ∨ l = 5)
    (c_g α_g : ℝ) {Sω S22 S23 S33 : Pt2 → ℝ}
    (hSω : ContDiff ℝ smoothOrder Sω) (hS22 : ContDiff ℝ smoothOrder S22)
    (hS23 : ContDiff ℝ smoothOrder S23) (hS33 : ContDiff ℝ smoothOrder S33) :
    let z₀ := slicePt4 p₀
    let J_bg := unitKerrVacJet b hb c
    let J₁ := J_bg.toStage1
    let ω_in := fun q => Sω q * taylorMon2 l p₀ q
    let H22 := fun q => S22 q * taylorMon2 l p₀ q
    let H23 := fun q => S23 q * taylorMon2 l p₀ q
    let H33 := fun q => S33 q * taylorMon2 l p₀ q
    let δJ₀ := stage1TopPertJet b c_g α_g ω_in H22 H23 H33
    let μ_div := α_g * unitKerrKappa b
    let δJ₁ := linStage1Step μ_div b hb c δJ₀
    let g₁_mod := stage2TopMod b hb c c_g α_g ω_in H22 H23 H33
    (∀ a d : Fin 4, ContDiffOn ℝ smoothOrder (fun z => g₁_mod z a d) (cylH4 0 2)) ∧
    (∀ a d : Fin 4, Jet4ZeroAt 1 z₀ (fun z => g₁_mod z a d)) ∧
    (∀ i : Fin 3,
      linStage2RHS b hb c δJ₁ z₀ i =
        -2 * linRicci4 (jetDoubleNullMetric4 J₁) g₁_mod z₀ (tanPairA i) (tanPairB i)) := by
    intro z₀ J_bg J₁ ω_in H22 H23 H33 δJ₀ μ_div δJ₁ g₁_mod
    have hopen := isOpen_cylH4 0 2
    have hz₀_cyl : z₀ ∈ cylH4 0 2 := (slicePt4_mem_cylH4_of_disk4 hp₀).1
    have hv1 : (1 : ℝ) ∈ Ioo (0 : ℝ) 2 := by norm_num
    let J₀ := J_bg.toStage0
    let g₀ := jetDoubleNullMetric4 J₀
    obtain ⟨_, _, hst1_f, _⟩ := jetFamilySmoothOn4_unitKerrVacJet b hb c
    obtain ⟨hbg_Ω, hbg_22, hbg_23, hbg_33, hbg_b12, hbg_b13, _⟩ :=
      contDiffOn_unitKerrVacJet_fields b hb c
    obtain ⟨hU1_open, hH1_mem, hg1_cd, hg1_det, _⟩ := unitKerrStage_domain_and_smooth b hb c J₁
      (fun k => (unitKerrVacJet_forall_nat_cd b hb c k).toStage1) rfl
    have hz₀_U1 : z₀ ∈ jetDoubleNullDomain4 0 2 J₁ := hH1_mem z₀ hz₀_cyl (slicePt4_zero p₀)
    have hsub1 : jetDoubleNullDomain4 0 2 J₁ ⊆ cylH4 0 2 := fun _ hw => hw.1
    have hp : ∀ {f : Vec4 → ℝ}, ContDiffOn ℝ smoothOrder f (cylH4 0 2) →
        ContDiffOn ℝ smoothOrder (fun z => f (projH4 z)) (cylH4 0 2) :=
      fun hf => hf.comp contDiff_projH4.contDiffOn fun _ hw => projH4_mem_cylH4.mpr hw
    have hu : ContDiffOn ℝ smoothOrder (fun z : Vec4 => z 0) (cylH4 0 2) :=
      (coordCLM4 0).contDiff.contDiffOn
    have hbg_Ω_z0 : J_bg.Ω₀ z₀ = 1 := unitKerrVacJet_Ω₀_slicePt4 b hb c p₀
    have hω_cd : ContDiff ℝ smoothOrder ω_in := hSω.mul (contDiff_taylorMon2 l p₀)
    have hH22_cd : ContDiff ℝ smoothOrder H22 := hS22.mul (contDiff_taylorMon2 l p₀)
    have hH23_cd : ContDiff ℝ smoothOrder H23 := hS23.mul (contDiff_taylorMon2 l p₀)
    have hH33_cd : ContDiff ℝ smoothOrder H33 := hS33.mul (contDiff_taylorMon2 l p₀)
    obtain ⟨hω0, _, _, _, _, _, _, hω_xy⟩ := mul_taylorMon2_top_derivs l hl p₀ hSω
    obtain ⟨h22_0, _, _, _, _, _, _, h22_xy⟩ := mul_taylorMon2_top_derivs l hl p₀ hS22
    obtain ⟨h23_0, _, _, _, _, _, _, h23_xy⟩ := mul_taylorMon2_top_derivs l hl p₀ hS23
    obtain ⟨h33_0, _, _, _, _, _, _, h33_xy⟩ := mul_taylorMon2_top_derivs l hl p₀ hS33
    have ew_α : ContDiffOn ℝ smoothOrder (kerrExpWeight b α_g) (cylH4 0 2) :=
      (contDiff_kerrExpWeight b α_g).contDiffOn
    have hH_j1 : ∀ {H : Pt2 → ℝ}, ContDiff ℝ smoothOrder H → XYJetZeroAt 1 p₀ (liftPt2_4 H) →
        Jet4ZeroAt 1 z₀ (liftPt2_4 H) := fun {H} hH hxy => by
      have := Jet4ZeroAt.of_xyJetZeroAt_projH4 hp₀ hv1 (contDiff_liftPt2_4 hH).contDiffOn hxy
      simpa [z₀, slicePt4, liftPt2_4_comp_projH4] using this
    obtain ⟨hδJ₀_sm, _⟩ := stage1Top_linChristoffel_1 b hb c c_g α_g hω_cd hH22_cd hH23_cd hH33_cd
    have hδJ₁_sm : JetSmoothOn4 δJ₁ := jetSmoothOn4_linStage1Step μ_div b hb c hδJ₀_sm
    let qA := stage1TopQ b hb c c_g α_g ω_in H22 H23 H33
    have hqA_props := stage1Top_qA_props b hb c hp₀ l hl c_g α_g hSω hS22 hS23 hS33
    let q2 := qA 2
    let q3 := qA 3
    obtain ⟨hq2_cd, hq2_z0, _⟩ := hqA_props 2 (Or.inl rfl)
    obtain ⟨hq3_cd, hq3_z0, _⟩ := hqA_props 3 (Or.inr rfl)
    have hg₁_mod_cd : ∀ a d : Fin 4, ContDiffOn ℝ smoothOrder (fun z => g₁_mod z a d) (cylH4 0 2) := by
      intro a d
      fin_cases a <;> fin_cases d <;>
        simp only [g₁_mod, stage2TopMod, q2, q3, qA, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      all_goals
        first
        | exact contDiffOn_const
        | exact (contDiff_const.mul (contDiff_liftPt2_4 hω_cd)).contDiffOn
        | exact hu.mul (hp hq2_cd)
        | exact hu.mul (hp hq3_cd)
        | exact (contDiff_const.mul (contDiff_liftPt2_4 hH22_cd)).contDiffOn
        | exact (contDiff_const.mul (contDiff_liftPt2_4 hH23_cd)).contDiffOn
        | exact (contDiff_const.mul (contDiff_liftPt2_4 hH33_cd)).contDiffOn
    have hg₁_mod_jet1 : ∀ a d : Fin 4, Jet4ZeroAt 1 z₀ (fun z => g₁_mod z a d) := by
      have uq_j1 : ∀ {q : Vec4 → ℝ}, ContDiffOn ℝ smoothOrder q (cylH4 0 2) → q z₀ = 0 →
          Jet4ZeroAt 1 z₀ (fun z => z 0 * q (projH4 z)) := fun {q} hq hqz => by
        have h0 : Jet4ZeroAt 0 z₀ (fun z => q (projH4 z)) := by
          dsimp [Jet4ZeroAt]; rw [projH4_slicePt4]; exact hqz
        exact h0.coord0_mul hopen hz₀_cyl (slicePt4_zero p₀) (hp hq)
      intro a d
      fin_cases a <;> fin_cases d <;>
        simp only [g₁_mod, stage2TopMod, q2, q3, qA, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      all_goals
        first
        | exact Jet4ZeroAt.zero _ _
        | exact (hH_j1 hω_cd hω_xy).const_mul hopen hz₀_cyl (-2) (contDiff_liftPt2_4 hω_cd).contDiffOn
        | exact uq_j1 hq2_cd hq2_z0
        | exact uq_j1 hq3_cd hq3_z0
        | exact (hH_j1 hH22_cd h22_xy).const_mul hopen hz₀_cyl c_g (contDiff_liftPt2_4 hH22_cd).contDiffOn
        | exact (hH_j1 hH23_cd h23_xy).const_mul hopen hz₀_cyl c_g (contDiff_liftPt2_4 hH23_cd).contDiffOn
        | exact (hH_j1 hH33_cd h33_xy).const_mul hopen hz₀_cyl c_g (contDiff_liftPt2_4 hH33_cd).contDiffOn
    -- Show `linJetMetric4 J₁ δJ₁ - g₁_mod` vanishes to order `2` at `z₀`!
    have hgb1_cancel : ∀ z : Vec4,
        -(J_bg.g22 (projH4 z) * δJ₁.b12 (projH4 z) + J_bg.g23 (projH4 z) * δJ₁.b13 (projH4 z)) =
          q2 (projH4 z) ∧
        -(J_bg.g23 (projH4 z) * δJ₁.b12 (projH4 z) + J_bg.g33 (projH4 z) * δJ₁.b13 (projH4 z)) =
          q3 (projH4 z) := by
      intro z
      have hΔz : (unitKerrVacJet b hb c).g22 (projH4 z) * (unitKerrVacJet b hb c).g33 (projH4 z) -
          ((unitKerrVacJet b hb c).g23 (projH4 z)) ^ 2 ≠ 0 := by
        obtain ⟨e1, e2, e3⟩ := unitKerrVacJet_g_eq b hb c (projH4 z)
        rw [e1, e2, e3, unitKerrHor_det_eq]; exact ne_of_gt (unitKerrHorDet_pos b _)
      have halg : ∀ (a22 a23 a33 x2 x3 : ℝ), a22 * a33 - a23 ^ 2 ≠ 0 →
          -(a22 * (-(a33 * x2 - a23 * x3) / (a22 * a33 - a23 ^ 2)) +
            a23 * (-(-a23 * x2 + a22 * x3) / (a22 * a33 - a23 ^ 2))) = x2 ∧
          -(a23 * (-(a33 * x2 - a23 * x3) / (a22 * a33 - a23 ^ 2)) +
            a33 * (-(-a23 * x2 + a22 * x3) / (a22 * a33 - a23 ^ 2))) = x3 := by
        intro a22 a23 a33 x2 x3 hd
        have calc_div : ∀ u v w : ℝ, -(u / (a22 * a33 - a23 ^ 2) + v / (a22 * a33 - a23 ^ 2)) = w ↔
            -(u + v) = w * (a22 * a33 - a23 ^ 2) := fun u v w => by
          rw [← add_div, ← neg_div, div_eq_iff hd]
        simp only [mul_div_assoc', calc_div]
        constructor <;> ring
      have hb12_eq : δJ₁.b12 (projH4 z) =
          -(J_bg.g33 (projH4 z) * q2 z - J_bg.g23 (projH4 z) * q3 z) /
            (J_bg.g22 (projH4 z) * J_bg.g33 (projH4 z) - (J_bg.g23 (projH4 z)) ^ 2) := by
        dsimp only [J_bg, δJ₁, linStage1Step, q2, q3, qA, stage1TopQ, stage1TopDrift, δJ₀, stage1TopPertJet, g₀, J₀]
        simp only [projH4_idem, Fin.isValue, Fin.reduceEq, ↓reduceIte]
        ring
      have hb13_eq : δJ₁.b13 (projH4 z) =
          -(-J_bg.g23 (projH4 z) * q2 z + J_bg.g22 (projH4 z) * q3 z) /
            (J_bg.g22 (projH4 z) * J_bg.g33 (projH4 z) - (J_bg.g23 (projH4 z)) ^ 2) := by
        dsimp only [J_bg, δJ₁, linStage1Step, q2, q3, qA, stage1TopQ, stage1TopDrift, δJ₀, stage1TopPertJet, g₀, J₀]
        simp only [projH4_idem, Fin.isValue, Fin.reduceEq, ↓reduceIte]
        ring
      have hq2_p : q2 (projH4 z) = q2 z := by dsimp [q2, qA, stage1TopQ, stage1TopDrift]; simp [projH4_idem]
      have hq3_p : q3 (projH4 z) = q3 z := by dsimp [q3, qA, stage1TopQ, stage1TopDrift]; simp [projH4_idem]
      rw [hq2_p, hq3_p, hb12_eq, hb13_eq]
      exact halg (J_bg.g22 (projH4 z)) (J_bg.g23 (projH4 z)) (J_bg.g33 (projH4 z)) (q2 z) (q3 z) hΔz
    obtain ⟨_, _, _, _, h1_b12, h1_b13, _⟩ := contDiffOn_cylH4_of_jetSmoothOn4 hδJ₁_sm
    have hb12_z0 : δJ₁.b12 (projH4 z₀) = 0 := by
      have heq : δJ₁.b12 (projH4 z₀) =
          -(J_bg.g33 (projH4 z₀) * qA 2 z₀ - J_bg.g23 (projH4 z₀) * qA 3 z₀) /
            (J_bg.g22 (projH4 z₀) * J_bg.g33 (projH4 z₀) - (J_bg.g23 (projH4 z₀)) ^ 2) := by
        dsimp only [J_bg, δJ₁, linStage1Step, qA, stage1TopQ, stage1TopDrift, δJ₀, stage1TopPertJet, g₀, J₀]
        simp only [projH4_idem, Fin.isValue, Fin.reduceEq, ↓reduceIte]
        ring
      rw [heq]; dsimp only [qA, z₀, ω_in, H22, H23, H33]; rw [hq2_z0, hq3_z0]; ring
    have hb13_z0 : δJ₁.b13 (projH4 z₀) = 0 := by
      have heq : δJ₁.b13 (projH4 z₀) =
          -(-J_bg.g23 (projH4 z₀) * qA 2 z₀ + J_bg.g22 (projH4 z₀) * qA 3 z₀) /
            (J_bg.g22 (projH4 z₀) * J_bg.g33 (projH4 z₀) - (J_bg.g23 (projH4 z₀)) ^ 2) := by
        dsimp only [J_bg, δJ₁, linStage1Step, qA, stage1TopQ, stage1TopDrift, δJ₀, stage1TopPertJet, g₀, J₀]
        simp only [projH4_idem, Fin.isValue, Fin.reduceEq, ↓reduceIte]
        ring
      rw [heq]; dsimp only [qA, z₀, ω_in, H22, H23, H33]; rw [hq2_z0, hq3_z0]; ring
    have hsub1_jet2 : ∀ a d : Fin 4,
        Jet4ZeroAt 2 z₀ (fun z => linJetMetric4 J₁ δJ₁ z a d - g₁_mod z a d) := by
      have hfreeze_H : ∀ {H : Pt2 → ℝ}, ContDiff ℝ smoothOrder H → XYJetZeroAt 1 p₀ (liftPt2_4 H) →
          Jet4ZeroAt 2 z₀ (fun z => c_g * kerrExpWeight b α_g z * liftPt2_4 H z - c_g * liftPt2_4 H z) := by
        intro H hH hxy
        have hrew : (fun z => c_g * kerrExpWeight b α_g z * liftPt2_4 H z - c_g * liftPt2_4 H z) =
            fun z => (c_g * (kerrExpWeight b α_g z - 1)) * liftPt2_4 H z := by ext z; ring
        rw [hrew]
        exact Jet4ZeroAt.mul_of_zero_left hopen hz₀_cyl
          (contDiffOn_const.mul (ew_α.sub contDiffOn_const))
          (contDiff_liftPt2_4 hH).contDiffOn
          (by dsimp [z₀]; rw [kerrExpWeight_slicePt4]; ring)
          (hH_j1 hH hxy)
      have hu2_zero_j2 : ∀ {F : Vec4 → ℝ}, ContDiffOn ℝ smoothOrder F (cylH4 0 2) → F z₀ = 0 →
          Jet4ZeroAt 2 z₀ (fun z => (z 0) ^ 2 * F z) := fun {F} hF hFz => by
        have h0 : Jet4ZeroAt 0 z₀ F := hFz
        have h1 := h0.coord0_mul hopen hz₀_cyl (slicePt4_zero p₀) hF
        have h2 := h1.coord0_mul hopen hz₀_cyl (slicePt4_zero p₀) (hu.mul hF)
        have hr : (fun z => (z 0) ^ 2 * F z) = fun z => z 0 * (z 0 * F z) := by ext z; ring
        rw [hr]; exact h2
      have h11_j2 : Jet4ZeroAt 2 z₀ (fun z => linJetMetric4 J₁ δJ₁ z 1 1 - 0) := by
        let F11 : Vec4 → ℝ := fun z =>
          let p := projH4 z
          c_g * kerrExpWeight b α_g z * liftPt2_4 H22 z * (J_bg.b12 p) ^ 2 +
          2 * J_bg.g22 p * J_bg.b12 p * δJ₁.b12 p +
          2 * c_g * kerrExpWeight b α_g z * liftPt2_4 H23 z * J_bg.b12 p * J_bg.b13 p +
          2 * J_bg.g23 p * δJ₁.b12 p * J_bg.b13 p +
          2 * J_bg.g23 p * J_bg.b12 p * δJ₁.b13 p +
          c_g * kerrExpWeight b α_g z * liftPt2_4 H33 z * (J_bg.b13 p) ^ 2 +
          2 * J_bg.g33 p * J_bg.b13 p * δJ₁.b13 p
        have hF11_cd : ContDiffOn ℝ smoothOrder F11 (cylH4 0 2) := by
          have cH22 := (((contDiffOn_const (c := c_g)).mul ew_α).mul (contDiff_liftPt2_4 hH22_cd).contDiffOn).mul ((hp hbg_b12).pow 2)
          have cb1 := ((((contDiffOn_const (c := (2 : ℝ))).mul (hp hbg_22)).mul (hp hbg_b12)).mul (hp h1_b12))
          have cH23 := (((((contDiffOn_const (c := 2 * c_g)).mul ew_α).mul (contDiff_liftPt2_4 hH23_cd).contDiffOn).mul (hp hbg_b12)).mul (hp hbg_b13))
          have cb2 := ((((contDiffOn_const (c := (2 : ℝ))).mul (hp hbg_23)).mul (hp h1_b12)).mul (hp hbg_b13))
          have cb3 := ((((contDiffOn_const (c := (2 : ℝ))).mul (hp hbg_23)).mul (hp hbg_b12)).mul (hp h1_b13))
          have cH33 := (((contDiffOn_const (c := c_g)).mul ew_α).mul (contDiff_liftPt2_4 hH33_cd).contDiffOn).mul ((hp hbg_b13).pow 2)
          have cb4 := ((((contDiffOn_const (c := (2 : ℝ))).mul (hp hbg_33)).mul (hp hbg_b13)).mul (hp h1_b13))
          have hr : F11 = fun z =>
              (((((c_g * kerrExpWeight b α_g z * liftPt2_4 H22 z * (J_bg.b12 (projH4 z)) ^ 2 +
                   2 * J_bg.g22 (projH4 z) * J_bg.b12 (projH4 z) * δJ₁.b12 (projH4 z)) +
                  (2 * c_g * kerrExpWeight b α_g z) * liftPt2_4 H23 z * J_bg.b12 (projH4 z) * J_bg.b13 (projH4 z)) +
                 2 * J_bg.g23 (projH4 z) * δJ₁.b12 (projH4 z) * J_bg.b13 (projH4 z)) +
                2 * J_bg.g23 (projH4 z) * J_bg.b12 (projH4 z) * δJ₁.b13 (projH4 z)) +
               c_g * kerrExpWeight b α_g z * liftPt2_4 H33 z * (J_bg.b13 (projH4 z)) ^ 2) +
              2 * J_bg.g33 (projH4 z) * J_bg.b13 (projH4 z) * δJ₁.b13 (projH4 z) := by
            ext z; rfl
          rw [hr]; exact (((((cH22.add cb1).add cH23).add cb2).add cb3).add cH33).add cb4
        have hF11_z0 : F11 z₀ = 0 := by
          dsimp only [F11]
          have e22 : liftPt2_4 H22 z₀ = 0 := by
            change H22 ((slicePt4 p₀) 2, (slicePt4 p₀) 3) = 0
            have hpt0 : ((slicePt4 p₀) 2, (slicePt4 p₀) 3) = p₀ := by ext <;> simp [slicePt4, mkVec4]
            rw [hpt0]; exact h22_0
          have e23 : liftPt2_4 H23 z₀ = 0 := by
            change H23 ((slicePt4 p₀) 2, (slicePt4 p₀) 3) = 0
            have hpt0 : ((slicePt4 p₀) 2, (slicePt4 p₀) 3) = p₀ := by ext <;> simp [slicePt4, mkVec4]
            rw [hpt0]; exact h23_0
          have e33 : liftPt2_4 H33 z₀ = 0 := by
            change H33 ((slicePt4 p₀) 2, (slicePt4 p₀) 3) = 0
            have hpt0 : ((slicePt4 p₀) 2, (slicePt4 p₀) 3) = p₀ := by ext <;> simp [slicePt4, mkVec4]
            rw [hpt0]; exact h33_0
          rw [e22, e23, e33, hb12_z0, hb13_z0]; ring
        have hrew : (fun z => linJetMetric4 J₁ δJ₁ z 1 1 - 0) = fun z => (z 0) ^ 2 * F11 z := by
          ext z
          simp [linJetMetric4, jetBeta2, jetBeta3, jetGamma22, jetGamma23, jetGamma33,
            J₁, DoubleNullJetData4.toStage1, δJ₁, linStage1Step, δJ₀, stage1TopPertJet, zeroJetData4,
            F11, liftPt2_4, kerrExpWeight_projH4]
          ring
        rw [hrew]; exact hu2_zero_j2 hF11_cd hF11_z0
      have hu_H_j2 : ∀ (W : Vec4 → ℝ) {H : Pt2 → ℝ},
          ContDiffOn ℝ smoothOrder W (cylH4 0 2) → ContDiff ℝ smoothOrder H →
          XYJetZeroAt 1 p₀ (liftPt2_4 H) →
          Jet4ZeroAt 2 z₀ (fun z => z 0 * (W z * liftPt2_4 H z)) := fun W {H} hW hH hxy =>
        (Jet4ZeroAt.mul hopen hz₀_cyl hW (contDiff_liftPt2_4 hH).contDiffOn (hH_j1 hH hxy)).coord0_mul
          hopen hz₀_cyl (slicePt4_zero p₀) (hW.mul (contDiff_liftPt2_4 hH).contDiffOn)
      have h12_j2 : Jet4ZeroAt 2 z₀ (fun z => linJetMetric4 J₁ δJ₁ z 1 2 - z 0 * q2 (projH4 z)) := by
        have hrew : (fun z => linJetMetric4 J₁ δJ₁ z 1 2 - z 0 * q2 (projH4 z)) =
            fun z => z 0 * ((-c_g * kerrExpWeight b α_g z * J_bg.b12 (projH4 z)) * liftPt2_4 H22 z) +
              z 0 * ((-c_g * kerrExpWeight b α_g z * J_bg.b13 (projH4 z)) * liftPt2_4 H23 z) := by
          ext z
          have hcanc := (hgb1_cancel z).1
          simp only [linJetMetric4, jetBeta2, jetBeta3, jetGamma22, jetGamma23,
            J₁, DoubleNullJetData4.toStage1, δJ₁, linStage1Step, δJ₀, stage1TopPertJet, zeroJetData4,
            liftPt2_4, kerrExpWeight_projH4, projH4_two, projH4_three] at hcanc ⊢
          simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
          linear_combination (z 0) * hcanc
        rw [hrew]
        have w1 := ((contDiffOn_const (c := -c_g)).mul ew_α).mul (hp hbg_b12)
        have w2 := ((contDiffOn_const (c := -c_g)).mul ew_α).mul (hp hbg_b13)
        exact (hu_H_j2 _ w1 hH22_cd h22_xy).add hopen hz₀_cyl
          (hu.mul (w1.mul (contDiff_liftPt2_4 hH22_cd).contDiffOn))
          (hu.mul (w2.mul (contDiff_liftPt2_4 hH23_cd).contDiffOn))
          (hu_H_j2 _ w2 hH23_cd h23_xy)
      have h13_j2 : Jet4ZeroAt 2 z₀ (fun z => linJetMetric4 J₁ δJ₁ z 1 3 - z 0 * q3 (projH4 z)) := by
        have hrew : (fun z => linJetMetric4 J₁ δJ₁ z 1 3 - z 0 * q3 (projH4 z)) =
            fun z => z 0 * ((-c_g * kerrExpWeight b α_g z * J_bg.b12 (projH4 z)) * liftPt2_4 H23 z) +
              z 0 * ((-c_g * kerrExpWeight b α_g z * J_bg.b13 (projH4 z)) * liftPt2_4 H33 z) := by
          ext z
          have hcanc := (hgb1_cancel z).2
          simp only [linJetMetric4, jetBeta2, jetBeta3, jetGamma23, jetGamma33,
            J₁, DoubleNullJetData4.toStage1, δJ₁, linStage1Step, δJ₀, stage1TopPertJet, zeroJetData4,
            liftPt2_4, kerrExpWeight_projH4, projH4_two, projH4_three] at hcanc ⊢
          simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
          linear_combination (z 0) * hcanc
        rw [hrew]
        have w1 := ((contDiffOn_const (c := -c_g)).mul ew_α).mul (hp hbg_b12)
        have w2 := ((contDiffOn_const (c := -c_g)).mul ew_α).mul (hp hbg_b13)
        exact (hu_H_j2 _ w1 hH23_cd h23_xy).add hopen hz₀_cyl
          (hu.mul (w1.mul (contDiff_liftPt2_4 hH23_cd).contDiffOn))
          (hu.mul (w2.mul (contDiff_liftPt2_4 hH33_cd).contDiffOn))
          (hu_H_j2 _ w2 hH33_cd h33_xy)
      have h01_zero : ∀ z : Vec4, linJetMetric4 J₁ δJ₁ z 0 1 - (-2 * liftPt2_4 ω_in z) = 0 := by
        intro z
        have hΩ_cancel : J_bg.Ω₀ (projH4 z) * kerrExpWeight b (-1 / 2) (projH4 z) = 1 := by
          rw [unitKerrVacJet_Ω₀_eq, kerrExpWeight_projH4, kerrExpWeight_projH4, kerrExpWeight_mul,
              show (1 / 2 : ℝ) + (-1 / 2) = 0 by ring, kerrExpWeight_zero]
        simp only [linJetMetric4, J₁, DoubleNullJetData4.toStage1, δJ₁, linStage1Step, δJ₀,
          stage1TopPertJet, zeroJetData4, liftPt2_4, projH4_two, projH4_three,
          Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.head_cons, Matrix.tail_cons]
        simp only [Real.exp_zero, mul_one, mul_zero, add_zero]
        linear_combination (-2 * ω_in (z 2, z 3)) * hΩ_cancel
      have hz_j2 : Jet4ZeroAt 2 z₀ (fun _ : Vec4 => (0 : ℝ)) := Jet4ZeroAt.zero _ _
      intro a d
      fin_cases a <;> fin_cases d <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
      · refine hz_j2.congr_on hopen hz₀_cyl fun z _ => by simp [linJetMetric4, g₁_mod, stage2TopMod, q2, q3, qA]
      · refine hz_j2.congr_on hopen hz₀_cyl fun z _ => ?_
        dsimp only [g₁_mod, stage2TopMod]; simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons]
        exact (h01_zero z).symm
      · refine hz_j2.congr_on hopen hz₀_cyl fun z _ => by simp [linJetMetric4, g₁_mod, stage2TopMod, q2, q3, qA]
      · refine hz_j2.congr_on hopen hz₀_cyl fun z _ => by simp [linJetMetric4, g₁_mod, stage2TopMod, q2, q3, qA]
      · refine hz_j2.congr_on hopen hz₀_cyl fun z _ => ?_
        have hsym : linJetMetric4 J₁ δJ₁ z 1 0 = linJetMetric4 J₁ δJ₁ z 0 1 := by simp [linJetMetric4]
        dsimp only [g₁_mod, stage2TopMod]; simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons]
        rw [hsym]; exact (h01_zero z).symm
      · refine h11_j2.congr_on hopen hz₀_cyl fun z _ => by simp [g₁_mod, stage2TopMod, q2, q3, qA]
      · refine h12_j2.congr_on hopen hz₀_cyl fun z _ => by simp [g₁_mod, stage2TopMod, q2, q3, qA]
      · refine h13_j2.congr_on hopen hz₀_cyl fun z _ => by simp [g₁_mod, stage2TopMod, q2, q3, qA]
      · refine hz_j2.congr_on hopen hz₀_cyl fun z _ => by simp [linJetMetric4, g₁_mod, stage2TopMod, q2, q3, qA]
      · refine h12_j2.congr_on hopen hz₀_cyl fun z _ => by simp [linJetMetric4, g₁_mod, stage2TopMod, q2, q3, qA]
      · refine (hfreeze_H hH22_cd h22_xy).congr_on hopen hz₀_cyl fun z _ => by
          simp [linJetMetric4, g₁_mod, stage2TopMod, J₁, DoubleNullJetData4.toStage1, δJ₁, linStage1Step,
            δJ₀, stage1TopPertJet, zeroJetData4, liftPt2_4]
      · refine (hfreeze_H hH23_cd h23_xy).congr_on hopen hz₀_cyl fun z _ => by
          simp [linJetMetric4, g₁_mod, stage2TopMod, J₁, DoubleNullJetData4.toStage1, δJ₁, linStage1Step,
            δJ₀, stage1TopPertJet, zeroJetData4, liftPt2_4]
      · refine hz_j2.congr_on hopen hz₀_cyl fun z _ => by simp [linJetMetric4, g₁_mod, stage2TopMod, q2, q3, qA]
      · refine h13_j2.congr_on hopen hz₀_cyl fun z _ => by simp [linJetMetric4, g₁_mod, stage2TopMod, q2, q3, qA]
      · refine (hfreeze_H hH23_cd h23_xy).congr_on hopen hz₀_cyl fun z _ => by
          simp [linJetMetric4, g₁_mod, stage2TopMod, J₁, DoubleNullJetData4.toStage1, δJ₁, linStage1Step,
            δJ₀, stage1TopPertJet, zeroJetData4, liftPt2_4]
      · refine (hfreeze_H hH33_cd h33_xy).congr_on hopen hz₀_cyl fun z _ => by
          simp [linJetMetric4, g₁_mod, stage2TopMod, J₁, DoubleNullJetData4.toStage1, δJ₁, linStage1Step,
            δJ₀, stage1TopPertJet, zeroJetData4, liftPt2_4]
    -- Evaluate `linStage2RHS b hb c δJ₁ z₀ i` via `linRicci4_eq_of_jet4ZeroAt_one`:
    have hrhs2_eq : ∀ i : Fin 3,
        linStage2RHS b hb c δJ₁ z₀ i =
          -2 * linRicci4 (jetDoubleNullMetric4 J₁) g₁_mod z₀ (tanPairA i) (tanPairB i) := by
      intro i
      have hd1_g_z0 : pderiv4 1 δJ₁.g22 z₀ = 0 ∧ pderiv4 1 δJ₁.g23 z₀ = 0 ∧ pderiv4 1 δJ₁.g33 z₀ = 0 := by
        have mk0 : ∀ {H : Pt2 → ℝ}, ContDiff ℝ smoothOrder H → H p₀ = 0 →
            pderiv4 1 (fun w => c_g * kerrExpWeight b α_g w * H (w 2, w 3)) z₀ = 0 := fun {H} hH hH0 => by
          have hr : (fun w : Vec4 => c_g * kerrExpWeight b α_g w * H (w 2, w 3)) =
              fun w => kerrExpWeight b α_g w * (c_g * liftPt2_4 H w) := by ext w; dsimp [liftPt2_4]; ring
          rw [hr, pderiv4_mul
                ((contDiff_kerrExpWeight b α_g).differentiable (by simp [smoothOrder]) z₀)
                ((contDiff_const.mul (contDiff_liftPt2_4 hH)).differentiable (by simp [smoothOrder]) z₀) 1,
              pderiv4_const_mul ((contDiff_liftPt2_4 hH).differentiable (by simp [smoothOrder]) z₀) c_g 1,
              pderiv4_one_liftPt2_4]
          simp [z₀, liftPt2_4, slicePt4, hH0]
        exact ⟨mk0 hH22_cd h22_0, mk0 hH23_cd h23_0, mk0 hH33_cd h33_0⟩
      have hpz : projH4 z₀ = z₀ := projH4_slicePt4 p₀
      have hm0 : ∀ j : Fin 3,
          linStage2Mat4 (unitKerrVacJet b hb c).g22 (unitKerrVacJet b hb c).g23
            (unitKerrVacJet b hb c).g33 δJ₁.g22 δJ₁.g23 δJ₁.g33 i j (projH4 z₀) = 0 := by
        intro j
        unfold linStage2Mat4
        simp only [projH4_idem, hpz, hd1_g_z0.1, hd1_g_z0.2.1, hd1_g_z0.2.2]
        fin_cases i <;> fin_cases j <;>
          (simp only [linStage2MatEntry, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
            Fin.val_zero, Fin.val_one]; ring)
      have hdΩ_z0 : δJ₁.Ω₀ z₀ = 0 := by
        change 1 / 2 * kerrExpWeight b (-1 / 2) z₀ * ω_in ((slicePt4 p₀) 2, (slicePt4 p₀) 3) = 0
        have hpt0 : ((slicePt4 p₀) 2, (slicePt4 p₀) 3) = p₀ := by ext <;> simp [slicePt4, mkVec4]
        rw [hpt0, show ω_in p₀ = 0 from hω0]; ring
      have hΩ1 : (unitKerrVacJet b hb c).Ω₀ z₀ = 1 := hbg_Ω_z0
      unfold linStage2RHS
      dsimp only
      simp_rw [hm0, zero_mul, Finset.sum_const_zero]
      rw [hpz, hΩ1, hdΩ_z0]
      simp only [one_pow, mul_one, mul_zero, zero_mul, sub_zero, zero_sub]
      rw [linRicci4_eq_of_sub_jet4ZeroAt_two hU1_open hz₀_U1
            (fun r s => (hg1_cd r s).mono hsub1) hg1_det
            (fun r s => (contDiffOn_linJetMetric4_of_jetSmoothOn4 hst1_f hδJ₁_sm r s).mono hsub1)
            (fun r s => (hg₁_mod_cd r s).mono hsub1)
            (fun r s => (hsub1_jet2 r s).congr_on hU1_open hz₀_U1 fun _ _ => rfl)]
      ring
    exact ⟨hg₁_mod_cd, hg₁_mod_jet1, hrhs2_eq⟩

/-- **Exact Stage 1–2 Top-Order (`l ∈ {3, 4, 5}`) Planar Symbols**:
Evaluates `kerrF2OmegaPointwise`, `kerrF2Sym2Pointwise`, and `kerrKFullPointwise` at
`p₀ ∈ stereoDisk2 4` on `S * taylorMon2 l p₀` (`l ∈ {3, 4, 5}`):
1. `kerrF2OmegaPointwise(S * M)_i(p₀) = +4 * S(p₀) * (dxx / dxy / dyy)`;
2. `kerrF2Sym2Pointwise(H)_{A B}(p₀) = -g_ℋ^{C D}(2 ∂_A ∂_C H_{B D} + 2 ∂_B ∂_C H_{A D} - ∂_C ∂_D H_{A B} - 3 ∂_A ∂_B H_{C D})`;
3. `kerrKFullPointwise(H)_i(p₀) = -kerrF2Sym2Pointwise(H)_i(p₀)`. -/
theorem kerrStage12_pointwise_top_eval (b : ℝ) (hb : |b| < 1) (c : Bool)
    {p₀ : Pt2} (hp₀ : p₀ ∈ stereoDisk2 4)
    (l : Fin 6) (hl : l = 3 ∨ l = 4 ∨ l = 5) :
    let g22 := unitKerrHorG22 b p₀
    let g23 := unitKerrHorG23 b p₀
    let g33 := unitKerrHorG33 b p₀
    let Δ₀ := g22 * g33 - g23 ^ 2
    let dxx := if l = 3 then (1 : ℝ) else 0
    let dxy := if l = 4 then (1 : ℝ) else 0
    let dyy := if l = 5 then (1 : ℝ) else 0
    (∀ {S : Pt2 → ℝ}, ContDiff ℝ smoothOrder S →
      let ω_in := fun q => S q * taylorMon2 l p₀ q
      kerrF2OmegaPointwise b hb c ω_in 0 p₀ = 4 * S p₀ * dxx ∧
      kerrF2OmegaPointwise b hb c ω_in 1 p₀ = 4 * S p₀ * dxy ∧
      kerrF2OmegaPointwise b hb c ω_in 2 p₀ = 4 * S p₀ * dyy) ∧
    (∀ {S22 S23 S33 : Pt2 → ℝ},
      ContDiff ℝ smoothOrder S22 → ContDiff ℝ smoothOrder S23 → ContDiff ℝ smoothOrder S33 →
      let H22 := fun q => S22 q * taylorMon2 l p₀ q
      let H23 := fun q => S23 q * taylorMon2 l p₀ q
      let H33 := fun q => S33 q * taylorMon2 l p₀ q
      let F0 := (2 * g23 * (S22 p₀ * dxy) + g22 * (S22 p₀ * dyy) -
                  2 * g23 * (S23 p₀ * dxx) - 4 * g22 * (S23 p₀ * dxy) +
                  3 * g22 * (S33 p₀ * dxx)) / Δ₀
      let F1 := (g33 * (S22 p₀ * dxy) + 2 * g23 * (S22 p₀ * dyy) -
                  g33 * (S23 p₀ * dxx) - 4 * g23 * (S23 p₀ * dxy) - g22 * (S23 p₀ * dyy) +
                  2 * g23 * (S33 p₀ * dxx) + g22 * (S33 p₀ * dxy)) / Δ₀
      let F2 := (3 * g33 * (S22 p₀ * dyy) - 4 * g33 * (S23 p₀ * dxy) - 2 * g23 * (S23 p₀ * dyy) +
                  g33 * (S33 p₀ * dxx) + 2 * g23 * (S33 p₀ * dxy)) / Δ₀
      (kerrF2Sym2Pointwise b hb c H22 H23 H33 0 p₀ = F0 ∧
       kerrF2Sym2Pointwise b hb c H22 H23 H33 1 p₀ = F1 ∧
       kerrF2Sym2Pointwise b hb c H22 H23 H33 2 p₀ = F2) ∧
      (kerrKFullPointwise b hb c H22 H23 H33 0 p₀ = -F0 ∧
       kerrKFullPointwise b hb c H22 H23 H33 1 p₀ = -F1 ∧
       kerrKFullPointwise b hb c H22 H23 H33 2 p₀ = -F2)) := by
  intro g22 g23 g33 Δ₀ dxx dxy dyy
  have hopen := isOpen_cylH4 0 2
  have hdiff_cyl : ∀ {f : Vec4 → ℝ}, ContDiffOn ℝ smoothOrder f (cylH4 0 2) →
      ∀ w ∈ cylH4 0 2, DifferentiableAt ℝ f w :=
    fun hf w hw => (hf.contDiffAt (hopen.mem_nhds hw)).differentiableAt (by simp [smoothOrder])
  let z₀ := slicePt4 p₀
  have hz₀_cyl : z₀ ∈ cylH4 0 2 := (slicePt4_mem_cylH4_of_disk4 hp₀).1
  let J_bg := unitKerrVacJet b hb c
  let J₀ := J_bg.toStage0
  let J₁ := J_bg.toStage1
  let g₀ := jetDoubleNullMetric4 J₀
  obtain ⟨hU1_open, hH1_mem, hg1_cd, hg1_det, _⟩ := unitKerrStage_domain_and_smooth b hb c J₁
    (fun k => (unitKerrVacJet_forall_nat_cd b hb c k).toStage1) rfl
  have hz₀_U1 : z₀ ∈ jetDoubleNullDomain4 0 2 J₁ := hH1_mem z₀ hz₀_cyl (slicePt4_zero p₀)
  have hsub1 : jetDoubleNullDomain4 0 2 J₁ ⊆ cylH4 0 2 := fun _ hw => hw.1
  have hbg_Ω_z0 : J_bg.Ω₀ z₀ = 1 := unitKerrVacJet_Ω₀_slicePt4 b hb c p₀
  obtain ⟨hbg_g22_z0, hbg_g23_z0, hbg_g33_z0⟩ := unitKerrVacJet_g_eq b hb c z₀
  simp only [z₀, slicePt4_two, slicePt4_three, Prod.mk.eta] at hbg_g22_z0 hbg_g23_z0 hbg_g33_z0
  have hΔ_pos : 0 < unitKerrHorG22 b p₀ * unitKerrHorG33 b p₀ - (unitKerrHorG23 b p₀) ^ 2 := by
    rw [unitKerrHor_det_eq]; exact unitKerrHorDet_pos b p₀
  have hΔ_ne : unitKerrHorG22 b p₀ * unitKerrHorG33 b p₀ - (unitKerrHorG23 b p₀) ^ 2 ≠ 0 :=
    ne_of_gt hΔ_pos
  have hκ_ne : unitKerrKappa b ≠ 0 := ne_of_gt (unitKerrKappa_pos hb)
  have hinv1_z0 : (jetDoubleNullMetric4 J₁ z₀)⁻¹ = invStage0Mat4 J_bg z₀ := by
    rw [inv_jetDoubleNullMetric4_eq_invStage0Mat4 J₁ z₀
      (by dsimp [J₁, DoubleNullJetData4.toStage1]; rw [projH4_slicePt4, hbg_Ω_z0]; norm_num)
      (by dsimp [J₁, DoubleNullJetData4.toStage1]; rw [projH4_slicePt4, hbg_g22_z0, hbg_g23_z0, hbg_g33_z0]; exact hΔ_ne)
      (Or.inl (slicePt4_zero p₀))]
    rfl
  have eval_stage12 : ∀ (c_g α_g : ℝ), α_g ≠ 0 →
      ∀ (Sω S22 S23 S33 : Pt2 → ℝ),
      ContDiff ℝ smoothOrder Sω → ContDiff ℝ smoothOrder S22 →
      ContDiff ℝ smoothOrder S23 → ContDiff ℝ smoothOrder S33 →
      let ω_in := fun q => Sω q * taylorMon2 l p₀ q
      let H22 := fun q => S22 q * taylorMon2 l p₀ q
      let H23 := fun q => S23 q * taylorMon2 l p₀ q
      let H33 := fun q => S33 q * taylorMon2 l p₀ q
      let δJ₀ := stage1TopPertJet b c_g α_g ω_in H22 H23 H33
      let μ_div := α_g * unitKerrKappa b
      let δJ₁ := linStage1Step μ_div b hb c δJ₀
      linStage2RHS b hb c δJ₁ z₀ 0 =
        ((2 - 2 * (unitKerrKappa b / μ_div)) * Sω p₀ * dxx) +
        c_g * ((2 * g23 * (S22 p₀ * dxy) + g22 * (S22 p₀ * dyy) -
                2 * g23 * (S23 p₀ * dxx) - 4 * g22 * (S23 p₀ * dxy) +
                3 * g22 * (S33 p₀ * dxx)) / Δ₀) ∧
      linStage2RHS b hb c δJ₁ z₀ 1 =
        ((2 - 2 * (unitKerrKappa b / μ_div)) * Sω p₀ * dxy) +
        c_g * ((g33 * (S22 p₀ * dxy) + 2 * g23 * (S22 p₀ * dyy) -
                g33 * (S23 p₀ * dxx) - 4 * g23 * (S23 p₀ * dxy) - g22 * (S23 p₀ * dyy) +
                2 * g23 * (S33 p₀ * dxx) + g22 * (S33 p₀ * dxy)) / Δ₀) ∧
      linStage2RHS b hb c δJ₁ z₀ 2 =
        ((2 - 2 * (unitKerrKappa b / μ_div)) * Sω p₀ * dyy) +
        c_g * ((3 * g33 * (S22 p₀ * dyy) - 4 * g33 * (S23 p₀ * dxy) - 2 * g23 * (S23 p₀ * dyy) +
                g33 * (S33 p₀ * dxx) + 2 * g23 * (S33 p₀ * dxy)) / Δ₀) := by
    intro c_g α_g hα_ne Sω S22 S23 S33 hSω hS22 hS23 hS33 ω_in H22 H23 H33 δJ₀ μ_div δJ₁
    have hω_cd : ContDiff ℝ smoothOrder ω_in := hSω.mul (contDiff_taylorMon2 l p₀)
    have hH22_cd : ContDiff ℝ smoothOrder H22 := hS22.mul (contDiff_taylorMon2 l p₀)
    have hH23_cd : ContDiff ℝ smoothOrder H23 := hS23.mul (contDiff_taylorMon2 l p₀)
    have hH33_cd : ContDiff ℝ smoothOrder H33 := hS33.mul (contDiff_taylorMon2 l p₀)
    obtain ⟨hω0, hωX, hωY, hωXX, hωXY, _, hωYY, _⟩ := mul_taylorMon2_top_derivs l hl p₀ hSω
    obtain ⟨h22_0, _, _, h22_XX, h22_XY, _, h22_YY, h22_xy⟩ := mul_taylorMon2_top_derivs l hl p₀ hS22
    obtain ⟨h23_0, _, _, h23_XX, h23_XY, _, h23_YY, h23_xy⟩ := mul_taylorMon2_top_derivs l hl p₀ hS23
    obtain ⟨h33_0, _, _, h33_XX, h33_XY, _, h33_YY, h33_xy⟩ := mul_taylorMon2_top_derivs l hl p₀ hS33
    have ew_α : ContDiffOn ℝ smoothOrder (kerrExpWeight b α_g) (cylH4 0 2) :=
      (contDiff_kerrExpWeight b α_g).contDiffOn
    let γC := stage1TopGammaC b hb c c_g α_g H22 H23 H33
    let qA := stage1TopQ b hb c c_g α_g ω_in H22 H23 H33
    let q2 := qA 2
    let q3 := qA 3
    let g₁_mod := stage2TopMod b hb c c_g α_g ω_in H22 H23 H33
    obtain ⟨hRic1A_formula_raw, _, hd2_γC_raw, hpE_Ric1A, hinv_C_cd, _⟩ :=
      stage1Top_ric1A_eval b hb c hp₀ l hl c_g α_g hSω hS22 hS23 hS33
    have hRic1A_formula : ∀ (A : Fin 4), (A = 2 ∨ A = 3) → ∀ w : Vec4,
        linRicci4 g₀ (linJetMetric4 J₀ δJ₀) w 1 A =
          (1 / 2 : ℝ) * unitKerrKappa b * kerrExpWeight b (-1) w * pderiv4 A (liftPt2_4 ω_in) w +
          (pderiv4 2 (γC 2 A) w - pderiv4 A (γC 2 2) w) +
          (pderiv4 3 (γC 3 A) w - pderiv4 A (γC 3 3) w) +
          ∑ C ∈ ({2, 3} : Finset (Fin 4)), ∑ D ∈ ({2, 3} : Finset (Fin 4)),
            (christoffel4 g₀ w C C D * γC D A w - christoffel4 g₀ w C A D * γC D C w) :=
      hRic1A_formula_raw
    have hd2_γC : ∀ (E D C B : Fin 4), (E = 2 ∨ E = 3) → (D = 2 ∨ D = 3) →
        (C = 2 ∨ C = 3) → (B = 2 ∨ B = 3) →
        pderiv4 E (pderiv4 D (γC C B)) z₀ =
          (1 / 2 : ℝ) * (α_g * unitKerrKappa b * c_g) *
            (invStage0Mat4 J_bg z₀ C 2 *
              pderiv4 E (pderiv4 D (if B = 2 then liftPt2_4 H22 else liftPt2_4 H23)) z₀ +
             invStage0Mat4 J_bg z₀ C 3 *
              pderiv4 E (pderiv4 D (if B = 2 then liftPt2_4 H23 else liftPt2_4 H33)) z₀) :=
      hd2_γC_raw
    have hqA_props := stage1Top_qA_props b hb c hp₀ l hl c_g α_g hSω hS22 hS23 hS33
    obtain ⟨hq2_cd, hq2_z0, hq2_d⟩ := hqA_props 2 (Or.inl rfl)
    obtain ⟨hq3_cd, hq3_z0, hq3_d⟩ := hqA_props 3 (Or.inr rfl)
    obtain ⟨hg₁_mod_cd, hg₁_mod_jet1, hrhs2_eq⟩ :=
      stage2TopMod_jet2 b hb c hp₀ l hl c_g α_g hSω hS22 hS23 hS33
    have eval_ric1 : ∀ A B : Fin 4,
        linRicci4 (jetDoubleNullMetric4 J₁) g₁_mod z₀ A B =
          (1 / 2 : ℝ) * ∑ σ : Fin 4, ∑ ρ : Fin 4, invStage0Mat4 J_bg z₀ σ ρ *
            (pderiv4 σ (fun z => christoffelB4 g₁_mod z ρ B A) z₀ -
             pderiv4 B (fun z => christoffelB4 g₁_mod z ρ σ A) z₀) := by
      intro A B
      rw [linRicci4_eq_of_jet4ZeroAt_one hU1_open hz₀_U1
            (fun r s => (hg1_cd r s).mono hsub1) hg1_det
            (fun r s => (hg₁_mod_cd r s).mono hsub1)
            (fun r s => (hg₁_mod_jet1 r s).congr_on hU1_open hz₀_U1 fun _ _ => rfl),
          hinv1_z0]
    have hd2_B_g₁ : ∀ (α ρ r s : Fin 4),
        pderiv4 α (fun z => christoffelB4 g₁_mod z ρ r s) z₀ =
          pderiv4 α (pderiv4 r (fun z => g₁_mod z s ρ)) z₀ +
          pderiv4 α (pderiv4 s (fun z => g₁_mod z r ρ)) z₀ -
          pderiv4 α (pderiv4 ρ (fun z => g₁_mod z r s)) z₀ := by
      intro α ρ r s
      have hd1 : ∀ k i j : Fin 4, DifferentiableAt ℝ (pderiv4 k (fun z => g₁_mod z i j)) z₀ :=
        fun k i j => hdiff_cyl (contDiffOn_smooth_pderiv4 hopen k (hg₁_mod_cd i j)) z₀ hz₀_cyl
      change pderiv4 α (fun z =>
        pderiv4 r (fun w => g₁_mod w s ρ) z +
        pderiv4 s (fun w => g₁_mod w r ρ) z -
        pderiv4 ρ (fun w => g₁_mod w r s) z) z₀ = _
      rw [pderiv4_sub ((hd1 r s ρ).fun_add (hd1 s r ρ)) (hd1 ρ r s) α,
          pderiv4_add (hd1 r s ρ) (hd1 s r ρ) α]
    have hd2_const_lift : ∀ (c₀ : ℝ) {G : Pt2 → ℝ} (hG : ContDiff ℝ smoothOrder G) (α β : Fin 4),
        pderiv4 α (pderiv4 β (fun z => c₀ * liftPt2_4 G z)) z₀ =
          if α = 2 ∧ β = 2 then c₀ * pderivX (pderivX G) p₀
          else if (α = 2 ∧ β = 3) ∨ (α = 3 ∧ β = 2) then c₀ * pderivX (pderivY G) p₀
          else if α = 3 ∧ β = 3 then c₀ * pderivY (pderivY G) p₀
          else 0 := by
      intro c₀ G hG α β
      have hcommG : pderivY (pderivX G) p₀ = pderivX (pderivY G) p₀ :=
        (pderivX_pderivY_comm hG p₀).symm
      have heq1 : pderiv4 β (fun z => c₀ * liftPt2_4 G z) =
          fun z => c₀ * pderiv4 β (liftPt2_4 G) z := by
        ext z; exact pderiv4_const_mul ((contDiff_liftPt2_4 hG).differentiable (by simp [smoothOrder]) z) c₀ β
      rw [heq1]
      fin_cases α <;> fin_cases β <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
          or_self, or_true, or_false, and_self, and_true, and_false, ↓reduceIte,
          pderiv4_zero_liftPt2_4, pderiv4_one_liftPt2_4,
          pderiv4_two_liftPt2_4 hG, pderiv4_three_liftPt2_4 hG,
          pderiv4_two_liftPt2_4 (contDiff_smooth_pderivX hG),
          pderiv4_three_liftPt2_4 (contDiff_smooth_pderivX hG),
          pderiv4_two_liftPt2_4 (contDiff_smooth_pderivY hG),
          pderiv4_three_liftPt2_4 (contDiff_smooth_pderivY hG),
          mul_zero, pderiv4_zero_fn]
      · rw [pderiv4_const_mul ((contDiff_liftPt2_4 (contDiff_smooth_pderivX hG)).differentiable (by simp [smoothOrder]) z₀) c₀ 0,
            pderiv4_zero_liftPt2_4]; ring
      · rw [pderiv4_const_mul ((contDiff_liftPt2_4 (contDiff_smooth_pderivY hG)).differentiable (by simp [smoothOrder]) z₀) c₀ 0,
            pderiv4_zero_liftPt2_4]; ring
      · rw [pderiv4_const_mul ((contDiff_liftPt2_4 (contDiff_smooth_pderivX hG)).differentiable (by simp [smoothOrder]) z₀) c₀ 1,
            pderiv4_one_liftPt2_4]; ring
      · rw [pderiv4_const_mul ((contDiff_liftPt2_4 (contDiff_smooth_pderivY hG)).differentiable (by simp [smoothOrder]) z₀) c₀ 1,
            pderiv4_one_liftPt2_4]; ring
      · rw [pderiv4_const_mul ((contDiff_liftPt2_4 (contDiff_smooth_pderivX hG)).differentiable (by simp [smoothOrder]) z₀) c₀ 2,
            pderiv4_two_liftPt2_4 (contDiff_smooth_pderivX hG)]; simp [z₀]
      · rw [pderiv4_const_mul ((contDiff_liftPt2_4 (contDiff_smooth_pderivY hG)).differentiable (by simp [smoothOrder]) z₀) c₀ 2,
            pderiv4_two_liftPt2_4 (contDiff_smooth_pderivY hG)]; simp [z₀]
      · rw [pderiv4_const_mul ((contDiff_liftPt2_4 (contDiff_smooth_pderivX hG)).differentiable (by simp [smoothOrder]) z₀) c₀ 3,
            pderiv4_three_liftPt2_4 (contDiff_smooth_pderivX hG)]; simp [z₀, hcommG]
      · rw [pderiv4_const_mul ((contDiff_liftPt2_4 (contDiff_smooth_pderivY hG)).differentiable (by simp [smoothOrder]) z₀) c₀ 3,
            pderiv4_three_liftPt2_4 (contDiff_smooth_pderivY hG)]; simp [z₀]
    have hd2_lift_1 : ∀ {G : Pt2 → ℝ} (hG : ContDiff ℝ smoothOrder G) (α β : Fin 4),
        pderiv4 α (pderiv4 β (liftPt2_4 G)) z₀ =
          if α = 2 ∧ β = 2 then pderivX (pderivX G) p₀
          else if (α = 2 ∧ β = 3) ∨ (α = 3 ∧ β = 2) then pderivX (pderivY G) p₀
          else if α = 3 ∧ β = 3 then pderivY (pderivY G) p₀
          else 0 := by
      intro G hG α β
      have := hd2_const_lift 1 hG α β
      simpa only [one_mul] using this
    have hd2_g₁ : ∀ (α β r s : Fin 4),
        pderiv4 α (pderiv4 β (fun z => g₁_mod z r s)) z₀ =
          if (r = 0 ∧ s = 1) ∨ (r = 1 ∧ s = 0) then
            pderiv4 α (pderiv4 β (fun z => (-2 : ℝ) * liftPt2_4 ω_in z)) z₀
          else if (r = 1 ∧ s = 2) ∨ (r = 2 ∧ s = 1) then
            (if α = 0 ∧ β ≠ 0 then pderiv4 β q2 z₀ else 0) +
            (if β = 0 ∧ α ≠ 0 then pderiv4 α q2 z₀ else 0)
          else if (r = 1 ∧ s = 3) ∨ (r = 3 ∧ s = 1) then
            (if α = 0 ∧ β ≠ 0 then pderiv4 β q3 z₀ else 0) +
            (if β = 0 ∧ α ≠ 0 then pderiv4 α q3 z₀ else 0)
          else if r = 2 ∧ s = 2 then
            pderiv4 α (pderiv4 β (fun z => c_g * liftPt2_4 H22 z)) z₀
          else if (r = 2 ∧ s = 3) ∨ (r = 3 ∧ s = 2) then
            pderiv4 α (pderiv4 β (fun z => c_g * liftPt2_4 H23 z)) z₀
          else if r = 3 ∧ s = 3 then
            pderiv4 α (pderiv4 β (fun z => c_g * liftPt2_4 H33 z)) z₀
          else 0 := by
      intro α β r s
      fin_cases r <;> fin_cases s <;>
        simp only [g₁_mod, stage2TopMod, q2, q3, qA, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
          or_self, or_true, or_false, and_self, and_true, and_false, ↓reduceIte]
      all_goals
        first
        | simp only [pderiv4_zero_fn]
        | rfl
        | exact pderiv4_two_coord0_mul_at_slicePt4 hp₀ hq2_cd hq2_z0 α β
        | exact pderiv4_two_coord0_mul_at_slicePt4 hp₀ hq3_cd hq3_z0 α β
    have hq_eval : ∀ (E A : Fin 4), (E = 2 ∨ E = 3) → (A = 2 ∨ A = 3) →
        pderiv4 E (if A = 2 then q2 else q3) z₀ =
          (-4 / μ_div) * (
            (1 / 2 : ℝ) * unitKerrKappa b * pderiv4 E (pderiv4 A (liftPt2_4 ω_in)) z₀ +
            (pderiv4 E (pderiv4 2 (γC 2 A)) z₀ - pderiv4 E (pderiv4 A (γC 2 2)) z₀) +
            (pderiv4 E (pderiv4 3 (γC 3 A)) z₀ - pderiv4 E (pderiv4 A (γC 3 3)) z₀)) := by
      intro E A hE hA
      rcases hA with rfl | rfl
      · simp only [Fin.isValue, ↓reduceIte]; rw [hq2_d E hE, hpE_Ric1A E 2 hE (Or.inl rfl)]
      · simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]; rw [hq3_d E hE, hpE_Ric1A E 3 hE (Or.inr rfl)]
    have hbg_Ω_s : (unitKerrVacJet b hb c).Ω₀ (slicePt4 p₀) = 1 := hbg_Ω_z0
    have hq22 := hq_eval 2 2 (Or.inl rfl) (Or.inl rfl)
    have hq32 := hq_eval 3 2 (Or.inr rfl) (Or.inl rfl)
    have hq23 := hq_eval 2 3 (Or.inl rfl) (Or.inr rfl)
    have hq33 := hq_eval 3 3 (Or.inr rfl) (Or.inr rfl)
    simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte] at hq22 hq32 hq23 hq33
    have hq1_zero : pderiv4 1 q2 z₀ = 0 ∧ pderiv4 1 q3 z₀ = 0 := by
      have mk1 : ∀ A : Fin 4, (A = 2 ∨ A = 3) → pderiv4 1 (qA A) z₀ = 0 := by
        intro A hA
        have hline : HasDerivAt (fun s : ℝ => qA A (z₀ + s • basisVec4 1)) 0 0 := by
          -- Every term of `qA A (z₀ + s • basisVec4 1)` vanishes identically for `|s| < 1`!
          have hev : (fun s : ℝ => qA A (z₀ + s • basisVec4 1)) =ᶠ[𝓝 0] fun _ => 0 := by
            filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with s hs
            have hpt : ∀ {G : Pt2 → ℝ}, G p₀ = 0 →
                G ((projH4 (z₀ + s • basisVec4 1)) 2, (projH4 (z₀ + s • basisVec4 1)) 3) = 0 := by
              intro G hG0
              have h23 : ((projH4 (z₀ + s • basisVec4 1)) 2, (projH4 (z₀ + s • basisVec4 1)) 3) = p₀ := by
                ext <;> simp [z₀, slicePt4, projH4, projH4CLM, mkVec4, basisVec4_apply]
              rw [h23]; exact hG0
            have hRic_s : linRicci4 g₀ (linJetMetric4 J₀ δJ₀) (projH4 (z₀ + s • basisVec4 1)) 1 A = 0 := by
              let ws := projH4 (z₀ + s • basisVec4 1)
              have hws_23 : (ws 2, ws 3) = p₀ := by
                ext <;> simp [ws, z₀, slicePt4, projH4, projH4CLM, mkVec4, basisVec4_apply]
              rw [hRic1A_formula A hA ws]
              have hp_om_s : pderiv4 A (liftPt2_4 ω_in) ws = 0 := by
                rcases hA with rfl | rfl
                · rw [pderiv4_two_liftPt2_4 hω_cd]; simpa [liftPt2_4, hws_23] using hωX
                · rw [pderiv4_three_liftPt2_4 hω_cd]; simpa [liftPt2_4, hws_23] using hωY
              have hγ_s : ∀ C B : Fin 4, (C = 2 ∨ C = 3) → (B = 2 ∨ B = 3) →
                  γC C B ws = 0 ∧ ∀ D : Fin 4, (D = 2 ∨ D = 3) → pderiv4 D (γC C B) ws = 0 := by
                intro C B hC hB
                have hws_cyl : ws ∈ cylH4 0 2 := by
                  have h1 : |s| < 1 := by simpa [Real.dist_eq] using hs
                  have habs := abs_lt.mp h1
                  refine ⟨⟨?_, ?_⟩, ?_⟩
                  · simp [ws, z₀, slicePt4, projH4, projH4CLM, mkVec4, basisVec4_apply]; linarith
                  · simp [ws, z₀, slicePt4, projH4, projH4CLM, mkVec4, basisVec4_apply]; linarith
                  · change (ws 2, ws 3) ∈ stereoDisk2 4; rw [hws_23]; exact hp₀
                have h1_xy : XYJetZeroAt 1 p₀ (fun w => if B = 2 then liftPt2_4 H22 w else liftPt2_4 H23 w) := by
                  rcases hB with rfl | rfl
                  · simpa only [↓reduceIte] using h22_xy
                  · have hne : (3 : Fin 4) ≠ 2 := by decide
                    simpa only [hne, ↓reduceIte] using h23_xy
                have h2_xy : XYJetZeroAt 1 p₀ (fun w => if B = 2 then liftPt2_4 H23 w else liftPt2_4 H33 w) := by
                  rcases hB with rfl | rfl
                  · simpa only [↓reduceIte] using h23_xy
                  · have hne : (3 : Fin 4) ≠ 2 := by decide
                    simpa only [hne, ↓reduceIte] using h33_xy
                have hws_eq : ws = mkVec4 0 (1 + s) p₀.1 p₀.2 := by
                  ext m; fin_cases m <;> simp [ws, z₀, slicePt4, projH4, projH4CLM, mkVec4, basisVec4_apply]
                have hv_s : 1 + s ∈ Ioo (0 : ℝ) 2 := by
                  have h1 : |s| < 1 := by simpa [Real.dist_eq] using hs
                  have habs := abs_lt.mp h1
                  exact ⟨by linarith, by linarith⟩
                have hj1 : Jet4ZeroAt 1 ws (γC C B) := by
                  rw [hws_eq] at hws_cyl ⊢
                  have i2 := hinv_C_cd C 2 hC (Or.inl rfl)
                  have i3 := hinv_C_cd C 3 hC (Or.inr rfl)
                  have c1 : ContDiffOn ℝ smoothOrder
                      (fun w => if B = 2 then liftPt2_4 H22 w else liftPt2_4 H23 w) (cylH4 0 2) := by
                    rcases hB with rfl | rfl <;>
                      simp [(contDiff_liftPt2_4 hH22_cd).contDiffOn, (contDiff_liftPt2_4 hH23_cd).contDiffOn]
                  have c2 : ContDiffOn ℝ smoothOrder
                      (fun w => if B = 2 then liftPt2_4 H23 w else liftPt2_4 H33 w) (cylH4 0 2) := by
                    rcases hB with rfl | rfl <;>
                      simp [(contDiff_liftPt2_4 hH23_cd).contDiffOn, (contDiff_liftPt2_4 hH33_cd).contDiffOn]
                  have j_1 : Jet4ZeroAt 1 (mkVec4 0 (1 + s) p₀.1 p₀.2)
                      (fun w => if B = 2 then liftPt2_4 H22 w else liftPt2_4 H23 w) := by
                    have := Jet4ZeroAt.of_xyJetZeroAt_projH4 hp₀ hv_s c1 h1_xy
                    rcases hB with rfl | rfl <;> simpa [liftPt2_4_comp_projH4] using this
                  have j_2 : Jet4ZeroAt 1 (mkVec4 0 (1 + s) p₀.1 p₀.2)
                      (fun w => if B = 2 then liftPt2_4 H23 w else liftPt2_4 H33 w) := by
                    have := Jet4ZeroAt.of_xyJetZeroAt_projH4 hp₀ hv_s c2 h2_xy
                    rcases hB with rfl | rfl <;> simpa [liftPt2_4_comp_projH4] using this
                  have hfac : ContDiffOn ℝ smoothOrder
                      (fun w => (1 / 2 : ℝ) * (α_g * unitKerrKappa b * c_g) * kerrExpWeight b α_g w) (cylH4 0 2) :=
                    contDiffOn_const.mul ew_α
                  have hsum_cd := (i2.mul c1).add (i3.mul c2)
                  have hsum_j1 := (Jet4ZeroAt.mul hopen hws_cyl i2 c1 j_1).add hopen hws_cyl
                    (i2.mul c1) (i3.mul c2) (Jet4ZeroAt.mul hopen hws_cyl i3 c2 j_2)
                  exact Jet4ZeroAt.mul hopen hws_cyl hfac hsum_cd hsum_j1
                exact ⟨hj1.1, fun D _ => hj1.2 D⟩
              rw [hp_om_s,
                  (hγ_s 2 A (Or.inl rfl) hA).2 2 (Or.inl rfl),
                  (hγ_s 2 2 (Or.inl rfl) (Or.inl rfl)).2 A hA,
                  (hγ_s 3 A (Or.inr rfl) hA).2 3 (Or.inr rfl),
                  (hγ_s 3 3 (Or.inr rfl) (Or.inr rfl)).2 A hA]
              have hγ_s0 : ∀ C B : Fin 4, (C = 2 ∨ C = 3) → (B = 2 ∨ B = 3) → γC C B ws = 0 :=
                fun C B hC hB => (hγ_s C B hC hB).1
              simp only [Finset.sum_insert (by decide : (2 : Fin 4) ∉ ({3} : Finset (Fin 4))),
                Finset.sum_singleton,
                hγ_s0 2 A (Or.inl rfl) hA, hγ_s0 3 A (Or.inr rfl) hA,
                hγ_s0 2 2 (Or.inl rfl) (Or.inl rfl), hγ_s0 3 2 (Or.inr rfl) (Or.inl rfl),
                hγ_s0 2 3 (Or.inl rfl) (Or.inr rfl), hγ_s0 3 3 (Or.inr rfl) (Or.inr rfl)]
              ring
            have hquot_s : pderiv4 1 (fun w => 2 * δJ₀.Ω₀ w / J_bg.Ω₀ w) (projH4 (z₀ + s • basisVec4 1)) = 0 := by
              have e := congrFun (show (fun z => pderiv4 1 (fun w => 2 * δJ₀.Ω₀ w / J_bg.Ω₀ w) (projH4 z)) =
                  fun z => (-unitKerrKappa b * kerrExpWeight b (-1) z) * liftPt2_4 ω_in z by
                ext z
                have hqe : (fun w => 2 * δJ₀.Ω₀ w / J_bg.Ω₀ w) =
                    fun w => kerrExpWeight b (-1) w * liftPt2_4 ω_in w := by
                  ext w; dsimp only [δJ₀, stage1TopPertJet, zeroJetData4, liftPt2_4]; rw [unitKerrVacJet_Ω₀_eq]
                  have he1 : kerrExpWeight b (1 / 2) w ≠ 0 := ne_of_gt (Real.exp_pos _)
                  have hm : kerrExpWeight b (-1) w * kerrExpWeight b (1 / 2) w = kerrExpWeight b (-1 / 2) w := by
                    rw [kerrExpWeight_mul]; congr 1; ring
                  rw [div_eq_iff he1]; linear_combination (ω_in (w 2, w 3)) * hm.symm
                rw [hqe, pderiv4_mul
                      ((contDiff_kerrExpWeight b (-1)).differentiable (by simp [smoothOrder]) (projH4 z))
                      ((contDiff_liftPt2_4 hω_cd).differentiable (by simp [smoothOrder]) (projH4 z)) 1,
                    pderiv4_one_kerrExpWeight, pderiv4_one_liftPt2_4]
                simp [liftPt2_4, kerrExpWeight_projH4]) (z₀ + s • basisVec4 1)
              change pderiv4 1 (fun w => 2 * δJ₀.Ω₀ w / J_bg.Ω₀ w) (projH4 (z₀ + s • basisVec4 1)) =
                (-unitKerrKappa b * kerrExpWeight b (-1) (z₀ + s • basisVec4 1)) *
                  liftPt2_4 ω_in (z₀ + s • basisVec4 1) at e
              rw [e]
              have : liftPt2_4 ω_in (z₀ + s • basisVec4 1) = 0 := by
                change ω_in ((z₀ + s • basisVec4 1).ofLp 2, (z₀ + s • basisVec4 1).ofLp 3) = 0
                have h23 : ((z₀ + s • basisVec4 1).ofLp 2, (z₀ + s • basisVec4 1).ofLp 3) = p₀ := by
                  ext <;> simp [z₀, slicePt4, mkVec4, basisVec4_apply]
                rw [h23]; exact hω0
              rw [this, mul_zero]
            have hdg_s : ∀ {H : Pt2 → ℝ}, ContDiff ℝ smoothOrder H → H p₀ = 0 →
                pderiv4 1 (fun w => c_g * kerrExpWeight b α_g w * H (w 2, w 3))
                  (projH4 (z₀ + s • basisVec4 1)) = 0 := by
              intro H hH hH0
              have hr : (fun w : Vec4 => c_g * kerrExpWeight b α_g w * H (w 2, w 3)) =
                  fun w => kerrExpWeight b α_g w * (c_g * liftPt2_4 H w) := by ext w; dsimp [liftPt2_4]; ring
              rw [hr, pderiv4_mul
                    ((contDiff_kerrExpWeight b α_g).differentiable (by simp [smoothOrder]) _)
                    ((contDiff_const.mul (contDiff_liftPt2_4 hH)).differentiable (by simp [smoothOrder]) _) 1,
                  pderiv4_const_mul ((contDiff_liftPt2_4 hH).differentiable (by simp [smoothOrder]) _) c_g 1,
                  pderiv4_one_liftPt2_4]
              have : liftPt2_4 H (projH4 (z₀ + s • basisVec4 1)) = 0 := hpt hH0
              rw [this]; simp
            dsimp only [qA, stage1TopQ, stage1TopDrift]
            rw [hquot_s, hRic_s]
            dsimp only [δJ₀, stage1TopPertJet, zeroJetData4]
            rw [hdg_s hH22_cd h22_0, hdg_s hH23_cd h23_0, hdg_s hH33_cd h33_0,
                hpt (G := ω_in) hω0, hpt (G := H22) h22_0,
                hpt (G := H23) h23_0, hpt (G := H33) h33_0]
            split_ifs <;> ring
          exact (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hev
        exact pderiv4_eq_of_hasDerivAt (hdiff_cyl (hqA_props A hA).1 z₀ hz₀_cyl) hline
      exact ⟨mk1 2 (Or.inl rfl), mk1 3 (Or.inr rfl)⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [hrhs2_eq 0]; dsimp only [tanPairA, tanPairB]
      rw [eval_ric1 2 2]
      simp only [Fin.sum_univ_four, invStage0Mat4, Fin.isValue,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
        zero_mul, add_zero, zero_add]
      simp only [hd2_B_g₁, hd2_g₁,
        Fin.isValue, Fin.reduceEq, or_self, or_true, or_false,
        and_self, and_true, and_false, ne_eq, not_true_eq_false, not_false_eq_true, ↓reduceIte,
        hq1_zero.1, hq1_zero.2, hq22, hq32, hq23, hq33,
        hd2_γC 2 2 2 2 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl),
        hd2_γC 2 3 3 2 (Or.inl rfl) (Or.inr rfl) (Or.inr rfl) (Or.inl rfl),
        hd2_γC 2 2 3 3 (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) (Or.inr rfl)]
      simp only [Fin.isValue, Fin.reduceEq, or_self, or_true, or_false,
        and_self, and_true, and_false, ↓reduceIte,
        hd2_const_lift (-2) hω_cd, hd2_lift_1 hω_cd,
        hd2_const_lift c_g hH22_cd, hd2_const_lift c_g hH23_cd, hd2_const_lift c_g hH33_cd,
        hd2_lift_1 hH22_cd, hd2_lift_1 hH23_cd, hd2_lift_1 hH33_cd]
      dsimp only [J_bg, z₀, invStage0Mat4, μ_div]
      simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons, projH4_slicePt4, hbg_Ω_s,
        hbg_g22_z0, hbg_g23_z0, hbg_g33_z0]
      dsimp only [ω_in, H22, H23, H33]
      repeat' first
        | rw [hωXX] | rw [hωXY] | rw [hωYY]
        | rw [h22_XX] | rw [h22_XY] | rw [h22_YY]
        | rw [h23_XX] | rw [h23_XY] | rw [h23_YY]
        | rw [h33_XX] | rw [h33_XY] | rw [h33_YY]
      dsimp only [g22, g23, g33, Δ₀, dxx, dxy, dyy]
      field_simp [hΔ_ne, hα_ne, hκ_ne]; ring
    · rw [hrhs2_eq 1]; dsimp only [tanPairA, tanPairB]
      rw [eval_ric1 2 3]
      simp only [Fin.sum_univ_four, invStage0Mat4, Fin.isValue,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
        zero_mul, add_zero, zero_add]
      simp only [hd2_B_g₁, hd2_g₁,
        Fin.isValue, Fin.reduceEq, or_self, or_true, or_false,
        and_self, and_true, and_false, ne_eq, not_true_eq_false, not_false_eq_true, ↓reduceIte,
        hq1_zero.1, hq1_zero.2, hq22, hq32, hq23, hq33,
        hd2_γC 3 2 2 2 (Or.inr rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl),
        hd2_γC 3 3 3 2 (Or.inr rfl) (Or.inr rfl) (Or.inr rfl) (Or.inl rfl),
        hd2_γC 3 2 3 3 (Or.inr rfl) (Or.inl rfl) (Or.inr rfl) (Or.inr rfl),
        hd2_γC 2 2 2 3 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inr rfl),
        hd2_γC 2 3 2 2 (Or.inl rfl) (Or.inr rfl) (Or.inl rfl) (Or.inl rfl),
        hd2_γC 2 3 3 3 (Or.inl rfl) (Or.inr rfl) (Or.inr rfl) (Or.inr rfl)]
      simp only [Fin.isValue, Fin.reduceEq, or_self, or_true, or_false,
        and_self, and_true, and_false, ↓reduceIte,
        hd2_const_lift (-2) hω_cd, hd2_lift_1 hω_cd,
        hd2_const_lift c_g hH22_cd, hd2_const_lift c_g hH23_cd, hd2_const_lift c_g hH33_cd,
        hd2_lift_1 hH22_cd, hd2_lift_1 hH23_cd, hd2_lift_1 hH33_cd]
      dsimp only [J_bg, z₀, invStage0Mat4, μ_div]
      simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons, projH4_slicePt4, hbg_Ω_s,
        hbg_g22_z0, hbg_g23_z0, hbg_g33_z0]
      dsimp only [ω_in, H22, H23, H33]
      repeat' first
        | rw [hωXX] | rw [hωXY] | rw [hωYY]
        | rw [h22_XX] | rw [h22_XY] | rw [h22_YY]
        | rw [h23_XX] | rw [h23_XY] | rw [h23_YY]
        | rw [h33_XX] | rw [h33_XY] | rw [h33_YY]
      dsimp only [g22, g23, g33, Δ₀, dxx, dxy, dyy]
      field_simp [hΔ_ne, hα_ne, hκ_ne]; ring
    · rw [hrhs2_eq 2]; dsimp only [tanPairA, tanPairB]
      rw [eval_ric1 3 3]
      simp only [Fin.sum_univ_four, invStage0Mat4, Fin.isValue,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
        zero_mul, add_zero, zero_add]
      simp only [hd2_B_g₁, hd2_g₁,
        Fin.isValue, Fin.reduceEq, or_self, or_true, or_false,
        and_self, and_true, and_false, ne_eq, not_true_eq_false, not_false_eq_true, ↓reduceIte,
        hq1_zero.1, hq1_zero.2, hq22, hq32, hq23, hq33,
        hd2_γC 3 2 2 3 (Or.inr rfl) (Or.inl rfl) (Or.inl rfl) (Or.inr rfl),
        hd2_γC 3 3 2 2 (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) (Or.inl rfl),
        hd2_γC 3 3 3 3 (Or.inr rfl) (Or.inr rfl) (Or.inr rfl) (Or.inr rfl)]
      simp only [Fin.isValue, Fin.reduceEq, or_self, or_true, or_false,
        and_self, and_true, and_false, ↓reduceIte,
        hd2_const_lift (-2) hω_cd, hd2_lift_1 hω_cd,
        hd2_const_lift c_g hH22_cd, hd2_const_lift c_g hH23_cd, hd2_const_lift c_g hH33_cd,
        hd2_lift_1 hH22_cd, hd2_lift_1 hH23_cd, hd2_lift_1 hH33_cd]
      dsimp only [J_bg, z₀, invStage0Mat4, μ_div]
      simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons, projH4_slicePt4, hbg_Ω_s,
        hbg_g22_z0, hbg_g23_z0, hbg_g33_z0]
      dsimp only [ω_in, H22, H23, H33]
      repeat' first
        | rw [hωXX] | rw [hωXY] | rw [hωYY]
        | rw [h22_XX] | rw [h22_XY] | rw [h22_YY]
        | rw [h23_XX] | rw [h23_XY] | rw [h23_YY]
        | rw [h33_XX] | rw [h33_XY] | rw [h33_YY]
      dsimp only [g22, g23, g33, Δ₀, dxx, dxy, dyy]
      field_simp [hΔ_ne, hα_ne, hκ_ne]; ring
  constructor
  · intro S hS
    have h := eval_stage12 1 (-1) (by norm_num) S (fun _ => 0) (fun _ => 0) (fun _ => 0)
      hS contDiff_const contDiff_const contDiff_const
    dsimp only [z₀, stage1TopPertJet, zeroJetData4] at h
    simp only [zero_mul, mul_zero, one_mul, neg_one_mul] at h
    unfold kerrF2OmegaPointwise qShearOmegaInitJet
    dsimp only [zeroJetData4]
    exact ⟨h.1.trans (by field_simp [hκ_ne]; ring),
           h.2.1.trans (by field_simp [hκ_ne]; ring),
           h.2.2.trans (by field_simp [hκ_ne]; ring)⟩
  · intro S22 S23 S33 hS22 hS23 hS33
    constructor
    · have h := eval_stage12 1 (-1) (by norm_num) (fun _ => 0) S22 S23 S33
        contDiff_const hS22 hS23 hS33
      dsimp only [z₀, stage1TopPertJet, zeroJetData4] at h
      simp only [zero_mul, mul_zero, one_mul, neg_one_mul] at h
      unfold kerrF2Sym2Pointwise qShearSym2InitJet
      dsimp only [zeroJetData4]
      exact ⟨h.1.trans (by ring), h.2.1.trans (by ring), h.2.2.trans (by ring)⟩
    · have h := eval_stage12 (unitKerrKappa b) (-2) (by norm_num) (fun _ => 0) S22 S23 S33
        contDiff_const hS22 hS23 hS33
      dsimp only [z₀, stage1TopPertJet, zeroJetData4] at h
      simp only [zero_mul, mul_zero] at h
      unfold kerrKFullPointwise linStage2Step pSubInitJet
      dsimp only [zeroJetData4]
      exact ⟨by rw [h.1]; field_simp [hκ_ne]; ring,
             by rw [h.2.1]; field_simp [hκ_ne]; ring,
             by rw [h.2.2]; field_simp [hκ_ne]; ring⟩

/-- **`+1` Sobolev Smoothing of `kerrKFullCLM + kerrF2Sym2CLM`**:
Because `kerrKFullPointwise` and `-kerrF2Sym2Pointwise` share the exact same 2nd-order symbol,
`kerrKFullCLM b hb r + kerrF2Sym2CLM b hb r` is a 1st-order operator factoring through
`sym2KillingIncl (r + 1) r`! -/
theorem factorsThroughSym2KillingIncl_kerrKFullCLM_add_kerrF2Sym2CLM
    (b : ℝ) (hb : |b| < 1) (r : ℕ) :
    FactorsThroughSym2KillingIncl r (kerrKFullCLM b hb r + kerrF2Sym2CLM b hb r) := by
  have hsum_eq :
      kerrKFullCLM b hb r + kerrF2Sym2CLM b hb r =
      mkSym2KillingCLM fun a₂ d₂ =>
        ∑ a₁ : Fin 3, ∑ d₁ : Fin 3,
          (extendChartDiffOpCLM 2 6 r (kerrKFullSlotCoeff b hb a₁ d₁ a₂ d₂)
              (fun c l => ((contDiffOn_kerrSlotCoeffs b hb).1 a₁ d₁ a₂ d₂ c l).2.1)
              dirs2 dirs2_length_le +
           extendChartDiffOpCLM 2 6 r (kerrF2Sym2SlotCoeff b hb a₁ d₁ a₂ d₂)
              (fun c l => ((contDiffOn_kerrSlotCoeffs b hb).1 a₁ d₁ a₂ d₂ c l).1)
              dirs2 dirs2_length_le).comp (projKillingMatCLM (r + 2) a₁ d₁) := by
    ext T a₂ d₂
    simp only [kerrKFullCLM, kerrF2Sym2CLM, _root_.add_apply, Pi.add_apply,
      mkSym2KillingCLM_apply, _root_.sum_apply, ContinuousLinearMap.comp_apply,
      projKillingMatCLM_apply, ← Finset.sum_add_distrib]
  rw [hsum_eq]
  refine FactorsThroughSym2KillingIncl.of_slots fun a₂ d₂ =>
    FactorsThroughSphereIncl.finset_sum Finset.univ fun a₁ _ =>
      FactorsThroughSphereIncl.finset_sum Finset.univ fun d₁ _ => ?_
  rw [extendChartDiffOpCLM_add]
  have hz := extendChartDiffOpCLM_zero 2 6 r dirs2 dirs2_length_le
  have htop : ∀ (l : Fin 6), (l = 3 ∨ l = 4 ∨ l = 5) → ∀ (c : Bool), ∀ p ∈ stereoDisk2 4,
      kerrKFullSlotCoeff b hb a₁ d₁ a₂ d₂ c l p +
        kerrF2Sym2SlotCoeff b hb a₁ d₁ a₂ d₂ c l p = 0 := by
    intro l hl c p hp
    obtain ⟨hs22, hs23, hs33⟩ := contDiff_slotPlanar c a₁ d₁
    obtain ⟨⟨eF0, eF1, eF2⟩, ⟨eK0, eK1, eK2⟩⟩ :=
      (kerrStage12_pointwise_top_eval b hb c hp l hl).2 hs22 hs23 hs33
    unfold kerrKFullSlotCoeff kerrF2Sym2SlotCoeff killingChartOfPlanar
    dsimp only at eF0 eF1 eF2 eK0 eK1 eK2 ⊢
    rw [eF0, eF1, eF2, eK0, eK1, eK2]; ring
  have hsub := factorsThroughSphereIncl_extendChartDiffOpCLM_dirs2_sub r
    (fun c l p => kerrKFullSlotCoeff b hb a₁ d₁ a₂ d₂ c l p +
      kerrF2Sym2SlotCoeff b hb a₁ d₁ a₂ d₂ c l p)
    (fun _ _ _ => 0)
    (fun c l => (((contDiffOn_kerrSlotCoeffs b hb).1 a₁ d₁ a₂ d₂ c l).2.1).add
      (((contDiffOn_kerrSlotCoeffs b hb).1 a₁ d₁ a₂ d₂ c l).1))
    (fun _ _ => contDiffOn_const)
    (htop 3 (Or.inl rfl)) (htop 4 (Or.inr (Or.inl rfl))) (htop 5 (Or.inr (Or.inr rfl)))
  rw [hz, sub_zero] at hsub
  exact hsub.comp_right _


end TruthMines.SubextremalKerrHorizonGluing
end
