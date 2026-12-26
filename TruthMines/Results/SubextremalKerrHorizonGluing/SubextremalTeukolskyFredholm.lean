module

public import TruthMines.Results.SubextremalKerrHorizonGluing.JetLocality

@[expose] public section

noncomputable section

open Filter Finset Function Matrix MeasureTheory Metric Real Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing
open TruthMines.BlackHoleUniqueness

set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

/-- **Fact A (Stage-1 Tangential Jet Locality)**: On a pure Stage-0 perturbation `δJ₀`
(`δJ₀.toStage0 = δJ₀`), `linRicci4 J₀ δJ₀ · 1 A` (`A ∈ {2, 3}`) differentiates `δJ₀` at most once
in `(X, Y)`, so `XYJetZeroAt (m + 1) p₀` on `(Ω₀, g)` implies `XYJetZeroAt m p₀` on `(b12, b13)`. -/
lemma xyJetZeroAt_linStage1Step (μ_div b : ℝ) (hb : |b| < 1) (c : Bool)
    {p₀ : Pt2} (hp₀ : p₀ ∈ stereoDisk2 4)
    {δJ₀ : DoubleNullJetData4} (hδJ₀ : JetSmoothOn4 δJ₀) (hst0_δ : δJ₀.toStage0 = δJ₀)
    {m : ℕ}
    (hΩ : XYJetZeroAt (m + 1) p₀ δJ₀.Ω₀)
    (hg22 : XYJetZeroAt (m + 1) p₀ δJ₀.g22)
    (hg23 : XYJetZeroAt (m + 1) p₀ δJ₀.g23)
    (hg33 : XYJetZeroAt (m + 1) p₀ δJ₀.g33) :
    XYJetZeroAt m p₀ (linStage1Step μ_div b hb c δJ₀).b12 ∧
    XYJetZeroAt m p₀ (linStage1Step μ_div b hb c δJ₀).b13 := by
  have hopen := isOpen_cylH4 0 2
  let J_bg := unitKerrVacJet b hb c
  let J₀ := J_bg.toStage0
  let g₀ := jetDoubleNullMetric4 J₀
  let g₁ := linJetMetric4 J₀ δJ₀
  obtain ⟨hbg_f, hst0_f, _⟩ := jetFamilySmoothOn4_unitKerrVacJet b hb c
  obtain ⟨hbg_Ω, hbg_22, hbg_23, hbg_33, hbg_b12, hbg_b13, _⟩ :=
    contDiffOn_unitKerrVacJet_fields b hb c
  obtain ⟨hδ_Ω, hδ_22, hδ_23, hδ_33, _⟩ := contDiffOn_cylH4_of_jetSmoothOn4 hδJ₀
  obtain ⟨_, _, hg₀_cd_raw, _, _⟩ := unitKerrStage_domain_and_smooth b hb c J₀
    (fun k => (unitKerrVacJet_forall_nat_cd b hb c k).toStage0) rfl
  have hg₀_cd : ∀ r s : Fin 4, ContDiffOn ℝ smoothOrder (fun z => g₀ z r s) (cylH4 0 2) := hg₀_cd_raw
  have hg₁_cd : ∀ r s : Fin 4, ContDiffOn ℝ smoothOrder (fun z => g₁ z r s) (cylH4 0 2) :=
    fun r s => contDiffOn_linJetMetric4_of_jetSmoothOn4 hst0_f hδJ₀ r s
  have hp : ∀ {f : Vec4 → ℝ}, ContDiffOn ℝ smoothOrder f (cylH4 0 2) →
      ContDiffOn ℝ smoothOrder (fun z => f (projH4 z)) (cylH4 0 2) :=
    fun hf => hf.comp contDiff_projH4.contDiffOn fun _ hw => projH4_mem_cylH4.mpr hw
  have hJ₀_Ω_ne : ∀ z : Vec4, J₀.Ω₀ (projH4 z) ≠ 0 :=
    fun _ => ne_of_gt (collarOmega0_pos _ _ _)
  have hJ₀_Δ_ne : ∀ z : Vec4,
      J₀.g22 (projH4 z) * J₀.g33 (projH4 z) - (J₀.g23 (projH4 z)) ^ 2 ≠ 0 := by
    intro z
    obtain ⟨e1, e2, e3⟩ := unitKerrSlice_collarG_eq b (le_of_lt hb) c (projH4 z)
    dsimp [J₀, J_bg, DoubleNullJetData4.toStage0, unitKerrVacJet, doubleNullCubicCollarJet4]
    rw [e1, e2, e3, unitKerrHor_det_eq]
    exact ne_of_gt (unitKerrHorDet_pos b _)
  have hinv₀_eq : ∀ z : Vec4, (g₀ z)⁻¹ = invStage0Mat4 J₀ z := fun z =>
    inv_jetDoubleNullMetric4_eq_invStage0Mat4 J₀ z (hJ₀_Ω_ne z) (hJ₀_Δ_ne z) (Or.inr rfl)
  have hinv₀_cd : ∀ r s : Fin 4, ContDiffOn ℝ smoothOrder (fun z => (g₀ z)⁻¹ r s) (cylH4 0 2) := by
    intro r s
    have hfn : (fun z => (g₀ z)⁻¹ r s) = fun z => invStage0Mat4 J₀ z r s := by
      ext z; rw [hinv₀_eq z]
    rw [hfn]
    have hΔ0_cd : ContDiffOn ℝ smoothOrder
        (fun z => J₀.g22 (projH4 z) * J₀.g33 (projH4 z) - (J₀.g23 (projH4 z)) ^ 2) (cylH4 0 2) :=
      ((hp hbg_22).mul (hp hbg_33)).sub ((hp hbg_23).pow 2)
    have hc01 : ContDiffOn ℝ smoothOrder
        (fun z => -(2 * (J₀.Ω₀ (projH4 z)) ^ 2)⁻¹) (cylH4 0 2) :=
      ((contDiffOn_const.mul ((hp hbg_Ω).pow 2)).inv fun z _ =>
        mul_ne_zero two_ne_zero (pow_ne_zero 2 (hJ₀_Ω_ne z))).neg
    fin_cases r <;> fin_cases s <;>
      simp only [invStage0Mat4, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    all_goals
      first
      | exact contDiffOn_const
      | exact hc01
      | exact (hp hbg_33).div hΔ0_cd fun z _ => hJ₀_Δ_ne z
      | exact (hp hbg_23).neg.div hΔ0_cd fun z _ => hJ₀_Δ_ne z
      | exact (hp hbg_22).div hΔ0_cd fun z _ => hJ₀_Δ_ne z
  have hg₁_mat : ∀ z : Vec4,
      g₁ z =
        let p := projH4 z
        !![0, -4 * J₀.Ω₀ p * δJ₀.Ω₀ p, 0, 0;
           -4 * J₀.Ω₀ p * δJ₀.Ω₀ p, 0, 0, 0;
           0, 0, δJ₀.g22 p, δJ₀.g23 p;
           0, 0, δJ₀.g23 p, δJ₀.g33 p] := by
    intro z
    dsimp only [g₁]
    rw [← hst0_δ]
    ext r s
    fin_cases r <;> fin_cases s <;>
      simp [DoubleNullJetData4.toStage0, J₀, linJetMetric4, jetBeta2, jetBeta3,
        jetGamma22, jetGamma23, jetGamma33]
  have hg₀_proj : ∀ (z : Vec4) (r s : Fin 4), g₀ (projH4 z) r s = g₀ z r s := by
    intro z r s
    fin_cases r <;> fin_cases s <;>
      simp [g₀, J₀, DoubleNullJetData4.toStage0, jetDoubleNullMetric4, doubleNullMetric4,
        jetOmega4, jetBeta2, jetBeta3, jetGamma22, jetGamma23, jetGamma33, projH4_idem]
  have hg₁_proj : ∀ (z : Vec4) (r s : Fin 4), g₁ (projH4 z) r s = g₁ z r s := by
    intro z r s
    rw [hg₁_mat (projH4 z), hg₁_mat z]; dsimp only; rw [projH4_idem]
  have hg₁_xy : ∀ r s : Fin 4, XYJetZeroAt (m + 1) p₀ (fun z => g₁ z r s) := by
    intro r s
    have hfn : (fun z => g₁ z r s) = fun z =>
        (!![0, -4 * J₀.Ω₀ (projH4 z) * δJ₀.Ω₀ (projH4 z), 0, 0;
            -4 * J₀.Ω₀ (projH4 z) * δJ₀.Ω₀ (projH4 z), 0, 0, 0;
            0, 0, δJ₀.g22 (projH4 z), δJ₀.g23 (projH4 z);
            0, 0, δJ₀.g23 (projH4 z), δJ₀.g33 (projH4 z)] : Matrix (Fin 4) (Fin 4) ℝ) r s := by
      ext z; rw [hg₁_mat z]
    rw [hfn]
    have hdom_xy : XYJetZeroAt (m + 1) p₀ (fun z => -4 * J₀.Ω₀ (projH4 z) * δJ₀.Ω₀ (projH4 z)) :=
      (hΩ.comp_projH4 hp₀ hδ_Ω).mul hp₀ (contDiffOn_const.mul (hp hbg_Ω)) (hp hδ_Ω)
    fin_cases r <;> fin_cases s <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    all_goals
      first
      | exact XYJetZeroAt.zero _ _
      | exact hdom_xy
      | exact hg22.comp_projH4 hp₀ hδ_22
      | exact hg23.comp_projH4 hp₀ hδ_23
      | exact hg33.comp_projH4 hp₀ hδ_33
  have hp_g₁ : ∀ k r s : Fin 4, XYJetZeroAt m p₀ (pderiv4 k (fun z => g₁ z r s)) := by
    intro k r s
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
    · have h0 : pderiv4 0 (fun z => g₁ z r s) = fun _ => 0 := by
        have hfn : (fun z => g₁ z r s) = fun z => g₁ (projH4 z) r s := by
          ext z; exact (hg₁_proj z r s).symm
        rw [hfn]; ext z; exact pderiv4_comp_projH4_zero (fun w => g₁ w r s) z
      rw [h0]; exact XYJetZeroAt.zero _ _
    · exact ((hg₁_xy r s).of_le (Nat.le_succ m)).pderiv4_one hp₀ (hg₁_cd r s)
    · exact (hg₁_xy r s).2.1
    · exact (hg₁_xy r s).2.2
  have hB₀_cd : ∀ ρ r s : Fin 4, ContDiffOn ℝ smoothOrder (fun z => christoffelB4 g₀ z ρ r s) (cylH4 0 2) :=
    fun ρ r s =>
      ((contDiffOn_smooth_pderiv4 hopen r (hg₀_cd s ρ)).add
        (contDiffOn_smooth_pderiv4 hopen s (hg₀_cd r ρ))).sub
        (contDiffOn_smooth_pderiv4 hopen ρ (hg₀_cd r s))
  have hGam₀_cd : ∀ σ r s : Fin 4, ContDiffOn ℝ smoothOrder (fun z => christoffel4 g₀ z σ r s) (cylH4 0 2) :=
    fun σ r s =>
      contDiffOn_const.mul (ContDiffOn.sum fun ρ _ => (hinv₀_cd σ ρ).mul (hB₀_cd ρ r s))
  have hB₁_cd : ∀ ρ r s : Fin 4, ContDiffOn ℝ smoothOrder (fun z => christoffelB4 g₁ z ρ r s) (cylH4 0 2) :=
    fun ρ r s =>
      ((contDiffOn_smooth_pderiv4 hopen r (hg₁_cd s ρ)).add
        (contDiffOn_smooth_pderiv4 hopen s (hg₁_cd r ρ))).sub
        (contDiffOn_smooth_pderiv4 hopen ρ (hg₁_cd r s))
  have hB₁_xy : ∀ ρ r s : Fin 4, XYJetZeroAt m p₀ (fun z => christoffelB4 g₁ z ρ r s) :=
    fun ρ r s =>
      (((hp_g₁ r s ρ).add hp₀
        (contDiffOn_smooth_pderiv4 hopen r (hg₁_cd s ρ))
        (contDiffOn_smooth_pderiv4 hopen s (hg₁_cd r ρ))
        (hp_g₁ s r ρ)).sub hp₀
        ((contDiffOn_smooth_pderiv4 hopen r (hg₁_cd s ρ)).add
          (contDiffOn_smooth_pderiv4 hopen s (hg₁_cd r ρ)))
        (contDiffOn_smooth_pderiv4 hopen ρ (hg₁_cd r s))
        (hp_g₁ ρ r s))
  have hxy_sum4 : ∀ {l : ℕ} (F : Fin 4 → Vec4 → ℝ),
      (∀ i : Fin 4, ContDiffOn ℝ smoothOrder (F i) (cylH4 0 2)) →
      (∀ i : Fin 4, XYJetZeroAt l p₀ (F i)) →
      XYJetZeroAt l p₀ (fun z => ∑ i : Fin 4, F i z) := by
    intro l F hFcd hFxy
    have hrew : (fun z => ∑ i : Fin 4, F i z) =
        fun z => ((F 0 z + F 1 z) + F 2 z) + F 3 z := by
      ext z; simp [Fin.sum_univ_four]
    rw [hrew]
    exact (((hFxy 0).add hp₀ (hFcd 0) (hFcd 1) (hFxy 1)).add hp₀
      ((hFcd 0).add (hFcd 1)) (hFcd 2) (hFxy 2)).add hp₀
      (((hFcd 0).add (hFcd 1)).add (hFcd 2)) (hFcd 3) (hFxy 3)
  have hlinInv_cd : ∀ σ ρ : Fin 4,
      ContDiffOn ℝ smoothOrder (fun z => linInv4 g₀ g₁ z σ ρ) (cylH4 0 2) := by
    intro σ ρ
    have hexp : (fun z => linInv4 g₀ g₁ z σ ρ) =
        fun z => -∑ k : Fin 4, ∑ i : Fin 4, ((g₀ z)⁻¹ σ i * (g₀ z)⁻¹ k ρ) * g₁ z i k := by
      ext z; simp [linInv4, Matrix.mul_apply, Finset.sum_mul]; congr 1
      ext k; exact Finset.sum_congr rfl fun i _ => by ring
    rw [hexp]
    exact (ContDiffOn.sum fun k _ => ContDiffOn.sum fun i _ =>
      ((hinv₀_cd σ i).mul (hinv₀_cd k ρ)).mul (hg₁_cd i k)).neg
  have hlinInv_xy : ∀ σ ρ : Fin 4,
      XYJetZeroAt (m + 1) p₀ (fun z => linInv4 g₀ g₁ z σ ρ) := by
    intro σ ρ
    have hexp : (fun z => linInv4 g₀ g₁ z σ ρ) =
        fun z => (-1 : ℝ) * ∑ k : Fin 4, ∑ i : Fin 4, ((g₀ z)⁻¹ σ i * (g₀ z)⁻¹ k ρ) * g₁ z i k := by
      ext z; simp [linInv4, Matrix.mul_apply, Fin.sum_univ_four]; ring
    rw [hexp]
    exact (hxy_sum4 _ (fun k => ContDiffOn.sum fun i _ => ((hinv₀_cd σ i).mul (hinv₀_cd k ρ)).mul (hg₁_cd i k))
      fun k => hxy_sum4 _ (fun i => ((hinv₀_cd σ i).mul (hinv₀_cd k ρ)).mul (hg₁_cd i k))
        fun i => (hg₁_xy i k).mul hp₀ ((hinv₀_cd σ i).mul (hinv₀_cd k ρ)) (hg₁_cd i k)).const_mul
      hp₀ (-1) (ContDiffOn.sum fun k _ => ContDiffOn.sum fun i _ =>
        ((hinv₀_cd σ i).mul (hinv₀_cd k ρ)).mul (hg₁_cd i k))
  have hlinGam_cd : ∀ σ r s : Fin 4,
      ContDiffOn ℝ smoothOrder (fun z => linChristoffel4 g₀ g₁ z σ r s) (cylH4 0 2) :=
    fun σ r s =>
      contDiffOn_const.mul (ContDiffOn.sum fun ρ _ =>
        ((hinv₀_cd σ ρ).mul (hB₁_cd ρ r s)).add ((hlinInv_cd σ ρ).mul (hB₀_cd ρ r s)))
  have hlinGam_xy : ∀ σ r s : Fin 4,
      XYJetZeroAt m p₀ (fun z => linChristoffel4 g₀ g₁ z σ r s) := by
    intro σ r s
    unfold linChristoffel4
    refine (hxy_sum4 _ (fun ρ =>
        ((hinv₀_cd σ ρ).mul (hB₁_cd ρ r s)).add ((hlinInv_cd σ ρ).mul (hB₀_cd ρ r s)))
      fun ρ => ?_).const_mul hp₀ (1 / 2 : ℝ)
      (ContDiffOn.sum fun ρ _ =>
        ((hinv₀_cd σ ρ).mul (hB₁_cd ρ r s)).add ((hlinInv_cd σ ρ).mul (hB₀_cd ρ r s)))
    have h2 : (fun z => linInv4 g₀ g₁ z σ ρ * christoffelB4 g₀ z ρ r s) =
        fun z => christoffelB4 g₀ z ρ r s * linInv4 g₀ g₁ z σ ρ := by ext z; ring
    exact ((hB₁_xy ρ r s).mul hp₀ (hinv₀_cd σ ρ) (hB₁_cd ρ r s)).add hp₀
      ((hinv₀_cd σ ρ).mul (hB₁_cd ρ r s)) ((hlinInv_cd σ ρ).mul (hB₀_cd ρ r s))
      (h2 ▸ ((hlinInv_xy σ ρ).of_le (Nat.le_succ m)).mul hp₀ (hB₀_cd ρ r s) (hlinInv_cd σ ρ))
  -- Block-diagonal vanishing of `(g₀ z)⁻¹` and `linInv4 g₀ g₁ z`, giving `XYJetZeroAt (m + 1)`
  -- for `linChristoffel4 g₀ g₁ · σ r 1` whenever `(σ, r) ∈ {(0,0), (1,1)} ∪ {2,3} × {2,3}`!
  have hblock_zero : ∀ z : Vec4,
      ((g₀ z)⁻¹ 0 0 = 0 ∧ (g₀ z)⁻¹ 0 2 = 0 ∧ (g₀ z)⁻¹ 0 3 = 0) ∧
      ((g₀ z)⁻¹ 1 1 = 0 ∧ (g₀ z)⁻¹ 1 2 = 0 ∧ (g₀ z)⁻¹ 1 3 = 0) ∧
      ((g₀ z)⁻¹ 2 0 = 0 ∧ (g₀ z)⁻¹ 2 1 = 0 ∧ (g₀ z)⁻¹ 3 0 = 0 ∧ (g₀ z)⁻¹ 3 1 = 0) ∧
      (linInv4 g₀ g₁ z 0 0 = 0 ∧ linInv4 g₀ g₁ z 0 2 = 0 ∧ linInv4 g₀ g₁ z 0 3 = 0) ∧
      (linInv4 g₀ g₁ z 1 1 = 0 ∧ linInv4 g₀ g₁ z 1 2 = 0 ∧ linInv4 g₀ g₁ z 1 3 = 0) ∧
      (linInv4 g₀ g₁ z 2 0 = 0 ∧ linInv4 g₀ g₁ z 2 1 = 0 ∧
       linInv4 g₀ g₁ z 3 0 = 0 ∧ linInv4 g₀ g₁ z 3 1 = 0) := by
    intro z
    have hi := hinv₀_eq z
    have hm1 := hg₁_mat z
    unfold linInv4
    rw [hi, hm1]
    simp [invStage0Mat4, Matrix.mul_apply, Fin.sum_univ_four]
  have hB₁_1_up : ∀ (ρ r : Fin 4),
      ((ρ = 1 ∧ r = 0) ∨ (ρ = 0 ∧ r = 1) ∨ ((ρ = 2 ∨ ρ = 3) ∧ (r = 2 ∨ r = 3))) →
      XYJetZeroAt (m + 1) p₀ (fun z => christoffelB4 g₁ z ρ r 1) := by
    intro ρ r hcase
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hρ, hr⟩
    · have h0 : (fun z => christoffelB4 g₁ z 1 0 1) = fun _ => 0 := by
        ext z; unfold christoffelB4
        have h11 : (fun w => g₁ w 1 1) = fun _ => 0 := by ext w; rw [hg₁_mat w]; rfl
        rw [h11, pderiv4_const]; ring
      rw [h0]; exact XYJetZeroAt.zero _ _
    · have heq : (fun z => christoffelB4 g₁ z 0 1 1) =
          fun z => 2 * pderiv4 1 (fun w => g₁ w 1 0) z := by
        ext z; unfold christoffelB4
        have h11 : (fun w => g₁ w 1 1) = fun _ => 0 := by ext w; rw [hg₁_mat w]; rfl
        rw [h11, pderiv4_const]; ring
      rw [heq]
      exact ((hg₁_xy 1 0).pderiv4_one hp₀ (hg₁_cd 1 0)).const_mul hp₀ 2
        (contDiffOn_smooth_pderiv4 hopen 1 (hg₁_cd 1 0))
    · have heq : (fun z => christoffelB4 g₁ z ρ r 1) =
          fun z => pderiv4 1 (fun w => g₁ w r ρ) z := by
        ext z; unfold christoffelB4
        have h1ρ : (fun w => g₁ w 1 ρ) = fun _ => 0 := by
          rcases hρ with rfl | rfl <;> (ext w; rw [hg₁_mat w]; rfl)
        have hr1 : (fun w => g₁ w r 1) = fun _ => 0 := by
          rcases hr with rfl | rfl <;> (ext w; rw [hg₁_mat w]; rfl)
        rw [h1ρ, hr1, pderiv4_const, pderiv4_const]; ring
      rw [heq]
      exact (hg₁_xy r ρ).pderiv4_one hp₀ (hg₁_cd r ρ)
  have hlinGam_1_up : ∀ (σ r : Fin 4),
      ((σ = 0 ∧ r = 0) ∨ (σ = 1 ∧ r = 1) ∨ ((σ = 2 ∨ σ = 3) ∧ (r = 2 ∨ r = 3))) →
      XYJetZeroAt (m + 1) p₀ (fun z => linChristoffel4 g₀ g₁ z σ r 1) := by
    intro σ r hcase
    unfold linChristoffel4
    refine (hxy_sum4 _ (fun ρ =>
        ((hinv₀_cd σ ρ).mul (hB₁_cd ρ r 1)).add ((hlinInv_cd σ ρ).mul (hB₀_cd ρ r 1)))
      fun ρ => ?_).const_mul hp₀ (1 / 2 : ℝ)
      (ContDiffOn.sum fun ρ _ =>
        ((hinv₀_cd σ ρ).mul (hB₁_cd ρ r 1)).add ((hlinInv_cd σ ρ).mul (hB₀_cd ρ r 1)))
    have h2 : (fun z => linInv4 g₀ g₁ z σ ρ * christoffelB4 g₀ z ρ r 1) =
        fun z => christoffelB4 g₀ z ρ r 1 * linInv4 g₀ g₁ z σ ρ := by ext z; ring
    have hterm2 := h2 ▸ (hlinInv_xy σ ρ).mul hp₀ (hB₀_cd ρ r 1) (hlinInv_cd σ ρ)
    have hterm1 : XYJetZeroAt (m + 1) p₀ (fun z => (g₀ z)⁻¹ σ ρ * christoffelB4 g₁ z ρ r 1) := by
      rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hσ, hr⟩
      · fin_cases ρ <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
        · have hz : (fun z => (g₀ z)⁻¹ 0 0 * christoffelB4 g₁ z 0 0 1) = fun _ => 0 := by
            ext z; simp [(hblock_zero z).1.1]
          rw [hz]; exact XYJetZeroAt.zero _ _
        · exact (hB₁_1_up 1 0 (Or.inl ⟨rfl, rfl⟩)).mul hp₀ (hinv₀_cd 0 1) (hB₁_cd 1 0 1)
        · have hz : (fun z => (g₀ z)⁻¹ 0 2 * christoffelB4 g₁ z 2 0 1) = fun _ => 0 := by
            ext z; simp [(hblock_zero z).1.2.1]
          rw [hz]; exact XYJetZeroAt.zero _ _
        · have hz : (fun z => (g₀ z)⁻¹ 0 3 * christoffelB4 g₁ z 3 0 1) = fun _ => 0 := by
            ext z; simp [(hblock_zero z).1.2.2]
          rw [hz]; exact XYJetZeroAt.zero _ _
      · fin_cases ρ <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
        · exact (hB₁_1_up 0 1 (Or.inr (Or.inl ⟨rfl, rfl⟩))).mul hp₀ (hinv₀_cd 1 0) (hB₁_cd 0 1 1)
        · have hz : (fun z => (g₀ z)⁻¹ 1 1 * christoffelB4 g₁ z 1 1 1) = fun _ => 0 := by
            ext z; simp [(hblock_zero z).2.1.1]
          rw [hz]; exact XYJetZeroAt.zero _ _
        · have hz : (fun z => (g₀ z)⁻¹ 1 2 * christoffelB4 g₁ z 2 1 1) = fun _ => 0 := by
            ext z; simp [(hblock_zero z).2.1.2.1]
          rw [hz]; exact XYJetZeroAt.zero _ _
        · have hz : (fun z => (g₀ z)⁻¹ 1 3 * christoffelB4 g₁ z 3 1 1) = fun _ => 0 := by
            ext z; simp [(hblock_zero z).2.1.2.2]
          rw [hz]; exact XYJetZeroAt.zero _ _
      · fin_cases ρ <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
        · have hz : (fun z => (g₀ z)⁻¹ σ 0 * christoffelB4 g₁ z 0 r 1) = fun _ => 0 := by
            rcases hσ with rfl | rfl <;> (ext z; simp [(hblock_zero z).2.2.1])
          rw [hz]; exact XYJetZeroAt.zero _ _
        · have hz : (fun z => (g₀ z)⁻¹ σ 1 * christoffelB4 g₁ z 1 r 1) = fun _ => 0 := by
            rcases hσ with rfl | rfl <;> (ext z; simp [(hblock_zero z).2.2.1])
          rw [hz]; exact XYJetZeroAt.zero _ _
        · exact (hB₁_1_up 2 r (Or.inr (Or.inr ⟨Or.inl rfl, hr⟩))).mul hp₀ (hinv₀_cd σ 2) (hB₁_cd 2 r 1)
        · exact (hB₁_1_up 3 r (Or.inr (Or.inr ⟨Or.inr rfl, hr⟩))).mul hp₀ (hinv₀_cd σ 3) (hB₁_cd 3 r 1)
    exact hterm1.add hp₀ ((hinv₀_cd σ ρ).mul (hB₁_cd ρ r 1)) ((hlinInv_cd σ ρ).mul (hB₀_cd ρ r 1)) hterm2
  have hlinGam_indep0 : ∀ (σ r s : Fin 4),
      EqOn (pderiv4 0 (fun z => linChristoffel4 g₀ g₁ z σ r s)) (fun _ => 0) (cylH4 0 2) := by
    intro σ r s w hw
    have hp_indep : ∀ {f : Vec4 → ℝ}, ContDiffOn ℝ smoothOrder f (cylH4 0 2) →
        (∀ y : Vec4, f (projH4 y) = f y) →
        ∀ k : Fin 4, ∀ z ∈ cylH4 0 2, pderiv4 k f (projH4 z) = pderiv4 k f z := by
      intro f hf hfp k z hz
      have hfn : f = fun y => f (projH4 y) := by ext y; exact (hfp y).symm
      by_cases hk : k = 0
      · subst hk; rw [hfn, pderiv4_comp_projH4_zero, pderiv4_comp_projH4_zero]
      · conv_rhs => rw [hfn]
        rw [pderiv4_comp_projH4_ne_zero
          ((hf.contDiffAt (hopen.mem_nhds (projH4_mem_cylH4.mpr hz))).differentiableAt
            (by simp [smoothOrder])) hk]
    have hLG_eq : ∀ z ∈ cylH4 0 2,
        linChristoffel4 g₀ g₁ (projH4 z) σ r s = linChristoffel4 g₀ g₁ z σ r s := by
      intro z hz
      have hB0_eq : ∀ ρ : Fin 4, christoffelB4 g₀ (projH4 z) ρ r s = christoffelB4 g₀ z ρ r s := by
        intro ρ; unfold christoffelB4
        rw [hp_indep (hg₀_cd s ρ) (fun y => hg₀_proj y s ρ) r z hz,
            hp_indep (hg₀_cd r ρ) (fun y => hg₀_proj y r ρ) s z hz,
            hp_indep (hg₀_cd r s) (fun y => hg₀_proj y r s) ρ z hz]
      have hB1_eq : ∀ ρ : Fin 4, christoffelB4 g₁ (projH4 z) ρ r s = christoffelB4 g₁ z ρ r s := by
        intro ρ; unfold christoffelB4
        rw [hp_indep (hg₁_cd s ρ) (fun y => hg₁_proj y s ρ) r z hz,
            hp_indep (hg₁_cd r ρ) (fun y => hg₁_proj y r ρ) s z hz,
            hp_indep (hg₁_cd r s) (fun y => hg₁_proj y r s) ρ z hz]
      have hinv_p : ∀ ρ : Fin 4, (g₀ (projH4 z))⁻¹ σ ρ = (g₀ z)⁻¹ σ ρ := by
        intro ρ; rw [hinv₀_eq (projH4 z), hinv₀_eq z]; simp only [invStage0Mat4, projH4_idem]
      have hlinI_p : ∀ ρ : Fin 4, linInv4 g₀ g₁ (projH4 z) σ ρ = linInv4 g₀ g₁ z σ ρ := by
        intro ρ; unfold linInv4
        rw [hinv₀_eq (projH4 z), hinv₀_eq z, hg₁_mat (projH4 z), hg₁_mat z]
        simp only [invStage0Mat4, projH4_idem]
      unfold linChristoffel4; simp_rw [hinv_p, hB1_eq, hlinI_p, hB0_eq]
    have hev : (fun z => linChristoffel4 g₀ g₁ z σ r s) =ᶠ[𝓝 w]
        fun z => linChristoffel4 g₀ g₁ (projH4 z) σ r s :=
      Filter.eventually_of_mem (hopen.mem_nhds hw) fun z hz => (hLG_eq z hz).symm
    rw [pderiv4_eq_of_eventuallyEq hev 0,
        pderiv4_comp_projH4_zero (fun y => linChristoffel4 g₀ g₁ y σ r s) w]
  have hRic_1A : ∀ (A : Fin 4), (A = 2 ∨ A = 3) →
      ContDiffOn ℝ smoothOrder (fun z => linRicci4 g₀ g₁ z 1 A) (cylH4 0 2) ∧
      XYJetZeroAt m p₀ (fun z => linRicci4 g₀ g₁ z 1 A) := by
    intro A hA
    have hcd : ContDiffOn ℝ smoothOrder (fun z => linRicci4 g₀ g₁ z 1 A) (cylH4 0 2) := by
      unfold linRicci4 linRiemann4
      exact ContDiffOn.sum fun σ _ =>
        ((contDiffOn_smooth_pderiv4 hopen σ (hlinGam_cd σ A 1)).sub
          (contDiffOn_smooth_pderiv4 hopen A (hlinGam_cd σ σ 1))).add
          (ContDiffOn.sum fun lam _ =>
            ((((hlinGam_cd σ σ lam).mul (hGam₀_cd lam A 1)).add
              ((hGam₀_cd σ σ lam).mul (hlinGam_cd lam A 1))).sub
              ((hlinGam_cd σ A lam).mul (hGam₀_cd lam σ 1))).sub
              ((hGam₀_cd σ A lam).mul (hlinGam_cd lam σ 1)))
    refine ⟨hcd, ?_⟩
    unfold linRicci4 linRiemann4
    refine hxy_sum4 _ (fun σ =>
      ((contDiffOn_smooth_pderiv4 hopen σ (hlinGam_cd σ A 1)).sub
        (contDiffOn_smooth_pderiv4 hopen A (hlinGam_cd σ σ 1))).add
        (ContDiffOn.sum fun lam _ =>
          ((((hlinGam_cd σ σ lam).mul (hGam₀_cd lam A 1)).add
            ((hGam₀_cd σ σ lam).mul (hlinGam_cd lam A 1))).sub
            ((hlinGam_cd σ A lam).mul (hGam₀_cd lam σ 1))).sub
            ((hGam₀_cd σ A lam).mul (hlinGam_cd lam σ 1)))) fun σ => ?_
    have hp1 : XYJetZeroAt m p₀ (pderiv4 σ (fun z => linChristoffel4 g₀ g₁ z σ A 1)) := by
      fin_cases σ <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
      · exact (XYJetZeroAt.zero m p₀).congr_on hp₀ fun w hw => (hlinGam_indep0 0 A 1 hw).symm
      · exact (hlinGam_xy 1 A 1).pderiv4_one hp₀ (hlinGam_cd 1 A 1)
      · exact (hlinGam_1_up 2 A (Or.inr (Or.inr ⟨Or.inl rfl, hA⟩))).2.1
      · exact (hlinGam_1_up 3 A (Or.inr (Or.inr ⟨Or.inr rfl, hA⟩))).2.2
    have hp2 : XYJetZeroAt m p₀ (pderiv4 A (fun z => linChristoffel4 g₀ g₁ z σ σ 1)) := by
      have hup : XYJetZeroAt (m + 1) p₀ (fun z => linChristoffel4 g₀ g₁ z σ σ 1) := by
        fin_cases σ <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
        · exact hlinGam_1_up 0 0 (Or.inl ⟨rfl, rfl⟩)
        · exact hlinGam_1_up 1 1 (Or.inr (Or.inl ⟨rfl, rfl⟩))
        · exact hlinGam_1_up 2 2 (Or.inr (Or.inr ⟨Or.inl rfl, Or.inl rfl⟩))
        · exact hlinGam_1_up 3 3 (Or.inr (Or.inr ⟨Or.inr rfl, Or.inr rfl⟩))
      rcases hA with rfl | rfl
      · exact hup.2.1
      · exact hup.2.2
    have hd_sub := hp1.sub hp₀
      (contDiffOn_smooth_pderiv4 hopen σ (hlinGam_cd σ A 1))
      (contDiffOn_smooth_pderiv4 hopen A (hlinGam_cd σ σ 1)) hp2
    have mul_r : ∀ {F G : Vec4 → ℝ},
        ContDiffOn ℝ smoothOrder F (cylH4 0 2) → ContDiffOn ℝ smoothOrder G (cylH4 0 2) →
        XYJetZeroAt m p₀ F → XYJetZeroAt m p₀ (fun z => F z * G z) := by
      intro F G hF hG hFz
      have hc : (fun z => F z * G z) = fun z => G z * F z := by ext z; ring
      rw [hc]; exact hFz.mul hp₀ hG hF
    have hquad := hxy_sum4 _ (fun lam =>
        ((((hlinGam_cd σ σ lam).mul (hGam₀_cd lam A 1)).add
          ((hGam₀_cd σ σ lam).mul (hlinGam_cd lam A 1))).sub
          ((hlinGam_cd σ A lam).mul (hGam₀_cd lam σ 1))).sub
          ((hGam₀_cd σ A lam).mul (hlinGam_cd lam σ 1))) fun lam =>
      (((mul_r (hlinGam_cd σ σ lam) (hGam₀_cd lam A 1) (hlinGam_xy σ σ lam)).add hp₀
        ((hlinGam_cd σ σ lam).mul (hGam₀_cd lam A 1))
        ((hGam₀_cd σ σ lam).mul (hlinGam_cd lam A 1))
        ((hlinGam_xy lam A 1).mul hp₀ (hGam₀_cd σ σ lam) (hlinGam_cd lam A 1))).sub hp₀
        (((hlinGam_cd σ σ lam).mul (hGam₀_cd lam A 1)).add
          ((hGam₀_cd σ σ lam).mul (hlinGam_cd lam A 1)))
        ((hlinGam_cd σ A lam).mul (hGam₀_cd lam σ 1))
        (mul_r (hlinGam_cd σ A lam) (hGam₀_cd lam σ 1) (hlinGam_xy σ A lam))).sub hp₀
        ((((hlinGam_cd σ σ lam).mul (hGam₀_cd lam A 1)).add
          ((hGam₀_cd σ σ lam).mul (hlinGam_cd lam A 1))).sub
          ((hlinGam_cd σ A lam).mul (hGam₀_cd lam σ 1)))
        ((hGam₀_cd σ A lam).mul (hlinGam_cd lam σ 1))
        ((hlinGam_xy lam σ 1).mul hp₀ (hGam₀_cd σ A lam) (hlinGam_cd lam σ 1))
    exact hd_sub.add hp₀
      ((contDiffOn_smooth_pderiv4 hopen σ (hlinGam_cd σ A 1)).sub
        (contDiffOn_smooth_pderiv4 hopen A (hlinGam_cd σ σ 1)))
      (ContDiffOn.sum fun lam _ =>
        ((((hlinGam_cd σ σ lam).mul (hGam₀_cd lam A 1)).add
          ((hGam₀_cd σ σ lam).mul (hlinGam_cd lam A 1))).sub
          ((hlinGam_cd σ A lam).mul (hGam₀_cd lam σ 1))).sub
          ((hGam₀_cd σ A lam).mul (hlinGam_cd lam σ 1))) hquad
  -- Assemble `(linStage1Step μ_div b hb c δJ₀).b12` and `.b13`:
  have hΩ_ne : ∀ z ∈ cylH4 0 2, J_bg.Ω₀ z ≠ 0 := fun _ _ => ne_of_gt (collarOmega0_pos _ _ _)
  have hΔ_cd : ContDiffOn ℝ smoothOrder
      (fun z => J_bg.g22 z * J_bg.g33 z - (J_bg.g23 z) ^ 2) (cylH4 0 2) :=
    (hbg_22.mul hbg_33).sub (hbg_23.pow 2)
  have hΔp_ne : ∀ z ∈ cylH4 0 2,
      J_bg.g22 (projH4 z) * J_bg.g33 (projH4 z) - (J_bg.g23 (projH4 z)) ^ 2 ≠ 0 :=
    fun z _ => hJ₀_Δ_ne z
  have hquot_cd : ContDiffOn ℝ smoothOrder (fun w => 2 * δJ₀.Ω₀ w / J_bg.Ω₀ w) (cylH4 0 2) :=
    (contDiffOn_const.mul hδ_Ω).div hbg_Ω hΩ_ne
  have hquot_xy : XYJetZeroAt m p₀
      (fun z => pderiv4 1 (fun w => 2 * δJ₀.Ω₀ w / J_bg.Ω₀ w) (projH4 z)) := by
    have hrew : (fun w => 2 * δJ₀.Ω₀ w / J_bg.Ω₀ w) =
        fun w => (2 / J_bg.Ω₀ w) * δJ₀.Ω₀ w := by ext w; ring
    have hq_xy : XYJetZeroAt m p₀ (fun w => 2 * δJ₀.Ω₀ w / J_bg.Ω₀ w) := by
      rw [hrew]
      exact (hΩ.of_le (Nat.le_succ m)).mul hp₀ (contDiffOn_const.div hbg_Ω hΩ_ne) hδ_Ω
    exact (hq_xy.pderiv4_one hp₀ hquot_cd).comp_projH4 hp₀
      (contDiffOn_smooth_pderiv4 hopen 1 hquot_cd)
  have hdg22_xy := ((hg22.of_le (Nat.le_succ m)).pderiv4_one hp₀ hδ_22).comp_projH4 hp₀
    (contDiffOn_smooth_pderiv4 hopen 1 hδ_22)
  have hdg23_xy := ((hg23.of_le (Nat.le_succ m)).pderiv4_one hp₀ hδ_23).comp_projH4 hp₀
    (contDiffOn_smooth_pderiv4 hopen 1 hδ_23)
  have hdg33_xy := ((hg33.of_le (Nat.le_succ m)).pderiv4_one hp₀ hδ_33).comp_projH4 hp₀
    (contDiffOn_smooth_pderiv4 hopen 1 hδ_33)
  have hdg22_cd := hp (contDiffOn_smooth_pderiv4 hopen 1 hδ_22)
  have hdg23_cd := hp (contDiffOn_smooth_pderiv4 hopen 1 hδ_23)
  have hdg33_cd := hp (contDiffOn_smooth_pderiv4 hopen 1 hδ_33)
  have hc2 : ContDiffOn ℝ smoothOrder (fun _ : Vec4 => (2 : ℝ)) (cylH4 0 2) := contDiffOn_const
  have hc4 : ContDiffOn ℝ smoothOrder (fun _ : Vec4 => (4 : ℝ)) (cylH4 0 2) := contDiffOn_const
  have hc8 : ContDiffOn ℝ smoothOrder (fun _ : Vec4 => (8 : ℝ)) (cylH4 0 2) := contDiffOn_const
  have htr_num_cd := (((hp hbg_33).mul hdg22_cd).add ((hp hbg_22).mul hdg33_cd)).sub
    ((hc2.mul (hp hbg_23)).mul hdg23_cd)
  have htr_num_xy :=
    (((hdg22_xy.mul hp₀ (hp hbg_33) hdg22_cd).add hp₀
      ((hp hbg_33).mul hdg22_cd) ((hp hbg_22).mul hdg33_cd)
      (hdg33_xy.mul hp₀ (hp hbg_22) hdg33_cd)).sub hp₀
      (((hp hbg_33).mul hdg22_cd).add ((hp hbg_22).mul hdg33_cd))
      ((hc2.mul (hp hbg_23)).mul hdg23_cd)
      (hdg23_xy.mul hp₀ (hc2.mul (hp hbg_23)) hdg23_cd))
  have hinv2Δ_cd : ContDiffOn ℝ smoothOrder
      (fun z => (2 * (J_bg.g22 (projH4 z) * J_bg.g33 (projH4 z) - (J_bg.g23 (projH4 z)) ^ 2))⁻¹)
      (cylH4 0 2) :=
    (hc2.mul (hp hΔ_cd)).inv fun z hz => mul_ne_zero two_ne_zero (hΔp_ne z hz)
  have hdrift_cd := (hp (contDiffOn_smooth_pderiv4 hopen 1 hquot_cd)).sub
    (hinv2Δ_cd.mul htr_num_cd)
  have hdrift_xy := hquot_xy.sub hp₀ (hp (contDiffOn_smooth_pderiv4 hopen 1 hquot_cd))
    (hinv2Δ_cd.mul htr_num_cd) (htr_num_xy.mul hp₀ hinv2Δ_cd htr_num_cd)
  have hric0_cd : ∀ A : Fin 4,
      ContDiffOn ℝ smoothOrder (fun z => ricci4 g₀ (projH4 z) 1 A) (cylH4 0 2) := fun A =>
    contDiffOn_smooth_of_forall_nat fun k =>
      contDiffOn_ricci4_jet_projH4 k
        (((unitKerrVacJet_forall_nat_cd b hb c k).toStage0).of_le (by omega))
        (fun _ _ => collarOmega0_pos _ _ _)
        (fun w _ => by
          dsimp [J₀, J_bg, DoubleNullJetData4.toStage0, unitKerrVacJet, doubleNullCubicCollarJet4]
          rw [(unitKerrSlice_collarG_eq b (le_of_lt hb) c w).1]
          exact unitKerrHorG22_pos b _)
        (fun w _ => by
          obtain ⟨e1, e2, e3⟩ := unitKerrSlice_collarG_eq b (le_of_lt hb) c w
          dsimp [J₀, J_bg, DoubleNullJetData4.toStage0, unitKerrVacJet, doubleNullCubicCollarJet4]
          rw [e1, e2, e3, unitKerrHor_det_eq]; exact unitKerrHorDet_pos b _) 1 A
  have hq_mk : ∀ (A : Fin 4), (A = 2 ∨ A = 3) →
      ∀ {P_bg b1a b1b : Vec4 → ℝ} {δga δgb : Vec4 → ℝ},
        ContDiffOn ℝ smoothOrder P_bg (cylH4 0 2) →
        ContDiffOn ℝ smoothOrder b1a (cylH4 0 2) →
        ContDiffOn ℝ smoothOrder b1b (cylH4 0 2) →
        ContDiffOn ℝ smoothOrder δga (cylH4 0 2) →
        ContDiffOn ℝ smoothOrder δgb (cylH4 0 2) →
        XYJetZeroAt m p₀ δga → XYJetZeroAt m p₀ δgb →
        ContDiffOn ℝ smoothOrder
          (fun z =>
            let p := projH4 z
            ((pderiv4 1 (fun w => 2 * δJ₀.Ω₀ w / J_bg.Ω₀ w) p -
                (J_bg.g33 p * pderiv4 1 δJ₀.g22 p + J_bg.g22 p * pderiv4 1 δJ₀.g33 p -
                  2 * J_bg.g23 p * pderiv4 1 δJ₀.g23 p) /
                (2 * (J_bg.g22 p * J_bg.g33 p - (J_bg.g23 p) ^ 2))) * P_bg p -
              4 * (J_bg.Ω₀ p) ^ 2 * linRicci4 g₀ g₁ p 1 A -
              8 * J_bg.Ω₀ p * δJ₀.Ω₀ p * ricci4 g₀ p 1 A) / μ_div +
            δga p * b1a p + δgb p * b1b p) (cylH4 0 2) ∧
        XYJetZeroAt m p₀
          (fun z =>
            let p := projH4 z
            ((pderiv4 1 (fun w => 2 * δJ₀.Ω₀ w / J_bg.Ω₀ w) p -
                (J_bg.g33 p * pderiv4 1 δJ₀.g22 p + J_bg.g22 p * pderiv4 1 δJ₀.g33 p -
                  2 * J_bg.g23 p * pderiv4 1 δJ₀.g23 p) /
                (2 * (J_bg.g22 p * J_bg.g33 p - (J_bg.g23 p) ^ 2))) * P_bg p -
              4 * (J_bg.Ω₀ p) ^ 2 * linRicci4 g₀ g₁ p 1 A -
              8 * J_bg.Ω₀ p * δJ₀.Ω₀ p * ricci4 g₀ p 1 A) / μ_div +
            δga p * b1a p + δgb p * b1b p) := by
    intro A hA P_bg b1a b1b δga δgb hP hb1a hb1b hδga hδgb hxy_a hxy_b
    obtain ⟨hR_cd, hR_xy⟩ := hRic_1A A hA
    have hRp_cd := hp hR_cd
    have hRp_xy := hR_xy.comp_projH4 hp₀ hR_cd
    have h1_cd := (hp hP).mul hdrift_cd
    have h1_xy := hdrift_xy.mul hp₀ (hp hP) hdrift_cd
    have h2_cd := (hc4.mul ((hp hbg_Ω).pow 2)).mul hRp_cd
    have h2_xy := hRp_xy.mul hp₀ (hc4.mul ((hp hbg_Ω).pow 2)) hRp_cd
    have h3_cd := ((hc8.mul (hp hbg_Ω)).mul (hric0_cd A)).mul (hp hδ_Ω)
    have h3_xy := ((hΩ.of_le (Nat.le_succ m)).comp_projH4 hp₀ hδ_Ω).mul hp₀
      ((hc8.mul (hp hbg_Ω)).mul (hric0_cd A)) (hp hδ_Ω)
    have hnum_cd := (h1_cd.sub h2_cd).sub h3_cd
    have hnum_xy := (h1_xy.sub hp₀ h1_cd h2_cd h2_xy).sub hp₀ (h1_cd.sub h2_cd) h3_cd h3_xy
    have hP_part_cd := contDiffOn_const (c := μ_div⁻¹).mul hnum_cd
    have hP_part_xy := hnum_xy.const_mul hp₀ μ_div⁻¹ hnum_cd
    have ha_cd := (hp hb1a).mul (hp hδga)
    have ha_xy := (hxy_a.comp_projH4 hp₀ hδga).mul hp₀ (hp hb1a) (hp hδga)
    have hb_cd := (hp hb1b).mul (hp hδgb)
    have hb_xy := (hxy_b.comp_projH4 hp₀ hδgb).mul hp₀ (hp hb1b) (hp hδgb)
    have htot_cd := (hP_part_cd.add ha_cd).add hb_cd
    have htot_xy := (hP_part_xy.add hp₀ hP_part_cd ha_cd ha_xy).add hp₀
      (hP_part_cd.add ha_cd) hb_cd hb_xy
    have hrew : (fun z =>
          let p := projH4 z
          ((pderiv4 1 (fun w => 2 * δJ₀.Ω₀ w / J_bg.Ω₀ w) p -
              (J_bg.g33 p * pderiv4 1 δJ₀.g22 p + J_bg.g22 p * pderiv4 1 δJ₀.g33 p -
                2 * J_bg.g23 p * pderiv4 1 δJ₀.g23 p) /
              (2 * (J_bg.g22 p * J_bg.g33 p - (J_bg.g23 p) ^ 2))) * P_bg p -
            4 * (J_bg.Ω₀ p) ^ 2 * linRicci4 g₀ g₁ p 1 A -
            8 * J_bg.Ω₀ p * δJ₀.Ω₀ p * ricci4 g₀ p 1 A) / μ_div +
          δga p * b1a p + δgb p * b1b p) =
        fun z =>
          let p := projH4 z
          μ_div⁻¹ * ((P_bg p *
            (pderiv4 1 (fun w => 2 * δJ₀.Ω₀ w / J_bg.Ω₀ w) p -
              (2 * (J_bg.g22 p * J_bg.g33 p - (J_bg.g23 p) ^ 2))⁻¹ *
                (J_bg.g33 p * pderiv4 1 δJ₀.g22 p + J_bg.g22 p * pderiv4 1 δJ₀.g33 p -
                  2 * J_bg.g23 p * pderiv4 1 δJ₀.g23 p)) -
            (4 * (J_bg.Ω₀ p) ^ 2) * linRicci4 g₀ g₁ p 1 A) -
            (8 * J_bg.Ω₀ p * ricci4 g₀ p 1 A) * δJ₀.Ω₀ p) +
          b1a p * δga p + b1b p * δgb p := by
      ext z; dsimp only; ring
    rw [hrew]; exact ⟨htot_cd, htot_xy⟩
  have hP2_bg_cd := ((hbg_22.mul hbg_b12).add (hbg_23.mul hbg_b13)).neg
  have hP3_bg_cd := ((hbg_23.mul hbg_b12).add (hbg_33.mul hbg_b13)).neg
  obtain ⟨hq2_cd, hq2_xy⟩ := hq_mk 2 (Or.inl rfl) hP2_bg_cd hbg_b12 hbg_b13 hδ_22 hδ_23
    (hg22.of_le (Nat.le_succ m)) (hg23.of_le (Nat.le_succ m))
  obtain ⟨hq3_cd, hq3_xy⟩ := hq_mk 3 (Or.inr rfl) hP3_bg_cd hbg_b12 hbg_b13 hδ_23 hδ_33
    (hg23.of_le (Nat.le_succ m)) (hg33.of_le (Nat.le_succ m))
  have hinvΔ_cd : ContDiffOn ℝ smoothOrder
      (fun z => -(J_bg.g22 (projH4 z) * J_bg.g33 (projH4 z) - (J_bg.g23 (projH4 z)) ^ 2)⁻¹)
      (cylH4 0 2) :=
    ((hp hΔ_cd).inv hΔp_ne).neg
  constructor
  · refine (((hq2_xy.mul hp₀ (hp hbg_33) hq2_cd).sub hp₀
      ((hp hbg_33).mul hq2_cd) ((hp hbg_23).mul hq3_cd)
      (hq3_xy.mul hp₀ (hp hbg_23) hq3_cd)).mul hp₀ hinvΔ_cd
      (((hp hbg_33).mul hq2_cd).sub ((hp hbg_23).mul hq3_cd))).congr_on hp₀ fun z _ => ?_
    unfold linStage1Step; dsimp only; ring
  · refine (((hq2_xy.mul hp₀ (hp hbg_23).neg hq2_cd).add hp₀
      ((hp hbg_23).neg.mul hq2_cd) ((hp hbg_22).mul hq3_cd)
      (hq3_xy.mul hp₀ (hp hbg_22) hq3_cd)).mul hp₀ hinvΔ_cd
      (((hp hbg_23).neg.mul hq2_cd).add ((hp hbg_22).mul hq3_cd))).congr_on hp₀ fun z _ => ?_
    unfold linStage1Step; dsimp only; ring

/-- **Fact B (Stage-3 Pure-`K` Jet Locality)**: On a pure-`k` perturbation `δJ_k`
(all fields except `k22, k23, k33` vanish), `linRicci4 J₂ δJ_k · 0 1` differentiates `δJ_k` zero
times in `(X, Y)` along `{u = 0}`, preserving `XYJetZeroAt 0 p₀` and `XYJetZeroAt 1 p₀`. -/
lemma xyJetZeroAt_linStage3Step_kOnly (b : ℝ) (hb : |b| < 1) (c : Bool)
    {p₀ : Pt2} (hp₀ : p₀ ∈ stereoDisk2 4)
    {δJ_k : DoubleNullJetData4} (hδJ_k : JetSmoothOn4 δJ_k)
    (hk_only : δJ_k.Ω₀ = (fun _ => 0) ∧ δJ_k.g22 = (fun _ => 0) ∧ δJ_k.g23 = (fun _ => 0) ∧
      δJ_k.g33 = (fun _ => 0) ∧ δJ_k.b12 = (fun _ => 0) ∧ δJ_k.b13 = (fun _ => 0) ∧
      δJ_k.w1 = (fun _ => 0) ∧ δJ_k.b22 = (fun _ => 0) ∧ δJ_k.b23 = (fun _ => 0) ∧
      δJ_k.h22 = (fun _ => 0) ∧ δJ_k.h23 = (fun _ => 0) ∧ δJ_k.h33 = (fun _ => 0) ∧
      δJ_k.w2 = (fun _ => 0) ∧ δJ_k.b32 = (fun _ => 0) ∧ δJ_k.b33 = (fun _ => 0) ∧
      δJ_k.tau3 = (fun _ => 0)) :
    (XYJetZeroAt 0 p₀ δJ_k.k22 → XYJetZeroAt 0 p₀ δJ_k.k23 → XYJetZeroAt 0 p₀ δJ_k.k33 →
      XYJetZeroAt 0 p₀ (linStage3Step b hb c δJ_k).w1) ∧
    (XYJetZeroAt 1 p₀ δJ_k.k22 → XYJetZeroAt 1 p₀ δJ_k.k23 → XYJetZeroAt 1 p₀ δJ_k.k33 →
      XYJetZeroAt 1 p₀ (linStage3Step b hb c δJ_k).w1) := by
  have hopen := isOpen_cylH4 0 2
  let J₂ := (unitKerrVacJet b hb c).toStage2
  let g₀ := jetDoubleNullMetric4 J₂
  obtain ⟨_, _, _, hst2_f, _⟩ := jetFamilySmoothOn4_unitKerrVacJet b hb c
  obtain ⟨_, _, _, _, hbg_b12, hbg_b13, _⟩ := contDiffOn_unitKerrVacJet_fields b hb c
  obtain ⟨_, _, _, _, _, _, hk22_cd, hk23_cd, hk33_cd, _⟩ := contDiffOn_cylH4_of_jetSmoothOn4 hδJ_k
  obtain ⟨hU_open, hH_mem, hg₀_cd_cyl, hg₀_det, _⟩ := unitKerrStage_domain_and_smooth b hb c J₂
    (fun k => (unitKerrVacJet_forall_nat_cd b hb c k).toStage2) rfl
  have hsub : jetDoubleNullDomain4 0 2 J₂ ⊆ cylH4 0 2 := fun _ hw => hw.1
  have hp : ∀ {f : Vec4 → ℝ}, ContDiffOn ℝ smoothOrder f (cylH4 0 2) →
      ContDiffOn ℝ smoothOrder (fun z => f (projH4 z)) (cylH4 0 2) :=
    fun hf => hf.comp contDiff_projH4.contDiffOn fun _ hw => projH4_mem_cylH4.mpr hw
  have hu : ContDiffOn ℝ smoothOrder (fun z : Vec4 => z 0) (cylH4 0 2) :=
    (coordCLM4 0).contDiff.contDiffOn
  let K_mat : Vec4 → Matrix (Fin 4) (Fin 4) ℝ := fun z =>
    !![0, 0, 0, 0;
       0, 0, 0, 0;
       0, 0, δJ_k.k22 (projH4 z), δJ_k.k23 (projH4 z);
       0, 0, δJ_k.k23 (projH4 z), δJ_k.k33 (projH4 z)]
  let h_k : Sym2Field4 := fun z => (z 0) • K_mat z
  let h_rem : Sym2Field4 := fun z => linJetMetric4 J₂ δJ_k z - h_k z
  have hh_k_cd : ∀ r s : Fin 4, ContDiffOn ℝ smoothOrder (fun z => h_k z r s) (cylH4 0 2) := by
    intro r s
    fin_cases r <;> fin_cases s <;>
      simp only [h_k, K_mat, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, mul_zero]
    all_goals
      first
      | exact contDiffOn_const
      | exact hu.mul (hp hk22_cd)
      | exact hu.mul (hp hk23_cd)
      | exact hu.mul (hp hk33_cd)
  have hh_rem_cd : ∀ r s : Fin 4, ContDiffOn ℝ smoothOrder (fun z => h_rem z r s) (cylH4 0 2) :=
    fun r s => (contDiffOn_linJetMetric4_of_jetSmoothOn4 hst2_f hδJ_k r s).sub (hh_k_cd r s)
  obtain ⟨eΩ, eg22, eg23, eg33, eb12, eb13, ew1, eb22, eb23, eh22, eh23, eh33, ew2, eb32, eb33, etau3⟩ :=
    hk_only
  have hh_rem_jet : ∀ (m : ℕ),
      XYJetZeroAt m p₀ δJ_k.k22 → XYJetZeroAt m p₀ δJ_k.k23 → XYJetZeroAt m p₀ δJ_k.k33 →
      ∀ {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 2) (r s : Fin 4),
        Jet4ZeroAt (m + 2) (mkVec4 0 v p₀.1 p₀.2) (fun z => h_rem z r s) := by
    intro m hk22 hk23 hk33 v hv r s
    let z₀ := mkVec4 0 v p₀.1 p₀.2
    have hz₀ : z₀ ∈ cylH4 0 2 := mkVec4_zero_mem_cylH4 hp₀ hv
    have hz0_u : z₀ 0 = 0 := by simp [z₀]
    have j22 := Jet4ZeroAt.of_xyJetZeroAt_projH4 hp₀ hv hk22_cd hk22
    have j23 := Jet4ZeroAt.of_xyJetZeroAt_projH4 hp₀ hv hk23_cd hk23
    have j33 := Jet4ZeroAt.of_xyJetZeroAt_projH4 hp₀ hv hk33_cd hk33
    have u2_mul : ∀ {A : Vec4 → ℝ}, ContDiffOn ℝ smoothOrder A (cylH4 0 2) →
        Jet4ZeroAt m z₀ A → Jet4ZeroAt (m + 2) z₀ (fun z => z 0 * (z 0 * A z)) :=
      fun hA hjA => (hjA.coord0_mul hopen hz₀ hz0_u hA).coord0_mul hopen hz₀ hz0_u (hu.mul hA)
    have hds2 : (fun z => h_rem z 1 2) =
        fun z => z 0 * (z 0 * (-J₂.b12 (projH4 z) * δJ_k.k22 (projH4 z) +
          (-J₂.b13 (projH4 z)) * δJ_k.k23 (projH4 z))) := by
      ext z; dsimp [h_rem, h_k, K_mat, J₂, DoubleNullJetData4.toStage2, linJetMetric4, jetBeta2, jetBeta3]
      simp [eΩ, eg22, eg23, eg33, eb12, eb13, ew1, eb22, eb23, eh22, eh23, eh33, ew2, eb32, eb33, etau3]
      ring
    have hds3 : (fun z => h_rem z 1 3) =
        fun z => z 0 * (z 0 * (-J₂.b12 (projH4 z) * δJ_k.k23 (projH4 z) +
          (-J₂.b13 (projH4 z)) * δJ_k.k33 (projH4 z))) := by
      ext z; dsimp [h_rem, h_k, K_mat, J₂, DoubleNullJetData4.toStage2, linJetMetric4, jetBeta2, jetBeta3]
      simp [eΩ, eg22, eg23, eg33, eb12, eb13, ew1, eb22, eb23, eh22, eh23, eh33, ew2, eb32, eb33, etau3]
      ring
    have hdg11 : (fun z => h_rem z 1 1) =
        fun z => z 0 * (z 0 * ((z 0 * (J₂.b12 (projH4 z)) ^ 2) * δJ_k.k22 (projH4 z) +
          ((2 * z 0 * J₂.b12 (projH4 z) * J₂.b13 (projH4 z)) * δJ_k.k23 (projH4 z) +
           (z 0 * (J₂.b13 (projH4 z)) ^ 2) * δJ_k.k33 (projH4 z)))) := by
      ext z; dsimp [h_rem, h_k, K_mat, J₂, DoubleNullJetData4.toStage2, linJetMetric4, jetBeta2, jetBeta3]
      simp [eΩ, eg22, eg23, eg33, eb12, eb13, ew1, eb22, eb23, eh22, eh23, eh33, ew2, eb32, eb33, etau3]
      ring
    have hsym_rem : ∀ a d : Fin 4, (fun z => h_rem z a d) = (fun z => h_rem z d a) := by
      intro a d; ext z
      have hs1 := (isSymm_linJetMetric4 J₂ δJ_k z).apply d a
      have hs2 : h_k z a d = h_k z d a := by fin_cases a <;> fin_cases d <;> rfl
      dsimp [h_rem]; rw [hs1, hs2]
    have hzero_other : ∀ a d : Fin 4,
        (a ≠ 1 ∧ d ≠ 1) → (fun z => h_rem z a d) = fun _ => 0 := by
      intro a d ⟨ha, hd⟩; ext z
      fin_cases a <;> fin_cases d <;> try contradiction
      all_goals
        dsimp [h_rem, h_k, K_mat, linJetMetric4, jetBeta2, jetBeta3]
        simp [eΩ, eg22, eg23, eg33, eb12, eb13, ew1, eb22, eb23, eh22, eh23, eh33, ew2, eb32, eb33, etau3]
    have hds2_j : Jet4ZeroAt (m + 2) z₀ (fun z => h_rem z 1 2) := by
      rw [hds2]
      exact u2_mul (((hp hbg_b12).neg.mul (hp hk22_cd)).add ((hp hbg_b13).neg.mul (hp hk23_cd)))
        ((Jet4ZeroAt.mul hopen hz₀ (hp hbg_b12).neg (hp hk22_cd) j22).add hopen hz₀
          ((hp hbg_b12).neg.mul (hp hk22_cd)) ((hp hbg_b13).neg.mul (hp hk23_cd))
          (Jet4ZeroAt.mul hopen hz₀ (hp hbg_b13).neg (hp hk23_cd) j23))
    have hds3_j : Jet4ZeroAt (m + 2) z₀ (fun z => h_rem z 1 3) := by
      rw [hds3]
      exact u2_mul (((hp hbg_b12).neg.mul (hp hk23_cd)).add ((hp hbg_b13).neg.mul (hp hk33_cd)))
        ((Jet4ZeroAt.mul hopen hz₀ (hp hbg_b12).neg (hp hk23_cd) j23).add hopen hz₀
          ((hp hbg_b12).neg.mul (hp hk23_cd)) ((hp hbg_b13).neg.mul (hp hk33_cd))
          (Jet4ZeroAt.mul hopen hz₀ (hp hbg_b13).neg (hp hk33_cd) j33))
    have hdg11_j : Jet4ZeroAt (m + 2) z₀ (fun z => h_rem z 1 1) := by
      rw [hdg11]
      have hc2 : ContDiffOn ℝ smoothOrder (fun _ : Vec4 => (2 : ℝ)) (cylH4 0 2) := contDiffOn_const
      have c1 := hu.mul ((hp hbg_b12).pow 2)
      have c2 := ((hc2.mul hu).mul (hp hbg_b12)).mul (hp hbg_b13)
      have c3 := hu.mul ((hp hbg_b13).pow 2)
      exact u2_mul ((c1.mul (hp hk22_cd)).add ((c2.mul (hp hk23_cd)).add (c3.mul (hp hk33_cd))))
        ((Jet4ZeroAt.mul hopen hz₀ c1 (hp hk22_cd) j22).add hopen hz₀ (c1.mul (hp hk22_cd))
          ((c2.mul (hp hk23_cd)).add (c3.mul (hp hk33_cd)))
          ((Jet4ZeroAt.mul hopen hz₀ c2 (hp hk23_cd) j23).add hopen hz₀
            (c2.mul (hp hk23_cd)) (c3.mul (hp hk33_cd))
            (Jet4ZeroAt.mul hopen hz₀ c3 (hp hk33_cd) j33)))
    fin_cases r <;> fin_cases s <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
    · rw [hzero_other 0 0 ⟨by decide, by decide⟩]; exact Jet4ZeroAt.zero _ _
    · rw [hsym_rem 0 1, show (fun z => h_rem z 1 0) = fun _ => 0 by
        ext z; dsimp [h_rem, h_k, K_mat, linJetMetric4]; simp [eΩ, ew1, ew2]]
      exact Jet4ZeroAt.zero _ _
    · rw [hzero_other 0 2 ⟨by decide, by decide⟩]; exact Jet4ZeroAt.zero _ _
    · rw [hzero_other 0 3 ⟨by decide, by decide⟩]; exact Jet4ZeroAt.zero _ _
    · rw [show (fun z => h_rem z 1 0) = fun _ => 0 by
        ext z; dsimp [h_rem, h_k, K_mat, linJetMetric4]; simp [eΩ, ew1, ew2]]
      exact Jet4ZeroAt.zero _ _
    · exact hdg11_j
    · exact hds2_j
    · exact hds3_j
    · rw [hzero_other 2 0 ⟨by decide, by decide⟩]; exact Jet4ZeroAt.zero _ _
    · rw [hsym_rem 2 1]; exact hds2_j
    · rw [hzero_other 2 2 ⟨by decide, by decide⟩]; exact Jet4ZeroAt.zero _ _
    · rw [hzero_other 2 3 ⟨by decide, by decide⟩]; exact Jet4ZeroAt.zero _ _
    · rw [hzero_other 3 0 ⟨by decide, by decide⟩]; exact Jet4ZeroAt.zero _ _
    · rw [hsym_rem 3 1]; exact hds3_j
    · rw [hzero_other 3 2 ⟨by decide, by decide⟩]; exact Jet4ZeroAt.zero _ _
    · rw [hzero_other 3 3 ⟨by decide, by decide⟩]; exact Jet4ZeroAt.zero _ _
  -- Exact `christoffelB4 h_k` formulas along `0`:
  have hB_hk_10 : ∀ ρ : Fin 4, (fun z => christoffelB4 h_k z ρ 1 0) = fun _ => 0 := by
    intro ρ; ext z; unfold christoffelB4
    have h0ρ : (fun y => h_k y 0 ρ) = fun _ => 0 := by fin_cases ρ <;> (ext y; simp [h_k, K_mat])
    have h1ρ : (fun y => h_k y 1 ρ) = fun _ => 0 := by fin_cases ρ <;> (ext y; simp [h_k, K_mat])
    have h10 : (fun y => h_k y 1 0) = fun _ => 0 := by ext y; simp [h_k, K_mat]
    rw [h0ρ, h1ρ, h10, pderiv4_const, pderiv4_const, pderiv4_const]; ring
  have hB_hk_σ0 : ∀ σ ρ : Fin 4,
      EqOn (fun z => christoffelB4 h_k z ρ σ 0) (fun z => K_mat z σ ρ) (cylH4 0 2) := by
    intro σ ρ z hz; dsimp only; unfold christoffelB4
    have h0ρ : (fun y => h_k y 0 ρ) = fun _ => 0 := by fin_cases ρ <;> (ext y; simp [h_k, K_mat])
    have hσ0 : (fun y => h_k y σ 0) = fun _ => 0 := by fin_cases σ <;> (ext y; simp [h_k, K_mat])
    rw [h0ρ, hσ0, pderiv4_const, pderiv4_const, zero_add, sub_zero]
    have hline : HasDerivAt (fun s : ℝ => h_k (z + s • basisVec4 0) σ ρ) (K_mat z σ ρ) 0 := by
      have hfn_s : (fun s : ℝ => h_k (z + s • basisVec4 0) σ ρ) =
          fun s : ℝ => (z 0 + id s) * K_mat z σ ρ := by
        ext s
        have hp_s : projH4 (z + s • basisVec4 0) = projH4 z := by
          ext i; fin_cases i <;> simp [projH4_eq_mkVec4, basisVec4_apply]
        dsimp [h_k, K_mat, id]; rw [hp_s]; simp [basisVec4_apply]
      rw [hfn_s]
      exact ((((hasDerivAt_id (0 : ℝ)).const_add (z 0)).mul_const (K_mat z σ ρ))).congr_deriv
        (by ring)
    exact pderiv4_eq_of_hasDerivAt
      (((hh_k_cd σ ρ).contDiffAt (hopen.mem_nhds hz)).differentiableAt (by simp [smoothOrder])) hline
  have hK_cd : ∀ σ ρ : Fin 4, ContDiffOn ℝ smoothOrder (fun z => K_mat z σ ρ) (cylH4 0 2) := by
    intro σ ρ
    fin_cases σ <;> fin_cases ρ <;>
      simp only [K_mat, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    all_goals
      first | exact contDiffOn_const | exact hp hk22_cd | exact hp hk23_cd | exact hp hk33_cd
  have hK_xy : ∀ (m : ℕ),
      XYJetZeroAt m p₀ δJ_k.k22 → XYJetZeroAt m p₀ δJ_k.k23 → XYJetZeroAt m p₀ δJ_k.k33 →
      ∀ σ ρ : Fin 4, XYJetZeroAt m p₀ (fun z => K_mat z σ ρ) := by
    intro m hk22 hk23 hk33 σ ρ
    fin_cases σ <;> fin_cases ρ <;>
      simp only [K_mat, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    all_goals
      first
      | exact XYJetZeroAt.zero _ _
      | exact hk22.comp_projH4 hp₀ hk22_cd
      | exact hk23.comp_projH4 hp₀ hk23_cd
      | exact hk33.comp_projH4 hp₀ hk33_cd
  have hsplit_fn : linJetMetric4 J₂ δJ_k = fun w => h_k w + h_rem w := by
    ext w r s; dsimp [h_rem]; ring
  have h4le : (4 : WithTop ℕ∞) ≤ smoothOrder := WithTop.coe_le_coe.mpr le_top
  have h3le : (3 : WithTop ℕ∞) ≤ smoothOrder := WithTop.coe_le_coe.mpr le_top
  have h2le : (2 : WithTop ℕ∞) ≤ smoothOrder := WithTop.coe_le_coe.mpr le_top
  have hric_split := (linRicci4_and_pderiv4_linear_on hU_open
    (fun r s => ((hg₀_cd_cyl r s).of_le h4le).mono hsub) hg₀_det
    (fun r s => ((hh_k_cd r s).of_le h4le).mono hsub)
    (fun r s => ((hh_rem_cd r s).of_le h4le).mono hsub))
  have hhk_zero_v : ∀ {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 2),
      XYJetZeroAt 0 p₀ δJ_k.k22 → XYJetZeroAt 0 p₀ δJ_k.k23 → XYJetZeroAt 0 p₀ δJ_k.k33 →
      linRicci4 g₀ h_k (mkVec4 0 v p₀.1 p₀.2) 0 1 = 0 := by
    intro v hv hk22 hk23 hk33
    let z₀ := mkVec4 0 v p₀.1 p₀.2
    have hz₀_cyl : z₀ ∈ cylH4 0 2 := mkVec4_zero_mem_cylH4 hp₀ hv
    have hz₀_dom : z₀ ∈ jetDoubleNullDomain4 0 2 J₂ := hH_mem z₀ hz₀_cyl (by simp [z₀])
    have hjet1 : ∀ r s : Fin 4, Jet4ZeroAt 1 z₀ (fun z => h_k z r s) := fun r s =>
      (Jet4ZeroAt.of_xyJetZeroAt_projH4 hp₀ hv (hK_cd r s)
        (hK_xy 0 hk22 hk23 hk33 r s)).congr_on hopen hz₀_cyl
        (fun w _ => by dsimp [K_mat]; rw [projH4_idem])
        |>.coord0_mul hopen hz₀_cyl (by simp [z₀]) (hK_cd r s)
    rw [linRicci4_of_jet1_zero
      (fun r s => ((hg₀_cd_cyl r s).of_le h2le).contDiffAt (hopen.mem_nhds hz₀_cyl))
      (isUnit_iff_ne_zero.mpr (hg₀_det z₀ hz₀_dom))
      (fun r s => ((hh_k_cd r s).of_le h2le).contDiffAt (hopen.mem_nhds hz₀_cyl))
      (fun r s => (hjet1 r s).1) (fun k r s => (hjet1 r s).2 k) 0 1]
    suffices hs0 : (∑ σ : Fin 4, ∑ ρ : Fin 4, (g₀ z₀)⁻¹ σ ρ *
        (pderiv4 σ (fun z => christoffelB4 h_k z ρ 1 0) z₀ -
         pderiv4 1 (fun z => christoffelB4 h_k z ρ σ 0) z₀)) = 0 by rw [hs0, mul_zero]
    refine Finset.sum_eq_zero fun σ _ => Finset.sum_eq_zero fun ρ _ => ?_
    rw [hB_hk_10 ρ, pderiv4_const,
        pderiv4_eq_of_eventuallyEq
          (Filter.eventually_of_mem (hopen.mem_nhds hz₀_cyl) fun w hw => hB_hk_σ0 σ ρ hw) 1,
        ((hK_xy 0 hk22 hk23 hk33 σ ρ).pderiv4_one hp₀ (hK_cd σ ρ)) v hv]
    ring
  refine ⟨fun hk22 hk23 hk33 v hv => ?_, fun hk22 hk23 hk33 => ?_⟩
  · let z₀ := mkVec4 0 v p₀.1 p₀.2
    have hz₀_cyl : z₀ ∈ cylH4 0 2 := mkVec4_zero_mem_cylH4 hp₀ hv
    have hz₀_dom : z₀ ∈ jetDoubleNullDomain4 0 2 J₂ := hH_mem z₀ hz₀_cyl (by simp [z₀])
    have hpz₀ : projH4 z₀ = z₀ := projH4_eq_self (by simp [z₀])
    have hrem0 : linRicci4 g₀ h_rem z₀ 0 1 = 0 :=
      Jet4ZeroAt.linRicci4 hU_open hz₀_dom
        (fun r s => (hg₀_cd_cyl r s).mono hsub) hg₀_det
        (fun r s => (hh_rem_cd r s).mono hsub)
        (hh_rem_jet 0 hk22 hk23 hk33 hv) 0 1
    change ((1 / 2 : ℝ) * linRicci4 g₀ (linJetMetric4 J₂ δJ_k) (projH4 z₀) 0 1 -
        0 * δJ_k.Ω₀ (projH4 z₀)) / (-unitKerrKappa b) = 0
    rw [hpz₀, eΩ, mul_zero, sub_zero, hsplit_fn, hric_split.1 z₀ hz₀_dom 0 1,
        hhk_zero_v hv hk22 hk23 hk33, hrem0]
    ring
  · have hw1_eq : EqOn (linStage3Step b hb c δJ_k).w1
        (fun z => ((1 / 2 : ℝ) / (-unitKerrKappa b)) * linRicci4 g₀ (linJetMetric4 J₂ δJ_k) (projH4 z) 0 1)
        (cylH4 0 2) := fun z _ => by
      unfold linStage3Step; dsimp only; rw [eΩ]; ring
    refine (xyJetZeroAt_one_of_forall_jet4ZeroAt_one fun v hv => ?_).congr_on hp₀ fun w hw =>
      (hw1_eq hw).symm
    let z₀ := mkVec4 0 v p₀.1 p₀.2
    have hz₀_cyl : z₀ ∈ cylH4 0 2 := mkVec4_zero_mem_cylH4 hp₀ hv
    have hz₀_dom : z₀ ∈ jetDoubleNullDomain4 0 2 J₂ := hH_mem z₀ hz₀_cyl (by simp [z₀])
    have hrem1 : Jet4ZeroAt 1 z₀ (fun z => linRicci4 g₀ h_rem z 0 1) :=
      Jet4ZeroAt.linRicci4 hU_open hz₀_dom
        (fun r s => (hg₀_cd_cyl r s).mono hsub) hg₀_det
        (fun r s => (hh_rem_cd r s).mono hsub)
        (hh_rem_jet 1 hk22 hk23 hk33 hv) 0 1
    have hjet2_hk : ∀ r s : Fin 4, Jet4ZeroAt 2 z₀ (fun z => h_k z r s) := fun r s =>
      (Jet4ZeroAt.of_xyJetZeroAt_projH4 hp₀ hv (hK_cd r s)
        (hK_xy 1 hk22 hk23 hk33 r s)).congr_on hopen hz₀_cyl
        (fun w _ => by dsimp [K_mat]; rw [projH4_idem])
        |>.coord0_mul hopen hz₀_cyl (by simp [z₀]) (hK_cd r s)
    have hhk_pderiv : ∀ k : Fin 4, k ≠ 0 →
        pderiv4 k (fun z => linRicci4 g₀ h_k z 0 1) z₀ = 0 := by
      intro k hk_ne
      rw [pderiv4_linRicci4_of_jet2_zero
        (fun r s => ((hg₀_cd_cyl r s).of_le h3le).contDiffAt (hopen.mem_nhds hz₀_cyl))
        (isUnit_iff_ne_zero.mpr (hg₀_det z₀ hz₀_dom))
        (fun r s => ((hh_k_cd r s).of_le h3le).contDiffAt (hopen.mem_nhds hz₀_cyl))
        (fun r s => (hjet2_hk r s).1.1)
        (fun m r s => (hjet2_hk r s).1.2 m)
        (fun l m r s => ((hjet2_hk r s).2 m).2 l) k 0 1]
      suffices hs0 : (∑ σ : Fin 4, ∑ ρ : Fin 4, (g₀ z₀)⁻¹ σ ρ *
          (pderiv4 k (pderiv4 σ (fun z => christoffelB4 h_k z ρ 1 0)) z₀ -
           pderiv4 k (pderiv4 1 (fun z => christoffelB4 h_k z ρ σ 0)) z₀)) = 0 by rw [hs0, mul_zero]
      refine Finset.sum_eq_zero fun σ _ => Finset.sum_eq_zero fun ρ _ => ?_
      have h0_10 : pderiv4 σ (fun z => christoffelB4 h_k z ρ 1 0) = fun _ => 0 := by
        rw [hB_hk_10 ρ]; ext w; exact pderiv4_const σ 0 w
      have hev_p1 : pderiv4 1 (fun z => christoffelB4 h_k z ρ σ 0) =ᶠ[𝓝 z₀]
          pderiv4 1 (fun z => K_mat z σ ρ) := by
        filter_upwards [hopen.mem_nhds hz₀_cyl] with w hw
        exact pderiv4_eq_of_eventuallyEq
          (Filter.eventually_of_mem (hopen.mem_nhds hw) fun y hy => hB_hk_σ0 σ ρ hy) 1
      have hK1_xy : XYJetZeroAt 1 p₀ (pderiv4 1 (fun z => K_mat z σ ρ)) :=
        (hK_xy 1 hk22 hk23 hk33 σ ρ).pderiv4_one hp₀ (hK_cd σ ρ)
      have hK1_k0 : pderiv4 k (pderiv4 1 (fun z => K_mat z σ ρ)) z₀ = 0 := by
        fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
        · exact absurd rfl hk_ne
        · exact (hK1_xy.pderiv4_one hp₀ (contDiffOn_smooth_pderiv4 hopen 1 (hK_cd σ ρ))).1 v hv
        · exact hK1_xy.2.1 v hv
        · exact hK1_xy.2.2 v hv
      rw [h0_10, pderiv4_const, pderiv4_eq_of_eventuallyEq hev_p1 k, hK1_k0]; ring
    have hsum_val : linRicci4 g₀ (linJetMetric4 J₂ δJ_k) z₀ 0 1 = 0 := by
      have hrem1_0 : linRicci4 (jetDoubleNullMetric4 J₂) h_rem z₀ 0 1 = 0 := hrem1.1
      rw [hsplit_fn, hric_split.1 z₀ hz₀_dom 0 1,
          hhk_zero_v hv (hk22.of_le (by omega)) (hk23.of_le (by omega)) (hk33.of_le (by omega)),
          hrem1_0, add_zero]
    have hsum_pk : ∀ k : Fin 4, k ≠ 0 →
        pderiv4 k (fun z => linRicci4 g₀ (linJetMetric4 J₂ δJ_k) z 0 1) z₀ = 0 := by
      intro k hk_ne
      rw [hsplit_fn, hric_split.2.2.1 z₀ hz₀_dom k 0 1, hhk_pderiv k hk_ne, hrem1.2 k, add_zero]
    have hRp_cd : ContDiffOn ℝ smoothOrder
        (fun z => linRicci4 g₀ (linJetMetric4 J₂ δJ_k) (projH4 z) 0 1) (cylH4 0 2) :=
      (contDiffOn_stage_linRicci_projH4_of_jetSmoothOn4 b hb c J₂
        (fun k => (unitKerrVacJet_forall_nat_cd b hb c k).toStage2) rfl hst2_f hδJ_k).1 0 1
    -- Differentiability of `linRicci4 g₀ (linJetMetric4 J₂ δJ_k) · 0 1` at `z₀ = projH4 z₀`:
    have hR_diff : DifferentiableAt ℝ
        (fun z => linRicci4 g₀ (linJetMetric4 J₂ δJ_k) z 0 1) (projH4 z₀) := by
      have hpz₀ : projH4 z₀ = z₀ := projH4_eq_self (by simp [z₀])
      rw [hpz₀]
      -- `linRicci4` is `C^∞` on `U_open`:
      have hW_dom : IsOpen ((Set.univ : Set Pt2) ×ˢ jetDoubleNullDomain4 0 2 J₂) :=
        isOpen_univ.prod hU_open
      have h1 := (contDiffOn_uncurry_linRicci4 (W := Set.univ ×ˢ jetDoubleNullDomain4 0 2 J₂)
        (g₀ := g₀) (g₁ := fun (_ : Pt2) => linJetMetric4 J₂ δJ_k) hW_dom
        (fun r s => (hg₀_cd_cyl r s).comp contDiff_snd.contDiffOn fun _ hq => hq.2.1)
        (fun _ hq => hg₀_det _ hq.2)
        (fun r s => (contDiffOn_uncurry_linJetMetric4 (J₀ := J₂) (δJ := fun _ => δJ_k) hst2_f hδJ_k r s).mono
          fun _ hq => ⟨trivial, hq.2.1⟩)).1 0 1
      have h2 : ContDiffOn ℝ smoothOrder
          (fun z => linRicci4 g₀ (linJetMetric4 J₂ δJ_k) z 0 1)
          (jetDoubleNullDomain4 0 2 J₂) :=
        contDiffOn_pull_pt2_zero_on h1
      exact (h2.contDiffAt (hU_open.mem_nhds hz₀_dom)).differentiableAt (by simp [smoothOrder])
    have hpz₀ : projH4 z₀ = z₀ := projH4_eq_self (by simp [z₀])
    have hRp_j1 : Jet4ZeroAt 1 z₀ (fun z => linRicci4 g₀ (linJetMetric4 J₂ δJ_k) (projH4 z) 0 1) := by
      refine ⟨by dsimp only [Jet4ZeroAt]; rw [hpz₀]; exact hsum_val, fun μ => ?_⟩
      change pderiv4 μ (fun z => linRicci4 g₀ (linJetMetric4 J₂ δJ_k) (projH4 z) 0 1) z₀ = 0
      by_cases hμ : μ = 0
      · subst hμ; exact pderiv4_comp_projH4_zero
          (fun w => linRicci4 g₀ (linJetMetric4 J₂ δJ_k) w 0 1) z₀
      · rw [pderiv4_comp_projH4_ne_zero hR_diff hμ, hpz₀]; exact hsum_pk μ hμ
    exact hRp_j1.const_mul hopen hz₀_cyl ((1 / 2 : ℝ) / (-unitKerrKappa b)) hRp_cd

private lemma linStage2RHS_xyJetZeroAt_of_stage0 (μ_div b : ℝ) (hb : |b| < 1) (c : Bool)
    {p₀ : Pt2} (hp₀ : p₀ ∈ stereoDisk2 4)
    {δJ₀ : DoubleNullJetData4} (hδJ₀ : JetSmoothOn4 δJ₀) (hst0_δ : δJ₀.toStage0 = δJ₀)
    {m : ℕ}
    (hΩ : XYJetZeroAt (m + 2) p₀ δJ₀.Ω₀)
    (hg22 : XYJetZeroAt (m + 2) p₀ δJ₀.g22)
    (hg23 : XYJetZeroAt (m + 2) p₀ δJ₀.g23)
    (hg33 : XYJetZeroAt (m + 2) p₀ δJ₀.g33) :
    (m = 0 → ∀ i : Fin 3, XYJetZeroAt 0 p₀ (fun z => linStage2RHS b hb c
      (linStage1Step μ_div b hb c δJ₀) z i)) ∧
    (m = 1 → ∀ i : Fin 3, XYJetZeroAt 1 p₀ (fun z => linStage2RHS b hb c
      (linStage1Step μ_div b hb c δJ₀) z i)) := by
  have hopen := isOpen_cylH4 0 2
  let δJ₁ := linStage1Step μ_div b hb c δJ₀
  have hδJ₁ : JetSmoothOn4 δJ₁ := jetSmoothOn4_linStage1Step μ_div b hb c hδJ₀
  obtain ⟨hb12_xy, hb13_xy⟩ := xyJetZeroAt_linStage1Step μ_div b hb c hp₀ hδJ₀ hst0_δ
    hΩ hg22 hg23 hg33
  let J₁ := (unitKerrVacJet b hb c).toStage1
  obtain ⟨hbg_f, _, hst1_f, _⟩ := jetFamilySmoothOn4_unitKerrVacJet b hb c
  obtain ⟨hbg_Ω, hbg_22, hbg_23, hbg_33, _, _, hbg_k22, hbg_k23, hbg_k33, _⟩ :=
    contDiffOn_unitKerrVacJet_fields b hb c
  obtain ⟨h1_Ω, h1_22, h1_23, h1_33, h1_b12, h1_b13, _⟩ := contDiffOn_cylH4_of_jetSmoothOn4 hδJ₁
  obtain ⟨hU_open, hH_mem, hg₀_cd_cyl, hg₀_det, _⟩ := unitKerrStage_domain_and_smooth b hb c J₁
    (fun k => (unitKerrVacJet_forall_nat_cd b hb c k).toStage1) rfl
  have hsub : jetDoubleNullDomain4 0 2 J₁ ⊆ cylH4 0 2 := fun _ hw => hw.1
  have hp : ∀ {f : Vec4 → ℝ}, ContDiffOn ℝ smoothOrder f (cylH4 0 2) →
      ContDiffOn ℝ smoothOrder (fun z => f (projH4 z)) (cylH4 0 2) :=
    fun hf => hf.comp contDiff_projH4.contDiffOn fun _ hw => projH4_mem_cylH4.mpr hw
  have hric_jet : ∀ {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 2) (μ ν : Fin 4),
      Jet4ZeroAt m (mkVec4 0 v p₀.1 p₀.2)
        (fun z => linRicci4 (jetDoubleNullMetric4 J₁) (linJetMetric4 J₁ δJ₁) z μ ν) := by
    intro v hv μ ν
    let z₀ := mkVec4 0 v p₀.1 p₀.2
    have hz₀_cyl : z₀ ∈ cylH4 0 2 := mkVec4_zero_mem_cylH4 hp₀ hv
    have hz₀_dom : z₀ ∈ jetDoubleNullDomain4 0 2 J₁ := hH_mem z₀ hz₀_cyl (by simp [z₀])
    refine Jet4ZeroAt.linRicci4 hU_open hz₀_dom
      (fun r s => (hg₀_cd_cyl r s).mono hsub) hg₀_det
      (fun r s => (contDiffOn_linJetMetric4_of_jetSmoothOn4 hst1_f hδJ₁ r s).mono hsub)
      (fun r s => (jet4ZeroAt_linJetMetric4_of_fields hst1_f hδJ₁
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hz₀_cyl (by simp [z₀]) (m := m + 1) (by omega)
        ⟨Jet4ZeroAt.of_xyJetZeroAt_projH4 hp₀ hv h1_Ω hΩ,
         Jet4ZeroAt.of_xyJetZeroAt_projH4 hp₀ hv h1_22 hg22,
         Jet4ZeroAt.of_xyJetZeroAt_projH4 hp₀ hv h1_23 hg23,
         Jet4ZeroAt.of_xyJetZeroAt_projH4 hp₀ hv h1_33 hg33⟩
        ⟨Jet4ZeroAt.of_xyJetZeroAt_projH4 hp₀ hv h1_b12 hb12_xy,
         Jet4ZeroAt.of_xyJetZeroAt_projH4 hp₀ hv h1_b13 hb13_xy,
         Jet4ZeroAt.zero _ _, Jet4ZeroAt.zero _ _, Jet4ZeroAt.zero _ _, Jet4ZeroAt.zero _ _⟩
        ⟨Jet4ZeroAt.zero _ _, Jet4ZeroAt.zero _ _⟩ r s).congr_on hU_open hz₀_dom
          fun _ _ => rfl) μ ν
  have hmat_xy : ∀ i j : Fin 3,
      ContDiffOn ℝ smoothOrder
        (fun z => linStage2Mat4 (unitKerrVacJet b hb c).g22 (unitKerrVacJet b hb c).g23
          (unitKerrVacJet b hb c).g33 δJ₁.g22 δJ₁.g23 δJ₁.g33 i j (projH4 z)) (cylH4 0 2) ∧
      XYJetZeroAt (m + 2) p₀
        (fun z => linStage2Mat4 (unitKerrVacJet b hb c).g22 (unitKerrVacJet b hb c).g23
          (unitKerrVacJet b hb c).g33 δJ₁.g22 δJ₁.g23 δJ₁.g33 i j (projH4 z)) := by
    intro i j
    have hcd := contDiffOn_linStage2Mat4_of_jetSmoothOn4 b hb c hδJ₁ i j
    refine ⟨hcd, ?_⟩
    have hdg22 := (hg22.pderiv4_one hp₀ h1_22).comp_projH4 hp₀
      (contDiffOn_smooth_pderiv4 hopen 1 h1_22)
    have hdg23 := (hg23.pderiv4_one hp₀ h1_23).comp_projH4 hp₀
      (contDiffOn_smooth_pderiv4 hopen 1 h1_23)
    have hdg33 := (hg33.pderiv4_one hp₀ h1_33).comp_projH4 hp₀
      (contDiffOn_smooth_pderiv4 hopen 1 h1_33)
    have cd22 := hp (contDiffOn_smooth_pderiv4 hopen 1 h1_22)
    have cd23 := hp (contDiffOn_smooth_pderiv4 hopen 1 h1_23)
    have cd33 := hp (contDiffOn_smooth_pderiv4 hopen 1 h1_33)
    let J_bg := unitKerrVacJet b hb c
    have h4Δ_cd : ContDiffOn ℝ smoothOrder
        (fun z => (4 * (J_bg.g22 (projH4 z) * J_bg.g33 (projH4 z) - (J_bg.g23 (projH4 z)) ^ 2))⁻¹)
        (cylH4 0 2) :=
      ((contDiffOn_const (c := (4 : ℝ))).mul
        (((hp hbg_22).mul (hp hbg_33)).sub ((hp hbg_23).pow 2))).inv fun z _ => by
        obtain ⟨e1, e2, e3⟩ := unitKerrSlice_collarG_eq b (le_of_lt hb) c (projH4 z)
        dsimp [J_bg, unitKerrVacJet, doubleNullCubicCollarJet4]
        rw [e1, e2, e3, unitKerrHor_det_eq]
        exact mul_ne_zero (by norm_num) (ne_of_gt (unitKerrHorDet_pos b _))
    have hlin3 : ∀ (a₁ a₂ a₃ : Vec4 → ℝ),
        ContDiffOn ℝ smoothOrder a₁ (cylH4 0 2) →
        ContDiffOn ℝ smoothOrder a₂ (cylH4 0 2) →
        ContDiffOn ℝ smoothOrder a₃ (cylH4 0 2) →
        XYJetZeroAt (m + 2) p₀
          (fun z => (4 * (J_bg.g22 (projH4 z) * J_bg.g33 (projH4 z) - (J_bg.g23 (projH4 z)) ^ 2))⁻¹ *
            ((a₁ z * pderiv4 1 δJ₁.g22 (projH4 z) + a₂ z * pderiv4 1 δJ₁.g23 (projH4 z)) +
             a₃ z * pderiv4 1 δJ₁.g33 (projH4 z))) := fun a₁ a₂ a₃ ha₁ ha₂ ha₃ =>
      (((hdg22.mul hp₀ ha₁ cd22).add hp₀ (ha₁.mul cd22) (ha₂.mul cd23)
        (hdg23.mul hp₀ ha₂ cd23)).add hp₀ ((ha₁.mul cd22).add (ha₂.mul cd23)) (ha₃.mul cd33)
        (hdg33.mul hp₀ ha₃ cd33)).mul hp₀ h4Δ_cd
        (((ha₁.mul cd22).add (ha₂.mul cd23)).add (ha₃.mul cd33))
    have hc0 : ContDiffOn ℝ smoothOrder (fun _ : Vec4 => (0 : ℝ)) (cylH4 0 2) := contDiffOn_const
    have hc2 : ContDiffOn ℝ smoothOrder (fun _ : Vec4 => (2 : ℝ)) (cylH4 0 2) := contDiffOn_const
    have hmc2 : ContDiffOn ℝ smoothOrder (fun _ : Vec4 => (-2 : ℝ)) (cylH4 0 2) := contDiffOn_const
    have hc4 : ContDiffOn ℝ smoothOrder (fun _ : Vec4 => (4 : ℝ)) (cylH4 0 2) := contDiffOn_const
    fin_cases i <;> fin_cases j
    · refine (hlin3 (fun z => 2 * J_bg.g33 (projH4 z)) (fun z => -2 * J_bg.g23 (projH4 z))
        (fun z => -J_bg.g22 (projH4 z)) (hc2.mul (hp hbg_33)) (hmc2.mul (hp hbg_23))
        (hp hbg_22).neg).congr_on hp₀ fun z _ => ?_
      simp only [linStage2Mat4, linStage2MatEntry, projH4_idem, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.val_zero, Fin.val_one]; ring
    · refine (hlin3 (fun z => -2 * J_bg.g23 (projH4 z)) (fun z => 4 * J_bg.g22 (projH4 z))
        (fun _ => 0) (hmc2.mul (hp hbg_23)) (hc4.mul (hp hbg_22)) hc0).congr_on hp₀ fun z _ => ?_
      simp only [linStage2Mat4, linStage2MatEntry, projH4_idem, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.val_zero, Fin.val_one]; ring
    · refine (hlin3 (fun z => -J_bg.g22 (projH4 z)) (fun _ => 0) (fun _ => 0)
        (hp hbg_22).neg hc0 hc0).congr_on hp₀ fun z _ => ?_
      simp only [linStage2Mat4, linStage2MatEntry, projH4_idem, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.val_zero, Fin.val_one]; ring
    · refine (hlin3 (fun _ => 0) (fun z => J_bg.g33 (projH4 z))
        (fun z => -2 * J_bg.g23 (projH4 z)) hc0 (hp hbg_33) (hmc2.mul (hp hbg_23))).congr_on
        hp₀ fun z _ => ?_
      simp only [linStage2Mat4, linStage2MatEntry, projH4_idem, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.val_zero, Fin.val_one]; ring
    · refine (hlin3 (fun z => J_bg.g33 (projH4 z)) (fun _ => 0) (fun z => J_bg.g22 (projH4 z))
        (hp hbg_33) hc0 (hp hbg_22)).congr_on hp₀ fun z _ => ?_
      simp only [linStage2Mat4, linStage2MatEntry, projH4_idem, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.val_zero, Fin.val_one]; ring
    · refine (hlin3 (fun z => -2 * J_bg.g23 (projH4 z)) (fun z => J_bg.g22 (projH4 z)) (fun _ => 0)
        (hmc2.mul (hp hbg_23)) (hp hbg_22) hc0).congr_on hp₀ fun z _ => ?_
      simp only [linStage2Mat4, linStage2MatEntry, projH4_idem, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.val_zero, Fin.val_one]; ring
    · refine (hlin3 (fun _ => 0) (fun _ => 0) (fun z => -J_bg.g33 (projH4 z))
        hc0 hc0 (hp hbg_33).neg).congr_on hp₀ fun z _ => ?_
      simp only [linStage2Mat4, linStage2MatEntry, projH4_idem, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.val_zero, Fin.val_one]; ring
    · refine (hlin3 (fun _ => 0) (fun z => 4 * J_bg.g33 (projH4 z))
        (fun z => -2 * J_bg.g23 (projH4 z)) hc0 (hc4.mul (hp hbg_33))
        (hmc2.mul (hp hbg_23))).congr_on hp₀ fun z _ => ?_
      simp only [linStage2Mat4, linStage2MatEntry, projH4_idem, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.val_zero, Fin.val_one]; ring
    · refine (hlin3 (fun z => -J_bg.g33 (projH4 z)) (fun z => -2 * J_bg.g23 (projH4 z))
        (fun z => 2 * J_bg.g22 (projH4 z)) (hp hbg_33).neg (hmc2.mul (hp hbg_23))
        (hc2.mul (hp hbg_22))).congr_on hp₀ fun z _ => ?_
      simp only [linStage2Mat4, linStage2MatEntry, projH4_idem, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.val_zero, Fin.val_one]; ring
  obtain ⟨hlin1_raw, hric1_raw⟩ := contDiffOn_stage_linRicci_projH4_of_jetSmoothOn4 b hb c J₁
    (fun k => (unitKerrVacJet_forall_nat_cd b hb c k).toStage1) rfl hst1_f hδJ₁
  have hric1_cd : ∀ i : Fin 3, ContDiffOn ℝ smoothOrder
      (fun z => ricci4 (jetDoubleNullMetric4 J₁) (projH4 z) (tanPairA i) (tanPairB i)) (cylH4 0 2) :=
    fun i => hric1_raw (tanPairA i) (tanPairB i)
  have hlin1_cd : ∀ i : Fin 3, ContDiffOn ℝ smoothOrder
      (fun z => linRicci4 (jetDoubleNullMetric4 J₁) (linJetMetric4 J₁ δJ₁) (projH4 z)
        (tanPairA i) (tanPairB i)) (cylH4 0 2) :=
    fun i => hlin1_raw (tanPairA i) (tanPairB i)
  have hsum_mat_xy : ∀ i : Fin 3,
      ContDiffOn ℝ smoothOrder
        (fun z => ∑ j : Fin 3,
          linStage2Mat4 (unitKerrVacJet b hb c).g22 (unitKerrVacJet b hb c).g23
            (unitKerrVacJet b hb c).g33 δJ₁.g22 δJ₁.g23 δJ₁.g33 i j (projH4 z) *
          (![(unitKerrVacJet b hb c).k22 (projH4 z),
             (unitKerrVacJet b hb c).k23 (projH4 z),
             (unitKerrVacJet b hb c).k33 (projH4 z)] : Fin 3 → ℝ) j -
          4 * (unitKerrVacJet b hb c).Ω₀ (projH4 z) * δJ₁.Ω₀ (projH4 z) *
            ricci4 (jetDoubleNullMetric4 J₁) (projH4 z) (tanPairA i) (tanPairB i)) (cylH4 0 2) ∧
      XYJetZeroAt (m + 2) p₀
        (fun z => ∑ j : Fin 3,
          linStage2Mat4 (unitKerrVacJet b hb c).g22 (unitKerrVacJet b hb c).g23
            (unitKerrVacJet b hb c).g33 δJ₁.g22 δJ₁.g23 δJ₁.g33 i j (projH4 z) *
          (![(unitKerrVacJet b hb c).k22 (projH4 z),
             (unitKerrVacJet b hb c).k23 (projH4 z),
             (unitKerrVacJet b hb c).k33 (projH4 z)] : Fin 3 → ℝ) j -
          4 * (unitKerrVacJet b hb c).Ω₀ (projH4 z) * δJ₁.Ω₀ (projH4 z) *
            ricci4 (jetDoubleNullMetric4 J₁) (projH4 z) (tanPairA i) (tanPairB i)) := by
    intro i
    have t0_cd := (hp hbg_k22).mul (hmat_xy i 0).1
    have t1_cd := (hp hbg_k23).mul (hmat_xy i 1).1
    have t2_cd := (hp hbg_k33).mul (hmat_xy i 2).1
    have t0_xy := (hmat_xy i 0).2.mul hp₀ (hp hbg_k22) (hmat_xy i 0).1
    have t1_xy := (hmat_xy i 1).2.mul hp₀ (hp hbg_k23) (hmat_xy i 1).1
    have t2_xy := (hmat_xy i 2).2.mul hp₀ (hp hbg_k33) (hmat_xy i 2).1
    have hc4 : ContDiffOn ℝ smoothOrder (fun _ : Vec4 => (4 : ℝ)) (cylH4 0 2) := contDiffOn_const
    have tr_cd := ((hc4.mul (hp hbg_Ω)).mul (hric1_cd i)).mul (hp h1_Ω)
    have tr_xy := (hΩ.comp_projH4 hp₀ h1_Ω).mul hp₀ ((hc4.mul (hp hbg_Ω)).mul (hric1_cd i)) (hp h1_Ω)
    have hs_cd := ((t0_cd.add t1_cd).add t2_cd).sub tr_cd
    have hs_xy := ((t0_xy.add hp₀ t0_cd t1_cd t1_xy).add hp₀ (t0_cd.add t1_cd) t2_cd t2_xy).sub
      hp₀ ((t0_cd.add t1_cd).add t2_cd) tr_cd tr_xy
    have hrew : (fun z => ∑ j : Fin 3,
          linStage2Mat4 (unitKerrVacJet b hb c).g22 (unitKerrVacJet b hb c).g23
            (unitKerrVacJet b hb c).g33 δJ₁.g22 δJ₁.g23 δJ₁.g33 i j (projH4 z) *
          (![(unitKerrVacJet b hb c).k22 (projH4 z),
             (unitKerrVacJet b hb c).k23 (projH4 z),
             (unitKerrVacJet b hb c).k33 (projH4 z)] : Fin 3 → ℝ) j -
          4 * (unitKerrVacJet b hb c).Ω₀ (projH4 z) * δJ₁.Ω₀ (projH4 z) *
            ricci4 (jetDoubleNullMetric4 J₁) (projH4 z) (tanPairA i) (tanPairB i)) =
        fun z => (((unitKerrVacJet b hb c).k22 (projH4 z) *
            linStage2Mat4 (unitKerrVacJet b hb c).g22 (unitKerrVacJet b hb c).g23
              (unitKerrVacJet b hb c).g33 δJ₁.g22 δJ₁.g23 δJ₁.g33 i 0 (projH4 z) +
          (unitKerrVacJet b hb c).k23 (projH4 z) *
            linStage2Mat4 (unitKerrVacJet b hb c).g22 (unitKerrVacJet b hb c).g23
              (unitKerrVacJet b hb c).g33 δJ₁.g22 δJ₁.g23 δJ₁.g33 i 1 (projH4 z)) +
          (unitKerrVacJet b hb c).k33 (projH4 z) *
            linStage2Mat4 (unitKerrVacJet b hb c).g22 (unitKerrVacJet b hb c).g23
              (unitKerrVacJet b hb c).g33 δJ₁.g22 δJ₁.g23 δJ₁.g33 i 2 (projH4 z)) -
          (4 * (unitKerrVacJet b hb c).Ω₀ (projH4 z) *
            ricci4 (jetDoubleNullMetric4 J₁) (projH4 z) (tanPairA i) (tanPairB i)) * δJ₁.Ω₀ (projH4 z) := by
      ext z; simp only [Fin.sum_univ_three]; dsimp; ring
    rw [hrew]; exact ⟨hs_cd, hs_xy⟩
  refine ⟨fun hm0 i => ?_, fun hm1 i => ?_⟩
  · subst hm0
    intro v hv
    let z₀ := mkVec4 0 v p₀.1 p₀.2
    have hpz₀ : projH4 z₀ = z₀ := projH4_eq_self (by simp [z₀])
    have hr0 : linRicci4 (jetDoubleNullMetric4 J₁) (linJetMetric4 J₁ δJ₁) z₀
        (tanPairA i) (tanPairB i) = 0 := hric_jet hv (tanPairA i) (tanPairB i)
    have hm_z : (∑ j : Fin 3,
          linStage2Mat4 (unitKerrVacJet b hb c).g22 (unitKerrVacJet b hb c).g23
            (unitKerrVacJet b hb c).g33 δJ₁.g22 δJ₁.g23 δJ₁.g33 i j (projH4 z₀) *
          (![(unitKerrVacJet b hb c).k22 (projH4 z₀),
             (unitKerrVacJet b hb c).k23 (projH4 z₀),
             (unitKerrVacJet b hb c).k33 (projH4 z₀)] : Fin 3 → ℝ) j -
          4 * (unitKerrVacJet b hb c).Ω₀ (projH4 z₀) * δJ₁.Ω₀ (projH4 z₀) *
            ricci4 (jetDoubleNullMetric4 J₁) (projH4 z₀) (tanPairA i) (tanPairB i)) = 0 :=
      ((hsum_mat_xy i).2.of_le (by omega : 0 ≤ 2)) v hv
    have hrhs_eq : linStage2RHS b hb c δJ₁ z₀ i =
        (∑ j : Fin 3,
          linStage2Mat4 (unitKerrVacJet b hb c).g22 (unitKerrVacJet b hb c).g23
            (unitKerrVacJet b hb c).g33 δJ₁.g22 δJ₁.g23 δJ₁.g33 i j (projH4 z₀) *
          (![(unitKerrVacJet b hb c).k22 (projH4 z₀),
             (unitKerrVacJet b hb c).k23 (projH4 z₀),
             (unitKerrVacJet b hb c).k33 (projH4 z₀)] : Fin 3 → ℝ) j -
          4 * (unitKerrVacJet b hb c).Ω₀ (projH4 z₀) * δJ₁.Ω₀ (projH4 z₀) *
            ricci4 (jetDoubleNullMetric4 J₁) (projH4 z₀) (tanPairA i) (tanPairB i)) -
        2 * ((unitKerrVacJet b hb c).Ω₀ (projH4 z₀)) ^ 2 *
          linRicci4 (jetDoubleNullMetric4 J₁) (linJetMetric4 J₁ δJ₁) (projH4 z₀)
            (tanPairA i) (tanPairB i) := by
      unfold linStage2RHS; dsimp only; ring
    change linStage2RHS b hb c δJ₁ z₀ i = 0
    rw [hrhs_eq, hm_z, hpz₀, hr0]; ring
  · subst hm1
    have hRic_unproj_cd : ContDiffOn ℝ smoothOrder
        (fun z => linRicci4 (jetDoubleNullMetric4 J₁) (linJetMetric4 J₁ δJ₁) z
          (tanPairA i) (tanPairB i)) (jetDoubleNullDomain4 0 2 J₁) :=
      contDiffOn_pull_pt2_zero_on
        ((contDiffOn_uncurry_linRicci4 (W := Set.univ ×ˢ jetDoubleNullDomain4 0 2 J₁)
          (g₀ := jetDoubleNullMetric4 J₁) (g₁ := fun (_ : Pt2) => linJetMetric4 J₁ δJ₁)
          (isOpen_univ.prod hU_open)
          (fun r s => (hg₀_cd_cyl r s).comp contDiff_snd.contDiffOn fun _ hq => hq.2.1)
          (fun _ hq => hg₀_det _ hq.2)
          (fun r s => (contDiffOn_uncurry_linJetMetric4 (J₀ := J₁) (δJ := fun _ => δJ₁) hst1_f hδJ₁ r s).mono
            fun _ hq => ⟨trivial, hq.2.1⟩)).1 (tanPairA i) (tanPairB i))
    have hRp_xy : XYJetZeroAt 1 p₀
        (fun z => linRicci4 (jetDoubleNullMetric4 J₁) (linJetMetric4 J₁ δJ₁) (projH4 z)
          (tanPairA i) (tanPairB i)) :=
      xyJetZeroAt_one_of_forall_jet4ZeroAt_one fun v hv =>
        (hric_jet hv (tanPairA i) (tanPairB i)).comp_projH4_one hU_open
          (hH_mem _ (mkVec4_zero_mem_cylH4 hp₀ hv) (by simp)) (by simp) hRic_unproj_cd
    have hc2 : ContDiffOn ℝ smoothOrder (fun _ : Vec4 => (2 : ℝ)) (cylH4 0 2) := contDiffOn_const
    have hrew : (fun z => linStage2RHS b hb c δJ₁ z i) =
        fun z => (∑ j : Fin 3,
          linStage2Mat4 (unitKerrVacJet b hb c).g22 (unitKerrVacJet b hb c).g23
            (unitKerrVacJet b hb c).g33 δJ₁.g22 δJ₁.g23 δJ₁.g33 i j (projH4 z) *
          (![(unitKerrVacJet b hb c).k22 (projH4 z),
             (unitKerrVacJet b hb c).k23 (projH4 z),
             (unitKerrVacJet b hb c).k33 (projH4 z)] : Fin 3 → ℝ) j -
          4 * (unitKerrVacJet b hb c).Ω₀ (projH4 z) * δJ₁.Ω₀ (projH4 z) *
            ricci4 (jetDoubleNullMetric4 J₁) (projH4 z) (tanPairA i) (tanPairB i)) -
        (2 * ((unitKerrVacJet b hb c).Ω₀ (projH4 z)) ^ 2) *
          linRicci4 (jetDoubleNullMetric4 J₁) (linJetMetric4 J₁ δJ₁) (projH4 z)
            (tanPairA i) (tanPairB i) := by
      ext z; unfold linStage2RHS; dsimp only; ring
    rw [hrew]
    exact ((hsum_mat_xy i).2.of_le (by omega : 1 ≤ 3)).sub hp₀
      (hsum_mat_xy i).1 ((hc2.mul ((hp hbg_Ω).pow 2)).mul (hlin1_cd i))
      (hRp_xy.mul hp₀ (hc2.mul ((hp hbg_Ω).pow 2)) (hlin1_cd i))

private lemma linStage5SymRHS_zero_of_stage3_jet (b : ℝ) (hb : |b| < 1) (c : Bool)
    {p₀ : Pt2} (hp₀ : p₀ ∈ stereoDisk2 4)
    {δJ₃ : DoubleNullJetData4} (hδJ₃ : JetSmoothOn4 δJ₃)
    (hh_zero : δJ₃.b22 = (fun _ => 0) ∧ δJ₃.b23 = (fun _ => 0) ∧
      δJ₃.h22 = (fun _ => 0) ∧ δJ₃.h23 = (fun _ => 0) ∧ δJ₃.h33 = (fun _ => 0) ∧
      δJ₃.w2 = (fun _ => 0) ∧ δJ₃.b32 = (fun _ => 0) ∧ δJ₃.b33 = (fun _ => 0) ∧
      δJ₃.tau3 = (fun _ => 0))
    (h_st0 : Jet4ZeroAt 3 (slicePt4 p₀) (fun z => δJ₃.Ω₀ (projH4 z)) ∧
             Jet4ZeroAt 3 (slicePt4 p₀) (fun z => δJ₃.g22 (projH4 z)) ∧
             Jet4ZeroAt 3 (slicePt4 p₀) (fun z => δJ₃.g23 (projH4 z)) ∧
             Jet4ZeroAt 3 (slicePt4 p₀) (fun z => δJ₃.g33 (projH4 z)))
    (h_st13 : Jet4ZeroAt 2 (slicePt4 p₀) (fun z => δJ₃.b12 (projH4 z)) ∧
              Jet4ZeroAt 2 (slicePt4 p₀) (fun z => δJ₃.b13 (projH4 z)) ∧
              Jet4ZeroAt 2 (slicePt4 p₀) (fun z => δJ₃.k22 (projH4 z)) ∧
              Jet4ZeroAt 2 (slicePt4 p₀) (fun z => δJ₃.k23 (projH4 z)) ∧
              Jet4ZeroAt 2 (slicePt4 p₀) (fun z => δJ₃.k33 (projH4 z)) ∧
              Jet4ZeroAt 2 (slicePt4 p₀) (fun z => δJ₃.w1 (projH4 z)))
    (hdg1 : pderiv4 1 δJ₃.g22 (slicePt4 p₀) = 0 ∧
            pderiv4 1 δJ₃.g23 (slicePt4 p₀) = 0 ∧
            pderiv4 1 δJ₃.g33 (slicePt4 p₀) = 0)
    (i : Fin 3) :
    linStage5SymRHS b hb c (linStage4Step b hb c δJ₃) (slicePt4 p₀) i = 0 := by
  have hopen := isOpen_cylH4 0 2
  let z₀ := slicePt4 p₀
  have hz₀_cyl : z₀ ∈ cylH4 0 2 := (slicePt4_mem_cylH4_of_disk4 hp₀).1
  have hz0_u : z₀ 0 = 0 := slicePt4_zero p₀
  have hpz₀ : projH4 z₀ = z₀ := projH4_slicePt4 p₀
  let J₃ := (unitKerrVacJet b hb c).toStage3
  let J₄ := (unitKerrVacJet b hb c).toStage4
  let δJ₄ := linStage4Step b hb c δJ₃
  have hδJ₄ : JetSmoothOn4 δJ₄ := jetSmoothOn4_linStage4Step b hb c hδJ₃
  obtain ⟨_, _, _, _, hst3_f, hst4_f⟩ := jetFamilySmoothOn4_unitKerrVacJet b hb c
  obtain ⟨hbg_Ω, hbg_22, hbg_23, hbg_33, _, _, _, _, _, _, hbg_b22, hbg_b23, _⟩ :=
    contDiffOn_unitKerrVacJet_fields b hb c
  obtain ⟨_, h3_22, h3_23, h3_33, _⟩ := contDiffOn_cylH4_of_jetSmoothOn4 hδJ₃
  obtain ⟨hU3_open, hH3_mem, hg3_cd_cyl, hg3_det, _⟩ := unitKerrStage_domain_and_smooth b hb c J₃
    (fun k => (unitKerrVacJet_forall_nat_cd b hb c k).toStage3) rfl
  obtain ⟨hU4_open, hH4_mem, hg4_cd_cyl, hg4_det, _⟩ := unitKerrStage_domain_and_smooth b hb c J₄
    (fun k => (unitKerrVacJet_forall_nat_cd b hb c k).toStage4) rfl
  have hz₀_dom3 : z₀ ∈ jetDoubleNullDomain4 0 2 J₃ := hH3_mem z₀ hz₀_cyl hz0_u
  have hz₀_dom4 : z₀ ∈ jetDoubleNullDomain4 0 2 J₄ := hH4_mem z₀ hz₀_cyl hz0_u
  have hric3_j1 : ∀ A : Fin 4,
      Jet4ZeroAt 1 z₀ (fun z => linRicci4 (jetDoubleNullMetric4 J₃) (linJetMetric4 J₃ δJ₃) z 0 A) :=
    fun A => Jet4ZeroAt.linRicci4 hU3_open hz₀_dom3
      (fun r s => (hg3_cd_cyl r s).mono fun _ hw => hw.1) hg3_det
      (fun r s => (contDiffOn_linJetMetric4_of_jetSmoothOn4 hst3_f hδJ₃ r s).mono fun _ hw => hw.1)
      (fun r s => (jet4ZeroAt_linJetMetric4_of_fields hst3_f hδJ₃
        ⟨hh_zero.2.2.1, hh_zero.2.2.2.1, hh_zero.2.2.2.2.1, hh_zero.2.2.2.2.2.1,
         hh_zero.2.2.2.2.2.2.1, hh_zero.2.2.2.2.2.2.2.1, hh_zero.2.2.2.2.2.2.2.2⟩
        hz₀_cyl hz0_u (m := 2) (by omega) h_st0 h_st13
        ⟨by rw [hh_zero.1]; exact Jet4ZeroAt.zero _ _,
         by rw [hh_zero.2.1]; exact Jet4ZeroAt.zero _ _⟩ r s).congr_on hU3_open hz₀_dom3
          fun _ _ => rfl) 0 A
  have hric3_unproj_cd : ∀ A : Fin 4,
      ContDiffOn ℝ smoothOrder
        (fun z => linRicci4 (jetDoubleNullMetric4 J₃) (linJetMetric4 J₃ δJ₃) z 0 A)
        (jetDoubleNullDomain4 0 2 J₃) := fun A =>
    contDiffOn_pull_pt2_zero_on
      ((contDiffOn_uncurry_linRicci4 (W := Set.univ ×ˢ jetDoubleNullDomain4 0 2 J₃)
        (g₀ := jetDoubleNullMetric4 J₃) (g₁ := fun (_ : Pt2) => linJetMetric4 J₃ δJ₃)
        (isOpen_univ.prod hU3_open)
        (fun r s => (hg3_cd_cyl r s).comp contDiff_snd.contDiffOn fun _ hq => hq.2.1)
        (fun _ hq => hg3_det _ hq.2)
        (fun r s => (contDiffOn_uncurry_linJetMetric4 (J₀ := J₃) (δJ := fun _ => δJ₃) hst3_f hδJ₃ r s).mono
          fun _ hq => ⟨trivial, hq.2.1⟩)).1 0 A)
  have hric3_p_cd : ∀ A : Fin 4,
      ContDiffOn ℝ smoothOrder
        (fun z => linRicci4 (jetDoubleNullMetric4 J₃) (linJetMetric4 J₃ δJ₃) (projH4 z) 0 A)
        (cylH4 0 2) := fun A =>
    (contDiffOn_stage_linRicci_projH4_of_jetSmoothOn4 b hb c J₃
      (fun k => (unitKerrVacJet_forall_nat_cd b hb c k).toStage3) rfl hst3_f hδJ₃).1 0 A
  have hric3_p_j1 : ∀ A : Fin 4,
      Jet4ZeroAt 1 z₀
        (fun z => linRicci4 (jetDoubleNullMetric4 J₃) (linJetMetric4 J₃ δJ₃) (projH4 z) 0 A) :=
    fun A => (hric3_j1 A).comp_projH4_one hU3_open hz₀_dom3 hz0_u (hric3_unproj_cd A)
  have hp : ∀ {f : Vec4 → ℝ}, ContDiffOn ℝ smoothOrder f (cylH4 0 2) →
      ContDiffOn ℝ smoothOrder (fun z => f (projH4 z)) (cylH4 0 2) :=
    fun hf => hf.comp contDiff_projH4.contDiffOn fun _ hw => projH4_mem_cylH4.mpr hw
  -- `δJ₄.b22 ∘ projH4` and `δJ₄.b23 ∘ projH4` equal `δJ₄.b22` and `δJ₄.b23` and have `Jet4ZeroAt 1 z₀`:
  let J_bg := unitKerrVacJet b hb c
  have hc4 : ContDiffOn ℝ smoothOrder (fun _ : Vec4 => (4 : ℝ)) (cylH4 0 2) := contDiffOn_const
  have hq2_cd := (((hc4.mul ((hp hbg_Ω).pow 2)).mul (hric3_p_cd 2)).add
    ((hp hbg_b22).mul (hp h3_22))).add ((hp hbg_b23).mul (hp h3_23))
  have hq3_cd := (((hc4.mul ((hp hbg_Ω).pow 2)).mul (hric3_p_cd 3)).add
    ((hp hbg_b22).mul (hp h3_23))).add ((hp hbg_b23).mul (hp h3_33))
  have hq2_j1 :=
    ((Jet4ZeroAt.mul hopen hz₀_cyl (hc4.mul ((hp hbg_Ω).pow 2)) (hric3_p_cd 2) (hric3_p_j1 2)).add
      hopen hz₀_cyl ((hc4.mul ((hp hbg_Ω).pow 2)).mul (hric3_p_cd 2))
      ((hp hbg_b22).mul (hp h3_22))
      (Jet4ZeroAt.mul hopen hz₀_cyl (hp hbg_b22) (hp h3_22) (h_st0.2.1.of_le (by omega)))).add
      hopen hz₀_cyl (((hc4.mul ((hp hbg_Ω).pow 2)).mul (hric3_p_cd 2)).add
        ((hp hbg_b22).mul (hp h3_22))) ((hp hbg_b23).mul (hp h3_23))
      (Jet4ZeroAt.mul hopen hz₀_cyl (hp hbg_b23) (hp h3_23) (h_st0.2.2.1.of_le (by omega)))
  have hq3_j1 :=
    ((Jet4ZeroAt.mul hopen hz₀_cyl (hc4.mul ((hp hbg_Ω).pow 2)) (hric3_p_cd 3) (hric3_p_j1 3)).add
      hopen hz₀_cyl ((hc4.mul ((hp hbg_Ω).pow 2)).mul (hric3_p_cd 3))
      ((hp hbg_b22).mul (hp h3_23))
      (Jet4ZeroAt.mul hopen hz₀_cyl (hp hbg_b22) (hp h3_23) (h_st0.2.2.1.of_le (by omega)))).add
      hopen hz₀_cyl (((hc4.mul ((hp hbg_Ω).pow 2)).mul (hric3_p_cd 3)).add
        ((hp hbg_b22).mul (hp h3_23))) ((hp hbg_b23).mul (hp h3_33))
      (Jet4ZeroAt.mul hopen hz₀_cyl (hp hbg_b23) (hp h3_33) (h_st0.2.2.2.of_le (by omega)))
  have hinvΔ_cd : ContDiffOn ℝ smoothOrder
      (fun z => -(J_bg.g22 (projH4 z) * J_bg.g33 (projH4 z) - (J_bg.g23 (projH4 z)) ^ 2)⁻¹)
      (cylH4 0 2) :=
    ((((hp hbg_22).mul (hp hbg_33)).sub ((hp hbg_23).pow 2)).inv fun z _ => by
      obtain ⟨e1, e2, e3⟩ := unitKerrSlice_collarG_eq b (le_of_lt hb) c (projH4 z)
      dsimp [J_bg, unitKerrVacJet, doubleNullCubicCollarJet4]
      rw [e1, e2, e3, unitKerrHor_det_eq]; exact ne_of_gt (unitKerrHorDet_pos b _)).neg
  have hb22_j1 : Jet4ZeroAt 1 z₀ (fun z => δJ₄.b22 (projH4 z)) := by
    refine ((Jet4ZeroAt.mul hopen hz₀_cyl hinvΔ_cd
      (((hp hbg_33).mul hq2_cd).sub ((hp hbg_23).mul hq3_cd))
      ((Jet4ZeroAt.mul hopen hz₀_cyl (hp hbg_33) hq2_cd hq2_j1).sub hopen hz₀_cyl
        ((hp hbg_33).mul hq2_cd) ((hp hbg_23).mul hq3_cd)
        (Jet4ZeroAt.mul hopen hz₀_cyl (hp hbg_23) hq3_cd hq3_j1)))).congr_on hopen hz₀_cyl
      fun z _ => ?_
    dsimp [δJ₄, linStage4Step, J_bg]; rw [projH4_idem]; ring
  have hb23_j1 : Jet4ZeroAt 1 z₀ (fun z => δJ₄.b23 (projH4 z)) := by
    refine ((Jet4ZeroAt.mul hopen hz₀_cyl hinvΔ_cd
      (((hp hbg_23).neg.mul hq2_cd).add ((hp hbg_22).mul hq3_cd))
      ((Jet4ZeroAt.mul hopen hz₀_cyl (hp hbg_23).neg hq2_cd hq2_j1).add hopen hz₀_cyl
        ((hp hbg_23).neg.mul hq2_cd) ((hp hbg_22).mul hq3_cd)
        (Jet4ZeroAt.mul hopen hz₀_cyl (hp hbg_22) hq3_cd hq3_j1)))).congr_on hopen hz₀_cyl
      fun z _ => ?_
    dsimp [δJ₄, linStage4Step, J_bg]; rw [projH4_idem]; ring
  have hric4_j1 : Jet4ZeroAt 1 z₀
      (fun z => linRicci4 (jetDoubleNullMetric4 J₄) (linJetMetric4 J₄ δJ₄) z
        (tanPairA i) (tanPairB i)) :=
    Jet4ZeroAt.linRicci4 hU4_open hz₀_dom4
      (fun r s => (hg4_cd_cyl r s).mono fun _ hw => hw.1) hg4_det
      (fun r s => (contDiffOn_linJetMetric4_of_jetSmoothOn4 hst4_f hδJ₄ r s).mono fun _ hw => hw.1)
      (fun r s => (jet4ZeroAt_linJetMetric4_of_fields hst4_f hδJ₄
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hz₀_cyl hz0_u (m := 2) (by omega)
        h_st0 h_st13 ⟨hb22_j1, hb23_j1⟩ r s).congr_on hU4_open hz₀_dom4 fun _ _ => rfl)
      (tanPairA i) (tanPairB i)
  have hmat_z : ∀ j : Fin 3,
      linStage2Mat4 J_bg.g22 J_bg.g23 J_bg.g33 δJ₄.g22 δJ₄.g23 δJ₄.g33 i j z₀ = 0 := by
    intro j
    unfold linStage2Mat4
    dsimp [δJ₄, linStage4Step]
    rw [hpz₀, hdg1.1, hdg1.2.1, hdg1.2.2]
    fin_cases i <;> fin_cases j <;>
      (simp only [linStage2MatEntry, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Fin.val_zero, Fin.val_one]; ring)
  have hpr4_0 : pderiv4 0
      (fun w => linRicci4 (jetDoubleNullMetric4 J₄) (linJetMetric4 J₄ δJ₄) w
        (tanPairA i) (tanPairB i)) z₀ = 0 := hric4_j1.2 0
  unfold linStage5SymRHS
  dsimp only
  rw [hpz₀, Finset.sum_eq_zero fun j _ => by rw [hmat_z j, zero_mul], hpr4_0]
  ring
private lemma kerrPlanarOps_jet_zero_dirs2_sym2 (b : ℝ) (hb : |b| < 1) (c : Bool)
    {p₀ : Pt2} (hp₀ : p₀ ∈ stereoDisk2 4)
    {H22 H23 H33 : Pt2 → ℝ}
    (h22 : ContDiff ℝ smoothOrder H22) (h23 : ContDiff ℝ smoothOrder H23)
    (h33 : ContDiff ℝ smoothOrder H33)
    (hz22 : ∀ l : Fin 6, iterPDeriv (dirs2 l) H22 p₀ = 0)
    (hz23 : ∀ l : Fin 6, iterPDeriv (dirs2 l) H23 p₀ = 0)
    (hz33 : ∀ l : Fin 6, iterPDeriv (dirs2 l) H33 p₀ = 0) :
    (∀ i : Fin 3, kerrF2Sym2Pointwise b hb c H22 H23 H33 i p₀ = 0) ∧
    (∀ i : Fin 3, kerrKFullPointwise b hb c H22 H23 H33 i p₀ = 0) ∧
    kerrW1RawPointwise b hb c H22 H23 H33 p₀ = 0 ∧
    (∀ i : Fin 3, kerrBSubKOnlyPointwise b hb c H22 H23 H33 i p₀ = 0) := by
  have hopen := isOpen_cylH4 0 2
  have hv1 : (1 : ℝ) ∈ Ioo (0 : ℝ) 2 := by norm_num
  have hsl_eq : slicePt4 p₀ = mkVec4 0 1 p₀.1 p₀.2 := rfl
  have lift_sm : ∀ {H : Pt2 → ℝ}, ContDiff ℝ smoothOrder H →
      ContDiff ℝ smoothOrder (Function.uncurry fun (_ : Pt2) (q : Pt2) => H q) :=
    fun hH => hH.comp contDiff_snd
  have lift_cd : ∀ {H : Pt2 → ℝ}, ContDiff ℝ smoothOrder H →
      ContDiffOn ℝ smoothOrder (fun z : Vec4 => H (z 2, z 3)) (cylH4 0 2) :=
    fun hH => (hH.comp (((coordCLM4 2).contDiff).prodMk ((coordCLM4 3).contDiff))).contDiffOn
  have xy22 := xyJetZeroAt_of_dirs2_zero h22 hz22
  have xy23 := xyJetZeroAt_of_dirs2_zero h23 hz23
  have xy33 := xyJetZeroAt_of_dirs2_zero h33 hz33
  have ew1 : ContDiffOn ℝ smoothOrder (kerrExpWeight b (-1)) (cylH4 0 2) :=
    (contDiff_kerrExpWeight b (-1)).contDiffOn
  have ew2 : ContDiffOn ℝ smoothOrder (fun z => unitKerrKappa b * kerrExpWeight b (-2) z) (cylH4 0 2) :=
    contDiffOn_const.mul (contDiff_kerrExpWeight b (-2)).contDiffOn
  have hJq_sm : JetSmoothOn4 (qShearSym2InitJet b H22 H23 H33) :=
    jetFamilySmoothOn4_qShearSym2 b (lift_sm h22) (lift_sm h23) (lift_sm h33)
  have hJp_sm : JetSmoothOn4 (pSubInitJet b H22 H23 H33) :=
    jetFamilySmoothOn4_pSub b (lift_sm h22) (lift_sm h23) (lift_sm h33)
  have hrhs_q := (linStage2RHS_xyJetZeroAt_of_stage0 (-unitKerrKappa b) b hb c hp₀ hJq_sm rfl
    (m := 0) (XYJetZeroAt.zero 2 p₀)
    (xy22.mul hp₀ ew1 (lift_cd h22))
    (xy23.mul hp₀ ew1 (lift_cd h23))
    (xy33.mul hp₀ ew1 (lift_cd h33))).1 rfl
  have hrhs_p := (linStage2RHS_xyJetZeroAt_of_stage0 (-2 * unitKerrKappa b) b hb c hp₀ hJp_sm rfl
    (m := 0) (XYJetZeroAt.zero 2 p₀)
    (xy22.mul hp₀ ew2 (lift_cd h22))
    (xy23.mul hp₀ ew2 (lift_cd h23))
    (xy33.mul hp₀ ew2 (lift_cd h33))).1 rfl
  have hF2 : ∀ i : Fin 3, kerrF2Sym2Pointwise b hb c H22 H23 H33 i p₀ = 0 := fun i => by
    unfold kerrF2Sym2Pointwise; rw [hsl_eq]; exact hrhs_q i 1 hv1
  have hK : ∀ i : Fin 3, kerrKFullPointwise b hb c H22 H23 H33 i p₀ = 0 := by
    intro i
    fin_cases i <;>
      (unfold kerrKFullPointwise; dsimp [linStage2Step]; rw [hsl_eq]
       exact div_eq_zero_iff.mpr (Or.inl (hrhs_p _ 1 hv1)))
  let δJ₁_p := linStage1Step (-2 * unitKerrKappa b) b hb c (pSubInitJet b H22 H23 H33)
  let δJ₂_p := linStage2Step b hb c δJ₁_p
  let δJ_k : DoubleNullJetData4 :=
    { zeroJetData4 with k22 := δJ₂_p.k22, k23 := δJ₂_p.k23, k33 := δJ₂_p.k33 }
  have hδJ₁_sm : JetSmoothOn4 δJ₁_p :=
    jetSmoothOn4_linStage1Step (-2 * unitKerrKappa b) b hb c hJp_sm
  have hδJ₂_sm : JetSmoothOn4 δJ₂_p := jetSmoothOn4_linStage2Step b hb c hδJ₁_sm
  have hδJk_sm : JetSmoothOn4 δJ_k :=
    ⟨contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const,
     contDiffOn_const, contDiffOn_const, hδJ₂_sm.hk22, hδJ₂_sm.hk23, hδJ₂_sm.hk33,
     contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const,
     contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const⟩
  have hW1 : kerrW1RawPointwise b hb c H22 H23 H33 p₀ = 0 := by
    have heq2 : JetDataEqOn4 (cylH4 0 2) δJ₂_p (addJetData4 δJ₁_p δJ_k) := fun z _ =>
      ⟨by dsimp only [δJ₂_p, linStage2Step, addJetData4, δJ_k, zeroJetData4]; ring,
       by dsimp only [δJ₂_p, linStage2Step, addJetData4, δJ_k, zeroJetData4]; ring,
       by dsimp only [δJ₂_p, linStage2Step, addJetData4, δJ_k, zeroJetData4]; ring,
       by dsimp only [δJ₂_p, linStage2Step, addJetData4, δJ_k, zeroJetData4]; ring,
       by dsimp only [δJ₂_p, linStage2Step, addJetData4, δJ_k, zeroJetData4]; ring,
       by dsimp only [δJ₂_p, linStage2Step, addJetData4, δJ_k, zeroJetData4]; ring,
       by dsimp only [δJ_k, addJetData4, δJ₁_p, linStage1Step]; ring,
       by dsimp only [δJ_k, addJetData4, δJ₁_p, linStage1Step]; ring,
       by dsimp only [δJ_k, addJetData4, δJ₁_p, linStage1Step]; ring,
       by dsimp only [δJ₂_p, linStage2Step, addJetData4, δJ_k, zeroJetData4, δJ₁_p, linStage1Step]; ring,
       by dsimp only [δJ₂_p, linStage2Step, addJetData4, δJ_k, zeroJetData4, δJ₁_p, linStage1Step]; ring,
       by dsimp only [δJ₂_p, linStage2Step, addJetData4, δJ_k, zeroJetData4, δJ₁_p, linStage1Step]; ring,
       by dsimp only [δJ₂_p, linStage2Step, addJetData4, δJ_k, zeroJetData4, δJ₁_p, linStage1Step]; ring,
       by dsimp only [δJ₂_p, linStage2Step, addJetData4, δJ_k, zeroJetData4, δJ₁_p, linStage1Step]; ring,
       by dsimp only [δJ₂_p, linStage2Step, addJetData4, δJ_k, zeroJetData4, δJ₁_p, linStage1Step]; ring,
       by dsimp only [δJ₂_p, linStage2Step, addJetData4, δJ_k, zeroJetData4, δJ₁_p, linStage1Step]; ring,
       by dsimp only [δJ₂_p, linStage2Step, addJetData4, δJ_k, zeroJetData4, δJ₁_p, linStage1Step]; ring,
       by dsimp only [δJ₂_p, linStage2Step, addJetData4, δJ_k, zeroJetData4, δJ₁_p, linStage1Step]; ring,
       by dsimp only [δJ₂_p, linStage2Step, addJetData4, δJ_k, zeroJetData4, δJ₁_p, linStage1Step]; ring⟩
    have hcongr := (linStages_congr_on hopen (fun _ hw => projH4_mem_cylH4.mpr hw)
      (-unitKerrKappa b) b hb c heq2).2.2.2.1 (slicePt4 p₀) (slicePt4_mem_cylH4_of_disk4 hp₀).1
    have hlin3 := (linStages_linear_on_cylH4 (-unitKerrKappa b) b hb c hδJ₁_sm hδJk_sm).2.2.2.2.2.2.1
      (slicePt4 p₀) (slicePt4_mem_cylH4_of_disk4 hp₀).1
    obtain ⟨hb12_p, hb13_p⟩ := xyJetZeroAt_linStage1Step (-2 * unitKerrKappa b) b hb c hp₀
      hJp_sm rfl (XYJetZeroAt.zero 2 p₀)
      (xy22.mul hp₀ ew2 (lift_cd h22))
      (xy23.mul hp₀ ew2 (lift_cd h23))
      (xy33.mul hp₀ ew2 (lift_cd h33))
    obtain ⟨_, h1p_22, h1p_23, h1p_33, h1p_b12, h1p_b13, _⟩ :=
      contDiffOn_cylH4_of_jetSmoothOn4 hδJ₁_sm
    obtain ⟨_, _, _, hst2_f, _⟩ := jetFamilySmoothOn4_unitKerrVacJet b hb c
    let J₂ := (unitKerrVacJet b hb c).toStage2
    obtain ⟨hU2_open, hH2_mem, hg2_cd, hg2_det, _⟩ := unitKerrStage_domain_and_smooth b hb c J₂
      (fun k => (unitKerrVacJet_forall_nat_cd b hb c k).toStage2) rfl
    have hz₀_dom2 : slicePt4 p₀ ∈ jetDoubleNullDomain4 0 2 J₂ :=
      hH2_mem _ (slicePt4_mem_cylH4_of_disk4 hp₀).1 (slicePt4_zero p₀)
    have hw1_1 : (linStage3Step b hb c δJ₁_p).w1 (slicePt4 p₀) = 0 := by
      have hr0 : linRicci4 (jetDoubleNullMetric4 J₂) (linJetMetric4 J₂ δJ₁_p) (slicePt4 p₀) 0 1 = 0 :=
        Jet4ZeroAt.linRicci4 hU2_open hz₀_dom2
          (fun r s => (hg2_cd r s).mono fun _ hw => hw.1) hg2_det
          (fun r s => (contDiffOn_linJetMetric4_of_jetSmoothOn4 hst2_f hδJ₁_sm r s).mono
            fun _ hw => hw.1)
          (fun r s => (jet4ZeroAt_linJetMetric4_of_fields hst2_f hδJ₁_sm
            ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
            (slicePt4_mem_cylH4_of_disk4 hp₀).1 (slicePt4_zero p₀) (m := 1) (by omega)
            ⟨Jet4ZeroAt.zero _ _,
             by rw [hsl_eq]; exact Jet4ZeroAt.of_xyJetZeroAt_projH4 hp₀ hv1 h1p_22
                  (xy22.mul hp₀ ew2 (lift_cd h22)),
             by rw [hsl_eq]; exact Jet4ZeroAt.of_xyJetZeroAt_projH4 hp₀ hv1 h1p_23
                  (xy23.mul hp₀ ew2 (lift_cd h23)),
             by rw [hsl_eq]; exact Jet4ZeroAt.of_xyJetZeroAt_projH4 hp₀ hv1 h1p_33
                  (xy33.mul hp₀ ew2 (lift_cd h33))⟩
            ⟨by rw [hsl_eq]; exact Jet4ZeroAt.of_xyJetZeroAt_projH4 hp₀ hv1 h1p_b12 hb12_p,
             by rw [hsl_eq]; exact Jet4ZeroAt.of_xyJetZeroAt_projH4 hp₀ hv1 h1p_b13 hb13_p,
             Jet4ZeroAt.zero _ _, Jet4ZeroAt.zero _ _, Jet4ZeroAt.zero _ _, Jet4ZeroAt.zero _ _⟩
            ⟨Jet4ZeroAt.zero _ _, Jet4ZeroAt.zero _ _⟩ r s).congr_on hU2_open hz₀_dom2
              fun _ _ => rfl) 0 1
      unfold linStage3Step; dsimp only
      rw [projH4_slicePt4, hr0]; simp [δJ₁_p, linStage1Step, pSubInitJet, zeroJetData4]
    have hk_xy0 : ∀ j : Fin 3, XYJetZeroAt 0 p₀
        (fun z => linStage2RHS b hb c δJ₁_p z j / (-unitKerrKappa b)) := fun j v hv =>
      div_eq_zero_iff.mpr (Or.inl (hrhs_p j v hv))
    have hw1_k : (linStage3Step b hb c δJ_k).w1 (slicePt4 p₀) = 0 := by
      rw [hsl_eq]
      exact ((xyJetZeroAt_linStage3Step_kOnly b hb c hp₀ hδJk_sm
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩).1
        (hk_xy0 0) (hk_xy0 1) (hk_xy0 2)) 1 hv1
    unfold kerrW1RawPointwise
    change (linStage3Step b hb c δJ₂_p).w1 (slicePt4 p₀) = 0
    rw [hcongr.2.2.2.2.2.2.2.2.2.1, hlin3.2.2.2.2.2.2.2.2.2.1]
    dsimp [addJetData4]; rw [hw1_1, hw1_k, add_zero]
  have hBK : ∀ i : Fin 3, kerrBSubKOnlyPointwise b hb c H22 H23 H33 i p₀ = 0 := fun i => by
    have hJK_sm : JetSmoothOn4 (pSubKOnlyJet3 b H22 H23 H33) :=
      jetFamilySmoothOn4_pSubKOnly b (lift_sm h22) (lift_sm h23) (lift_sm h33)
    obtain ⟨_, _, _, _, _, _, hk22_cd, hk23_cd, hk33_cd, _⟩ :=
      contDiffOn_cylH4_of_jetSmoothOn4 hJK_sm
    exact linStage5SymRHS_zero_of_stage3_jet b hb c hp₀ hJK_sm
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      ⟨Jet4ZeroAt.zero _ _, Jet4ZeroAt.zero _ _, Jet4ZeroAt.zero _ _, Jet4ZeroAt.zero _ _⟩
      ⟨Jet4ZeroAt.zero _ _, Jet4ZeroAt.zero _ _,
       by rw [hsl_eq]; exact Jet4ZeroAt.of_xyJetZeroAt_projH4 hp₀ hv1 hk22_cd
            (xy22.mul hp₀ ew1 (lift_cd h22)),
       by rw [hsl_eq]; exact Jet4ZeroAt.of_xyJetZeroAt_projH4 hp₀ hv1 hk23_cd
            (xy23.mul hp₀ ew1 (lift_cd h23)),
       by rw [hsl_eq]; exact Jet4ZeroAt.of_xyJetZeroAt_projH4 hp₀ hv1 hk33_cd
            (xy33.mul hp₀ ew1 (lift_cd h33)),
       Jet4ZeroAt.zero _ _⟩
      ⟨by simp [pSubKOnlyJet3, zeroJetData4, pderiv4_const],
       by simp [pSubKOnlyJet3, zeroJetData4, pderiv4_const],
       by simp [pSubKOnlyJet3, zeroJetData4, pderiv4_const]⟩ i
  exact ⟨hF2, hK, hW1, hBK⟩

private lemma kerrPlanarOps_jet_zero_dirs2_omega (b : ℝ) (hb : |b| < 1) (c : Bool)
    {p₀ : Pt2} (hp₀ : p₀ ∈ stereoDisk2 4)
    {ω_in : Pt2 → ℝ}
    (hω : ContDiff ℝ smoothOrder ω_in)
    (hzω : ∀ l : Fin 6, iterPDeriv (dirs2 l) ω_in p₀ = 0) :
    (∀ i : Fin 3, kerrF2OmegaPointwise b hb c ω_in i p₀ = 0) ∧
    (∀ i : Fin 3, kerrBSubW1Pointwise b hb c ω_in i p₀ = 0) := by
  have hv1 : (1 : ℝ) ∈ Ioo (0 : ℝ) 2 := by norm_num
  have hsl_eq : slicePt4 p₀ = mkVec4 0 1 p₀.1 p₀.2 := rfl
  have lift_sm : ∀ {H : Pt2 → ℝ}, ContDiff ℝ smoothOrder H →
      ContDiff ℝ smoothOrder (Function.uncurry fun (_ : Pt2) (q : Pt2) => H q) :=
    fun hH => hH.comp contDiff_snd
  have lift_cd : ∀ {H : Pt2 → ℝ}, ContDiff ℝ smoothOrder H →
      ContDiffOn ℝ smoothOrder (fun z : Vec4 => H (z 2, z 3)) (cylH4 0 2) :=
    fun hH => (hH.comp (((coordCLM4 2).contDiff).prodMk ((coordCLM4 3).contDiff))).contDiffOn
  have xyω := xyJetZeroAt_of_dirs2_zero hω hzω
  have ewh : ContDiffOn ℝ smoothOrder (fun z => (1 / 2 : ℝ) * kerrExpWeight b (-1 / 2) z) (cylH4 0 2) :=
    contDiffOn_const.mul (contDiff_kerrExpWeight b (-1 / 2)).contDiffOn
  have ew1 : ContDiffOn ℝ smoothOrder (kerrExpWeight b (-1)) (cylH4 0 2) :=
    (contDiff_kerrExpWeight b (-1)).contDiffOn
  have hJω_sm : JetSmoothOn4 (qShearOmegaInitJet b ω_in) :=
    jetFamilySmoothOn4_qShearOmega b (lift_sm hω)
  have hrhs_ω := (linStage2RHS_xyJetZeroAt_of_stage0 (-unitKerrKappa b) b hb c hp₀ hJω_sm rfl
    (m := 0) (xyω.mul hp₀ ewh (lift_cd hω))
    (XYJetZeroAt.zero 2 p₀) (XYJetZeroAt.zero 2 p₀) (XYJetZeroAt.zero 2 p₀)).1 rfl
  refine ⟨fun i => by unfold kerrF2OmegaPointwise; rw [hsl_eq]; exact hrhs_ω i 1 hv1, fun i => ?_⟩
  have hJW_sm : JetSmoothOn4 (pSubW1OnlyJet3 b ω_in) :=
    jetFamilySmoothOn4_pSubW1Only b (lift_sm hω)
  obtain ⟨_, _, _, _, _, _, _, _, _, hw1_cd, _⟩ := contDiffOn_cylH4_of_jetSmoothOn4 hJW_sm
  exact linStage5SymRHS_zero_of_stage3_jet b hb c hp₀ hJW_sm
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    ⟨Jet4ZeroAt.zero _ _, Jet4ZeroAt.zero _ _, Jet4ZeroAt.zero _ _, Jet4ZeroAt.zero _ _⟩
    ⟨Jet4ZeroAt.zero _ _, Jet4ZeroAt.zero _ _,
     Jet4ZeroAt.zero _ _, Jet4ZeroAt.zero _ _, Jet4ZeroAt.zero _ _,
     by rw [hsl_eq]; exact Jet4ZeroAt.of_xyJetZeroAt_projH4 hp₀ hv1 hw1_cd
          (xyω.mul hp₀ ew1 (lift_cd hω))⟩
    ⟨by simp [pSubW1OnlyJet3, zeroJetData4, pderiv4_const],
     by simp [pSubW1OnlyJet3, zeroJetData4, pderiv4_const],
     by simp [pSubW1OnlyJet3, zeroJetData4, pderiv4_const]⟩ i

private def pSubStage3RemJet (b : ℝ) (hb : |b| < 1) (c : Bool) (H22 H23 H33 : Pt2 → ℝ) :
    DoubleNullJetData4 :=
  let δJ₁ := linStage1Step (-2 * unitKerrKappa b) b hb c (pSubInitJet b H22 H23 H33)
  let δJ₂ := linStage2Step b hb c δJ₁
  let δJ₃_full := linStage3Step b hb c δJ₂
  let K0 := kerrKFullPointwise b hb c H22 H23 H33 0
  let K1 := kerrKFullPointwise b hb c H22 H23 H33 1
  let K2 := kerrKFullPointwise b hb c H22 H23 H33 2
  let W1 := kerrW1RawPointwise b hb c H22 H23 H33
  addJetData4 δJ₃_full (smulJetData4 (-1) (addJetData4 (pSubKOnlyJet3 b K0 K1 K2) (pSubW1OnlyJet3 b W1)))

private lemma kerrRSub3_eq_stage5_rem (b : ℝ) (hb : |b| < 1) (c : Bool)
    {p₀ : Pt2} (hp₀ : p₀ ∈ stereoDisk2 4)
    {H22 H23 H33 : Pt2 → ℝ}
    (h22 : ContDiff ℝ smoothOrder H22) (h23 : ContDiff ℝ smoothOrder H23)
    (h33 : ContDiff ℝ smoothOrder H33) (i : Fin 3) :
    JetSmoothOn4 (pSubStage3RemJet b hb c H22 H23 H33) ∧
    kerrRSub3Pointwise b hb c H22 H23 H33 i p₀ =
      linStage5SymRHS b hb c (linStage4Step b hb c (pSubStage3RemJet b hb c H22 H23 H33))
        (slicePt4 p₀) i := by
  have hopen := isOpen_cylH4 0 2
  have lift_sm : ∀ {H : Pt2 → ℝ}, ContDiff ℝ smoothOrder H →
      ContDiff ℝ smoothOrder (Function.uncurry fun (_ : Pt2) (q : Pt2) => H q) :=
    fun hH => hH.comp contDiff_snd
  have hJ0_sm : JetSmoothOn4 (pSubInitJet b H22 H23 H33) :=
    jetFamilySmoothOn4_pSub b (lift_sm h22) (lift_sm h23) (lift_sm h33)
  let δJ₁ := linStage1Step (-2 * unitKerrKappa b) b hb c (pSubInitJet b H22 H23 H33)
  let δJ₂ := linStage2Step b hb c δJ₁
  let δJ₃_full := linStage3Step b hb c δJ₂
  let K0 := kerrKFullPointwise b hb c H22 H23 H33 0
  let K1 := kerrKFullPointwise b hb c H22 H23 H33 1
  let K2 := kerrKFullPointwise b hb c H22 H23 H33 2
  let W1 := kerrW1RawPointwise b hb c H22 H23 H33
  let δJ₃_K := pSubKOnlyJet3 b K0 K1 K2
  let δJ₃_W := pSubW1OnlyJet3 b W1
  have hJ1_sm : JetSmoothOn4 δJ₁ :=
    jetSmoothOn4_linStage1Step (-2 * unitKerrKappa b) b hb c hJ0_sm
  have hJ2_sm : JetSmoothOn4 δJ₂ := jetSmoothOn4_linStage2Step b hb c hJ1_sm
  have hJ3_sm : JetSmoothOn4 δJ₃_full := jetSmoothOn4_linStage3Step b hb c hJ2_sm
  obtain ⟨hops_3, _⟩ := contDiffOn_uncurry_kerrPlanarOps b hb c
  obtain ⟨_, hK_cd_all, hW_cd_all, _, _⟩ := hops_3 (lift_sm h22) (lift_sm h23) (lift_sm h33)
  have hJK_sm : JetSmoothOn4 δJ₃_K :=
    jetFamilySmoothOn4_pSubKOnly_on b
      (F22 := fun _ q => K0 q) (F23 := fun _ q => K1 q) (F33 := fun _ q => K2 q)
      (hK_cd_all 0).1 (hK_cd_all 1).1 (hK_cd_all 2).1
  have hJW_sm : JetSmoothOn4 δJ₃_W :=
    jetFamilySmoothOn4_pSubW1Only_on b (FW := fun _ q => W1 q) hW_cd_all.1
  have hJKW_sm : JetSmoothOn4 (addJetData4 δJ₃_K δJ₃_W) :=
    JetSmoothOn4.add hJK_sm hJW_sm
  have hJrem_sm : JetSmoothOn4 (pSubStage3RemJet b hb c H22 H23 H33) :=
    JetSmoothOn4.add hJ3_sm (JetSmoothOn4.smul (-1) hJKW_sm)
  refine ⟨hJrem_sm, ?_⟩
  have hz₀_cyl := (slicePt4_mem_cylH4_of_disk4 hp₀).1
  have hlin_KW := linStages_linear_on_cylH4 (-unitKerrKappa b) b hb c hJK_sm hJW_sm
  have hlin_m1 := linStages_linear_on_cylH4 (-unitKerrKappa b) b hb c hJKW_sm hJKW_sm
  have hlin_rem := linStages_linear_on_cylH4 (-unitKerrKappa b) b hb c hJ3_sm
    (JetSmoothOn4.smul (-1) hJKW_sm)
  have hcomb : ∀ (A B C D E F : DoubleNullJetData4),
      JetDataEqOn4 (cylH4 0 2) A (addJetData4 B C) →
      JetDataEqOn4 (cylH4 0 2) C (smulJetData4 (-1) D) →
      JetDataEqOn4 (cylH4 0 2) D (addJetData4 E F) →
      JetDataEqOn4 (cylH4 0 2) A (addJetData4 B (smulJetData4 (-1) (addJetData4 E F))) := by
    intro A B C D E F h1 h2 h3 z hz
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19⟩ := h1 z hz
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19⟩ := h2 z hz
    obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19⟩ := h3 z hz
    dsimp only [addJetData4, smulJetData4] at *
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith,
      by linarith, by linarith, by linarith, by linarith, by linarith,
      by linarith, by linarith, by linarith, by linarith, by linarith,
      by linarith, by linarith, by linarith, by linarith⟩
  have hst4_rem : JetDataEqOn4 (cylH4 0 2)
      (linStage4Step b hb c (pSubStage3RemJet b hb c H22 H23 H33))
      (addJetData4 (linStage4Step b hb c δJ₃_full)
        (smulJetData4 (-1) (addJetData4 (linStage4Step b hb c δJ₃_K)
          (linStage4Step b hb c δJ₃_W)))) :=
    hcomb _ _ _ _ _ _ hlin_rem.2.2.2.2.2.2.2.2.1 (hlin_m1.2.2.2.2.2.2.2.2.2.1 (-1))
      hlin_KW.2.2.2.2.2.2.2.2.1
  have hc5 := (linStages_congr_on hopen (fun _ hw => projH4_mem_cylH4.mpr hw)
    (-unitKerrKappa b) b hb c hst4_rem).2.2.2.2.2 (slicePt4 p₀) hz₀_cyl i
  have h4_3 : JetSmoothOn4 (linStage4Step b hb c δJ₃_full) :=
    jetSmoothOn4_linStage4Step b hb c hJ3_sm
  have h4_K : JetSmoothOn4 (linStage4Step b hb c δJ₃_K) :=
    jetSmoothOn4_linStage4Step b hb c hJK_sm
  have h4_W : JetSmoothOn4 (linStage4Step b hb c δJ₃_W) :=
    jetSmoothOn4_linStage4Step b hb c hJW_sm
  have h4_KW : JetSmoothOn4 (addJetData4 (linStage4Step b hb c δJ₃_K) (linStage4Step b hb c δJ₃_W)) :=
    JetSmoothOn4.add h4_K h4_W
  have hl5_1 := (linStages_linear_on_cylH4 (-unitKerrKappa b) b hb c h4_3
    (JetSmoothOn4.smul (-1) h4_KW)).2.2.2.2.2.2.2.2.2.2.1 (slicePt4 p₀) hz₀_cyl i
  have hl5_2 := (linStages_linear_on_cylH4 (-unitKerrKappa b) b hb c h4_KW
    h4_KW).2.2.2.2.2.2.2.2.2.2.2 (-1) (slicePt4 p₀) hz₀_cyl i
  have hl5_3 := (linStages_linear_on_cylH4 (-unitKerrKappa b) b hb c h4_K h4_W).2.2.2.2.2.2.2.2.2.2.1
    (slicePt4 p₀) hz₀_cyl i
  rw [hc5, hl5_1, hl5_2, hl5_3]
  unfold kerrRSub3Pointwise kerrF5Pointwise kerrBSubKOnlyPointwise kerrBSubW1Pointwise
  dsimp only [δJ₃_full, δJ₂, δJ₁, δJ₃_K, δJ₃_W, K0, K1, K2, W1]; ring

private lemma kerrPlanarOps_jet_zero_dirs3_rSub3 (b : ℝ) (hb : |b| < 1) (c : Bool)
    {p₀ : Pt2} (hp₀ : p₀ ∈ stereoDisk2 4)
    {H22 H23 H33 : Pt2 → ℝ}
    (h22 : ContDiff ℝ smoothOrder H22) (h23 : ContDiff ℝ smoothOrder H23)
    (h33 : ContDiff ℝ smoothOrder H33)
    (hz22 : ∀ l : Fin 10, iterPDeriv (dirs3 l) H22 p₀ = 0)
    (hz23 : ∀ l : Fin 10, iterPDeriv (dirs3 l) H23 p₀ = 0)
    (hz33 : ∀ l : Fin 10, iterPDeriv (dirs3 l) H33 p₀ = 0)
    (i : Fin 3) :
    kerrRSub3Pointwise b hb c H22 H23 H33 i p₀ = 0 := by
  have hopen := isOpen_cylH4 0 2
  have hv1 : (1 : ℝ) ∈ Ioo (0 : ℝ) 2 := by norm_num
  have hsl_eq : slicePt4 p₀ = mkVec4 0 1 p₀.1 p₀.2 := rfl
  have lift_sm : ∀ {H : Pt2 → ℝ}, ContDiff ℝ smoothOrder H →
      ContDiff ℝ smoothOrder (Function.uncurry fun (_ : Pt2) (q : Pt2) => H q) :=
    fun hH => hH.comp contDiff_snd
  have lift_cd : ∀ {H : Pt2 → ℝ}, ContDiff ℝ smoothOrder H →
      ContDiffOn ℝ smoothOrder (fun z : Vec4 => H (z 2, z 3)) (cylH4 0 2) :=
    fun hH => (hH.comp (((coordCLM4 2).contDiff).prodMk ((coordCLM4 3).contDiff))).contDiffOn
  have xy22 := xyJetZeroAt_of_dirs3_zero h22 hz22
  have xy23 := xyJetZeroAt_of_dirs3_zero h23 hz23
  have xy33 := xyJetZeroAt_of_dirs3_zero h33 hz33
  have ew1 : ContDiffOn ℝ smoothOrder (kerrExpWeight b (-1)) (cylH4 0 2) :=
    (contDiff_kerrExpWeight b (-1)).contDiffOn
  have ew2 : ContDiffOn ℝ smoothOrder (fun z => unitKerrKappa b * kerrExpWeight b (-2) z) (cylH4 0 2) :=
    contDiffOn_const.mul (contDiff_kerrExpWeight b (-2)).contDiffOn
  have hJ0_sm : JetSmoothOn4 (pSubInitJet b H22 H23 H33) :=
    jetFamilySmoothOn4_pSub b (lift_sm h22) (lift_sm h23) (lift_sm h33)
  let δJ₁ := linStage1Step (-2 * unitKerrKappa b) b hb c (pSubInitJet b H22 H23 H33)
  let δJ₂ := linStage2Step b hb c δJ₁
  let δJ₃_full := linStage3Step b hb c δJ₂
  let K0 := kerrKFullPointwise b hb c H22 H23 H33 0
  let K1 := kerrKFullPointwise b hb c H22 H23 H33 1
  let K2 := kerrKFullPointwise b hb c H22 H23 H33 2
  let W1 := kerrW1RawPointwise b hb c H22 H23 H33
  let δJ₃_K := pSubKOnlyJet3 b K0 K1 K2
  let δJ₃_W := pSubW1OnlyJet3 b W1
  let δJ₃_rem := pSubStage3RemJet b hb c H22 H23 H33
  have hJ1_sm : JetSmoothOn4 δJ₁ :=
    jetSmoothOn4_linStage1Step (-2 * unitKerrKappa b) b hb c hJ0_sm
  have hJ2_sm : JetSmoothOn4 δJ₂ := jetSmoothOn4_linStage2Step b hb c hJ1_sm
  have hJ3_sm : JetSmoothOn4 δJ₃_full := jetSmoothOn4_linStage3Step b hb c hJ2_sm
  obtain ⟨hops_3, _⟩ := contDiffOn_uncurry_kerrPlanarOps b hb c
  obtain ⟨_, hK_cd_all, hW_cd_all, _, _⟩ := hops_3 (lift_sm h22) (lift_sm h23) (lift_sm h33)
  have hJK_sm : JetSmoothOn4 δJ₃_K :=
    jetFamilySmoothOn4_pSubKOnly_on b
      (F22 := fun _ q => K0 q) (F23 := fun _ q => K1 q) (F33 := fun _ q => K2 q)
      (hK_cd_all 0).1 (hK_cd_all 1).1 (hK_cd_all 2).1
  have hJW_sm : JetSmoothOn4 δJ₃_W :=
    jetFamilySmoothOn4_pSubW1Only_on b (FW := fun _ q => W1 q) hW_cd_all.1
  obtain ⟨hJrem_sm, hR_eq⟩ := kerrRSub3_eq_stage5_rem b hb c hp₀ h22 h23 h33 i
  rw [hR_eq]
  have hg22_xy := xy22.mul hp₀ ew2 (lift_cd h22)
  have hg23_xy := xy23.mul hp₀ ew2 (lift_cd h23)
  have hg33_xy := xy33.mul hp₀ ew2 (lift_cd h33)
  obtain ⟨hb12_xy, hb13_xy⟩ := xyJetZeroAt_linStage1Step (-2 * unitKerrKappa b) b hb c hp₀
    hJ0_sm rfl (XYJetZeroAt.zero 3 p₀) hg22_xy hg23_xy hg33_xy
  have hrhs2_xy1 := (linStage2RHS_xyJetZeroAt_of_stage0 (-2 * unitKerrKappa b) b hb c hp₀
    hJ0_sm rfl (m := 1) (XYJetZeroAt.zero 3 p₀) hg22_xy hg23_xy hg33_xy).2 rfl
  obtain ⟨_, hrem_22, hrem_23, hrem_33, hrem_b12, hrem_b13,
    hrem_k22, hrem_k23, hrem_k33, hrem_w1, _⟩ := contDiffOn_cylH4_of_jetSmoothOn4 hJrem_sm
  obtain ⟨_, _, _, _, _, _, h2_k22, h2_k23, h2_k33, _⟩ := contDiffOn_cylH4_of_jetSmoothOn4 hJ2_sm
  obtain ⟨_, _, _, _, _, _, _, _, _, h3_w1, _⟩ := contDiffOn_cylH4_of_jetSmoothOn4 hJ3_sm
  obtain ⟨_, _, _, _, _, _, hK_k22, hK_k23, hK_k33, _⟩ := contDiffOn_cylH4_of_jetSmoothOn4 hJK_sm
  obtain ⟨_, _, _, _, _, _, _, _, _, hW_w1, _⟩ := contDiffOn_cylH4_of_jetSmoothOn4 hJW_sm
  have hk22_xy1 : XYJetZeroAt 1 p₀ δJ₂.k22 := by
    have hrew : δJ₂.k22 = fun z => (-unitKerrKappa b)⁻¹ * linStage2RHS b hb c δJ₁ z 0 := by
      ext z; dsimp [δJ₂, linStage2Step]; ring
    rw [hrew]; exact (hrhs2_xy1 0).const_mul hp₀ (-unitKerrKappa b)⁻¹
      (contDiffOn_linStage2RHS_of_jetSmoothOn4 b hb c hJ1_sm 0)
  have hk23_xy1 : XYJetZeroAt 1 p₀ δJ₂.k23 := by
    have hrew : δJ₂.k23 = fun z => (-unitKerrKappa b)⁻¹ * linStage2RHS b hb c δJ₁ z 1 := by
      ext z; dsimp [δJ₂, linStage2Step]; ring
    rw [hrew]; exact (hrhs2_xy1 1).const_mul hp₀ (-unitKerrKappa b)⁻¹
      (contDiffOn_linStage2RHS_of_jetSmoothOn4 b hb c hJ1_sm 1)
  have hk33_xy1 : XYJetZeroAt 1 p₀ δJ₂.k33 := by
    have hrew : δJ₂.k33 = fun z => (-unitKerrKappa b)⁻¹ * linStage2RHS b hb c δJ₁ z 2 := by
      ext z; dsimp [δJ₂, linStage2Step]; ring
    rw [hrew]; exact (hrhs2_xy1 2).const_mul hp₀ (-unitKerrKappa b)⁻¹
      (contDiffOn_linStage2RHS_of_jetSmoothOn4 b hb c hJ1_sm 2)
  have slice_lift_xy1 : ∀ {f : Vec4 → ℝ}, ContDiffOn ℝ smoothOrder f (cylH4 0 2) →
      XYJetZeroAt 1 p₀ f → XYJetZeroAt 1 p₀ (fun z => f (slicePt4 (z 2, z 3))) := by
    intro f hf hxy
    have hmap : MapsTo (fun z : Vec4 => slicePt4 (z 2, z 3)) (cylH4 0 2) (cylH4 0 2) :=
      fun z hz => (slicePt4_mem_cylH4_of_disk4 (by simpa [stereoDisk2, normSq2] using hz.2)).1
    have hsm_sl : ContDiff ℝ smoothOrder (fun z : Vec4 => slicePt4 (z 2, z 3)) :=
      contDiff_slicePt4.comp (((coordCLM4 2).contDiff).prodMk ((coordCLM4 3).contDiff))
    have hd_sl : ∀ (k : Fin 4), (k = 2 ∨ k = 3) →
        EqOn (fun z => pderiv4 k f (slicePt4 (z 2, z 3)))
          (pderiv4 k (fun z => f (slicePt4 (z 2, z 3)))) (cylH4 0 2) := by
      intro k hk z hz
      have hdf_sl : DifferentiableAt ℝ f (slicePt4 (z 2, z 3)) :=
        (hf.contDiffAt (hopen.mem_nhds (hmap hz))).differentiableAt (by simp [smoothOrder])
      have hd_comp : DifferentiableAt ℝ (fun w => f (slicePt4 (w 2, w 3))) z :=
        hdf_sl.comp z (hsm_sl.differentiable (by simp [smoothOrder]) z)
      have hsh : ∀ s : ℝ, slicePt4 ((z + s • basisVec4 k) 2, (z + s • basisVec4 k) 3) =
          slicePt4 (z 2, z 3) + s • basisVec4 k := by
        intro s; rcases hk with rfl | rfl <;>
          (ext m; fin_cases m <;> simp [slicePt4, basisVec4_apply])
      have hline : HasDerivAt (fun s : ℝ => f (slicePt4 ((z + s • basisVec4 k) 2, (z + s • basisVec4 k) 3)))
          (pderiv4 k f (slicePt4 (z 2, z 3))) 0 := by
        simp_rw [hsh]
        have hfd : HasFDerivAt f (fderiv ℝ f (slicePt4 (z 2, z 3)))
            (slicePt4 (z 2, z 3) + (0 : ℝ) • basisVec4 k) := by simpa using hdf_sl.hasFDerivAt
        exact hfd.comp_hasDerivAt 0 (hasDerivAt_shift_basisVec4 (slicePt4 (z 2, z 3)) k 0)
      exact (pderiv4_eq_of_hasDerivAt hd_comp hline).symm
    refine ⟨fun _ _ => by change f (mkVec4 0 1 p₀.1 p₀.2) = 0; exact hxy.1 1 hv1,
      (XYJetZeroAt.congr_on hp₀ (hd_sl 2 (Or.inl rfl))
        fun _ _ => by change pderiv4 2 f (mkVec4 0 1 p₀.1 p₀.2) = 0; exact hxy.2.1 1 hv1),
      (XYJetZeroAt.congr_on hp₀ (hd_sl 3 (Or.inr rfl))
        fun _ _ => by change pderiv4 3 f (mkVec4 0 1 p₀.1 p₀.2) = 0; exact hxy.2.2 1 hv1)⟩
  have hw1_xy1 : XYJetZeroAt 1 p₀ δJ₃_full.w1 := by
    let δJ_k : DoubleNullJetData4 :=
      { zeroJetData4 with k22 := δJ₂.k22, k23 := δJ₂.k23, k33 := δJ₂.k33 }
    have hδJk_sm : JetSmoothOn4 δJ_k :=
      ⟨contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const,
       contDiffOn_const, contDiffOn_const, hJ2_sm.hk22, hJ2_sm.hk23, hJ2_sm.hk33,
       contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const,
       contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const⟩
    have heq2 : JetDataEqOn4 (cylH4 0 2) δJ₂ (addJetData4 δJ₁ δJ_k) := fun z _ =>
      ⟨by dsimp only [δJ₂, linStage2Step, addJetData4, δJ_k, zeroJetData4]; ring,
       by dsimp only [δJ₂, linStage2Step, addJetData4, δJ_k, zeroJetData4]; ring,
       by dsimp only [δJ₂, linStage2Step, addJetData4, δJ_k, zeroJetData4]; ring,
       by dsimp only [δJ₂, linStage2Step, addJetData4, δJ_k, zeroJetData4]; ring,
       by dsimp only [δJ₂, linStage2Step, addJetData4, δJ_k, zeroJetData4]; ring,
       by dsimp only [δJ₂, linStage2Step, addJetData4, δJ_k, zeroJetData4]; ring,
       by dsimp only [δJ_k, addJetData4, δJ₁, linStage1Step]; ring,
       by dsimp only [δJ_k, addJetData4, δJ₁, linStage1Step]; ring,
       by dsimp only [δJ_k, addJetData4, δJ₁, linStage1Step]; ring,
       by dsimp only [δJ₂, linStage2Step, addJetData4, δJ_k, zeroJetData4, δJ₁, linStage1Step]; ring,
       by dsimp only [δJ₂, linStage2Step, addJetData4, δJ_k, zeroJetData4, δJ₁, linStage1Step]; ring,
       by dsimp only [δJ₂, linStage2Step, addJetData4, δJ_k, zeroJetData4, δJ₁, linStage1Step]; ring,
       by dsimp only [δJ₂, linStage2Step, addJetData4, δJ_k, zeroJetData4, δJ₁, linStage1Step]; ring,
       by dsimp only [δJ₂, linStage2Step, addJetData4, δJ_k, zeroJetData4, δJ₁, linStage1Step]; ring,
       by dsimp only [δJ₂, linStage2Step, addJetData4, δJ_k, zeroJetData4, δJ₁, linStage1Step]; ring,
       by dsimp only [δJ₂, linStage2Step, addJetData4, δJ_k, zeroJetData4, δJ₁, linStage1Step]; ring,
       by dsimp only [δJ₂, linStage2Step, addJetData4, δJ_k, zeroJetData4, δJ₁, linStage1Step]; ring,
       by dsimp only [δJ₂, linStage2Step, addJetData4, δJ_k, zeroJetData4, δJ₁, linStage1Step]; ring,
       by dsimp only [δJ₂, linStage2Step, addJetData4, δJ_k, zeroJetData4, δJ₁, linStage1Step]; ring⟩
    have hcongr := (linStages_congr_on hopen (fun _ hw => projH4_mem_cylH4.mpr hw)
      (-unitKerrKappa b) b hb c heq2).2.2.2.1
    have hlin3 := (linStages_linear_on_cylH4 (-unitKerrKappa b) b hb c hJ1_sm hδJk_sm).2.2.2.2.2.2.1
    have hw1_sum_eq : EqOn (fun z => (linStage3Step b hb c δJ₁).w1 z + (linStage3Step b hb c δJ_k).w1 z)
        δJ₃_full.w1 (cylH4 0 2) := fun z hz =>
      ((hlin3 z hz).2.2.2.2.2.2.2.2.2.1).symm.trans (hcongr z hz).2.2.2.2.2.2.2.2.2.1.symm
    obtain ⟨_, h1_22, h1_23, h1_33, h1_b12, h1_b13, _⟩ := contDiffOn_cylH4_of_jetSmoothOn4 hJ1_sm
    obtain ⟨_, _, _, hst2_f, _⟩ := jetFamilySmoothOn4_unitKerrVacJet b hb c
    let J₂ := (unitKerrVacJet b hb c).toStage2
    obtain ⟨hU2_open, hH2_mem, hg2_cd, hg2_det, _⟩ := unitKerrStage_domain_and_smooth b hb c J₂
      (fun k => (unitKerrVacJet_forall_nat_cd b hb c k).toStage2) rfl
    have hR2_unproj_cd : ContDiffOn ℝ smoothOrder
        (fun z => linRicci4 (jetDoubleNullMetric4 J₂) (linJetMetric4 J₂ δJ₁) z 0 1)
        (jetDoubleNullDomain4 0 2 J₂) :=
      contDiffOn_pull_pt2_zero_on
        ((contDiffOn_uncurry_linRicci4 (W := Set.univ ×ˢ jetDoubleNullDomain4 0 2 J₂)
          (g₀ := jetDoubleNullMetric4 J₂) (g₁ := fun (_ : Pt2) => linJetMetric4 J₂ δJ₁)
          (isOpen_univ.prod hU2_open)
          (fun r s => (hg2_cd r s).comp contDiff_snd.contDiffOn fun _ hq => hq.2.1)
          (fun _ hq => hg2_det _ hq.2)
          (fun r s => (contDiffOn_uncurry_linJetMetric4 (J₀ := J₂) (δJ := fun _ => δJ₁) hst2_f hJ1_sm r s).mono
            fun _ hq => ⟨trivial, hq.2.1⟩)).1 0 1)
    have hR2_p_cd : ContDiffOn ℝ smoothOrder
        (fun z => linRicci4 (jetDoubleNullMetric4 J₂) (linJetMetric4 J₂ δJ₁) (projH4 z) 0 1)
        (cylH4 0 2) :=
      (contDiffOn_stage_linRicci_projH4_of_jetSmoothOn4 b hb c J₂
        (fun k => (unitKerrVacJet_forall_nat_cd b hb c k).toStage2) rfl hst2_f hJ1_sm).1 0 1
    have hw1_1_xy : XYJetZeroAt 1 p₀ (linStage3Step b hb c δJ₁).w1 := by
      have hRp_xy : XYJetZeroAt 1 p₀
          (fun z => linRicci4 (jetDoubleNullMetric4 J₂) (linJetMetric4 J₂ δJ₁) (projH4 z) 0 1) :=
        xyJetZeroAt_one_of_forall_jet4ZeroAt_one fun v hv => by
          let z₀ := mkVec4 0 v p₀.1 p₀.2
          have hz₀_cyl := mkVec4_zero_mem_cylH4 hp₀ hv
          have hz₀_dom := hH2_mem z₀ hz₀_cyl (by simp [z₀])
          exact (Jet4ZeroAt.linRicci4 hU2_open hz₀_dom
            (fun r s => (hg2_cd r s).mono fun _ hw => hw.1) hg2_det
            (fun r s => (contDiffOn_linJetMetric4_of_jetSmoothOn4 hst2_f hJ1_sm r s).mono
              fun _ hw => hw.1)
            (fun r s => (jet4ZeroAt_linJetMetric4_of_fields hst2_f hJ1_sm
              ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hz₀_cyl (by simp [z₀]) (m := 2) (by omega)
              ⟨Jet4ZeroAt.zero _ _,
               Jet4ZeroAt.of_xyJetZeroAt_projH4 hp₀ hv h1_22 hg22_xy,
               Jet4ZeroAt.of_xyJetZeroAt_projH4 hp₀ hv h1_23 hg23_xy,
               Jet4ZeroAt.of_xyJetZeroAt_projH4 hp₀ hv h1_33 hg33_xy⟩
              ⟨Jet4ZeroAt.of_xyJetZeroAt_projH4 hp₀ hv h1_b12 hb12_xy,
               Jet4ZeroAt.of_xyJetZeroAt_projH4 hp₀ hv h1_b13 hb13_xy,
               Jet4ZeroAt.zero _ _, Jet4ZeroAt.zero _ _, Jet4ZeroAt.zero _ _, Jet4ZeroAt.zero _ _⟩
              ⟨Jet4ZeroAt.zero _ _, Jet4ZeroAt.zero _ _⟩ r s).congr_on hU2_open hz₀_dom
                fun _ _ => rfl) 0 1).comp_projH4_one hU2_open hz₀_dom (by simp [z₀]) hR2_unproj_cd
      refine (hRp_xy.const_mul hp₀ ((1 / 2 : ℝ) / (-unitKerrKappa b)) hR2_p_cd).congr_on hp₀
        fun z _ => ?_
      unfold linStage3Step; dsimp only [δJ₁, linStage1Step, pSubInitJet, zeroJetData4]; ring
    have hw1_k_xy : XYJetZeroAt 1 p₀ (linStage3Step b hb c δJ_k).w1 :=
      (xyJetZeroAt_linStage3Step_kOnly b hb c hp₀ hδJk_sm
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩).2
        hk22_xy1 hk23_xy1 hk33_xy1
    have hw1_1_cd := (contDiffOn_cylH4_of_jetSmoothOn4 (jetSmoothOn4_linStage3Step b hb c hJ1_sm)).2.2.2.2.2.2.2.2.2.1
    have hw1_k_cd := (contDiffOn_cylH4_of_jetSmoothOn4 (jetSmoothOn4_linStage3Step b hb c hδJk_sm)).2.2.2.2.2.2.2.2.2.1
    exact (hw1_1_xy.add hp₀ hw1_1_cd hw1_k_cd hw1_k_xy).congr_on hp₀ hw1_sum_eq
  have hK0_eq : ∀ q : Pt2, kerrKFullPointwise b hb c H22 H23 H33 0 q =
      (linStage2Step b hb c (linStage1Step (-2 * unitKerrKappa b) b hb c (pSubInitJet b H22 H23 H33))).k22 (slicePt4 q) :=
    fun _ => rfl
  have hK1_eq : ∀ q : Pt2, kerrKFullPointwise b hb c H22 H23 H33 1 q =
      (linStage2Step b hb c (linStage1Step (-2 * unitKerrKappa b) b hb c (pSubInitJet b H22 H23 H33))).k23 (slicePt4 q) :=
    fun _ => rfl
  have hK2_eq : ∀ q : Pt2, kerrKFullPointwise b hb c H22 H23 H33 2 q =
      (linStage2Step b hb c (linStage1Step (-2 * unitKerrKappa b) b hb c (pSubInitJet b H22 H23 H33))).k33 (slicePt4 q) :=
    fun _ => rfl
  have hW1_eq : ∀ q : Pt2, kerrW1RawPointwise b hb c H22 H23 H33 q =
      (linStage3Step b hb c (linStage2Step b hb c (linStage1Step (-2 * unitKerrKappa b) b hb c (pSubInitJet b H22 H23 H33)))).w1 (slicePt4 q) :=
    fun _ => rfl
  have hsq_sl : ∀ q : Pt2, slicePt4 ((slicePt4 q) 2, (slicePt4 q) 3) = slicePt4 q := fun q => by
    ext m; fin_cases m <;> simp [slicePt4]
  have hk22_rem_j2 : Jet4ZeroAt 2 (slicePt4 p₀) (fun z => δJ₃_rem.k22 (projH4 z)) := by
    refine Jet4ZeroAt.of_xyJetZeroAt_one_and_slice_zero hp₀ hrem_k22 ?_ fun q _ => ?_
    · have hrew : δJ₃_rem.k22 = fun z => δJ₂.k22 z - kerrExpWeight b (-1) z * δJ₂.k22 (slicePt4 (z 2, z 3)) := by
        ext z; dsimp only [δJ₃_rem, pSubStage3RemJet, δJ₃_full, δJ₂, δJ₁, linStage3Step, addJetData4, smulJetData4,
          pSubKOnlyJet3, pSubW1OnlyJet3, zeroJetData4]; rw [hK0_eq]; ring
      rw [hrew]
      exact hk22_xy1.sub hp₀ h2_k22 hK_k22 ((slice_lift_xy1 h2_k22 hk22_xy1).mul hp₀ ew1
        (h2_k22.comp (contDiff_slicePt4.comp (((coordCLM4 2).contDiff).prodMk ((coordCLM4 3).contDiff))).contDiffOn
          fun z hz => (slicePt4_mem_cylH4_of_disk4 (by simpa [stereoDisk2, normSq2] using hz.2)).1))
    · dsimp only [δJ₃_rem, pSubStage3RemJet, δJ₃_full, δJ₂, δJ₁, linStage3Step, addJetData4, smulJetData4,
        pSubKOnlyJet3, pSubW1OnlyJet3, zeroJetData4]
      rw [hK0_eq, kerrExpWeight_slicePt4, hsq_sl]; ring
  have hk23_rem_j2 : Jet4ZeroAt 2 (slicePt4 p₀) (fun z => δJ₃_rem.k23 (projH4 z)) := by
    refine Jet4ZeroAt.of_xyJetZeroAt_one_and_slice_zero hp₀ hrem_k23 ?_ fun q _ => ?_
    · have hrew : δJ₃_rem.k23 = fun z => δJ₂.k23 z - kerrExpWeight b (-1) z * δJ₂.k23 (slicePt4 (z 2, z 3)) := by
        ext z; dsimp only [δJ₃_rem, pSubStage3RemJet, δJ₃_full, δJ₂, δJ₁, linStage3Step, addJetData4, smulJetData4,
          pSubKOnlyJet3, pSubW1OnlyJet3, zeroJetData4]; rw [hK1_eq]; ring
      rw [hrew]
      exact hk23_xy1.sub hp₀ h2_k23 hK_k23 ((slice_lift_xy1 h2_k23 hk23_xy1).mul hp₀ ew1
        (h2_k23.comp (contDiff_slicePt4.comp (((coordCLM4 2).contDiff).prodMk ((coordCLM4 3).contDiff))).contDiffOn
          fun z hz => (slicePt4_mem_cylH4_of_disk4 (by simpa [stereoDisk2, normSq2] using hz.2)).1))
    · dsimp only [δJ₃_rem, pSubStage3RemJet, δJ₃_full, δJ₂, δJ₁, linStage3Step, addJetData4, smulJetData4,
        pSubKOnlyJet3, pSubW1OnlyJet3, zeroJetData4]
      rw [hK1_eq, kerrExpWeight_slicePt4, hsq_sl]; ring
  have hk33_rem_j2 : Jet4ZeroAt 2 (slicePt4 p₀) (fun z => δJ₃_rem.k33 (projH4 z)) := by
    refine Jet4ZeroAt.of_xyJetZeroAt_one_and_slice_zero hp₀ hrem_k33 ?_ fun q _ => ?_
    · have hrew : δJ₃_rem.k33 = fun z => δJ₂.k33 z - kerrExpWeight b (-1) z * δJ₂.k33 (slicePt4 (z 2, z 3)) := by
        ext z; dsimp only [δJ₃_rem, pSubStage3RemJet, δJ₃_full, δJ₂, δJ₁, linStage3Step, addJetData4, smulJetData4,
          pSubKOnlyJet3, pSubW1OnlyJet3, zeroJetData4]; rw [hK2_eq]; ring
      rw [hrew]
      exact hk33_xy1.sub hp₀ h2_k33 hK_k33 ((slice_lift_xy1 h2_k33 hk33_xy1).mul hp₀ ew1
        (h2_k33.comp (contDiff_slicePt4.comp (((coordCLM4 2).contDiff).prodMk ((coordCLM4 3).contDiff))).contDiffOn
          fun z hz => (slicePt4_mem_cylH4_of_disk4 (by simpa [stereoDisk2, normSq2] using hz.2)).1))
    · dsimp only [δJ₃_rem, pSubStage3RemJet, δJ₃_full, δJ₂, δJ₁, linStage3Step, addJetData4, smulJetData4,
        pSubKOnlyJet3, pSubW1OnlyJet3, zeroJetData4]
      rw [hK2_eq, kerrExpWeight_slicePt4, hsq_sl]; ring
  have hw1_rem_j2 : Jet4ZeroAt 2 (slicePt4 p₀) (fun z => δJ₃_rem.w1 (projH4 z)) := by
    refine Jet4ZeroAt.of_xyJetZeroAt_one_and_slice_zero hp₀ hrem_w1 ?_ fun q _ => ?_
    · have hrew : δJ₃_rem.w1 = fun z => δJ₃_full.w1 z - kerrExpWeight b (-1) z * δJ₃_full.w1 (slicePt4 (z 2, z 3)) := by
        ext z; dsimp only [δJ₃_rem, pSubStage3RemJet, δJ₃_full, δJ₂, δJ₁, addJetData4, smulJetData4,
          pSubKOnlyJet3, pSubW1OnlyJet3, zeroJetData4]; rw [hW1_eq]; ring
      rw [hrew]
      exact hw1_xy1.sub hp₀ h3_w1 hW_w1 ((slice_lift_xy1 h3_w1 hw1_xy1).mul hp₀ ew1
        (h3_w1.comp (contDiff_slicePt4.comp (((coordCLM4 2).contDiff).prodMk ((coordCLM4 3).contDiff))).contDiffOn
          fun z hz => (slicePt4_mem_cylH4_of_disk4 (by simpa [stereoDisk2, normSq2] using hz.2)).1))
    · dsimp only [δJ₃_rem, pSubStage3RemJet, δJ₃_full, δJ₂, δJ₁, addJetData4, smulJetData4,
        pSubKOnlyJet3, pSubW1OnlyJet3, zeroJetData4]
      rw [hW1_eq, kerrExpWeight_slicePt4, hsq_sl]; ring
  have h3_Ω : δJ₃_full.Ω₀ = fun _ => 0 := rfl
  have h3_g22 : δJ₃_full.g22 = (pSubInitJet b H22 H23 H33).g22 := rfl
  have h3_g23 : δJ₃_full.g23 = (pSubInitJet b H22 H23 H33).g23 := rfl
  have h3_g33 : δJ₃_full.g33 = (pSubInitJet b H22 H23 H33).g33 := rfl
  have h3_b12 : δJ₃_full.b12 = δJ₁.b12 := rfl
  have h3_b13 : δJ₃_full.b13 = δJ₁.b13 := rfl
  have h3_b22 : δJ₃_full.b22 = fun _ => 0 := rfl
  have h3_b23 : δJ₃_full.b23 = fun _ => 0 := rfl
  have h3_h22 : δJ₃_full.h22 = fun _ => 0 := rfl
  have h3_h23 : δJ₃_full.h23 = fun _ => 0 := rfl
  have h3_h33 : δJ₃_full.h33 = fun _ => 0 := rfl
  have h3_w2 : δJ₃_full.w2 = fun _ => 0 := rfl
  have h3_b32 : δJ₃_full.b32 = fun _ => 0 := rfl
  have h3_b33 : δJ₃_full.b33 = fun _ => 0 := rfl
  have h3_tau3 : δJ₃_full.tau3 = fun _ => 0 := rfl
  have hrem_g_eq : δJ₃_rem.Ω₀ = (fun _ => 0) ∧
      δJ₃_rem.g22 = (pSubInitJet b H22 H23 H33).g22 ∧
      δJ₃_rem.g23 = (pSubInitJet b H22 H23 H33).g23 ∧
      δJ₃_rem.g33 = (pSubInitJet b H22 H23 H33).g33 ∧
      δJ₃_rem.b12 = δJ₁.b12 ∧ δJ₃_rem.b13 = δJ₁.b13 :=
    ⟨by ext z; dsimp only [δJ₃_rem, pSubStage3RemJet, addJetData4, smulJetData4,
          pSubKOnlyJet3, pSubW1OnlyJet3, zeroJetData4]; rw [h3_Ω]; ring,
     by ext z; dsimp only [δJ₃_rem, pSubStage3RemJet, addJetData4, smulJetData4,
          pSubKOnlyJet3, pSubW1OnlyJet3, zeroJetData4]; rw [h3_g22]; ring,
     by ext z; dsimp only [δJ₃_rem, pSubStage3RemJet, addJetData4, smulJetData4,
          pSubKOnlyJet3, pSubW1OnlyJet3, zeroJetData4]; rw [h3_g23]; ring,
     by ext z; dsimp only [δJ₃_rem, pSubStage3RemJet, addJetData4, smulJetData4,
          pSubKOnlyJet3, pSubW1OnlyJet3, zeroJetData4]; rw [h3_g33]; ring,
     by ext z; dsimp only [δJ₃_rem, pSubStage3RemJet, addJetData4, smulJetData4,
          pSubKOnlyJet3, pSubW1OnlyJet3, zeroJetData4]; rw [h3_b12]; ring,
     by ext z; dsimp only [δJ₃_rem, pSubStage3RemJet, addJetData4, smulJetData4,
          pSubKOnlyJet3, pSubW1OnlyJet3, zeroJetData4]; rw [h3_b13]; ring⟩
  exact linStage5SymRHS_zero_of_stage3_jet b hb c hp₀ hJrem_sm
    ⟨by ext z; dsimp only [δJ₃_rem, pSubStage3RemJet, addJetData4, smulJetData4,
          pSubKOnlyJet3, pSubW1OnlyJet3, zeroJetData4]; rw [h3_b22]; ring,
     by ext z; dsimp only [δJ₃_rem, pSubStage3RemJet, addJetData4, smulJetData4,
          pSubKOnlyJet3, pSubW1OnlyJet3, zeroJetData4]; rw [h3_b23]; ring,
     by ext z; dsimp only [δJ₃_rem, pSubStage3RemJet, addJetData4, smulJetData4,
          pSubKOnlyJet3, pSubW1OnlyJet3, zeroJetData4]; rw [h3_h22]; ring,
     by ext z; dsimp only [δJ₃_rem, pSubStage3RemJet, addJetData4, smulJetData4,
          pSubKOnlyJet3, pSubW1OnlyJet3, zeroJetData4]; rw [h3_h23]; ring,
     by ext z; dsimp only [δJ₃_rem, pSubStage3RemJet, addJetData4, smulJetData4,
          pSubKOnlyJet3, pSubW1OnlyJet3, zeroJetData4]; rw [h3_h33]; ring,
     by ext z; dsimp only [δJ₃_rem, pSubStage3RemJet, addJetData4, smulJetData4,
          pSubKOnlyJet3, pSubW1OnlyJet3, zeroJetData4]; rw [h3_w2]; ring,
     by ext z; dsimp only [δJ₃_rem, pSubStage3RemJet, addJetData4, smulJetData4,
          pSubKOnlyJet3, pSubW1OnlyJet3, zeroJetData4]; rw [h3_b32]; ring,
     by ext z; dsimp only [δJ₃_rem, pSubStage3RemJet, addJetData4, smulJetData4,
          pSubKOnlyJet3, pSubW1OnlyJet3, zeroJetData4]; rw [h3_b33]; ring,
     by ext z; dsimp only [δJ₃_rem, pSubStage3RemJet, addJetData4, smulJetData4,
          pSubKOnlyJet3, pSubW1OnlyJet3, zeroJetData4]; rw [h3_tau3]; ring⟩
    ⟨by rw [hrem_g_eq.1]; exact Jet4ZeroAt.zero _ _,
     by rw [hsl_eq]; exact Jet4ZeroAt.of_xyJetZeroAt_projH4 hp₀ hv1 hrem_22
          (hrem_g_eq.2.1 ▸ hg22_xy),
     by rw [hsl_eq]; exact Jet4ZeroAt.of_xyJetZeroAt_projH4 hp₀ hv1 hrem_23
          (hrem_g_eq.2.2.1 ▸ hg23_xy),
     by rw [hsl_eq]; exact Jet4ZeroAt.of_xyJetZeroAt_projH4 hp₀ hv1 hrem_33
          (hrem_g_eq.2.2.2.1 ▸ hg33_xy)⟩
    ⟨by rw [hsl_eq]; exact Jet4ZeroAt.of_xyJetZeroAt_projH4 hp₀ hv1 hrem_b12
          (hrem_g_eq.2.2.2.2.1 ▸ hb12_xy),
     by rw [hsl_eq]; exact Jet4ZeroAt.of_xyJetZeroAt_projH4 hp₀ hv1 hrem_b13
          (hrem_g_eq.2.2.2.2.2 ▸ hb13_xy),
     hk22_rem_j2, hk23_rem_j2, hk33_rem_j2, hw1_rem_j2⟩
    ⟨by rw [hsl_eq, hrem_g_eq.2.1]; exact ((hg22_xy.of_le (by omega : 0 ≤ 3)).pderiv4_one hp₀
          (ew2.mul (lift_cd h22))) 1 hv1,
     by rw [hsl_eq, hrem_g_eq.2.2.1]; exact ((hg23_xy.of_le (by omega : 0 ≤ 3)).pderiv4_one hp₀
          (ew2.mul (lift_cd h23))) 1 hv1,
     by rw [hsl_eq, hrem_g_eq.2.2.2.1]; exact ((hg33_xy.of_le (by omega : 0 ≤ 3)).pderiv4_one hp₀
          (ew2.mul (lift_cd h33))) 1 hv1⟩ i

/-- **All 7 Pointwise Jet-Locality Vanishing Theorems on `stereoDisk2 4`**:
- `dirs2` (`≤ 2`) vanishing at `p₀` annihilates `kerrF2Sym2Pointwise`, `kerrF2OmegaPointwise`,
  `kerrKFullPointwise`, `kerrW1RawPointwise`, `kerrBSubKOnlyPointwise`, and `kerrBSubW1Pointwise`;
- `dirs3` (`≤ 3`) vanishing at `p₀` annihilates `kerrRSub3Pointwise`. -/
theorem kerrPlanarOps_jet_zero (b : ℝ) (hb : |b| < 1) (c : Bool)
    {p₀ : Pt2} (hp₀ : p₀ ∈ stereoDisk2 4) :
    (∀ {H22 H23 H33 : Pt2 → ℝ},
      ContDiff ℝ smoothOrder H22 → ContDiff ℝ smoothOrder H23 → ContDiff ℝ smoothOrder H33 →
      (∀ l : Fin 6, iterPDeriv (dirs2 l) H22 p₀ = 0) →
      (∀ l : Fin 6, iterPDeriv (dirs2 l) H23 p₀ = 0) →
      (∀ l : Fin 6, iterPDeriv (dirs2 l) H33 p₀ = 0) →
      (∀ i : Fin 3, kerrF2Sym2Pointwise b hb c H22 H23 H33 i p₀ = 0) ∧
      (∀ i : Fin 3, kerrKFullPointwise b hb c H22 H23 H33 i p₀ = 0) ∧
      kerrW1RawPointwise b hb c H22 H23 H33 p₀ = 0 ∧
      (∀ i : Fin 3, kerrBSubKOnlyPointwise b hb c H22 H23 H33 i p₀ = 0)) ∧
    (∀ {ω_in : Pt2 → ℝ},
      ContDiff ℝ smoothOrder ω_in →
      (∀ l : Fin 6, iterPDeriv (dirs2 l) ω_in p₀ = 0) →
      (∀ i : Fin 3, kerrF2OmegaPointwise b hb c ω_in i p₀ = 0) ∧
      (∀ i : Fin 3, kerrBSubW1Pointwise b hb c ω_in i p₀ = 0)) ∧
    (∀ {H22 H23 H33 : Pt2 → ℝ},
      ContDiff ℝ smoothOrder H22 → ContDiff ℝ smoothOrder H23 → ContDiff ℝ smoothOrder H33 →
      (∀ l : Fin 10, iterPDeriv (dirs3 l) H22 p₀ = 0) →
      (∀ l : Fin 10, iterPDeriv (dirs3 l) H23 p₀ = 0) →
      (∀ l : Fin 10, iterPDeriv (dirs3 l) H33 p₀ = 0) →
      ∀ i : Fin 3, kerrRSub3Pointwise b hb c H22 H23 H33 i p₀ = 0) :=
  ⟨fun h22 h23 h33 hz22 hz23 hz33 =>
    kerrPlanarOps_jet_zero_dirs2_sym2 b hb c hp₀ h22 h23 h33 hz22 hz23 hz33,
   fun hω hzω =>
    kerrPlanarOps_jet_zero_dirs2_omega b hb c hp₀ hω hzω,
   fun h22 h23 h33 hz22 hz23 hz33 i =>
    kerrPlanarOps_jet_zero_dirs3_rSub3 b hb c hp₀ h22 h23 h33 hz22 hz23 hz33 i⟩

end TruthMines.SubextremalKerrHorizonGluing
