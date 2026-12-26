module

public import TruthMines.Results.RotatingDegenerateHawkingRigidity.BoostedCollarClosure
public import TruthMines.Results.RotatingDegenerateHawkingRigidity.HorizonIntrinsicAxisymmetry

/-!
# Step 1C-1: Pole-free transverse null geodesic shooting and the affine Gaussian null chart

Builds on `exists_hollands_ishibashi_resliced_section` (`HorizonIntrinsicAxisymmetry.lean`):
1. **Part 1**: Explicit pole-free transverse null section field `sectionTransverseNull4` along the
   resliced zero-surface-gravity cross-section `ι_HI` and smooth two-sided affine null geodesic
   map `Ψ_aff : ℝ → Vec3 → Vec4` on `Ioo (-r_aff0) r_aff0 ×ˢ shellO_S2`.
2. **Part 2**: Equal-area meridian coordinate `y_of_s` / `s_of_y`, horizon scale `R_0_sq = 2 a₀²`
   (`a₀ > 0`), and corotating affine Gaussian null pullback metric `G_aff`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Filter Finset Function intervalIntegral Matrix MeasureTheory Metric Set
open scoped ContDiff Real Topology

open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.RotatingDegenerateHawkingRigidity

/-! ### Part 1: Pole-Free Transverse Null Section Field and Affine Null Geodesic Shooting -/

/-- Explicit radially-constant (`x ↦ radProjS2 x`) pole-free transverse null vector field along a
horizon section `ι' : Vec3 → Vec4`, calibrated so that at every `p ∈ unitSphere2`:
* `quadForm4 (g (ι' p)) (sectionTransverseNull4 g T f_H ι' p) = 0`,
* `bilinForm4 (g (ι' p)) (sectionGeneratorVec4 g T ι' p) (sectionTransverseNull4 g T f_H ι' p) = 1`,
* `bilinForm4 (g (ι' p)) (sectionTransverseNull4 g T f_H ι' p) (fderiv ℝ ι' p u) = 0` for all
  `u ∈ T_p S²` (`⟨p, u⟩ = 0`). -/
def sectionTransverseNull4 (g : Sym2Field4) (T : VecField4) (f_H : Vec4 → ℝ)
    (ι' : Vec3 → Vec4) (x : Vec3) : Vec4 :=
  let p : Vec3 := radProjS2 x
  let n_p : Vec4 := sectionGeneratorVec4 g T ι' p
  let c_p : ℝ := sectionCollinearityFactor3 g T f_H ι' p
  let W_0 : Vec4 := c_p⁻¹ • horizonTransverseGrad4 f_H (ι' p)
  let W_1 : Vec4 := sectionGeneratorVec4 g (fun _ => W_0) ι' p
  W_1 - ((1 / 2 : ℝ) * quadForm4 (g (ι' p)) W_1) • n_p

lemma sectionTransverseNull4_radProjS2 (g : Sym2Field4) (T : VecField4) (f_H : Vec4 → ℝ)
    (ι' : Vec3 → Vec4) {x : Vec3} (hx : x ≠ 0) :
    sectionTransverseNull4 g T f_H ι' (radProjS2 x) =
      sectionTransverseNull4 g T f_H ι' x := by
  have hp_S2 : radProjS2 x ∈ unitSphere2 := radProjS2_mem_unitSphere2 hx
  unfold sectionTransverseNull4
  dsimp only
  rw [radProjS2_eq_self hp_S2]

lemma sectionTransverseNull4_properties
    {g : Sym2Field4} {T : VecField4} {ΦT : ℝ → Vec4 → Vec4}
    {Ω H : Set Vec4} {f_H : Vec4 → ℝ} {ι : Vec3 → Vec4}
    (hData : RotatingMeanDegenerateHorizonData4 g T ΦT Ω H f_H ι) :
    ContDiffOn ℝ (⊤ : ℕ∞) (sectionTransverseNull4 g T f_H ι) shellO_S2 ∧
    (∀ x ∈ shellO_S2,
      sectionTransverseNull4 g T f_H ι (radProjS2 x) =
        sectionTransverseNull4 g T f_H ι x) ∧
    (∀ p ∈ unitSphere2,
      quadForm4 (g (ι p)) (sectionTransverseNull4 g T f_H ι p) = 0 ∧
      bilinForm4 (g (ι p)) (sectionGeneratorVec4 g T ι p)
        (sectionTransverseNull4 g T f_H ι p) = 1 ∧
      ∀ u : Vec3, @inner ℝ Vec3 _ p u = 0 →
        bilinForm4 (g (ι p)) (sectionTransverseNull4 g T f_H ι p)
          (fderiv ℝ ι p u) = 0) := by
  have hOpen_Ω := hData.vacuum.isOpen_domain
  have hnz_sh : ∀ x ∈ shellO_S2, x ≠ 0 := fun _ hx => norm_ne_zero_iff.mp (by linarith [hx.1])
  have hrad_sm : ContDiffOn ℝ (⊤ : ℕ∞) radProjS2 shellO_S2 := contDiffOn_radProjS2 hnz_sh
  have hrad_maps_S2 : MapsTo radProjS2 shellO_S2 unitSphere2 :=
    fun x hx => radProjS2_mem_unitSphere2 (hnz_sh x hx)
  have hcol : ∀ q ∈ unitSphere2,
      ∃ c : ℝ, c ≠ 0 ∧ sectionGeneratorVec4 g T ι q = c • lorentzGrad4 g f_H (ι q) :=
    fun _ hq => (sectionGeneratorVec4_collinear_with_lorentzGrad4_and_null hData hq).1
  have hsg := sectionGeneratorAccel4_and_surfaceGravity_of_collinear hData
    hData.smooth_section hData.section_mapsTo hData.section_spacelike
    hData.slicing_transverse hcol
  rcases hsg.1 with ⟨W_reg, _hOpen_W, hS2_W, hc_ne_W, hc_sm_W, _⟩
  have hsg_pt := hsg.2
  -- Smoothness of all constituent building blocks on shellO_S2 via p = radProjS2 x
  have hιp_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : Vec3 => ι (radProjS2 x)) shellO_S2 :=
    hData.smooth_section.comp_contDiffOn hrad_sm
  have hιp_reg : MapsTo (fun x : Vec3 => ι (radProjS2 x)) shellO_S2 (horizonRegDomain4 Ω f_H) :=
    fun x hx => horizon_subset_horizonRegDomain4 hData (hData.section_mapsTo (hrad_maps_S2 hx))
  have hιp_Ω : MapsTo (fun x : Vec3 => ι (radProjS2 x)) shellO_S2 Ω :=
    fun x hx => (hιp_reg hx).1
  have hcp_sm : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x : Vec3 => sectionCollinearityFactor3 g T f_H ι (radProjS2 x)) shellO_S2 :=
    hc_sm_W.comp hrad_sm (fun _ hx => hS2_W (hrad_maps_S2 hx))
  have hcp_ne : ∀ x ∈ shellO_S2, sectionCollinearityFactor3 g T f_H ι (radProjS2 x) ≠ 0 :=
    fun x hx => hc_ne_W _ (hS2_W (hrad_maps_S2 hx))
  have hW0_sm : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x : Vec3 =>
        (sectionCollinearityFactor3 g T f_H ι (radProjS2 x))⁻¹ •
          horizonTransverseGrad4 f_H (ι (radProjS2 x))) shellO_S2 :=
    (hcp_sm.inv hcp_ne).smul
      ((contDiffOn_horizonTransverseGrad4 hOpen_Ω hData.smooth_fH).comp hιp_sm hιp_reg)
  have hfd_ι_sm : ∀ v : Vec3 → Vec3, ContDiffOn ℝ (⊤ : ℕ∞) v shellO_S2 →
      ContDiffOn ℝ (⊤ : ℕ∞) (fun x : Vec3 => fderiv ℝ ι (radProjS2 x) (v x)) shellO_S2 := by
    intro v hv_sm
    exact ((hData.smooth_section.contDiff_fderiv_apply (by simp)).comp_contDiffOn
      (hrad_sm.prodMk hv_sm))
  have hP_sm : ∀ j : Fin 3,
      ContDiffOn ℝ (⊤ : ℕ∞)
        (fun x : Vec3 => sphereTangentProj3 (radProjS2 x) (basisVec3 j)) shellO_S2 :=
    fun j => (contDiff_sphereTangentProj3 j).comp_contDiffOn hrad_sm
  have hg_ιp_sm : ∀ μ ν : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun x : Vec3 => g (ι (radProjS2 x)) μ ν) shellO_S2 :=
    fun μ ν => (hData.vacuum.smooth μ ν).comp hιp_sm hιp_Ω
  have hbilin_sm : ∀ {U₁ U₂ : Vec3 → Vec4},
      ContDiffOn ℝ (⊤ : ℕ∞) U₁ shellO_S2 → ContDiffOn ℝ (⊤ : ℕ∞) U₂ shellO_S2 →
      ContDiffOn ℝ (⊤ : ℕ∞)
        (fun x : Vec3 => bilinForm4 (g (ι (radProjS2 x))) (U₁ x) (U₂ x)) shellO_S2 := by
    intro U₁ U₂ h1 h2
    unfold bilinForm4
    refine ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ => ?_
    exact ((hg_ιp_sm μ ν).mul
      ((contDiffOn_const (c := EuclideanSpace.proj (𝕜 := ℝ) μ)).clm_apply h1)).mul
      ((contDiffOn_const (c := EuclideanSpace.proj (𝕜 := ℝ) ν)).clm_apply h2)
  have hG_sm : ∀ i j : Fin 3,
      ContDiffOn ℝ (⊤ : ℕ∞)
        (fun x : Vec3 => sectionGramMat3 g ι (radProjS2 x) i j) shellO_S2 := by
    intro i j
    unfold sectionGramMat3
    have hqi : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : Vec3 => (radProjS2 x) i) shellO_S2 :=
      (contDiffOn_const (c := EuclideanSpace.proj (𝕜 := ℝ) i)).clm_apply hrad_sm
    have hqj : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : Vec3 => (radProjS2 x) j) shellO_S2 :=
      (contDiffOn_const (c := EuclideanSpace.proj (𝕜 := ℝ) j)).clm_apply hrad_sm
    exact (hqi.mul hqj).add (hbilin_sm (hfd_ι_sm _ (hP_sm i)) (hfd_ι_sm _ (hP_sm j)))
  have hmat3_det_sm : ∀ {M : Vec3 → Matrix (Fin 3) (Fin 3) ℝ},
      (∀ i j : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => M x i j) shellO_S2) →
      ContDiffOn ℝ (⊤ : ℕ∞) (fun x => (M x).det) shellO_S2 := by
    intro M hM
    have hfn : (fun x : Vec3 => (M x).det) =
        fun x =>
          M x 0 0 * (M x 1 1 * M x 2 2 - M x 1 2 * M x 2 1) -
          M x 0 1 * (M x 1 0 * M x 2 2 - M x 1 2 * M x 2 0) +
          M x 0 2 * (M x 1 0 * M x 2 1 - M x 1 1 * M x 2 0) := by
      ext x; rw [Matrix.det_fin_three]; ring
    rw [hfn]
    exact (((hM 0 0).mul (((hM 1 1).mul (hM 2 2)).sub ((hM 1 2).mul (hM 2 1)))).sub
      ((hM 0 1).mul (((hM 1 0).mul (hM 2 2)).sub ((hM 1 2).mul (hM 2 0))))).add
      ((hM 0 2).mul (((hM 1 0).mul (hM 2 1)).sub ((hM 1 1).mul (hM 2 0))))
  have hG_det_sm : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x : Vec3 => (sectionGramMat3 g ι (radProjS2 x)).det) shellO_S2 :=
    hmat3_det_sm hG_sm
  have hG_det_ne : ∀ x ∈ shellO_S2, (sectionGramMat3 g ι (radProjS2 x)).det ≠ 0 := by
    intro x hx
    have hp := hrad_maps_S2 hx
    have hLor := hData.vacuum.lorentzian (ι (radProjS2 x)) (hData.section_mapsTo_domain hp)
    exact (sectionGramMat3_det_pos hp hLor.isSymm (hData.section_spacelike _ hp)).ne'
  have hGinv_sm : ∀ i j : Fin 3,
      ContDiffOn ℝ (⊤ : ℕ∞)
        (fun x : Vec3 => (sectionGramMat3 g ι (radProjS2 x))⁻¹ i j) shellO_S2 := by
    intro i j
    have hadj_sm : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun x : Vec3 => (sectionGramMat3 g ι (radProjS2 x)).adjugate i j) shellO_S2 := by
      have hfn : (fun x : Vec3 => (sectionGramMat3 g ι (radProjS2 x)).adjugate i j) =
          fun x => ((sectionGramMat3 g ι (radProjS2 x)).updateRow j (Pi.single i 1)).det := by
        ext x; rw [Matrix.adjugate_apply]
      rw [hfn]
      refine hmat3_det_sm fun r c => ?_
      by_cases hr : r = j
      · subst hr
        have hu : (fun x : Vec3 =>
            (sectionGramMat3 g ι (radProjS2 x)).updateRow r (Pi.single i 1) r c) =
            fun _ => (Pi.single i (1 : ℝ) : Fin 3 → ℝ) c := by ext x; simp
        rw [hu]; exact contDiffOn_const
      · have hu : (fun x : Vec3 =>
            (sectionGramMat3 g ι (radProjS2 x)).updateRow j (Pi.single i 1) r c) =
            fun x => sectionGramMat3 g ι (radProjS2 x) r c := by ext x; simp [hr]
        rw [hu]; exact hG_sm r c
    refine (hadj_sm.div hG_det_sm hG_det_ne).congr ?_
    intro x _
    change (sectionGramMat3 g ι (radProjS2 x))⁻¹ i j =
      (sectionGramMat3 g ι (radProjS2 x)).adjugate i j / (sectionGramMat3 g ι (radProjS2 x)).det
    rw [Matrix.inv_def]
    simp [Ring.inverse_eq_inv', div_eq_inv_mul]
  have hTp_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : Vec3 => T (ι (radProjS2 x))) shellO_S2 :=
    hData.smooth_T.comp hιp_sm hιp_Ω
  have hgen_of_vec_sm : ∀ {V : Vec3 → Vec4}, ContDiffOn ℝ (⊤ : ℕ∞) V shellO_S2 →
      ContDiffOn ℝ (⊤ : ℕ∞)
        (fun x : Vec3 => sectionGeneratorVec4 g (fun _ => V x) ι (radProjS2 x)) shellO_S2 := by
    intro V hV_sm
    unfold sectionGeneratorVec4 sectionShiftVec4 sectionShiftParam3
    dsimp only
    refine hV_sm.sub (hfd_ι_sm _ ?_)
    refine ContDiffOn.sum fun i _ => ?_
    refine (ContDiffOn.sum fun j _ => (hGinv_sm i j).mul
      (hbilin_sm hV_sm (hfd_ι_sm _ (hP_sm j)))).smul (hP_sm i)
  have hnp_sm : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x : Vec3 => sectionGeneratorVec4 g T ι (radProjS2 x)) shellO_S2 := by
    have hfn : (fun x : Vec3 => sectionGeneratorVec4 g T ι (radProjS2 x)) =
        fun x => sectionGeneratorVec4 g (fun _ => T (ι (radProjS2 x))) ι (radProjS2 x) := by
      ext x; rfl
    rw [hfn]; exact hgen_of_vec_sm hTp_sm
  have hW1_sm : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x : Vec3 =>
        let p := radProjS2 x
        let c_p := sectionCollinearityFactor3 g T f_H ι p
        let W_0 := c_p⁻¹ • horizonTransverseGrad4 f_H (ι p)
        sectionGeneratorVec4 g (fun _ => W_0) ι p) shellO_S2 :=
    hgen_of_vec_sm hW0_sm
  have hL0_sm : ContDiffOn ℝ (⊤ : ℕ∞) (sectionTransverseNull4 g T f_H ι) shellO_S2 := by
    unfold sectionTransverseNull4
    have hq_sm : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun x : Vec3 =>
          let p := radProjS2 x
          let c_p := sectionCollinearityFactor3 g T f_H ι p
          let W_0 := c_p⁻¹ • horizonTransverseGrad4 f_H (ι p)
          let W_1 := sectionGeneratorVec4 g (fun _ => W_0) ι p
          (1 / 2 : ℝ) * quadForm4 (g (ι p)) W_1) shellO_S2 :=
      contDiffOn_const.mul (hbilin_sm hW1_sm hW1_sm)
    exact hW1_sm.sub (hq_sm.smul hnp_sm)
  refine ⟨hL0_sm, fun x hx => sectionTransverseNull4_radProjS2 g T f_H ι (hnz_sh x hx), ?_⟩
  intro p hp
  have hp_H : ι p ∈ H := hData.section_mapsTo hp
  have hp_reg : ι p ∈ horizonRegDomain4 Ω f_H := horizon_subset_horizonRegDomain4 hData hp_H
  have hp_Ω : ι p ∈ Ω := hp_reg.1
  have hLor := hData.vacuum.lorentzian (ι p) hp_Ω
  unfold sectionTransverseNull4
  dsimp only
  rw [radProjS2_eq_self hp]
  set n_p : Vec4 := sectionGeneratorVec4 g T ι p
  set c_p : ℝ := sectionCollinearityFactor3 g T f_H ι p
  set W_0 : Vec4 := c_p⁻¹ • horizonTransverseGrad4 f_H (ι p)
  set W_1 : Vec4 := sectionGeneratorVec4 g (fun _ => W_0) ι p
  have hc_ne : c_p ≠ 0 := (hsg_pt p hp).1
  have hn_col : n_p = c_p • lorentzGrad4 g f_H (ι p) := (hsg_pt p hp).2.1
  have hn_null : bilinForm4 (g (ι p)) n_p n_p = 0 :=
    (sectionGeneratorVec4_collinear_with_lorentzGrad4_and_null hData hp).2
  have hn_orth : ∀ u : Vec3, @inner ℝ Vec3 _ p u = 0 →
      bilinForm4 (g (ι p)) n_p (fderiv ℝ ι p u) = 0 :=
    (sectionGeneratorVec4_orthog_and_ne_zero hp hLor.isSymm
      (hData.section_spacelike p hp) (hData.slicing_transverse p hp)).2.1
  have h_n_W0 : bilinForm4 (g (ι p)) n_p W_0 = 1 := by
    dsimp only [W_0]
    rw [hn_col, bilinForm4_smul_left, bilinForm4_smul_right,
        bilinForm4_lorentzGrad4_horizonTransverseGrad4 hData.vacuum.lorentzian hp_reg,
        mul_one, mul_inv_cancel₀ hc_ne]
  have hW0_trans : W_0 ∉ (fderiv ℝ ι p) '' {u : Vec3 | @inner ℝ Vec3 _ p u = 0} := by
    rintro ⟨u, (hpu : @inner ℝ Vec3 _ p u = 0), hW0_eq⟩
    have h0 : bilinForm4 (g (ι p)) n_p W_0 = 0 := by
      rw [← hW0_eq]; exact hn_orth u hpu
    linarith [h_n_W0, h0]
  have hW1_orth_all := sectionGeneratorVec4_orthog_and_ne_zero (T := fun _ => W_0)
    hp hLor.isSymm (hData.section_spacelike p hp) hW0_trans
  have huW_tan : @inner ℝ Vec3 _ p (sectionShiftParam3 g (fun _ => W_0) ι p) = 0 :=
    hW1_orth_all.1
  have hW1_orth : ∀ u : Vec3, @inner ℝ Vec3 _ p u = 0 →
      bilinForm4 (g (ι p)) W_1 (fderiv ℝ ι p u) = 0 := hW1_orth_all.2.1
  have h_n_W1 : bilinForm4 (g (ι p)) n_p W_1 = 1 := by
    change bilinForm4 (g (ι p)) n_p (W_0 - fderiv ℝ ι p (sectionShiftParam3 g (fun _ => W_0) ι p)) = 1
    rw [sub_eq_add_neg, bilinForm4_add_right, ← map_neg,
        hn_orth _ (by rw [inner_neg_right, huW_tan, neg_zero]), add_zero, h_n_W0]
  let α_q : ℝ := (1 / 2 : ℝ) * quadForm4 (g (ι p)) W_1
  have hL_orth : ∀ u : Vec3, @inner ℝ Vec3 _ p u = 0 →
      bilinForm4 (g (ι p)) (W_1 - α_q • n_p) (fderiv ℝ ι p u) = 0 := by
    intro u hpu
    rw [bilinForm4_sub_left, hW1_orth u hpu, bilinForm4_smul_left, hn_orth u hpu,
        mul_zero, sub_zero]
  have hL_pair : bilinForm4 (g (ι p)) n_p (W_1 - α_q • n_p) = 1 := by
    rw [sub_eq_add_neg, bilinForm4_add_right, ← neg_smul, bilinForm4_smul_right,
        hn_null, mul_zero, add_zero, h_n_W1]
  have hL_null : quadForm4 (g (ι p)) (W_1 - α_q • n_p) = 0 := by
    unfold quadForm4
    rw [bilinForm4_sub_left, sub_eq_add_neg W_1, bilinForm4_add_right, bilinForm4_add_right,
        ← neg_smul, bilinForm4_smul_left, bilinForm4_smul_left,
        bilinForm4_smul_right, bilinForm4_smul_right,
        hn_null, h_n_W1, bilinForm4_symm hLor.isSymm W_1 n_p, h_n_W1]
    dsimp only [α_q, quadForm4]
    ring
  exact ⟨hL_null, hL_pair, hL_orth⟩

private abbrev Phase8 := EuclideanSpace ℝ (Fin 8)

private def mkPhase8 (x w : Vec4) : Phase8 :=
  (WithLp.equiv 2 (Fin 8 → ℝ)).symm fun k =>
    if hk : k.1 < 4 then x ⟨k.1, hk⟩ else w ⟨k.1 - 4, by omega⟩

private def phase8Pos (P : Phase8) : Vec4 :=
  (WithLp.equiv 2 (Fin 4 → ℝ)).symm fun μ => P ⟨μ.1, by omega⟩

private def phase8Vel (P : Phase8) : Vec4 :=
  (WithLp.equiv 2 (Fin 4 → ℝ)).symm fun μ => P ⟨μ.1 + 4, by omega⟩

private lemma phase8Pos_mkPhase8 (x w : Vec4) : phase8Pos (mkPhase8 x w) = x := by
  ext μ
  change (if hk : μ.1 < 4 then x ⟨μ.1, hk⟩ else w ⟨μ.1 - 4, _⟩) = x μ
  simp [μ.2]

private lemma phase8Vel_mkPhase8 (x w : Vec4) : phase8Vel (mkPhase8 x w) = w := by
  ext μ
  have hnot : ¬ (μ.1 + 4 < 4) := by omega
  change (if hk : μ.1 + 4 < 4 then x ⟨μ.1 + 4, hk⟩ else w ⟨(μ.1 + 4) - 4, _⟩) = w μ
  rw [dite_eq_right_iff.mpr fun h => (hnot h).elim]
  have hidx : (⟨(μ.1 + 4) - 4, by omega⟩ : Fin 4) = μ := by ext; simp
  rw [hidx]

private lemma contDiff_phase8Pos : ContDiff ℝ (⊤ : ℕ∞) phase8Pos := by
  rw [contDiff_euclidean]
  intro μ
  have hfn : (fun P : Phase8 => (phase8Pos P).ofLp μ) =
      fun P : Phase8 => P ⟨μ.1, by omega⟩ := by ext P; rfl
  rw [hfn]
  exact (EuclideanSpace.proj (𝕜 := ℝ) (⟨μ.1, by omega⟩ : Fin 8)).contDiff

private lemma contDiff_phase8Vel : ContDiff ℝ (⊤ : ℕ∞) phase8Vel := by
  rw [contDiff_euclidean]
  intro μ
  have hfn : (fun P : Phase8 => (phase8Vel P).ofLp μ) =
      fun P : Phase8 => P ⟨μ.1 + 4, by omega⟩ := by ext P; rfl
  rw [hfn]
  exact (EuclideanSpace.proj (𝕜 := ℝ) (⟨μ.1 + 4, by omega⟩ : Fin 8)).contDiff

private lemma contDiffOn_mkPhase8 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {f₁ f₂ : E → Vec4}
    (h₁ : ContDiffOn ℝ (⊤ : ℕ∞) f₁ S) (h₂ : ContDiffOn ℝ (⊤ : ℕ∞) f₂ S) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z => mkPhase8 (f₁ z) (f₂ z)) S := by
  rw [contDiffOn_euclidean]
  intro k
  by_cases hk : k.1 < 4
  · have hfn : (fun z => (mkPhase8 (f₁ z) (f₂ z)).ofLp k) =
        fun z => (f₁ z).ofLp ⟨k.1, hk⟩ := by
      ext z; change (if h : k.1 < 4 then _ else _) = _; simp [hk]
    rw [hfn]
    exact (contDiffOn_const (c := EuclideanSpace.proj (𝕜 := ℝ) (⟨k.1, hk⟩ : Fin 4))).clm_apply h₁
  · have hfn : (fun z => (mkPhase8 (f₁ z) (f₂ z)).ofLp k) =
        fun z => (f₂ z).ofLp ⟨k.1 - 4, by omega⟩ := by
      ext z; change (if h : k.1 < 4 then _ else _) = _; simp [hk]
    rw [hfn]
    exact (contDiffOn_const
      (c := EuclideanSpace.proj (𝕜 := ℝ) (⟨k.1 - 4, by omega⟩ : Fin 4))).clm_apply h₂

/-- Two-sided `C^∞` affine null geodesic shooting `(Ψ_aff, V_aff)` from `(ι, sectionTransverseNull4)`
on `Ioo (-r_aff0) r_aff0 ×ˢ shellO_S2`, radially homogeneous in `x ∈ shellO_S2` (`x ↦ radProjS2 x`),
mapping into `Ω`, and satisfying `∇_{V_aff} V_aff = 0` and `g(V_aff, V_aff) = 0` everywhere. -/
lemma exists_affine_null_geodesic_map
    {g : Sym2Field4} {T : VecField4} {ΦT : ℝ → Vec4 → Vec4}
    {Ω H : Set Vec4} {f_H : Vec4 → ℝ} {ι : Vec3 → Vec4}
    (hData : RotatingMeanDegenerateHorizonData4 g T ΦT Ω H f_H ι) :
    let L₀_sec := sectionTransverseNull4 g T f_H ι
    ∃ (r_aff0 : ℝ) (Ψ_aff V_aff : ℝ → Vec3 → Vec4),
      0 < r_aff0 ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry Ψ_aff) (Ioo (-r_aff0) r_aff0 ×ˢ shellO_S2) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry V_aff) (Ioo (-r_aff0) r_aff0 ×ˢ shellO_S2) ∧
      (∀ r ∈ Ioo (-r_aff0) r_aff0, ∀ x ∈ shellO_S2, Ψ_aff r x ∈ Ω) ∧
      (∀ r ∈ Ioo (-r_aff0) r_aff0, ∀ x ∈ shellO_S2,
        Ψ_aff r (radProjS2 x) = Ψ_aff r x ∧ V_aff r (radProjS2 x) = V_aff r x) ∧
      (∀ p ∈ unitSphere2, Ψ_aff 0 p = ι p ∧ V_aff 0 p = L₀_sec p) ∧
      (∀ r ∈ Ioo (-r_aff0) r_aff0, ∀ x ∈ shellO_S2,
        HasDerivAt (fun s => Ψ_aff s x) (V_aff r x) r ∧
        ∀ σ : Fin 4,
          HasDerivAt (fun s => V_aff s x σ)
            (-(∑ μ : Fin 4, ∑ ν : Fin 4,
              christoffel4 g (Ψ_aff r x) σ μ ν * V_aff r x μ * V_aff r x ν)) r) ∧
      (∀ r ∈ Ioo (-r_aff0) r_aff0, ∀ x ∈ shellO_S2,
        quadForm4 (g (Ψ_aff r x)) (V_aff r x) = 0) := by
  intro L₀_sec
  have hOpen_Ω := hData.vacuum.isOpen_domain
  have hL0 := sectionTransverseNull4_properties hData
  have hnz_sh : ∀ x ∈ shellO_S2, x ≠ 0 := fun _ hx => norm_ne_zero_iff.mp (by linarith [hx.1])
  have hrad_sm : ContDiffOn ℝ (⊤ : ℕ∞) radProjS2 shellO_S2 := contDiffOn_radProjS2 hnz_sh
  have hrad_S2 : MapsTo radProjS2 shellO_S2 unitSphere2 :=
    fun x hx => radProjS2_mem_unitSphere2 (hnz_sh x hx)
  let Ω_P : Set Phase8 := phase8Pos ⁻¹' Ω
  have hOpen_ΩP : IsOpen Ω_P := hOpen_Ω.preimage contDiff_phase8Pos.continuous
  let accVec4 : Phase8 → Vec4 := fun P =>
    (WithLp.equiv 2 (Fin 4 → ℝ)).symm fun σ =>
      -(∑ μ : Fin 4, ∑ ν : Fin 4,
        christoffel4 g (phase8Pos P) σ μ ν * (phase8Vel P) μ * (phase8Vel P) ν)
  let F_geod : Phase8 → Phase8 := fun P => mkPhase8 (phase8Vel P) (accVec4 P)
  have hdet_Ω : ∀ z ∈ Ω, (g z).det ≠ 0 := fun z hz => (hData.vacuum.lorentzian z hz).det_neg.ne
  have hacc_sm : ContDiffOn ℝ (⊤ : ℕ∞) accVec4 Ω_P := by
    rw [contDiffOn_euclidean]
    intro σ
    have hfn : (fun P : Phase8 => (accVec4 P).ofLp σ) =
        fun P : Phase8 =>
          -(∑ μ : Fin 4, ∑ ν : Fin 4,
            christoffel4 g (phase8Pos P) σ μ ν * (phase8Vel P) μ * (phase8Vel P) ν) := by
      ext P; rfl
    rw [hfn]
    refine ContDiffOn.neg (ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ => ?_)
    have hΓ : ContDiffOn ℝ (⊤ : ℕ∞) (fun P : Phase8 => christoffel4 g (phase8Pos P) σ μ ν) Ω_P :=
      (contDiffOn_christoffel4 hOpen_Ω hData.vacuum.smooth hdet_Ω σ μ ν).comp
        contDiff_phase8Pos.contDiffOn (fun _ hP => hP)
    have hvμ : ContDiffOn ℝ (⊤ : ℕ∞) (fun P : Phase8 => (phase8Vel P) μ) Ω_P :=
      ((EuclideanSpace.proj (𝕜 := ℝ) μ).contDiff.comp contDiff_phase8Vel).contDiffOn
    have hvν : ContDiffOn ℝ (⊤ : ℕ∞) (fun P : Phase8 => (phase8Vel P) ν) Ω_P :=
      ((EuclideanSpace.proj (𝕜 := ℝ) ν).contDiff.comp contDiff_phase8Vel).contDiffOn
    exact (hΓ.mul hvμ).mul hvν
  have hF_sm : ContDiffOn ℝ (⊤ : ℕ∞) F_geod Ω_P :=
    contDiffOn_mkPhase8 contDiff_phase8Vel.contDiffOn hacc_sm
  let initMap : Vec3 → Phase8 := fun x => mkPhase8 (ι (radProjS2 x)) (L₀_sec x)
  have hinit_sm : ContDiffOn ℝ (⊤ : ℕ∞) initMap shellO_S2 :=
    contDiffOn_mkPhase8 (hData.smooth_section.comp_contDiffOn hrad_sm) hL0.1
  have hS2_comp : IsCompact unitSphere2 := by
    have hS2_eq : unitSphere2 = Metric.sphere (0 : Vec3) 1 := by ext q; simp [unitSphere2]
    rw [hS2_eq]; exact isCompact_sphere (0 : Vec3) 1
  let K_init : Set Phase8 := initMap '' unitSphere2
  have hK_comp : IsCompact K_init :=
    hS2_comp.image_of_continuousOn (hinit_sm.continuousOn.mono unitSphere2_subset_shellO_S2)
  have hK_sub : K_init ⊆ Ω_P := by
    rintro _ ⟨p, hp, rfl⟩
    change phase8Pos (mkPhase8 (ι (radProjS2 p)) (L₀_sec p)) ∈ Ω
    rw [phase8Pos_mkPhase8, radProjS2_eq_self hp]
    exact hData.section_mapsTo_domain hp
  rcases exists_contDiffOn_ode_flow_on_compact hOpen_ΩP hK_comp hK_sub hF_sm with
    ⟨r_aff0, W_P, Φ_P, hr0_pos, _hOpen_WP, hK_WP, _hWP_ΩP, hΦP_sm, hΦP_mem, hΦP_zero,
     hΦP_ode, _⟩
  have hinit_WP : ∀ x ∈ shellO_S2, initMap x ∈ W_P := by
    intro x hx
    have hp : radProjS2 x ∈ unitSphere2 := hrad_S2 hx
    have heq : initMap x = initMap (radProjS2 x) := by
      dsimp only [initMap, L₀_sec]
      rw [radProjS2_eq_self hp, hL0.2.1 x hx]
    rw [heq]
    exact hK_WP ⟨radProjS2 x, hp, rfl⟩
  let Ψ_aff : ℝ → Vec3 → Vec4 := fun r x => phase8Pos (Φ_P r (initMap x))
  let V_aff : ℝ → Vec3 → Vec4 := fun r x => phase8Vel (Φ_P r (initMap x))
  let dom : Set (ℝ × Vec3) := Ioo (-r_aff0) r_aff0 ×ˢ shellO_S2
  have harg_sm : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × Vec3 => (p.1, initMap p.2)) dom :=
    contDiff_fst.contDiffOn.prodMk (hinit_sm.comp contDiff_snd.contDiffOn fun _ hp => hp.2)
  have harg_maps : MapsTo (fun p : ℝ × Vec3 => (p.1, initMap p.2)) dom
      (Ioo (-r_aff0) r_aff0 ×ˢ W_P) :=
    fun p hp => ⟨hp.1, hinit_WP p.2 hp.2⟩
  have hΦ_comp_sm : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × Vec3 => Φ_P p.1 (initMap p.2)) dom :=
    hΦP_sm.comp harg_sm harg_maps
  have hΨ_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry Ψ_aff) dom :=
    contDiff_phase8Pos.comp_contDiffOn hΦ_comp_sm
  have hV_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry V_aff) dom :=
    contDiff_phase8Vel.comp_contDiffOn hΦ_comp_sm
  have hΨ_Ω : ∀ r ∈ Ioo (-r_aff0) r_aff0, ∀ x ∈ shellO_S2, Ψ_aff r x ∈ Ω :=
    fun r hr x hx => hΦP_mem r hr (initMap x) (hinit_WP x hx)
  have hrad_inv : ∀ r ∈ Ioo (-r_aff0) r_aff0, ∀ x ∈ shellO_S2,
      Ψ_aff r (radProjS2 x) = Ψ_aff r x ∧ V_aff r (radProjS2 x) = V_aff r x := by
    intro r _ x hx
    have hp : radProjS2 x ∈ unitSphere2 := hrad_S2 hx
    have heq : initMap (radProjS2 x) = initMap x := by
      dsimp only [initMap, L₀_sec]; rw [radProjS2_eq_self hp, hL0.2.1 x hx]
    dsimp only [Ψ_aff, V_aff]; rw [heq]; exact ⟨rfl, rfl⟩
  have h0_val : ∀ p ∈ unitSphere2, Ψ_aff 0 p = ι p ∧ V_aff 0 p = L₀_sec p := by
    intro p hp
    have hp_sh := unitSphere2_subset_shellO_S2 hp
    dsimp only [Ψ_aff, V_aff]
    rw [hΦP_zero (initMap p) (hinit_WP p hp_sh)]
    dsimp only [initMap]
    rw [phase8Pos_mkPhase8, phase8Vel_mkPhase8, radProjS2_eq_self hp]
    exact ⟨rfl, rfl⟩
  have hode_both : ∀ r ∈ Ioo (-r_aff0) r_aff0, ∀ x ∈ shellO_S2,
      HasDerivAt (fun s => Ψ_aff s x) (V_aff r x) r ∧
      ∀ σ : Fin 4,
        HasDerivAt (fun s => V_aff s x σ)
          (-(∑ μ : Fin 4, ∑ ν : Fin 4,
            christoffel4 g (Ψ_aff r x) σ μ ν * V_aff r x μ * V_aff r x ν)) r := by
    intro r hr x hx
    have hdP := hΦP_ode r hr (initMap x) (hinit_WP x hx)
    refine ⟨?_, ?_⟩
    · apply hasDerivAt_vec4_of_coords
      intro μ
      let pr : Phase8 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (⟨μ.1, by omega⟩ : Fin 8)
      have hc := pr.hasFDerivAt.comp_hasDerivAt r hdP
      have hval : pr (F_geod (Φ_P r (initMap x))) = V_aff r x μ := by
        change (mkPhase8 (phase8Vel (Φ_P r (initMap x))) (accVec4 (Φ_P r (initMap x))))
          ⟨μ.1, by omega⟩ = _
        have hlt : μ.1 < 4 := μ.2
        change (if hk : μ.1 < 4 then (phase8Vel (Φ_P r (initMap x))) ⟨μ.1, hk⟩ else _) = _
        simp [hlt, V_aff]
      rwa [hval] at hc
    · intro σ
      let pr : Phase8 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (⟨σ.1 + 4, by omega⟩ : Fin 8)
      have hc := pr.hasFDerivAt.comp_hasDerivAt r hdP
      have hval : pr (F_geod (Φ_P r (initMap x))) =
          -(∑ μ : Fin 4, ∑ ν : Fin 4,
            christoffel4 g (Ψ_aff r x) σ μ ν * V_aff r x μ * V_aff r x ν) := by
        have hnot : ¬ (σ.1 + 4 < 4) := by omega
        change (if hk : σ.1 + 4 < 4 then (phase8Vel (Φ_P r (initMap x))) ⟨σ.1 + 4, hk⟩ else
          (accVec4 (Φ_P r (initMap x))) ⟨(σ.1 + 4) - 4, by omega⟩) = _
        rw [dite_eq_right_iff.mpr fun h => (hnot h).elim]
        have hidx : (⟨(σ.1 + 4) - 4, by omega⟩ : Fin 4) = σ := by ext; simp
        rw [hidx]; rfl
      rwa [hval] at hc
  -- Geodesic null norm conservation: (d/ds) g(V_aff s x, V_aff s x) = 0 across (-r_aff0, r_aff0)
  have hnull_all : ∀ r ∈ Ioo (-r_aff0) r_aff0, ∀ x ∈ shellO_S2,
      quadForm4 (g (Ψ_aff r x)) (V_aff r x) = 0 := by
    intro r hr x hx
    let p : Vec3 := radProjS2 x
    have hp_S2 : p ∈ unitSphere2 := hrad_S2 hx
    have hp_sh : p ∈ shellO_S2 := unitSphere2_subset_shellO_S2 hp_S2
    rw [← (hrad_inv r hr x hx).1, ← (hrad_inv r hr x hx).2]
    let Q : ℝ → ℝ := fun s => quadForm4 (g (Ψ_aff s p)) (V_aff s p)
    have hQ0 : Q 0 = 0 := by
      dsimp only [Q]; rw [(h0_val p hp_S2).1, (h0_val p hp_S2).2]; exact (hL0.2.2 p hp_S2).1
    have hQ_d0 : ∀ s ∈ Ioo (-r_aff0) r_aff0, HasDerivAt Q 0 s := by
      intro s hs
      have hxs_Ω : Ψ_aff s p ∈ Ω := hΨ_Ω s hs p hp_sh
      have hLor_s := hData.vacuum.lorentzian (Ψ_aff s p) hxs_Ω
      have hγ_d := (hode_both s hs p hp_sh).1
      have hw_d := (hode_both s hs p hp_sh).2
      have hg_d : ∀ α β : Fin 4,
          HasDerivAt (fun τ => g (Ψ_aff τ p) α β)
            (∑ ρ : Fin 4, V_aff s p ρ * pderiv4 ρ (fun z => g z α β) (Ψ_aff s p)) s := by
        intro α β
        have hgd : DifferentiableAt ℝ (fun z => g z α β) (Ψ_aff s p) :=
          ((hData.vacuum.smooth α β).contDiffAt (hOpen_Ω.mem_nhds hxs_Ω)).differentiableAt (by simp)
        exact hasDerivAt_comp_vec4_scalar hgd hγ_d
      have hterm_d : ∀ α β : Fin 4,
          HasDerivAt (fun τ => g (Ψ_aff τ p) α β * V_aff τ p α * V_aff τ p β)
            ((∑ ρ : Fin 4, V_aff s p ρ * pderiv4 ρ (fun z => g z α β) (Ψ_aff s p)) *
                V_aff s p α * V_aff s p β +
              g (Ψ_aff s p) α β *
                (-(∑ μ : Fin 4, ∑ ν : Fin 4,
                  christoffel4 g (Ψ_aff s p) α μ ν * V_aff s p μ * V_aff s p ν)) *
                V_aff s p β +
              g (Ψ_aff s p) α β * V_aff s p α *
                (-(∑ μ : Fin 4, ∑ ν : Fin 4,
                  christoffel4 g (Ψ_aff s p) β μ ν * V_aff s p μ * V_aff s p ν))) s := by
        intro α β
        have h12 := (hg_d α β).fun_mul (hw_d α)
        have h123 := h12.fun_mul (hw_d β)
        convert h123 using 1; ring
      have hsum_d : HasDerivAt Q
          (∑ α : Fin 4, ∑ β : Fin 4,
            ((∑ ρ : Fin 4, V_aff s p ρ * pderiv4 ρ (fun z => g z α β) (Ψ_aff s p)) *
                V_aff s p α * V_aff s p β +
              g (Ψ_aff s p) α β *
                (-(∑ μ : Fin 4, ∑ ν : Fin 4,
                  christoffel4 g (Ψ_aff s p) α μ ν * V_aff s p μ * V_aff s p ν)) *
                V_aff s p β +
              g (Ψ_aff s p) α β * V_aff s p α *
                (-(∑ μ : Fin 4, ∑ ν : Fin 4,
                  christoffel4 g (Ψ_aff s p) β μ ν * V_aff s p μ * V_aff s p ν)))) s := by
        dsimp only [Q, quadForm4, bilinForm4]
        exact HasDerivAt.fun_sum fun α _ => HasDerivAt.fun_sum fun β _ => hterm_d α β
      have hsym_g : ∀ α β : Fin 4, g (Ψ_aff s p) α β = g (Ψ_aff s p) β α :=
        fun α β => by simpa [Matrix.transpose_apply] using congr_fun (congr_fun hLor_s.isSymm β) α
      have hΓ_low : ∀ β μ ν : Fin 4,
          (∑ α : Fin 4, g (Ψ_aff s p) β α * christoffel4 g (Ψ_aff s p) α μ ν) =
            (1 / 2 : ℝ) *
              (pderiv4 μ (fun z => g z ν β) (Ψ_aff s p) +
               pderiv4 ν (fun z => g z μ β) (Ψ_aff s p) -
               pderiv4 β (fun z => g z μ ν) (Ψ_aff s p)) :=
        fun β μ ν => sum_metric_mul_christoffel4 hdet_Ω hxs_Ω β μ ν
      have hzero_val :
          (∑ α : Fin 4, ∑ β : Fin 4,
            ((∑ ρ : Fin 4, V_aff s p ρ * pderiv4 ρ (fun z => g z α β) (Ψ_aff s p)) *
                V_aff s p α * V_aff s p β +
              g (Ψ_aff s p) α β *
                (-(∑ μ : Fin 4, ∑ ν : Fin 4,
                  christoffel4 g (Ψ_aff s p) α μ ν * V_aff s p μ * V_aff s p ν)) *
                V_aff s p β +
              g (Ψ_aff s p) α β * V_aff s p α *
                (-(∑ μ : Fin 4, ∑ ν : Fin 4,
                  christoffel4 g (Ψ_aff s p) β μ ν * V_aff s p μ * V_aff s p ν)))) = 0 := by
        have hrew1 : ∀ β : Fin 4,
            (∑ α : Fin 4, g (Ψ_aff s p) α β *
              (-(∑ μ : Fin 4, ∑ ν : Fin 4,
                christoffel4 g (Ψ_aff s p) α μ ν * V_aff s p μ * V_aff s p ν)) *
              V_aff s p β) =
            -(V_aff s p β * ∑ μ : Fin 4, ∑ ν : Fin 4,
              (∑ α : Fin 4, g (Ψ_aff s p) β α * christoffel4 g (Ψ_aff s p) α μ ν) *
                V_aff s p μ * V_aff s p ν) := by
          intro β
          simp_rw [hsym_g _ β]
          simp only [Fin.sum_univ_four]; ring
        have hrew2 : ∀ α : Fin 4,
            (∑ β : Fin 4, g (Ψ_aff s p) α β * V_aff s p α *
              (-(∑ μ : Fin 4, ∑ ν : Fin 4,
                christoffel4 g (Ψ_aff s p) β μ ν * V_aff s p μ * V_aff s p ν))) =
            -(V_aff s p α * ∑ μ : Fin 4, ∑ ν : Fin 4,
              (∑ β : Fin 4, g (Ψ_aff s p) α β * christoffel4 g (Ψ_aff s p) β μ ν) *
                V_aff s p μ * V_aff s p ν) := by
          intro α
          simp only [Fin.sum_univ_four]; ring
        simp only [Finset.sum_add_distrib]
        rw [Finset.sum_comm (s := univ) (t := univ)
          (f := fun α β => g (Ψ_aff s p) α β *
            (-(∑ μ : Fin 4, ∑ ν : Fin 4,
              christoffel4 g (Ψ_aff s p) α μ ν * V_aff s p μ * V_aff s p ν)) *
            V_aff s p β)]
        simp_rw [hrew1, hrew2, hΓ_low]
        have hp_sym : ∀ ρ α β : Fin 4,
            pderiv4 ρ (fun z => g z β α) (Ψ_aff s p) =
              pderiv4 ρ (fun z => g z α β) (Ψ_aff s p) :=
          fun ρ α β => pderiv4_metric_symm hOpen_Ω
            (fun z hz => (hData.vacuum.lorentzian z hz).isSymm) hxs_Ω ρ β α
        simp only [Fin.sum_univ_four]
        simp only [hp_sym 0, hp_sym 1, hp_sym 2, hp_sym 3]
        ring
      rwa [hzero_val] at hsum_d
    have h0_mem : (0 : ℝ) ∈ Ioo (-r_aff0) r_aff0 := ⟨by linarith, hr0_pos⟩
    have hQ_const : Q r = Q 0 := by
      have hdiff_on : DifferentiableOn ℝ Q (Ioo (-r_aff0) r_aff0) :=
        fun s hs => (hQ_d0 s hs).differentiableAt.differentiableWithinAt
      exact (convex_Ioo (-r_aff0) r_aff0).is_const_of_fderivWithin_eq_zero hdiff_on
        (fun s hs => ContinuousLinearMap.ext fun c => by
          rw [fderivWithin_eq_fderiv (isOpen_Ioo.uniqueDiffWithinAt hs)
                (hQ_d0 s hs).differentiableAt,
              (hQ_d0 s hs).hasFDerivAt.fderiv]
          simp)
        h0_mem hr |>.symm
    change Q r = 0
    rw [hQ_const, hQ0]
  exact ⟨r_aff0, Ψ_aff, V_aff, hr0_pos, hΨ_sm, hV_sm, hΨ_Ω, hrad_inv, h0_val, hode_both, hnull_all⟩

/-! ### Part 2: Equal-Area Meridian Calibration and Corotating Affine Gaussian Null Metric -/

/-- From a smooth meridian radius profile `R_jac : ℝ → ℝ` on `[0, L_mer]` (`L_mer > 0`,
`R_jac 0 = R_jac L_mer = 0`, `R_jac'(0) = 1`, `R_jac'(L_mer) = -1`, `R_jac > 0` on `(0, L_mer)`),
constructs the equal-area horizon scale `R_0_sq = 2 a₀² > 0` (`a₀ > 0`), the strictly increasing
equal-area coordinate `y_of_s : ℝ → ℝ`, its smooth inverse `s_of_y : ℝ → ℝ` on `(-1, 1)`
(continuous on `[-1, 1]` with `s_of_y (-1) = 0`, `s_of_y 1 = L_mer`), and the metric profile
`P : ℝ → ℝ` satisfying all boundary and regularity hypotheses of
`near_horizon_axisymmetric_vacuum_ode_unique`. -/
theorem exists_equal_area_meridian_calibration
    {R_jac : ℝ → ℝ} {L_mer : ℝ}
    (hL_pos : 0 < L_mer)
    (hR_sm : ContDiff ℝ (⊤ : ℕ∞) R_jac)
    (hR_0 : R_jac 0 = 0)
    (hR_L : R_jac L_mer = 0)
    (hR_d0 : HasDerivAt R_jac 1 0)
    (hR_dL : HasDerivAt R_jac (-1) L_mer)
    (hR_pos_Ioo : ∀ s ∈ Ioo 0 L_mer, 0 < R_jac s) :
    ∃ (R_0_sq a₀ : ℝ) (y_of_s s_of_y P : ℝ → ℝ),
      0 < R_0_sq ∧
      0 < a₀ ∧
      R_0_sq = 2 * a₀ ^ 2 ∧
      ContDiff ℝ (⊤ : ℕ∞) y_of_s ∧
      y_of_s 0 = -1 ∧
      y_of_s L_mer = 1 ∧
      (∀ s : ℝ, HasDerivAt y_of_s (R_jac s / R_0_sq) s) ∧
      StrictMonoOn y_of_s (Icc 0 L_mer) ∧
      ContinuousOn s_of_y (Icc (-1 : ℝ) 1) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) s_of_y (Ioo (-1 : ℝ) 1) ∧
      s_of_y (-1) = 0 ∧
      s_of_y 1 = L_mer ∧
      MapsTo s_of_y (Icc (-1 : ℝ) 1) (Icc 0 L_mer) ∧
      MapsTo s_of_y (Ioo (-1 : ℝ) 1) (Ioo 0 L_mer) ∧
      (∀ s ∈ Icc 0 L_mer, s_of_y (y_of_s s) = s) ∧
      (∀ y ∈ Icc (-1 : ℝ) 1, y_of_s (s_of_y y) = y) ∧
      (∀ y ∈ Ioo (-1 : ℝ) 1, HasDerivAt s_of_y (R_0_sq / R_jac (s_of_y y)) y) ∧
      ContinuousOn P (Icc (-1 : ℝ) 1) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) P (Ioo (-1 : ℝ) 1) ∧
      P (-1) = 0 ∧
      P 1 = 0 ∧
      (∀ y ∈ Ioo (-1 : ℝ) 1, 0 < P y ∧ P y = (R_jac (s_of_y y)) ^ 2 / R_0_sq) ∧
      (∀ y ∈ Ioo (-1 : ℝ) 1, HasDerivAt P (2 * deriv R_jac (s_of_y y)) y) ∧
      HasDerivWithinAt P 2 (Icc (-1 : ℝ) 1) (-1) ∧
      HasDerivWithinAt P (-2) (Icc (-1 : ℝ) 1) 1 := by
  classical
  have hR_cont : Continuous R_jac := hR_sm.continuous
  have hR_nonneg : ∀ s ∈ Icc 0 L_mer, 0 ≤ R_jac s := by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with rfl | hgt
    · rw [hR_0]
    · rcases eq_or_lt_of_le hs.2 with rfl | hlt
      · rw [hR_L]
      · exact (hR_pos_Ioo s ⟨hgt, hlt⟩).le
  -- Positivity of I_tot := ∫ σ in 0..L_mer, R_jac σ
  let I_fn : ℝ → ℝ := fun s => ∫ σ in (0 : ℝ)..s, R_jac σ
  have hI_deriv : ∀ s : ℝ, HasDerivAt I_fn (R_jac s) s :=
    fun s => intervalIntegral.integral_hasDerivAt_right
      (hR_cont.intervalIntegrable 0 s) (hR_cont.stronglyMeasurableAtFilter volume (𝓝 s))
      hR_cont.continuousAt
  have hI_sm : ContDiff ℝ (⊤ : ℕ∞) I_fn := by
    rw [contDiff_infty_iff_deriv]
    refine ⟨fun s => (hI_deriv s).differentiableAt, ?_⟩
    have heq : deriv I_fn = R_jac := funext fun s => (hI_deriv s).deriv
    rwa [heq]
  have hI_0 : I_fn 0 = 0 := intervalIntegral.integral_same
  have hI_strictMono : StrictMonoOn I_fn (Icc 0 L_mer) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 L_mer) hI_sm.continuous.continuousOn ?_
    intro s hs
    rw [interior_Icc] at hs
    rw [(hI_deriv s).deriv]
    exact hR_pos_Ioo s hs
  have hI_L_pos : 0 < I_fn L_mer := by
    rw [← hI_0]
    exact hI_strictMono ⟨le_rfl, hL_pos.le⟩ ⟨hL_pos.le, le_rfl⟩ hL_pos
  let R_0_sq : ℝ := (1 / 2 : ℝ) * I_fn L_mer
  have hR0_pos : 0 < R_0_sq := by dsimp only [R_0_sq]; positivity
  have hR0_ne : R_0_sq ≠ 0 := hR0_pos.ne'
  let a₀ : ℝ := Real.sqrt (R_0_sq / 2)
  have ha₀_pos : 0 < a₀ := Real.sqrt_pos.mpr (by positivity)
  have hR0_a0 : R_0_sq = 2 * a₀ ^ 2 := by
    dsimp only [a₀]
    rw [Real.sq_sqrt (by positivity)]; ring
  let y_of_s : ℝ → ℝ := fun s => -1 + I_fn s / R_0_sq
  have hy_sm : ContDiff ℝ (⊤ : ℕ∞) y_of_s :=
    contDiff_const.add (hI_sm.div_const R_0_sq)
  have hy_0 : y_of_s 0 = -1 := by dsimp only [y_of_s]; rw [hI_0]; ring
  have hy_L : y_of_s L_mer = 1 := by
    dsimp only [y_of_s, R_0_sq]; field_simp [hI_L_pos.ne']; ring
  have hy_deriv : ∀ s : ℝ, HasDerivAt y_of_s (R_jac s / R_0_sq) s := by
    intro s
    have h1 := (hasDerivAt_const s (-1 : ℝ)).fun_add ((hI_deriv s).div_const R_0_sq)
    rwa [zero_add] at h1
  have hy_strict : StrictMonoOn y_of_s (Icc 0 L_mer) := by
    intro s₁ hs₁ s₂ hs₂ hlt
    dsimp only [y_of_s]
    have hi := hI_strictMono hs₁ hs₂ hlt
    linarith [(div_lt_div_iff_of_pos_right hR0_pos).mpr hi]
  have hy_maps_Icc : MapsTo y_of_s (Icc 0 L_mer) (Icc (-1 : ℝ) 1) := by
    intro s hs
    refine ⟨?_, ?_⟩
    · rw [← hy_0]
      rcases eq_or_lt_of_le hs.1 with rfl | hgt
      · exact le_rfl
      · exact (hy_strict ⟨le_rfl, hL_pos.le⟩ hs hgt).le
    · rw [← hy_L]
      rcases eq_or_lt_of_le hs.2 with rfl | hlt
      · exact le_rfl
      · exact (hy_strict hs ⟨hL_pos.le, le_rfl⟩ hlt).le
  have hy_surj_Icc : ∀ y ∈ Icc (-1 : ℝ) 1,
      ∃ s : ℝ, (s ∈ Icc 0 L_mer ∧ y_of_s s = y) ∧
        ∀ s', (s' ∈ Icc 0 L_mer ∧ y_of_s s' = y) → s' = s := by
    intro y hy
    have hy' : y ∈ Icc (y_of_s 0) (y_of_s L_mer) := by rwa [hy_0, hy_L]
    rcases intermediate_value_Icc hL_pos.le hy_sm.continuous.continuousOn hy' with ⟨s, hs, hys⟩
    refine ⟨s, ⟨hs, hys⟩, ?_⟩
    rintro s' ⟨hs', hys'⟩
    exact hy_strict.injOn hs' hs (hys'.trans hys.symm)
  let s_of_y : ℝ → ℝ := fun y =>
    if hy : y ∈ Icc (-1 : ℝ) 1 then Classical.choose (hy_surj_Icc y hy) else 0
  have hs_mem_eq : ∀ y ∈ Icc (-1 : ℝ) 1, s_of_y y ∈ Icc 0 L_mer ∧ y_of_s (s_of_y y) = y := by
    intro y hy
    simp only [s_of_y, hy, ↓reduceDIte]
    exact (Classical.choose_spec (hy_surj_Icc y hy)).1
  have hs_left_inv : ∀ s ∈ Icc 0 L_mer, s_of_y (y_of_s s) = s := by
    intro s hs
    have hy := hy_maps_Icc hs
    simp only [s_of_y, hy, ↓reduceDIte]
    exact ((Classical.choose_spec (hy_surj_Icc (y_of_s s) hy)).2 s ⟨hs, rfl⟩).symm
  have hs_neg1 : s_of_y (-1) = 0 := by
    rw [← hy_0]; exact hs_left_inv 0 ⟨le_rfl, hL_pos.le⟩
  have hs_pos1 : s_of_y 1 = L_mer := by
    rw [← hy_L]; exact hs_left_inv L_mer ⟨hL_pos.le, le_rfl⟩
  have hs_maps_Icc : MapsTo s_of_y (Icc (-1 : ℝ) 1) (Icc 0 L_mer) :=
    fun y hy => (hs_mem_eq y hy).1
  have hs_right_inv : ∀ y ∈ Icc (-1 : ℝ) 1, y_of_s (s_of_y y) = y :=
    fun y hy => (hs_mem_eq y hy).2
  have hs_maps_Ioo : MapsTo s_of_y (Ioo (-1 : ℝ) 1) (Ioo 0 L_mer) := by
    intro y hy
    have hy_c : y ∈ Icc (-1 : ℝ) 1 := Ioo_subset_Icc_self hy
    have hs_c := hs_maps_Icc hy_c
    refine ⟨?_, ?_⟩
    · refine lt_of_le_of_ne hs_c.1 fun h0 => ?_
      have h1 : y = -1 := by rw [← hs_right_inv y hy_c, ← h0, hy_0]
      linarith [hy.1]
    · refine lt_of_le_of_ne hs_c.2 fun hL => ?_
      have h1 : y = 1 := by rw [← hs_right_inv y hy_c, hL, hy_L]
      linarith [hy.2]
  -- Continuity of s_of_y on [-1, 1] from compactness of [0, L_mer] and continuous bijection y_of_s
  have hs_cont : ContinuousOn s_of_y (Icc (-1 : ℝ) 1) := by
    let e_homeo : Icc (0 : ℝ) L_mer ≃ₜ Icc (-1 : ℝ) 1 :=
      Continuous.homeoOfEquivCompactToT2
        (f := Equiv.ofBijective
          (fun s : Icc (0 : ℝ) L_mer => (⟨y_of_s s.1, hy_maps_Icc s.2⟩ : Icc (-1 : ℝ) 1))
          ⟨fun s₁ s₂ h => Subtype.ext (hy_strict.injOn s₁.2 s₂.2 (congr_arg Subtype.val h)),
           fun y => ⟨⟨s_of_y y.1, hs_maps_Icc y.2⟩, Subtype.ext (hs_right_inv y.1 y.2)⟩⟩)
        (Continuous.subtype_mk (hy_sm.continuous.comp continuous_subtype_val) _)
    rw [continuousOn_iff_continuous_domRestrict]
    have hfun : (Icc (-1 : ℝ) 1).domRestrict s_of_y = fun y => (e_homeo.symm y).1 := by
      ext y
      have h1 : (e_homeo (e_homeo.symm y)).1 = y.1 := congr_arg Subtype.val (e_homeo.apply_symm_apply y)
      change s_of_y y.1 = (e_homeo.symm y).1
      rw [← h1]
      exact hs_left_inv (e_homeo.symm y).1 (e_homeo.symm y).2
    rw [hfun]
    exact continuous_subtype_val.comp e_homeo.symm.continuous
  -- Smoothness and derivative of s_of_y on (-1, 1) via 1D Inverse Function Theorem
  have hs_sm_deriv :
      ContDiffOn ℝ (⊤ : ℕ∞) s_of_y (Ioo (-1 : ℝ) 1) ∧
      (∀ y ∈ Ioo (-1 : ℝ) 1, HasDerivAt s_of_y (R_0_sq / R_jac (s_of_y y)) y) := by
    have hpt : ∀ y₀ ∈ Ioo (-1 : ℝ) 1,
        ContDiffAt ℝ (⊤ : ℕ∞) s_of_y y₀ ∧
        HasDerivAt s_of_y (R_0_sq / R_jac (s_of_y y₀)) y₀ := by
      intro y₀ hy₀
      let s₀ : ℝ := s_of_y y₀
      have hs₀ : s₀ ∈ Ioo 0 L_mer := hs_maps_Ioo hy₀
      have hRs₀_pos : 0 < R_jac s₀ := hR_pos_Ioo s₀ hs₀
      let c₀ : ℝ := R_jac s₀ / R_0_sq
      have hc₀_pos : 0 < c₀ := div_pos hRs₀_pos hR0_pos
      have hc₀_ne : c₀ ≠ 0 := hc₀_pos.ne'
      let L_eq : ℝ ≃L[ℝ] ℝ :=
        ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 c₀ hc₀_ne)
      have hd_fderiv : HasFDerivAt y_of_s (L_eq : ℝ →L[ℝ] ℝ) s₀ := by
        have hd1 := (hy_deriv s₀).hasFDerivAt
        convert hd1 using 1
        apply ContinuousLinearMap.ext
        intro v; simp [L_eq, c₀]
      have hy_at : ContDiffAt ℝ (⊤ : ℕ∞) y_of_s s₀ := hy_sm.contDiffAt
      let e₀ := hy_at.toOpenPartialHomeomorph y_of_s hd_fderiv (by simp)
      have hgood : (fderiv ℝ y_of_s s₀).IsInvertible := by
        rw [hd_fderiv.fderiv]; exact ⟨L_eq, rfl⟩
      have hfd_cont : Continuous (fderiv ℝ y_of_s) :=
        hy_sm.continuous_fderiv (by simp)
      have hev_inv : ∀ᶠ u in 𝓝 s₀, (fderiv ℝ y_of_s u).IsInvertible :=
        hfd_cont.continuousAt.tendsto.eventually hgood.eventually_nhds
      rcases _root_.mem_nhds_iff.mp (Filter.inter_mem (isOpen_Ioo.mem_nhds hs₀) hev_inv) with
        ⟨W_inv, hW_sub, hOpenW, hs₀_W⟩
      let e := e₀.restrOpen W_inv hOpenW
      have hs₀_src : s₀ ∈ e.source :=
        ⟨hy_at.mem_toOpenPartialHomeomorph_source hd_fderiv (by simp), hs₀_W⟩
      have hy_s₀ : y_of_s s₀ = y₀ := hs_right_inv y₀ (Ioo_subset_Icc_self hy₀)
      have hy₀_tgt : y₀ ∈ e.target := by
        have hm := e.map_source hs₀_src
        change y_of_s s₀ ∈ e.target at hm
        rwa [hy_s₀] at hm
      have hev_eq : s_of_y =ᶠ[𝓝 y₀] (e.symm : ℝ → ℝ) := by
        filter_upwards [Filter.inter_mem (isOpen_Ioo.mem_nhds hy₀)
          (e.open_target.mem_nhds hy₀_tgt)] with y ⟨_, hy_t⟩
        have hs_src : e.symm y ∈ e.source := e.map_target hy_t
        have hs_Ioo : e.symm y ∈ Ioo 0 L_mer := (hW_sub hs_src.2).1
        have happ : y_of_s (e.symm y) = y := e.right_inv hy_t
        conv_lhs => rw [← happ]
        exact hs_left_inv (e.symm y) (Ioo_subset_Icc_self hs_Ioo)
      have he_symm_at : ContDiffAt ℝ (⊤ : ℕ∞) (e.symm : ℝ → ℝ) y₀ := by
        have hy : e.symm y₀ ∈ e.source := e.map_target hy₀_tgt
        rcases (hW_sub hy.2).2 with ⟨Q_eq, hQ⟩
        have hΦ_y : ContDiffAt ℝ (⊤ : ℕ∞) y_of_s (e.symm y₀) := hy_sm.contDiffAt
        have hdy : HasFDerivAt (e : ℝ → ℝ) (Q_eq : ℝ →L[ℝ] ℝ) (e.symm y₀) := by
          change HasFDerivAt y_of_s (Q_eq : ℝ →L[ℝ] ℝ) (e.symm y₀)
          rw [hQ]; exact (hΦ_y.differentiableAt (by simp)).hasFDerivAt
        exact e.contDiffAt_symm hy₀_tgt hdy hΦ_y
      have hs_at : ContDiffAt ℝ (⊤ : ℕ∞) s_of_y y₀ := he_symm_at.congr_of_eventuallyEq hev_eq
      have hs_diff : DifferentiableAt ℝ s_of_y y₀ := hs_at.differentiableAt (by simp)
      have hcomp_id : (fun y : ℝ => y) =ᶠ[𝓝 y₀] (y_of_s ∘ s_of_y) := by
        filter_upwards [isOpen_Ioo.mem_nhds hy₀] with y hy
        exact (hs_right_inv y (Ioo_subset_Icc_self hy)).symm
      have hd_comp : HasDerivAt (y_of_s ∘ s_of_y)
          (deriv s_of_y y₀ • (R_jac s₀ / R_0_sq)) y₀ :=
        (hy_deriv s₀).scomp y₀ hs_diff.hasDerivAt
      have hd_id : HasDerivAt (fun y : ℝ => y) 1 y₀ := hasDerivAt_id y₀
      have hmul_eq : deriv s_of_y y₀ * (R_jac s₀ / R_0_sq) = 1 := by
        simpa only [smul_eq_mul] using (hd_comp.congr_of_eventuallyEq hcomp_id).unique hd_id
      have hderiv_val : deriv s_of_y y₀ = R_0_sq / R_jac s₀ := by
        have hRs₀_ne : R_jac s₀ ≠ 0 := hRs₀_pos.ne'
        field_simp [hR0_ne, hRs₀_ne] at hmul_eq ⊢
        linarith
      refine ⟨hs_at, ?_⟩
      rw [← hderiv_val]; exact hs_diff.hasDerivAt
    exact ⟨fun y hy => (hpt y hy).1.contDiffWithinAt, fun y hy => (hpt y hy).2⟩
  -- Profile P(y) = (R_jac(s_of_y y))² / R_0_sq on (-1, 1), 0 outside
  let P : ℝ → ℝ := fun y =>
    if y ∈ Ioo (-1 : ℝ) 1 then (R_jac (s_of_y y)) ^ 2 / R_0_sq else 0
  have hP_neg1 : P (-1) = 0 := by
    dsimp only [P]; exact ite_eq_right_iff.mpr fun h => (lt_irrefl (-1 : ℝ) h.1).elim
  have hP_pos1 : P 1 = 0 := by
    dsimp only [P]; exact ite_eq_right_iff.mpr fun h => (lt_irrefl (1 : ℝ) h.2).elim
  have hP_eq_Icc : EqOn P (fun y => (R_jac (s_of_y y)) ^ 2 / R_0_sq) (Icc (-1 : ℝ) 1) := by
    intro y hy
    rcases eq_or_lt_of_le hy.1 with rfl | hgt
    · rw [hP_neg1]; dsimp; rw [hs_neg1, hR_0]; ring
    · rcases eq_or_lt_of_le hy.2 with rfl | hlt
      · rw [hP_pos1]; dsimp; rw [hs_pos1, hR_L]; ring
      · dsimp only [P]; exact ite_eq_left_iff.mpr fun h => (h ⟨hgt, hlt⟩).elim
  have hP_cont : ContinuousOn P (Icc (-1 : ℝ) 1) := by
    have hc : ContinuousOn (fun y => (R_jac (s_of_y y)) ^ 2 / R_0_sq) (Icc (-1 : ℝ) 1) :=
      (((hR_cont.comp_continuousOn hs_cont).pow 2).div_const R_0_sq)
    exact hc.congr hP_eq_Icc
  have hP_sm : ContDiffOn ℝ (⊤ : ℕ∞) P (Ioo (-1 : ℝ) 1) := by
    have hc : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => (R_jac (s_of_y y)) ^ 2 / R_0_sq) (Ioo (-1 : ℝ) 1) :=
      (((hR_sm.comp_contDiffOn hs_sm_deriv.1).pow 2).div_const R_0_sq)
    exact hc.congr fun y hy => by
      dsimp only [P]; exact ite_eq_left_iff.mpr fun h => (h hy).elim
  have hP_pos : ∀ y ∈ Ioo (-1 : ℝ) 1, 0 < P y ∧ P y = (R_jac (s_of_y y)) ^ 2 / R_0_sq := by
    intro y hy
    have hval : P y = (R_jac (s_of_y y)) ^ 2 / R_0_sq := by
      dsimp only [P]; exact ite_eq_left_iff.mpr fun h => (h hy).elim
    refine ⟨?_, hval⟩
    rw [hval]
    exact div_pos (pow_pos (hR_pos_Ioo _ (hs_maps_Ioo hy)) 2) hR0_pos
  have hP_deriv : ∀ y ∈ Ioo (-1 : ℝ) 1, HasDerivAt P (2 * deriv R_jac (s_of_y y)) y := by
    intro y hy
    let s : ℝ := s_of_y y
    have hs : s ∈ Ioo 0 L_mer := hs_maps_Ioo hy
    have hRs_ne : R_jac s ≠ 0 := (hR_pos_Ioo s hs).ne'
    have hd_R : HasDerivAt R_jac (deriv R_jac s) s :=
      (hR_sm.differentiable (by simp) s).hasDerivAt
    have hd_sq : HasDerivAt (fun τ => (R_jac τ) ^ 2 / R_0_sq)
        ((2 * R_jac s * deriv R_jac s) / R_0_sq) s := by
      have h1 := (hd_R.pow 2).div_const R_0_sq
      convert h1 using 1; ring
    have hd_comp0 : HasDerivAt ((fun τ => (R_jac τ) ^ 2 / R_0_sq) ∘ s_of_y)
        ((R_0_sq / R_jac s) • ((2 * R_jac s * deriv R_jac s) / R_0_sq)) y :=
      hd_sq.scomp y (hs_sm_deriv.2 y hy)
    have hsimp : (R_0_sq / R_jac s) • ((2 * R_jac s * deriv R_jac s) / R_0_sq) =
        2 * deriv R_jac s := by
      rw [smul_eq_mul]; field_simp [hR0_ne, hRs_ne]
    rw [hsimp] at hd_comp0
    have hev : P =ᶠ[𝓝 y] ((fun τ => (R_jac τ) ^ 2 / R_0_sq) ∘ s_of_y) := by
      filter_upwards [isOpen_Ioo.mem_nhds hy] with w hw
      dsimp only [P, Function.comp_apply]; exact ite_eq_left_iff.mpr fun h => (h hw).elim
    exact hd_comp0.congr_of_eventuallyEq hev
  -- Boundary derivatives P'(-1) = 2 and P'(1) = -2 on [-1, 1] via MVT
  let f_d : ℝ → ℝ := fun w => 2 * deriv R_jac (s_of_y w)
  have hdR_cont : Continuous (deriv R_jac) :=
    (contDiff_infty_iff_deriv.mp hR_sm).2.continuous
  have hfd_cont : ContinuousOn f_d (Icc (-1 : ℝ) 1) :=
    continuousOn_const.mul (hdR_cont.comp_continuousOn hs_cont)
  have hfd_neg1 : f_d (-1) = 2 := by
    dsimp only [f_d]; rw [hs_neg1, hR_d0.deriv]; ring
  have hfd_pos1 : f_d 1 = -2 := by
    dsimp only [f_d]; rw [hs_pos1, hR_dL.deriv]; ring
  have hdP_neg1 : HasDerivWithinAt P 2 (Icc (-1 : ℝ) 1) (-1) := by
    rw [hasDerivWithinAt_iff_tendsto_slope]
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    have hmem : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
    rcases Metric.continuousOn_iff.mp hfd_cont (-1) hmem ε hε with ⟨δ₀, hδ₀_pos, hδ₀⟩
    refine ⟨min δ₀ 1, lt_min hδ₀_pos one_pos, ?_⟩
    intro y hy_mem hy_dist
    have hy_gt : -1 < y := lt_of_le_of_ne hy_mem.1.1 (Ne.symm hy_mem.2)
    have hy_lt : y < 1 := by
      rw [Real.dist_eq] at hy_dist
      have h1 : |y - (-1)| < 1 := lt_of_lt_of_le hy_dist (min_le_right _ _)
      linarith [(abs_lt.mp h1).2]
    rcases exists_hasDerivAt_eq_slope P f_d hy_gt
      (hP_cont.mono (Icc_subset_Icc le_rfl hy_lt.le))
      (fun w hw => hP_deriv w ⟨hw.1, lt_trans hw.2 hy_lt⟩) with ⟨ξ, hξ, hslope_eq⟩
    rw [slope_def_field, ← hslope_eq, ← hfd_neg1, Real.dist_eq]
    have hξ_Icc : ξ ∈ Icc (-1 : ℝ) 1 := ⟨hξ.1.le, (lt_trans hξ.2 hy_lt).le⟩
    have hξ_dist : dist ξ (-1) < δ₀ := by
      rw [Real.dist_eq] at hy_dist ⊢
      have h1 : |y - (-1)| < δ₀ := lt_of_lt_of_le hy_dist (min_le_left _ _)
      rw [abs_of_pos (by linarith [hξ.1])]
      rw [abs_of_pos (by linarith [hy_gt])] at h1
      linarith [hξ.2]
    simpa [Real.dist_eq] using hδ₀ ξ hξ_Icc hξ_dist
  have hdP_pos1 : HasDerivWithinAt P (-2) (Icc (-1 : ℝ) 1) 1 := by
    rw [hasDerivWithinAt_iff_tendsto_slope]
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    have hmem : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
    rcases Metric.continuousOn_iff.mp hfd_cont 1 hmem ε hε with ⟨δ₀, hδ₀_pos, hδ₀⟩
    refine ⟨min δ₀ 1, lt_min hδ₀_pos one_pos, ?_⟩
    intro y hy_mem hy_dist
    have hy_lt : y < 1 := lt_of_le_of_ne hy_mem.1.2 hy_mem.2
    have hy_gt : -1 < y := by
      rw [Real.dist_eq] at hy_dist
      have h1 : |y - 1| < 1 := lt_of_lt_of_le hy_dist (min_le_right _ _)
      linarith [(abs_lt.mp h1).1]
    rcases exists_hasDerivAt_eq_slope P f_d hy_lt
      (hP_cont.mono (Icc_subset_Icc hy_gt.le le_rfl))
      (fun w hw => hP_deriv w ⟨lt_trans hy_gt hw.1, hw.2⟩) with ⟨ξ, hξ, hslope_eq⟩
    have hslope_symm : slope P 1 y = slope P y 1 := slope_comm P 1 y
    rw [hslope_symm, slope_def_field, ← hslope_eq, ← hfd_pos1]
    have hξ_Icc : ξ ∈ Icc (-1 : ℝ) 1 := ⟨(lt_trans hy_gt hξ.1).le, hξ.2.le⟩
    have hξ_dist : dist ξ 1 < δ₀ := by
      rw [Real.dist_eq] at hy_dist ⊢
      have h1 : |y - 1| < δ₀ := lt_of_lt_of_le hy_dist (min_le_left _ _)
      rw [abs_of_neg (by linarith [hξ.2])]
      rw [abs_of_neg (by linarith [hy_lt])] at h1
      linarith [hξ.1]
    exact hδ₀ ξ hξ_Icc hξ_dist
  exact ⟨R_0_sq, a₀, y_of_s, s_of_y, P,
    hR0_pos, ha₀_pos, hR0_a0, hy_sm, hy_0, hy_L, hy_deriv, hy_strict,
    hs_cont, hs_sm_deriv.1, hs_neg1, hs_pos1, hs_maps_Icc, hs_maps_Ioo,
    hs_left_inv, hs_right_inv, hs_sm_deriv.2,
    hP_cont, hP_sm, hP_neg1, hP_pos1, hP_pos, hP_deriv, hdP_neg1, hdP_pos1⟩

/-- Open coordinate box `V_box = {z ∈ ℝ⁴ | z₁ ∈ (-r_aff0, r_aff0) ∧ z₂ ∈ (-1, 1)}` for the
corotating affine Gaussian null coordinate map `(v, r_aff, y, φ)`. -/
def affineGncBox4 (r_aff0 : ℝ) : Set Vec4 :=
  {z : Vec4 | z 1 ∈ Ioo (-r_aff0) r_aff0 ∧ z 2 ∈ Ioo (-1 : ℝ) 1}

lemma isOpen_affineGncBox4 (r_aff0 : ℝ) : IsOpen (affineGncBox4 r_aff0) := by
  let p1 : Vec4 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)
  let p2 : Vec4 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)
  exact (isOpen_Ioo.preimage p1.continuous).inter (isOpen_Ioo.preimage p2.continuous)

/-- Helical translation `(s, 0, 0, Ω_rot * s)` along the stationary Killing orbits in `(v, r, y, φ)`
coordinates. -/
def helixShift4 (Ω_rot s : ℝ) : Vec4 :=
  (WithLp.equiv 2 (Fin 4 → ℝ)).symm ![s, 0, 0, Ω_rot * s]

/-- Azimuthal period shift `(0, 0, 0, 2π)` in `(v, r, y, φ)` coordinates. -/
def periodShift4 : Vec4 :=
  (WithLp.equiv 2 (Fin 4 → ℝ)).symm ![0, 0, 0, 2 * Real.pi]

/-- Corotating affine Gaussian null map
`(v, r_aff, y, φ) ↦ ΦT v (Ψ_aff r_aff (Φ_tilde (φ - Ω_rot * v) (m (s_of_y y))))`. -/
def corotAffineMap4 (ΦT : ℝ → Vec4 → Vec4) (Ψ_aff : ℝ → Vec3 → Vec4)
    (Φ_tilde : ℝ → Vec3 → Vec3) (m : ℝ → Vec3) (s_of_y : ℝ → ℝ) (Ω_rot : ℝ) (z : Vec4) : Vec4 :=
  ΦT (z 0) (Ψ_aff (z 1) (Φ_tilde (z 3 - Ω_rot * z 0) (m (s_of_y (z 2)))))

lemma jacobianMat4_add_const (c z : Vec4) :
    jacobianMat4 (fun w : Vec4 => w + c) z = 1 := by
  ext μ ν
  unfold jacobianMat4 pderiv4
  have hd : HasFDerivAt (fun w : Vec4 => (w + c) μ)
      (EuclideanSpace.proj (𝕜 := ℝ) μ) z := by
    have h1 : (fun w : Vec4 => (w + c) μ) = fun w : Vec4 => w μ + c μ := by ext w; simp
    rw [h1]
    simpa using (EuclideanSpace.proj (𝕜 := ℝ) μ).hasFDerivAt.add_const (c μ)
  rw [hd.fderiv]
  fin_cases μ <;> fin_cases ν <;>
    simp [basisVec4, EuclideanSpace.single]

lemma iterPderiv4_add_const_of_inv
    {V : Set Vec4} (hOpen : IsOpen V) {c : Vec4}
    (hmem : ∀ z : Vec4, z + c ∈ V ↔ z ∈ V)
    {F : Vec4 → ℝ} (hF : ContDiffOn ℝ (⊤ : ℕ∞) F V)
    (hinv : ∀ z ∈ V, F (z + c) = F z) (L : List (Fin 4)) :
    ∀ z ∈ V, iterPderiv4 L F (z + c) = iterPderiv4 L F z := by
  induction L with
  | nil => exact fun z hz => hinv z hz
  | cons μ L' ih =>
      intro z hz
      have hzc : z + c ∈ V := (hmem z).mpr hz
      let H : Vec4 → ℝ := iterPderiv4 L' F
      have hH_sm : ContDiffOn ℝ (⊤ : ℕ∞) H V := contDiffOn_iterPderiv4 hOpen hF L'
      have hH_diff_zc : DifferentiableAt ℝ H (z + c) :=
        (hH_sm.contDiffAt (hOpen.mem_nhds hzc)).differentiableAt (by simp)
      have htr : HasFDerivAt (fun w : Vec4 => w + c) (ContinuousLinearMap.id ℝ Vec4) z := by
        simpa using (hasFDerivAt_id z).add_const c
      have hcomp0 := hH_diff_zc.hasFDerivAt.comp z htr
      rw [ContinuousLinearMap.comp_id] at hcomp0
      have hev : (H ∘ fun w : Vec4 => w + c) =ᶠ[𝓝 z] H := by
        filter_upwards [hOpen.mem_nhds hz] with w hw using ih w hw
      have hfd_eq : fderiv ℝ H (z + c) = fderiv ℝ H z :=
        hcomp0.fderiv.symm.trans hev.fderiv_eq
      simp only [iterPderiv4_cons, pderiv4]
      change fderiv ℝ H (z + c) (basisVec4 μ) = fderiv ℝ H z (basisVec4 μ)
      rw [hfd_eq]

lemma pderiv4_zero_eq_neg_mul_pderiv4_three_of_helixShift4
    {r_aff0 Ω_rot : ℝ} {F : Vec4 → ℝ}
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) F (affineGncBox4 r_aff0))
    (hinv : ∀ s : ℝ, ∀ z ∈ affineGncBox4 r_aff0, F (z + helixShift4 Ω_rot s) = F z)
    {z : Vec4} (hz : z ∈ affineGncBox4 r_aff0) :
    pderiv4 0 F z = - Ω_rot * pderiv4 3 F z := by
  have hOpen := isOpen_affineGncBox4 r_aff0
  have hF_diff : DifferentiableAt ℝ F z :=
    (hF.contDiffAt (hOpen.mem_nhds hz)).differentiableAt (by simp)
  let γ : ℝ → Vec4 := fun s => z + helixShift4 Ω_rot s
  let w_dir : Vec4 := (WithLp.equiv 2 (Fin 4 → ℝ)).symm ![1, 0, 0, Ω_rot]
  have hγ0 : γ 0 = z := by
    ext i; fin_cases i <;> simp [γ, helixShift4]
  have hγ_d : HasDerivAt γ w_dir 0 := by
    apply hasDerivAt_vec4_of_coords
    intro μ
    fin_cases μ
    · change HasDerivAt (fun s : ℝ => z 0 + s) 1 0
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (z 0)
    · change HasDerivAt (fun _ : ℝ => z 1 + 0) 0 0
      exact hasDerivAt_const 0 (z 1 + 0)
    · change HasDerivAt (fun _ : ℝ => z 2 + 0) 0 0
      exact hasDerivAt_const 0 (z 2 + 0)
    · change HasDerivAt (fun s : ℝ => z 3 + Ω_rot * s) Ω_rot 0
      have h1 : HasDerivAt (fun s : ℝ => Ω_rot * s) (Ω_rot * 1) 0 :=
        (hasDerivAt_id (0 : ℝ)).const_mul Ω_rot
      rw [mul_one] at h1
      exact h1.const_add (z 3)
  have hF_γ0 : DifferentiableAt ℝ F (γ 0) := by rwa [hγ0]
  have hd_chain := hasDerivAt_comp_vec4_scalar hF_γ0 hγ_d
  rw [hγ0] at hd_chain
  have hconst_fn : (fun s : ℝ => F (γ s)) = fun _ : ℝ => F z := by
    ext s; exact hinv s z hz
  have hd_zero : HasDerivAt (fun s : ℝ => F (γ s)) 0 0 := by
    rw [hconst_fn]; exact hasDerivAt_const 0 (F z)
  have hsum0 := hd_chain.unique hd_zero
  simp only [Fin.sum_univ_four] at hsum0
  have hw0 : w_dir 0 = 1 := rfl
  have hw1 : w_dir 1 = 0 := rfl
  have hw2 : w_dir 2 = 0 := rfl
  have hw3 : w_dir 3 = Ω_rot := rfl
  rw [hw0, hw1, hw2, hw3] at hsum0
  linarith

lemma hasDerivAt_flow_comp_zero
    {g : Sym2Field4} {T : VecField4} {ΦT : ℝ → Vec4 → Vec4}
    {Ω H : Set Vec4} {f_H : Vec4 → ℝ} {ι' : Vec3 → Vec4}
    (hData : RotatingMeanDegenerateHorizonData4 g T ΦT Ω H f_H ι')
    {γ : ℝ → Vec4} {x₀ v₀ : Vec4}
    (hx₀ : x₀ ∈ Ω) (hγ0 : γ 0 = x₀) (hγ_d : HasDerivAt γ v₀ 0) :
    HasDerivAt (fun t => ΦT t (γ t)) (T x₀ + v₀) 0 := by
  have hOpen_Ω := hData.vacuum.isOpen_domain
  have hOpen_prod : IsOpen ((Set.univ : Set ℝ) ×ˢ Ω) := isOpen_univ.prod hOpen_Ω
  have hmem0 : ((0 : ℝ), x₀) ∈ (Set.univ : Set ℝ) ×ˢ Ω := ⟨trivial, hx₀⟩
  have hΦ_diff : DifferentiableAt ℝ (Function.uncurry ΦT) (0, x₀) :=
    (hData.smooth_flow_T.contDiffAt (hOpen_prod.mem_nhds hmem0)).differentiableAt (by simp)
  let L : ℝ × Vec4 →L[ℝ] Vec4 := fderiv ℝ (Function.uncurry ΦT) (0, x₀)
  have hL_10 : L (1, 0) = T x₀ := by
    have hc1 : HasDerivAt (fun t : ℝ => (t, x₀)) ((1 : ℝ), (0 : Vec4)) 0 :=
      (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const 0 x₀)
    have hcomp1 : HasDerivAt ((Function.uncurry ΦT) ∘ fun t : ℝ => (t, x₀)) (L (1, 0)) 0 :=
      hΦ_diff.hasFDerivAt.comp_hasDerivAt 0 hc1
    have hgen : HasDerivAt ((Function.uncurry ΦT) ∘ fun t : ℝ => (t, x₀)) (T x₀) 0 :=
      hasDerivAt_vec4_of_coords fun σ => hData.flow_generator x₀ hx₀ σ
    exact hcomp1.unique hgen
  have hL_0v : L (0, v₀) = v₀ := by
    have hc2 : HasFDerivAt (fun x : Vec4 => ((0 : ℝ), x))
        (ContinuousLinearMap.inr ℝ ℝ Vec4) x₀ :=
      (hasFDerivAt_const (0 : ℝ) x₀).prodMk (hasFDerivAt_id x₀)
    have hcomp2 : HasFDerivAt ((Function.uncurry ΦT) ∘ fun x : Vec4 => ((0 : ℝ), x))
        (L.comp (ContinuousLinearMap.inr ℝ ℝ Vec4)) x₀ :=
      HasFDerivAt.comp (g := Function.uncurry ΦT) x₀ hΦ_diff.hasFDerivAt hc2
    have hev_id : ((Function.uncurry ΦT) ∘ fun x : Vec4 => ((0 : ℝ), x)) =ᶠ[𝓝 x₀]
        (fun x : Vec4 => x) := by
      filter_upwards [hOpen_Ω.mem_nhds hx₀] with x hx using hData.flow_zero x hx
    have hid : HasFDerivAt ((Function.uncurry ΦT) ∘ fun x : Vec4 => ((0 : ℝ), x))
        (ContinuousLinearMap.id ℝ Vec4) x₀ :=
      (hasFDerivAt_id x₀).congr_of_eventuallyEq hev_id
    exact congr_arg (fun M : Vec4 →L[ℝ] Vec4 => M v₀) (hcomp2.unique hid)
  have hcurve : HasDerivAt (fun t : ℝ => (t, γ t)) ((1 : ℝ), v₀) 0 :=
    (hasDerivAt_id (0 : ℝ)).prodMk hγ_d
  have hΦ_at0 : DifferentiableAt ℝ (Function.uncurry ΦT) (0, γ 0) := by rwa [hγ0]
  have hcomp_all : HasDerivAt ((Function.uncurry ΦT) ∘ fun t : ℝ => (t, γ t)) (L (1, v₀)) 0 := by
    have h1 := hΦ_at0.hasFDerivAt.comp_hasDerivAt 0 hcurve
    rwa [hγ0] at h1
  have hdecomp : ((1 : ℝ), v₀) = ((1 : ℝ), (0 : Vec4)) + ((0 : ℝ), v₀) := by ext <;> simp
  rw [hdecomp, map_add, hL_10, hL_0v] at hcomp_all
  exact hcomp_all

private lemma gauss_lemma_4d_cancel
    (M : Matrix (Fin 4) (Fin 4) ℝ)
    (dg Γ : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (V JA dJ1 : Fin 4 → ℝ)
    (hsym : ∀ μ ν : Fin 4, M μ ν = M ν μ)
    (hdsym : ∀ ρ μ ν : Fin 4, dg ρ ν μ = dg ρ μ ν)
    (hΓ : ∀ ν α β : Fin 4,
      (∑ μ : Fin 4, M ν μ * Γ μ α β) =
        (1 / 2 : ℝ) * (dg α β ν + dg β α ν - dg ν α β)) :
    (∑ μ : Fin 4, ∑ ν : Fin 4,
      ((∑ ρ : Fin 4, V ρ * dg ρ μ ν) * V μ * JA ν +
        M μ ν * (-(∑ α : Fin 4, ∑ β : Fin 4, Γ μ α β * V α * V β)) * JA ν +
        M μ ν * V μ * dJ1 ν)) -
    (1 / 2 : ℝ) *
      (∑ μ : Fin 4, ∑ ν : Fin 4,
        ((∑ ρ : Fin 4, JA ρ * dg ρ μ ν) * V μ * V ν +
          M μ ν * dJ1 μ * V ν +
          M μ ν * V μ * dJ1 ν)) = 0 := by
  have hrew :
      (∑ μ : Fin 4, ∑ ν : Fin 4,
        M μ ν * (-(∑ α : Fin 4, ∑ β : Fin 4, Γ μ α β * V α * V β)) * JA ν) =
      -(∑ ν : Fin 4, JA ν *
          ∑ α : Fin 4, ∑ β : Fin 4,
            ((1 / 2 : ℝ) * (dg α β ν + dg β α ν - dg ν α β)) * V α * V β) := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun ν _ => ?_
    have h1 : (∑ μ : Fin 4, M μ ν * (-(∑ α : Fin 4, ∑ β : Fin 4, Γ μ α β * V α * V β)) * JA ν) =
        -(JA ν * ∑ α : Fin 4, ∑ β : Fin 4, (∑ μ : Fin 4, M ν μ * Γ μ α β) * V α * V β) := by
      simp_rw [hsym _ ν]
      simp only [Fin.sum_univ_four]; ring
    rw [h1]; simp_rw [hΓ]
  simp only [Finset.sum_add_distrib]
  rw [hrew]
  simp only [Fin.sum_univ_four,
    hsym 1 0, hsym 2 0, hsym 3 0, hsym 2 1, hsym 3 1, hsym 3 2,
    hdsym _ 1 0, hdsym _ 2 0, hdsym _ 3 0, hdsym _ 2 1, hdsym _ 3 1, hdsym _ 3 2]
  ring

private lemma noether_killing_4d_cancel
    (M : Matrix (Fin 4) (Fin 4) ℝ)
    (dg Γ : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (dT : Fin 4 → Fin 4 → ℝ)
    (V Tv : Fin 4 → ℝ)
    (hsym : ∀ α β : Fin 4, M α β = M β α)
    (hdsym : ∀ ρ α β : Fin 4, dg ρ β α = dg ρ α β)
    (hΓ : ∀ β μ ν : Fin 4,
      (∑ α : Fin 4, M β α * Γ α μ ν) =
        (1 / 2 : ℝ) * (dg μ ν β + dg ν μ β - dg β μ ν)) :
    (∑ α : Fin 4, ∑ β : Fin 4,
      ((∑ ρ : Fin 4, V ρ * dg ρ α β) * V α * Tv β +
        M α β * (-(∑ μ : Fin 4, ∑ ν : Fin 4, Γ α μ ν * V μ * V ν)) * Tv β +
        M α β * V α * (∑ ρ : Fin 4, V ρ * dT ρ β))) -
    (1 / 2 : ℝ) *
      (∑ μ : Fin 4, ∑ ν : Fin 4,
        ((∑ σ : Fin 4, Tv σ * dg σ μ ν) +
         (∑ σ : Fin 4, M σ ν * dT μ σ) +
         (∑ σ : Fin 4, M μ σ * dT ν σ)) * V μ * V ν) = 0 := by
  -- Contract the Lie derivative with V twice in the Gauss identity.
  have h := gauss_lemma_4d_cancel M dg Γ V Tv (fun β => ∑ ρ, V ρ * dT ρ β)
    hsym hdsym hΓ
  rw [sub_eq_zero, sub_eq_zero.mp h]
  congr 1
  simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
  congr 1
  · congr 1
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  · refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private lemma accel_g00_4d_cancel
    (M : Matrix (Fin 4) (Fin 4) ℝ)
    (dg Γ : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (J1 n0 dJ1 : Fin 4 → ℝ)
    (hsym : ∀ μ ν : Fin 4, M μ ν = M ν μ)
    (hdsym : ∀ ρ μ ν : Fin 4, dg ρ ν μ = dg ρ μ ν)
    (hΓ : ∀ μ α β : Fin 4,
      (∑ ν : Fin 4, M μ ν * Γ ν α β) =
        (1 / 2 : ℝ) * (dg α β μ + dg β α μ - dg μ α β)) :
    (∑ μ : Fin 4, ∑ ν : Fin 4,
      ((∑ ρ : Fin 4, J1 ρ * dg ρ μ ν) * n0 μ * n0 ν +
        M μ ν * dJ1 μ * n0 ν +
        M μ ν * n0 μ * dJ1 ν)) -
    2 * (∑ μ : Fin 4, ∑ ν : Fin 4,
      ((∑ ρ : Fin 4, n0 ρ * dg ρ μ ν) * J1 μ * n0 ν +
        M μ ν * dJ1 μ * n0 ν +
        M μ ν * J1 μ * (-(∑ α : Fin 4, ∑ β : Fin 4, Γ ν α β * n0 α * n0 β)))) = 0 := by
  have h := gauss_lemma_4d_cancel M dg Γ n0 J1 dJ1 hsym hdsym hΓ
  have half (X Y : ℝ) (hXY : 1 / 2 * X = Y) : X - 2 * Y = 0 := by linarith
  apply half
  rw [← sub_eq_zero.mp h, Finset.sum_comm]
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
  simp_rw [hsym ν μ, hdsym _ μ ν]
  ring

private lemma differentiableAt_sectionGeneratorVec4_coord
    {g : Sym2Field4} {T : VecField4} {ΦT : ℝ → Vec4 → Vec4}
    {Ω H : Set Vec4} {f_H : Vec4 → ℝ} {ι_HI : Vec3 → Vec4}
    (hData_HI : RotatingMeanDegenerateHorizonData4 g T ΦT Ω H f_H ι_HI)
    {q : Vec3} (hq : q ∈ unitSphere2) (μ : Fin 4) :
    DifferentiableAt ℝ (fun w : Vec3 => sectionGeneratorVec4 g T ι_HI w μ) q := by
  have hqΩ := hData_HI.section_mapsTo_domain hq
  have hdet := sectionGramMat3_det_pos hq (hData_HI.vacuum.lorentzian _ hqΩ).isSymm
    (hData_HI.section_spacelike q hq)
  exact differentiableAt_sectionGenerator_coord hData_HI.vacuum.isOpen_domain hqΩ hdet.ne'
    hData_HI.vacuum.smooth hData_HI.smooth_T hData_HI.smooth_section μ

private lemma hasDerivAt_pderiv4_flow_along_curve
    {g : Sym2Field4} {T : VecField4} {ΦT : ℝ → Vec4 → Vec4}
    {Ω H : Set Vec4} {f_H : Vec4 → ℝ} {ι_HI : Vec3 → Vec4}
    (hData_HI : RotatingMeanDegenerateHorizonData4 g T ΦT Ω H f_H ι_HI)
    {x_v : ℝ → Vec4} {x₀ wx0 : Vec4}
    (hx_Ω : ∀ v : ℝ, x_v v ∈ Ω) (hx0 : x_v 0 = x₀)
    (hxv_d : HasDerivAt x_v wx0 0) (σ μ : Fin 4) :
    HasDerivAt (fun v : ℝ => pderiv4 μ (fun x => ΦT v x σ) (x_v v))
      (pderiv4 μ (fun x => T x σ) x₀) 0 := by
  have hOpen_Ω : IsOpen Ω := hData_HI.vacuum.isOpen_domain
  have hx₀_Ω : x₀ ∈ Ω := hx0 ▸ hx_Ω 0
  let U_prod : Set (ℝ × Vec4) := (Set.univ : Set ℝ) ×ˢ Ω
  have hOpen_prod : IsOpen U_prod := isOpen_univ.prod hOpen_Ω
  let g_σ : ℝ × Vec4 → ℝ := fun u => ΦT u.1 u.2 σ
  have hgσ_sm : ContDiffOn ℝ (⊤ : ℕ∞) g_σ U_prod :=
    (contDiffOn_const (c := EuclideanSpace.proj (𝕜 := ℝ) σ)).clm_apply hData_HI.smooth_flow_T
  have hgσ_at0 : ContDiffAt ℝ (⊤ : ℕ∞) g_σ (0, x₀) :=
    hgσ_sm.contDiffAt (hOpen_prod.mem_nhds ⟨trivial, hx₀_Ω⟩)
  let G_pΦ : ℝ × Vec4 → ℝ := fun p => fderiv ℝ g_σ p ((0 : ℝ), basisVec4 μ)
  have hGpΦ_sm : ContDiffOn ℝ (⊤ : ℕ∞) G_pΦ U_prod :=
    (hgσ_sm.fderiv_of_isOpen hOpen_prod (by simp)).clm_apply contDiffOn_const
  have hFpΦ_eq : ∀ p ∈ U_prod, pderiv4 μ (fun x => ΦT p.1 x σ) p.2 = G_pΦ p := by
    rintro ⟨v, x⟩ ⟨_, hx⟩
    have hu_diff : DifferentiableAt ℝ g_σ (v, x) :=
      (hgσ_sm.contDiffAt (hOpen_prod.mem_nhds ⟨trivial, hx⟩)).differentiableAt (by simp)
    have hv_in : HasFDerivAt (fun y : Vec4 => (v, y))
        (ContinuousLinearMap.inr ℝ ℝ Vec4) x :=
      (hasFDerivAt_const v x).prodMk (hasFDerivAt_id x)
    unfold pderiv4
    change fderiv ℝ (g_σ ∘ fun y : Vec4 => (v, y)) x (basisVec4 μ) =
      fderiv ℝ g_σ (v, x) ((0 : ℝ), basisVec4 μ)
    rw [(hu_diff.hasFDerivAt.comp x hv_in).fderiv]
    rfl
  have hGpΦ_diff : DifferentiableAt ℝ G_pΦ (0, x₀) :=
    (hGpΦ_sm.contDiffAt (hOpen_prod.mem_nhds ⟨trivial, hx₀_Ω⟩)).differentiableAt (by simp)
  have hGpΦ_0x : ∀ wx : Vec4, fderiv ℝ G_pΦ (0, x₀) ((0 : ℝ), wx) = 0 := by
    intro wx
    have hev_const : (G_pΦ ∘ fun x : Vec4 => ((0 : ℝ), x)) =ᶠ[𝓝 x₀]
        fun _ : Vec4 => (if σ = μ then (1 : ℝ) else 0) := by
      filter_upwards [hOpen_Ω.mem_nhds hx₀_Ω] with x hx
      change G_pΦ (0, x) = _
      rw [← hFpΦ_eq (0, x) ⟨trivial, hx⟩]
      have hev_id : (fun y : Vec4 => ΦT 0 y σ) =ᶠ[𝓝 x]
          fun y : Vec4 => (EuclideanSpace.proj (𝕜 := ℝ) σ) y := by
        filter_upwards [hOpen_Ω.mem_nhds hx] with y hy
        exact congr_arg (fun w : Vec4 => w σ) (hData_HI.flow_zero y hy)
      unfold pderiv4
      rw [hev_id.fderiv_eq, (EuclideanSpace.proj (𝕜 := ℝ) σ).fderiv]
      fin_cases σ <;> fin_cases μ <;> simp [basisVec4, EuclideanSpace.single]
    have hc1 : HasFDerivAt (G_pΦ ∘ fun x : Vec4 => ((0 : ℝ), x))
        ((fderiv ℝ G_pΦ (0, x₀)).comp (ContinuousLinearMap.inr ℝ ℝ Vec4)) x₀ :=
      HasFDerivAt.comp (g := G_pΦ) x₀ hGpΦ_diff.hasFDerivAt
        ((hasFDerivAt_const (0 : ℝ) x₀).prodMk (hasFDerivAt_id x₀))
    have hc2 : HasFDerivAt (G_pΦ ∘ fun x : Vec4 => ((0 : ℝ), x)) 0 x₀ :=
      (hasFDerivAt_const (𝕜 := ℝ) (if σ = μ then (1 : ℝ) else 0) x₀).congr_of_eventuallyEq
        hev_const
    exact congr_arg (fun L : Vec4 →L[ℝ] ℝ => L wx) (hc1.unique hc2)
  have hGpΦ_10 : fderiv ℝ G_pΦ (0, x₀) ((1 : ℝ), (0 : Vec4)) =
      pderiv4 μ (fun x => T x σ) x₀ := by
    have hfd_diff : DifferentiableAt ℝ (fderiv ℝ g_σ) (0, x₀) :=
      ((hgσ_sm.fderiv_of_isOpen hOpen_prod (m := (⊤ : ℕ∞)) (by simp)).contDiffAt
        (hOpen_prod.mem_nhds ⟨trivial, hx₀_Ω⟩)).differentiableAt (by simp)
    have hclm1 : fderiv ℝ G_pΦ (0, x₀) ((1 : ℝ), (0 : Vec4)) =
        fderiv ℝ (fderiv ℝ g_σ) (0, x₀) ((1 : ℝ), (0 : Vec4)) ((0 : ℝ), basisVec4 μ) := by
      have h1 : HasFDerivAt ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), basisVec4 μ)) ∘ fderiv ℝ g_σ)
          ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), basisVec4 μ)).comp
            (fderiv ℝ (fderiv ℝ g_σ) (0, x₀))) (0, x₀) :=
        HasFDerivAt.comp (0, x₀)
          (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), basisVec4 μ)).hasFDerivAt hfd_diff.hasFDerivAt
      exact congr_arg (fun L : ℝ × Vec4 →L[ℝ] ℝ => L ((1 : ℝ), (0 : Vec4))) h1.fderiv
    have hsymm2 :
        fderiv ℝ (fderiv ℝ g_σ) (0, x₀) ((1 : ℝ), (0 : Vec4)) ((0 : ℝ), basisVec4 μ) =
        fderiv ℝ (fderiv ℝ g_σ) (0, x₀) ((0 : ℝ), basisVec4 μ) ((1 : ℝ), (0 : Vec4)) :=
      hgσ_at0.isSymmSndFDerivAt (by simp) _ _
    have hT_on_Ω : (fun x : Vec4 => fderiv ℝ g_σ (0, x) ((1 : ℝ), (0 : Vec4))) =ᶠ[𝓝 x₀]
        fun x : Vec4 => T x σ := by
      filter_upwards [hOpen_Ω.mem_nhds hx₀_Ω] with x hx
      have hdiff_0x : DifferentiableAt ℝ g_σ (0, x) :=
        (hgσ_sm.contDiffAt (hOpen_prod.mem_nhds ⟨trivial, hx⟩)).differentiableAt (by simp)
      have hc_t : HasDerivAt (g_σ ∘ fun t : ℝ => (t, x))
          (fderiv ℝ g_σ (0, x) ((1 : ℝ), (0 : Vec4))) 0 :=
        hdiff_0x.hasFDerivAt.comp_hasDerivAt 0
          ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const 0 x))
      exact hc_t.unique (hData_HI.flow_generator x hx σ)
    have hclm2 :
        fderiv ℝ (fun x : Vec4 => fderiv ℝ g_σ (0, x) ((1 : ℝ), (0 : Vec4)))
          x₀ (basisVec4 μ) =
        fderiv ℝ (fderiv ℝ g_σ) (0, x₀) ((0 : ℝ), basisVec4 μ) ((1 : ℝ), (0 : Vec4)) := by
      let ev10 : (ℝ × Vec4 →L[ℝ] ℝ) →L[ℝ] ℝ :=
        ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : Vec4))
      have h2 : HasFDerivAt (ev10 ∘ fderiv ℝ g_σ)
          (ev10.comp (fderiv ℝ (fderiv ℝ g_σ) (0, x₀))) (0, x₀) :=
        HasFDerivAt.comp (0, x₀) ev10.hasFDerivAt hfd_diff.hasFDerivAt
      have h3 : HasFDerivAt ((ev10 ∘ fderiv ℝ g_σ) ∘ fun x : Vec4 => ((0 : ℝ), x))
          ((ev10.comp (fderiv ℝ (fderiv ℝ g_σ) (0, x₀))).comp
            (ContinuousLinearMap.inr ℝ ℝ Vec4)) x₀ :=
        HasFDerivAt.comp x₀ h2 ((hasFDerivAt_const (0 : ℝ) x₀).prodMk (hasFDerivAt_id x₀))
      exact congr_arg (fun L : Vec4 →L[ℝ] ℝ => L (basisVec4 μ)) h3.fderiv
    rw [hclm1, hsymm2, ← hclm2, hT_on_Ω.fderiv_eq]
    rfl
  have hcurve_d : HasDerivAt (fun v : ℝ => (v, x_v v)) ((1 : ℝ), wx0) 0 :=
    (hasDerivAt_id (0 : ℝ)).prodMk hxv_d
  have hGpΦ_at0 : DifferentiableAt ℝ G_pΦ (0, x_v 0) := by rwa [hx0]
  have hd_Gcomp : HasDerivAt (G_pΦ ∘ fun v : ℝ => (v, x_v v))
      (fderiv ℝ G_pΦ (0, x₀) ((1 : ℝ), wx0)) 0 := by
    have h1 := hGpΦ_at0.hasFDerivAt.comp_hasDerivAt 0 hcurve_d
    rwa [hx0] at h1
  have hdecomp : ((1 : ℝ), wx0) = ((1 : ℝ), (0 : Vec4)) + ((0 : ℝ), wx0) := by ext <;> simp
  rw [hdecomp, map_add, hGpΦ_10, hGpΦ_0x wx0, add_zero] at hd_Gcomp
  have hfn_eq : (fun v : ℝ => pderiv4 μ (fun x => ΦT v x σ) (x_v v)) =
      (G_pΦ ∘ fun v : ℝ => (v, x_v v)) := by
    ext v; exact hFpΦ_eq (v, x_v v) ⟨trivial, hx_Ω v⟩
  rwa [hfn_eq]

/-- Full structural and horizon boundary properties of the corotating affine Gaussian null pullback
metric `G_aff = pullbackSym2_4 Ξ_aff g` on `affineGncBox4 r_aff0`:
* `Ξ_aff : affineGncBox4 r_aff0 → Ω` is `C^∞` and `G_aff` is symmetric and `C^∞`;
* `G_aff` is invariant under `helixShift4 Ω_rot s` and `periodShift4` on `affineGncBox4 r_aff0`;
* `G_aff` satisfies the exact affine Gaussian null gauge `G_aff z 1 0 = 1`, `G_aff z 1 1 = 0`,
  `G_aff z 1 2 = 0`, `G_aff z 1 3 = 0` everywhere on `affineGncBox4 r_aff0`;
* on `{z ∈ affineGncBox4 r_aff0 | z 1 = 0}`, `G_aff z 0 0 = 0`,
  `pderiv4 1 (fun w => G_aff w 0 0) z = 0`, `G_aff z 0 2 = 0`, `G_aff z 0 3 = 0`,
  `G_aff z 2 2 = R_0_sq / P (z 2)`, `G_aff z 2 3 = 0`, `G_aff z 3 3 = R_0_sq * P (z 2)`, and
  `(jacobianMat4 Ξ_aff z).det ≠ 0`. -/
theorem corotating_affine_gnc_metric_properties
    {g : Sym2Field4} {T : VecField4} {ΦT : ℝ → Vec4 → Vec4}
    {Ω H : Set Vec4} {f_H : Vec4 → ℝ} {ι_HI : Vec3 → Vec4}
    (hData_HI : RotatingMeanDegenerateHorizonData4 g T ΦT Ω H f_H ι_HI)
    (hzero_acc : ∀ q ∈ unitSphere2, sectionGeneratorAccel4 g T ι_HI q = 0)
    {Φ_tilde : ℝ → Vec3 → Vec3} {Z_rad : Vec3 → Vec3} {Ω_rot : ℝ}
    {m m' J_perp : ℝ → Vec3} {R_jac : ℝ → ℝ} {L_mer : ℝ}
    (hΩ_ne : Ω_rot ≠ 0)
    (hΦ_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry Φ_tilde) ((Set.univ : Set ℝ) ×ˢ shellO_S2))
    (hΦ_S2 : ∀ θ : ℝ, MapsTo (Φ_tilde θ) unitSphere2 unitSphere2)
    (hΦ_add_2pi : ∀ θ : ℝ, ∀ q ∈ shellO_S2, Φ_tilde (θ + 2 * Real.pi) q = Φ_tilde θ q)
    (hΦ_deriv : ∀ θ : ℝ, ∀ q ∈ shellO_S2, HasDerivAt (fun s => Φ_tilde s q) (Z_rad (Φ_tilde θ q)) θ)
    (hZ_S2 : ∀ q ∈ unitSphere2,
      Z_rad q = Ω_rot⁻¹ • sectionShiftParam3 g T ι_HI q ∧ @inner ℝ Vec3 _ q (Z_rad q) = 0)
    (hΦ_tan : ∀ θ : ℝ, ∀ {q v : Vec3}, q ∈ unitSphere2 → @inner ℝ Vec3 _ q v = 0 →
      @inner ℝ Vec3 _ (Φ_tilde θ q) (fderiv ℝ (Φ_tilde θ) q v) = 0)
    (hΦ_iso : ∀ θ : ℝ, ∀ q ∈ shellO_S2, ∀ u w : Vec3,
      bilin3 (cylMetricMat3 g ι_HI (Φ_tilde θ q))
        (fderiv ℝ (Φ_tilde θ) q u) (fderiv ℝ (Φ_tilde θ) q w) =
        bilin3 (cylMetricMat3 g ι_HI q) u w)
    (hm_sm : ContDiff ℝ (⊤ : ℕ∞) m)
    (hm_frame : ∀ s : ℝ,
      m s ∈ unitSphere2 ∧
      @inner ℝ Vec3 _ (m s) (m' s) = 0 ∧
      @inner ℝ Vec3 _ (m s) (J_perp s) = 0 ∧
      bilin3 (cylMetricMat3 g ι_HI (m s)) (m' s) (m' s) = 1 ∧
      bilin3 (cylMetricMat3 g ι_HI (m s)) (J_perp s) (J_perp s) = 1 ∧
      bilin3 (cylMetricMat3 g ι_HI (m s)) (m' s) (J_perp s) = 0 ∧
      HasDerivAt m (m' s) s)
    (hZ_along_rot : ∀ θ s : ℝ,
      Z_rad (Φ_tilde θ (m s)) = R_jac s • (fderiv ℝ (Φ_tilde θ) (m s) (J_perp s)))
    (hR_pos_Ioo : ∀ s ∈ Ioo 0 L_mer, 0 < R_jac s)
    {r_aff0 : ℝ} {Ψ_aff V_aff : ℝ → Vec3 → Vec4}
    (hr0_pos : 0 < r_aff0)
    (hΨ_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry Ψ_aff) (Ioo (-r_aff0) r_aff0 ×ˢ shellO_S2))
    (hΨ_Ω : ∀ r ∈ Ioo (-r_aff0) r_aff0, ∀ x ∈ shellO_S2, Ψ_aff r x ∈ Ω)
    (hrad_inv : ∀ r ∈ Ioo (-r_aff0) r_aff0, ∀ x ∈ shellO_S2,
      Ψ_aff r (radProjS2 x) = Ψ_aff r x ∧ V_aff r (radProjS2 x) = V_aff r x)
    (h0_val : ∀ p ∈ unitSphere2, Ψ_aff 0 p = ι_HI p ∧ V_aff 0 p = sectionTransverseNull4 g T f_H ι_HI p)
    (hode_both : ∀ r ∈ Ioo (-r_aff0) r_aff0, ∀ x ∈ shellO_S2,
      HasDerivAt (fun s => Ψ_aff s x) (V_aff r x) r ∧
      ∀ σ : Fin 4,
        HasDerivAt (fun s => V_aff s x σ)
          (-(∑ μ : Fin 4, ∑ ν : Fin 4,
            christoffel4 g (Ψ_aff r x) σ μ ν * V_aff r x μ * V_aff r x ν)) r)
    (hnull_all : ∀ r ∈ Ioo (-r_aff0) r_aff0, ∀ x ∈ shellO_S2,
      quadForm4 (g (Ψ_aff r x)) (V_aff r x) = 0)
    {R_0_sq : ℝ} {s_of_y P : ℝ → ℝ}
    (hR0_pos : 0 < R_0_sq)
    (hs_sm : ContDiffOn ℝ (⊤ : ℕ∞) s_of_y (Ioo (-1 : ℝ) 1))
    (hs_maps : MapsTo s_of_y (Ioo (-1 : ℝ) 1) (Ioo 0 L_mer))
    (hs_deriv : ∀ y ∈ Ioo (-1 : ℝ) 1, HasDerivAt s_of_y (R_0_sq / R_jac (s_of_y y)) y)
    (hP_pos : ∀ y ∈ Ioo (-1 : ℝ) 1, 0 < P y ∧ P y = (R_jac (s_of_y y)) ^ 2 / R_0_sq) :
    let V_box := affineGncBox4 r_aff0
    let Ξ_aff := corotAffineMap4 ΦT Ψ_aff Φ_tilde m s_of_y Ω_rot
    let G_aff := pullbackSym2_4 Ξ_aff g
    ContDiffOn ℝ (⊤ : ℕ∞) Ξ_aff V_box ∧
    MapsTo Ξ_aff V_box Ω ∧
    (∀ α β : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => G_aff z α β) V_box) ∧
    (∀ z ∈ V_box, (G_aff z).IsSymm) ∧
    (∀ s : ℝ, ∀ z ∈ V_box, G_aff (z + helixShift4 Ω_rot s) = G_aff z) ∧
    (∀ z ∈ V_box, G_aff (z + periodShift4) = G_aff z) ∧
    (∀ z ∈ V_box,
      G_aff z 1 0 = 1 ∧ G_aff z 0 1 = 1 ∧
      G_aff z 1 1 = 0 ∧
      G_aff z 1 2 = 0 ∧ G_aff z 2 1 = 0 ∧
      G_aff z 1 3 = 0 ∧ G_aff z 3 1 = 0) ∧
    (∀ z ∈ V_box, z 1 = 0 →
      G_aff z 0 0 = 0 ∧
      pderiv4 1 (fun w => G_aff w 0 0) z = 0 ∧
      G_aff z 0 2 = 0 ∧ G_aff z 2 0 = 0 ∧
      G_aff z 0 3 = 0 ∧ G_aff z 3 0 = 0 ∧
      G_aff z 2 2 = R_0_sq / P (z 2) ∧
      G_aff z 2 3 = 0 ∧ G_aff z 3 2 = 0 ∧
      G_aff z 3 3 = R_0_sq * P (z 2) ∧
      (jacobianMat4 Ξ_aff z).det ≠ 0) := by
  intro V_box Ξ_aff G_aff
  have hOpen_V : IsOpen V_box := isOpen_affineGncBox4 r_aff0
  have hOpen_Ω : IsOpen Ω := hData_HI.vacuum.isOpen_domain
  have hOpen_sh : IsOpen shellO_S2 := isOpen_shellO_S2
  have hdet_Ω : ∀ x ∈ Ω, (g x).det ≠ 0 :=
    fun x hx => (hData_HI.vacuum.lorentzian x hx).det_neg.ne
  have hL0_props := sectionTransverseNull4_properties hData_HI
  -- Step 1: Smoothness and domain of Ξ_aff and G_aff
  let pr0 : Vec4 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)
  let pr1 : Vec4 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)
  let pr2 : Vec4 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)
  let pr3 : Vec4 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)
  let q_map : Vec4 → Vec3 := fun z => Φ_tilde (z 3 - Ω_rot * z 0) (m (s_of_y (z 2)))
  have hq_S2 : ∀ z ∈ V_box, q_map z ∈ unitSphere2 :=
    fun z _ => hΦ_S2 _ (hm_frame (s_of_y (z 2))).1
  have hq_sh : ∀ z ∈ V_box, q_map z ∈ shellO_S2 :=
    fun z hz => unitSphere2_subset_shellO_S2 (hq_S2 z hz)
  have hq_sm : ContDiffOn ℝ (⊤ : ℕ∞) q_map V_box := by
    have hθ_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Vec4 => z 3 - Ω_rot * z 0) V_box :=
      pr3.contDiff.contDiffOn.sub (contDiffOn_const.mul pr0.contDiff.contDiffOn)
    have hms_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Vec4 => m (s_of_y (z 2))) V_box :=
      hm_sm.comp_contDiffOn (hs_sm.comp pr2.contDiff.contDiffOn fun _ hz => hz.2)
    exact hΦ_sm.comp (hθ_sm.prodMk hms_sm) fun z _ =>
      ⟨trivial, unitSphere2_subset_shellO_S2 (hm_frame (s_of_y (z 2))).1⟩
  let ψ_map : Vec4 → Vec4 := fun z => Ψ_aff (z 1) (q_map z)
  have hψ_Ω : ∀ z ∈ V_box, ψ_map z ∈ Ω :=
    fun z hz => hΨ_Ω (z 1) hz.1 (q_map z) (hq_sh z hz)
  have hψ_sm : ContDiffOn ℝ (⊤ : ℕ∞) ψ_map V_box :=
    hΨ_sm.comp (pr1.contDiff.contDiffOn.prodMk hq_sm) fun z hz => ⟨hz.1, hq_sh z hz⟩
  have hΞ_sm : ContDiffOn ℝ (⊤ : ℕ∞) Ξ_aff V_box :=
    hData_HI.smooth_flow_T.comp (pr0.contDiff.contDiffOn.prodMk hψ_sm)
      fun z hz => ⟨trivial, hψ_Ω z hz⟩
  have hΞ_maps : MapsTo Ξ_aff V_box Ω :=
    fun z hz => hData_HI.flow_mapsTo (z 0) (hψ_Ω z hz)
  have hJ_sm : ∀ μ α : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => jacobianMat4 Ξ_aff z μ α) V_box :=
    contDiffOn_jacobianMat4 hOpen_V hΞ_sm
  have hG_fn : ∀ α β : Fin 4,
      (fun z => G_aff z α β) = fun z =>
        ∑ μ : Fin 4, ∑ ν : Fin 4,
          g (Ξ_aff z) μ ν * jacobianMat4 Ξ_aff z μ α * jacobianMat4 Ξ_aff z ν β := by
    intro α β; ext z; dsimp only [G_aff, pullbackSym2_4]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four]; ring
  have hG_sm : ∀ α β : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => G_aff z α β) V_box := by
    intro α β
    rw [hG_fn α β]
    exact ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ =>
      (((hData_HI.vacuum.smooth μ ν).comp hΞ_sm hΞ_maps).mul (hJ_sm μ α)).mul (hJ_sm ν β)
  have hG_symm : ∀ z ∈ V_box, (G_aff z).IsSymm := by
    intro z hz
    change ((jacobianMat4 Ξ_aff z).transpose * g (Ξ_aff z) * jacobianMat4 Ξ_aff z).transpose =
      (jacobianMat4 Ξ_aff z).transpose * g (Ξ_aff z) * jacobianMat4 Ξ_aff z
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose]
    rw [(hData_HI.vacuum.lorentzian (Ξ_aff z) (hΞ_maps hz)).isSymm.eq, Matrix.mul_assoc]
  -- Step 2: Helical shift invariance and 2π azimuthal periodicity
  have hhelix_mem : ∀ s : ℝ, ∀ z : Vec4, z + helixShift4 Ω_rot s ∈ V_box ↔ z ∈ V_box := by
    intro s z; simp [V_box, affineGncBox4, helixShift4]
  have hper_mem : ∀ z : Vec4, z + periodShift4 ∈ V_box ↔ z ∈ V_box := by
    intro z; simp [V_box, affineGncBox4, periodShift4]
  have hG_helix : ∀ s : ℝ, ∀ z ∈ V_box, G_aff (z + helixShift4 Ω_rot s) = G_aff z := by
    intro s z hz
    have hzc : z + helixShift4 Ω_rot s ∈ V_box := (hhelix_mem s z).mpr hz
    have hΞ_eq_fn : (Ξ_aff ∘ fun w : Vec4 => w + helixShift4 Ω_rot s) =ᶠ[𝓝 z]
        (ΦT s ∘ Ξ_aff) := by
      filter_upwards [hOpen_V.mem_nhds hz] with w hw
      have hw0 : (w + helixShift4 Ω_rot s) 0 = w 0 + s := by simp [helixShift4]
      have hw1 : (w + helixShift4 Ω_rot s) 1 = w 1 := by simp [helixShift4]
      have hw2 : (w + helixShift4 Ω_rot s) 2 = w 2 := by simp [helixShift4]
      have hw3 : (w + helixShift4 Ω_rot s) 3 = w 3 + Ω_rot * s := by simp [helixShift4]
      dsimp only [Function.comp_apply, Ξ_aff, corotAffineMap4]
      rw [hw0, hw1, hw2, hw3]
      have hangle : w 3 + Ω_rot * s - Ω_rot * (w 0 + s) = w 3 - Ω_rot * w 0 := by ring
      rw [hangle, add_comm (w 0) s, hData_HI.flow_add s (w 0) _ (hψ_Ω w hw)]
    have hΞ_diff_z : DifferentiableAt ℝ Ξ_aff z :=
      (hΞ_sm.contDiffAt (hOpen_V.mem_nhds hz)).differentiableAt (by simp)
    have hΞ_diff_zc : DifferentiableAt ℝ Ξ_aff (z + helixShift4 Ω_rot s) :=
      (hΞ_sm.contDiffAt (hOpen_V.mem_nhds hzc)).differentiableAt (by simp)
    have hΦT_diff : DifferentiableAt ℝ (ΦT s) (Ξ_aff z) := by
      have hc : ContDiffOn ℝ (⊤ : ℕ∞) (ΦT s) Ω :=
        hData_HI.smooth_flow_T.comp (contDiffOn_const.prodMk contDiffOn_id)
          fun x hx => ⟨trivial, hx⟩
      exact (hc.contDiffAt (hOpen_Ω.mem_nhds (hΞ_maps hz))).differentiableAt (by simp)
    have htr_diff : DifferentiableAt ℝ (fun w : Vec4 => w + helixShift4 Ω_rot s) z :=
      differentiableAt_id.add (differentiableAt_const _)
    have hJ_lhs : jacobianMat4 Ξ_aff (z + helixShift4 Ω_rot s) =
        jacobianMat4 (Ξ_aff ∘ fun w : Vec4 => w + helixShift4 Ω_rot s) z := by
      rw [jacobianMat4_comp (Ψ := Ξ_aff) (Φ := fun w : Vec4 => w + helixShift4 Ω_rot s)
            hΞ_diff_zc htr_diff,
          jacobianMat4_add_const, Matrix.mul_one]
    have hJ_congr : jacobianMat4 (Ξ_aff ∘ fun w : Vec4 => w + helixShift4 Ω_rot s) z =
        jacobianMat4 (ΦT s ∘ Ξ_aff) z := by
      ext μ α; unfold jacobianMat4 pderiv4
      have hev_μ : (fun w : Vec4 => ((Ξ_aff ∘ fun u : Vec4 => u + helixShift4 Ω_rot s) w) μ) =ᶠ[𝓝 z]
          fun w : Vec4 => ((ΦT s ∘ Ξ_aff) w) μ :=
        hΞ_eq_fn.fun_comp (fun v : Vec4 => v μ)
      exact congr_arg (fun L : Vec4 →L[ℝ] ℝ => L (basisVec4 α)) hev_μ.fderiv_eq
    have hJ_rhs : jacobianMat4 (ΦT s ∘ Ξ_aff) z =
        jacobianMat4 (ΦT s) (Ξ_aff z) * jacobianMat4 Ξ_aff z :=
      jacobianMat4_comp hΦT_diff hΞ_diff_z
    have hJ_all : jacobianMat4 Ξ_aff (z + helixShift4 Ω_rot s) =
        jacobianMat4 (ΦT s) (Ξ_aff z) * jacobianMat4 Ξ_aff z :=
      hJ_lhs.trans (hJ_congr.trans hJ_rhs)
    have hpt : Ξ_aff (z + helixShift4 Ω_rot s) = ΦT s (Ξ_aff z) := hΞ_eq_fn.self_of_nhds
    dsimp only [G_aff, pullbackSym2_4]
    rw [hJ_all, hpt, Matrix.transpose_mul]
    calc (jacobianMat4 Ξ_aff z).transpose * (jacobianMat4 (ΦT s) (Ξ_aff z)).transpose *
          g (ΦT s (Ξ_aff z)) * (jacobianMat4 (ΦT s) (Ξ_aff z) * jacobianMat4 Ξ_aff z)
        = (jacobianMat4 Ξ_aff z).transpose *
            (pullbackSym2_4 (ΦT s) g (Ξ_aff z)) * jacobianMat4 Ξ_aff z := by
          dsimp only [pullbackSym2_4]; simp only [Matrix.mul_assoc]
      _ = (jacobianMat4 Ξ_aff z).transpose * g (Ξ_aff z) * jacobianMat4 Ξ_aff z := by
          rw [stationary_flow_isometry hData_HI s (Ξ_aff z) (hΞ_maps hz)]
  have hG_per : ∀ z ∈ V_box, G_aff (z + periodShift4) = G_aff z := by
    intro z hz
    have hzc : z + periodShift4 ∈ V_box := (hper_mem z).mpr hz
    have hΞ_eq_fn : (Ξ_aff ∘ fun w : Vec4 => w + periodShift4) =ᶠ[𝓝 z] Ξ_aff := by
      filter_upwards [hOpen_V.mem_nhds hz] with w _
      have hw0 : (w + periodShift4) 0 = w 0 := by simp [periodShift4]
      have hw1 : (w + periodShift4) 1 = w 1 := by simp [periodShift4]
      have hw2 : (w + periodShift4) 2 = w 2 := by simp [periodShift4]
      have hw3 : (w + periodShift4) 3 = w 3 + 2 * Real.pi := by simp [periodShift4]
      dsimp only [Function.comp_apply, Ξ_aff, corotAffineMap4]
      rw [hw0, hw1, hw2, hw3]
      have hangle : w 3 + 2 * Real.pi - Ω_rot * w 0 = (w 3 - Ω_rot * w 0) + 2 * Real.pi := by ring
      rw [hangle, hΦ_add_2pi _ _ (unitSphere2_subset_shellO_S2 (hm_frame (s_of_y (w 2))).1)]
    have hΞ_diff_zc : DifferentiableAt ℝ Ξ_aff (z + periodShift4) :=
      (hΞ_sm.contDiffAt (hOpen_V.mem_nhds hzc)).differentiableAt (by simp)
    have htr_diff : DifferentiableAt ℝ (fun w : Vec4 => w + periodShift4) z :=
      differentiableAt_id.add (differentiableAt_const _)
    have hJ_lhs : jacobianMat4 Ξ_aff (z + periodShift4) =
        jacobianMat4 (Ξ_aff ∘ fun w : Vec4 => w + periodShift4) z := by
      rw [jacobianMat4_comp (Ψ := Ξ_aff) (Φ := fun w : Vec4 => w + periodShift4)
            hΞ_diff_zc htr_diff,
          jacobianMat4_add_const, Matrix.mul_one]
    have hJ_eq : jacobianMat4 Ξ_aff (z + periodShift4) = jacobianMat4 Ξ_aff z := by
      rw [hJ_lhs]
      ext μ α; unfold jacobianMat4 pderiv4
      have hev_μ : (fun w : Vec4 => ((Ξ_aff ∘ fun u : Vec4 => u + periodShift4) w) μ) =ᶠ[𝓝 z]
          fun w : Vec4 => Ξ_aff w μ :=
        hΞ_eq_fn.fun_comp (fun v : Vec4 => v μ)
      exact congr_arg (fun L : Vec4 →L[ℝ] ℝ => L (basisVec4 α)) hev_μ.fderiv_eq
    have hpt : Ξ_aff (z + periodShift4) = Ξ_aff z := hΞ_eq_fn.self_of_nhds
    dsimp only [G_aff, pullbackSym2_4]
    rw [hJ_eq, hpt]
  -- Step 3: Coordinate tangent vectors of Ξ_aff at z₀ = (0, r, y, φ) ∈ V_box
  let mkZ4 : ℝ → ℝ → ℝ → ℝ → Vec4 := fun v r y φ =>
    (WithLp.equiv 2 (Fin 4 → ℝ)).symm ![v, r, y, φ]
  have hmk_mem : ∀ v r y φ : ℝ, r ∈ Ioo (-r_aff0) r_aff0 → y ∈ Ioo (-1 : ℝ) 1 →
      mkZ4 v r y φ ∈ V_box := fun _ _ _ _ hr hy => ⟨hr, hy⟩
  have hG_bilin : ∀ z ∈ V_box, ∀ α β : Fin 4,
      G_aff z α β =
        bilinForm4 (g (Ξ_aff z))
          (fderiv ℝ Ξ_aff z (basisVec4 α)) (fderiv ℝ Ξ_aff z (basisVec4 β)) := by
    intro z hz α β
    have hdiff : DifferentiableAt ℝ Ξ_aff z :=
      (hΞ_sm.contDiffAt (hOpen_V.mem_nhds hz)).differentiableAt (by simp)
    rw [bilinForm4_pullbackSym2_4_eq hdiff]
    dsimp only [G_aff]
    fin_cases α <;> fin_cases β <;>
      simp [bilinForm4, basisVec4, EuclideanSpace.single]
  have hcol_deriv : ∀ z ∈ V_box, ∀ α : Fin 4,
      HasDerivAt (fun t : ℝ => Ξ_aff (z + (t - z α) • basisVec4 α))
        (fderiv ℝ Ξ_aff z (basisVec4 α)) (z α) := by
    intro z hz α
    have hdiff : DifferentiableAt ℝ Ξ_aff z :=
      (hΞ_sm.contDiffAt (hOpen_V.mem_nhds hz)).differentiableAt (by simp)
    let γ : ℝ → Vec4 := fun t => z + (t - z α) • basisVec4 α
    have hγ0 : γ (z α) = z := by simp [γ]
    have hγ_d : HasDerivAt γ (basisVec4 α) (z α) := by
      have h1 : HasDerivAt (fun t : ℝ => t - z α) 1 (z α) := by
        simpa using (hasDerivAt_id (z α)).sub_const (z α)
      have h2 := h1.smul_const (basisVec4 α)
      rw [one_smul] at h2
      simpa [γ] using h2.const_add z
    have hdiff' : DifferentiableAt ℝ Ξ_aff (γ (z α)) := by rwa [hγ0]
    have hc := hdiff'.hasFDerivAt.comp_hasDerivAt (z α) hγ_d
    rwa [hγ0] at hc
  have hΞ_at_v0 : ∀ r ∈ Ioo (-r_aff0) r_aff0, ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ : ℝ,
      Ξ_aff (mkZ4 0 r y φ) = Ψ_aff r (Φ_tilde φ (m (s_of_y y))) := by
    intro r hr y hy φ
    have hm0 : (mkZ4 0 r y φ) 0 = 0 := rfl
    have hm1 : (mkZ4 0 r y φ) 1 = r := rfl
    have hm2 : (mkZ4 0 r y φ) 2 = y := rfl
    have hm3 : (mkZ4 0 r y φ) 3 = φ := rfl
    dsimp only [Ξ_aff, corotAffineMap4]
    rw [hm0, hm1, hm2, hm3, mul_zero, sub_zero]
    exact hData_HI.flow_zero _ (hΨ_Ω r hr _ (unitSphere2_subset_shellO_S2
      (hΦ_S2 φ (hm_frame (s_of_y y)).1)))
  have hΨ_q_sm : ∀ r ∈ Ioo (-r_aff0) r_aff0, ContDiffOn ℝ (⊤ : ℕ∞) (Ψ_aff r) shellO_S2 := by
    intro r hr
    exact hΨ_sm.comp (contDiffOn_const.prodMk contDiffOn_id) fun x hx => ⟨hr, hx⟩
  have hΦ_θ_sm : ∀ θ : ℝ, ContDiffOn ℝ (⊤ : ℕ∞) (Φ_tilde θ) shellO_S2 := by
    intro θ
    exact hΦ_sm.comp (contDiffOn_const.prodMk contDiffOn_id) fun x hx => ⟨trivial, hx⟩
  have hcols_v0 : ∀ r ∈ Ioo (-r_aff0) r_aff0, ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ : ℝ,
      let z := mkZ4 0 r y φ
      let s := s_of_y y
      let q := Φ_tilde φ (m s)
      fderiv ℝ Ξ_aff z (basisVec4 1) = V_aff r q ∧
      fderiv ℝ Ξ_aff z (basisVec4 2) =
        (R_0_sq / R_jac s) • fderiv ℝ (Ψ_aff r) q (fderiv ℝ (Φ_tilde φ) (m s) (m' s)) ∧
      fderiv ℝ Ξ_aff z (basisVec4 3) = fderiv ℝ (Ψ_aff r) q (Z_rad q) ∧
      fderiv ℝ Ξ_aff z (basisVec4 0) =
        T (Ψ_aff r q) - Ω_rot • fderiv ℝ (Ψ_aff r) q (Z_rad q) := by
    intro r hr y hy φ z s q
    have hz : z ∈ V_box := hmk_mem 0 r y φ hr hy
    have hs_Ioo : s ∈ Ioo 0 L_mer := hs_maps hy
    have hms_S2 : m s ∈ unitSphere2 := (hm_frame s).1
    have hms_sh : m s ∈ shellO_S2 := unitSphere2_subset_shellO_S2 hms_S2
    have hq_S2' : q ∈ unitSphere2 := hΦ_S2 φ hms_S2
    have hq_sh' : q ∈ shellO_S2 := unitSphere2_subset_shellO_S2 hq_S2'
    have hΨr_diff : DifferentiableAt ℝ (Ψ_aff r) q :=
      ((hΨ_q_sm r hr).contDiffAt (hOpen_sh.mem_nhds hq_sh')).differentiableAt (by simp)
    have hΦφ_diff : DifferentiableAt ℝ (Φ_tilde φ) (m s) :=
      ((hΦ_θ_sm φ).contDiffAt (hOpen_sh.mem_nhds hms_sh)).differentiableAt (by simp)
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hc1 := hcol_deriv z hz 1
      have hz1 : z 1 = r := rfl
      rw [hz1] at hc1
      have hev1 : (fun t : ℝ => Ξ_aff (z + (t - r) • basisVec4 1)) =ᶠ[𝓝 r]
          fun t : ℝ => Ψ_aff t q := by
        filter_upwards [isOpen_Ioo.mem_nhds hr] with t ht
        have hvec : z + (t - r) • basisVec4 1 = mkZ4 0 t y φ := by
          ext i; fin_cases i <;> simp [z, mkZ4, basisVec4, EuclideanSpace.single]
        rw [hvec, hΞ_at_v0 t ht y hy φ]
      exact (hc1.congr_of_eventuallyEq hev1.symm).unique (hode_both r hr q hq_sh').1
    · have hc2 := hcol_deriv z hz 2
      have hz2 : z 2 = y := rfl
      rw [hz2] at hc2
      have hev2 : (fun t : ℝ => Ξ_aff (z + (t - y) • basisVec4 2)) =ᶠ[𝓝 y]
          fun t : ℝ => Ψ_aff r (Φ_tilde φ (m (s_of_y t))) := by
        filter_upwards [isOpen_Ioo.mem_nhds hy] with t ht
        have hvec : z + (t - y) • basisVec4 2 = mkZ4 0 r t φ := by
          ext i; fin_cases i <;> simp [z, mkZ4, basisVec4, EuclideanSpace.single]
        rw [hvec, hΞ_at_v0 r hr t ht φ]
      have hdm : HasDerivAt (m ∘ s_of_y) ((R_0_sq / R_jac s) • m' s) y :=
        (hm_frame s).2.2.2.2.2.2.scomp y (hs_deriv y hy)
      have hdΦ : HasDerivAt (fun t : ℝ => Φ_tilde φ (m (s_of_y t)))
          (fderiv ℝ (Φ_tilde φ) (m s) ((R_0_sq / R_jac s) • m' s)) y :=
        hΦφ_diff.hasFDerivAt.comp_hasDerivAt y hdm
      have hdΨ : HasDerivAt (fun t : ℝ => Ψ_aff r (Φ_tilde φ (m (s_of_y t))))
          ((R_0_sq / R_jac s) • fderiv ℝ (Ψ_aff r) q (fderiv ℝ (Φ_tilde φ) (m s) (m' s))) y := by
        have h1 := hΨr_diff.hasFDerivAt.comp_hasDerivAt y hdΦ
        rwa [map_smul, map_smul] at h1
      exact (hc2.congr_of_eventuallyEq hev2.symm).unique hdΨ
    · have hc3 := hcol_deriv z hz 3
      have hz3 : z 3 = φ := rfl
      rw [hz3] at hc3
      have hfn3 : (fun t : ℝ => Ξ_aff (z + (t - φ) • basisVec4 3)) =
          fun t : ℝ => Ψ_aff r (Φ_tilde t (m s)) := by
        ext t
        have hvec : z + (t - φ) • basisVec4 3 = mkZ4 0 r y t := by
          ext i; fin_cases i <;> simp [z, mkZ4, basisVec4, EuclideanSpace.single]
        rw [hvec, hΞ_at_v0 r hr y hy t]
      rw [hfn3] at hc3
      have hdΨ3 : HasDerivAt (fun t : ℝ => Ψ_aff r (Φ_tilde t (m s)))
          (fderiv ℝ (Ψ_aff r) q (Z_rad q)) φ :=
        hΨr_diff.hasFDerivAt.comp_hasDerivAt φ (hΦ_deriv φ (m s) hms_sh)
      exact hc3.unique hdΨ3
    · have hc0 := hcol_deriv z hz 0
      have hz0 : z 0 = 0 := rfl
      rw [hz0] at hc0
      have hfn0 : (fun t : ℝ => Ξ_aff (z + (t - 0) • basisVec4 0)) =
          fun t : ℝ => ΦT t (Ψ_aff r (Φ_tilde (φ - Ω_rot * t) (m s))) := by
        ext t
        have hvec : z + (t - 0) • basisVec4 0 = mkZ4 t r y φ := by
          ext i; fin_cases i <;> simp [z, mkZ4, basisVec4, EuclideanSpace.single]
        rw [hvec]; rfl
      rw [hfn0] at hc0
      have hlin_d : HasDerivAt (fun t : ℝ => φ - Ω_rot * t) (-Ω_rot) 0 := by
        have h1 : HasDerivAt (fun t : ℝ => Ω_rot * t) (Ω_rot * 1) 0 :=
          (hasDerivAt_id (0 : ℝ)).const_mul Ω_rot
        have h2 := (hasDerivAt_const (0 : ℝ) φ).sub h1
        convert h2 using 1; ring
      have hdΦ0 : HasDerivAt (fun t : ℝ => Φ_tilde (φ - Ω_rot * t) (m s))
          ((-Ω_rot) • Z_rad q) 0 := by
        have h0_angle : φ - Ω_rot * (0 : ℝ) = φ := by ring
        have hd_base : HasDerivAt (fun θ : ℝ => Φ_tilde θ (m s)) (Z_rad q) (φ - Ω_rot * 0) := by
          rw [h0_angle]; exact hΦ_deriv φ (m s) hms_sh
        exact hd_base.scomp 0 hlin_d
      have hγp0 : Ψ_aff r (Φ_tilde (φ - Ω_rot * 0) (m s)) = Ψ_aff r q := by
        have h0_angle : φ - Ω_rot * (0 : ℝ) = φ := by ring
        rw [h0_angle]
      have hΨr_at0 : DifferentiableAt ℝ (Ψ_aff r) (Φ_tilde (φ - Ω_rot * 0) (m s)) := by
        have h0_angle : φ - Ω_rot * (0 : ℝ) = φ := by ring
        rwa [h0_angle]
      have hdγp : HasDerivAt (fun t : ℝ => Ψ_aff r (Φ_tilde (φ - Ω_rot * t) (m s)))
          (-(Ω_rot • fderiv ℝ (Ψ_aff r) q (Z_rad q))) 0 := by
        have h1 := hΨr_at0.hasFDerivAt.comp_hasDerivAt 0 hdΦ0
        have h0_angle : φ - Ω_rot * (0 : ℝ) = φ := by ring
        rw [h0_angle, map_smul, neg_smul] at h1
        exact h1
      have hd_all := hasDerivAt_flow_comp_zero hData_HI (hΨ_Ω r hr q hq_sh') hγp0 hdγp
      rw [← sub_eq_add_neg] at hd_all
      exact hc0.unique hd_all
  -- Step 4: Exact Gaussian null gauge G_aff z 1 α = δ_{0α} on all of V_box
  have hG_11 : ∀ z ∈ V_box, G_aff z 1 1 = 0 := by
    intro z hz
    let z₀ := z + helixShift4 Ω_rot (- z 0)
    have hz₀_eq : z₀ = mkZ4 0 (z 1) (z 2) (z 3 - Ω_rot * z 0) := by
      ext i; fin_cases i <;> simp [z₀, mkZ4, helixShift4]; ring
    rw [← hG_helix (- z 0) z hz]
    change G_aff z₀ 1 1 = 0
    rw [hz₀_eq, hG_bilin _ (hmk_mem 0 (z 1) (z 2) _ hz.1 hz.2) 1 1,
        (hcols_v0 (z 1) hz.1 (z 2) hz.2 (z 3 - Ω_rot * z 0)).1,
        hΞ_at_v0 (z 1) hz.1 (z 2) hz.2 _]
    exact hnull_all (z 1) hz.1 _ (unitSphere2_subset_shellO_S2
      (hΦ_S2 _ (hm_frame (s_of_y (z 2))).1))
  -- Gauss lemma along r for A ∈ {2, 3} at v = 0: (d/dr) G_aff (0, r, y, φ) 1 A = 0
  have h0_mem_r : (0 : ℝ) ∈ Ioo (-r_aff0) r_aff0 := ⟨by linarith, hr0_pos⟩
  have hΨ0_tan : ∀ p ∈ unitSphere2, ∀ u : Vec3, @inner ℝ Vec3 _ p u = 0 →
      fderiv ℝ (Ψ_aff 0) p u = fderiv ℝ ι_HI p u := by
    intro p hp u hpu
    have hp_sh : p ∈ shellO_S2 := unitSphere2_subset_shellO_S2 hp
    have hp_ne : p ≠ 0 := by
      intro h0; have h1 : ‖p‖ = 1 := hp; rw [h0, norm_zero] at h1; norm_num at h1
    have hev_sh : Ψ_aff 0 =ᶠ[𝓝 p] (ι_HI ∘ radProjS2) := by
      filter_upwards [hOpen_sh.mem_nhds hp_sh] with x hx
      have hx_ne : x ≠ 0 := by
        intro h0; have h1 : (1 / 2 : ℝ) < ‖x‖ := hx.1; rw [h0, norm_zero] at h1; norm_num at h1
      rw [← (hrad_inv 0 h0_mem_r x hx).1, (h0_val (radProjS2 x) (radProjS2_mem_unitSphere2 hx_ne)).1]
      rfl
    rw [hev_sh.fderiv_eq]
    have hd_π : DifferentiableAt ℝ radProjS2 p :=
      ((contDiffOn_radProjS2 (U := {z : Vec3 | z ≠ 0}) (fun _ hz => hz)).contDiffAt
        (isOpen_compl_singleton.mem_nhds hp_ne)).differentiableAt (by simp)
    have hd_ι : DifferentiableAt ℝ ι_HI (radProjS2 p) :=
      hData_HI.smooth_section.differentiable (by simp) (radProjS2 p)
    have hn : ‖p‖ = 1 := hp
    rw [fderiv_comp p hd_ι hd_π, ContinuousLinearMap.comp_apply,
        radProjS2_eq_self hp, fderiv_radProjS2 hp_ne u, hn, hpu]
    simp
  have hJ_col_eq : ∀ z ∈ V_box, ∀ α μ : Fin 4,
      jacobianMat4 Ξ_aff z μ α = fderiv ℝ Ξ_aff z (basisVec4 α) μ := by
    intro z hz α μ
    have hdiff : DifferentiableAt ℝ Ξ_aff z :=
      (hΞ_sm.contDiffAt (hOpen_V.mem_nhds hz)).differentiableAt (by simp)
    exact jacobianMat4_apply_basis hdiff μ α
  have hpderiv_along_r : ∀ {F : Vec4 → ℝ}, ContDiffOn ℝ (⊤ : ℕ∞) F V_box →
      ∀ v r y φ : ℝ, r ∈ Ioo (-r_aff0) r_aff0 → y ∈ Ioo (-1 : ℝ) 1 →
        HasDerivAt (fun τ : ℝ => F (mkZ4 v τ y φ)) (pderiv4 1 F (mkZ4 v r y φ)) r := by
    intro F hF v r y φ hr hy
    let z := mkZ4 v r y φ
    have hz : z ∈ V_box := hmk_mem v r y φ hr hy
    have hF_diff : DifferentiableAt ℝ F z :=
      (hF.contDiffAt (hOpen_V.mem_nhds hz)).differentiableAt (by simp)
    have hγ_d : HasDerivAt (fun τ : ℝ => mkZ4 v τ y φ) (basisVec4 1) r := by
      apply hasDerivAt_vec4_of_coords
      intro μ; fin_cases μ
      · exact hasDerivAt_const r v
      · exact hasDerivAt_id r
      · exact hasDerivAt_const r y
      · exact hasDerivAt_const r φ
    have hF_at : DifferentiableAt ℝ F (mkZ4 v r y φ) := hF_diff
    have hc := hasDerivAt_comp_vec4_scalar (g := F) (γ := fun τ : ℝ => mkZ4 v τ y φ) hF_at hγ_d
    convert hc using 1
    simp only [Fin.sum_univ_four, basisVec4, EuclideanSpace.single]
    change pderiv4 1 F z =
      (if (0 : Fin 4) = 1 then (1 : ℝ) else 0) * pderiv4 0 F z +
      (if (1 : Fin 4) = 1 then (1 : ℝ) else 0) * pderiv4 1 F z +
      (if (2 : Fin 4) = 1 then (1 : ℝ) else 0) * pderiv4 2 F z +
      (if (3 : Fin 4) = 1 then (1 : ℝ) else 0) * pderiv4 3 F z
    norm_num
  have hG_1A_v0 : ∀ (A : Fin 4), (A = 2 ∨ A = 3) →
      ∀ r ∈ Ioo (-r_aff0) r_aff0, ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ : ℝ,
        G_aff (mkZ4 0 r y φ) 1 A = 0 := by
    intro A hA r hr y hy φ
    let s := s_of_y y
    let q := Φ_tilde φ (m s)
    have hs_Ioo : s ∈ Ioo 0 L_mer := hs_maps hy
    have hms_S2 : m s ∈ unitSphere2 := (hm_frame s).1
    have hms_sh : m s ∈ shellO_S2 := unitSphere2_subset_shellO_S2 hms_S2
    have hq_S2' : q ∈ unitSphere2 := hΦ_S2 φ hms_S2
    have hq_sh' : q ∈ shellO_S2 := unitSphere2_subset_shellO_S2 hq_S2'
    let Q_A : ℝ → ℝ := fun τ => G_aff (mkZ4 0 τ y φ) 1 A
    have hQA_0 : Q_A 0 = 0 := by
      dsimp only [Q_A]
      rw [hG_bilin _ (hmk_mem 0 0 y φ h0_mem_r hy) 1 A,
          (hcols_v0 0 h0_mem_r y hy φ).1, hΞ_at_v0 0 h0_mem_r y hy φ,
          (h0_val q hq_S2').1, (h0_val q hq_S2').2]
      rcases hA with rfl | rfl
      · rw [(hcols_v0 0 h0_mem_r y hy φ).2.1]
        have hu_tan : @inner ℝ Vec3 _ q (fderiv ℝ (Φ_tilde φ) (m s) (m' s)) = 0 :=
          hΦ_tan φ hms_S2 (hm_frame s).2.1
        rw [hΨ0_tan q hq_S2' _ hu_tan, ← map_smul]
        exact (hL0_props.2.2 q hq_S2').2.2 _ (by rw [real_inner_smul_right, hu_tan, mul_zero])
      · rw [(hcols_v0 0 h0_mem_r y hy φ).2.2.1]
        have hu_tan : @inner ℝ Vec3 _ q (Z_rad q) = 0 := (hZ_S2 q hq_S2').2
        rw [hΨ0_tan q hq_S2' _ hu_tan]
        exact (hL0_props.2.2 q hq_S2').2.2 _ hu_tan
    have hQA_d0 : ∀ τ ∈ Ioo (-r_aff0) r_aff0, HasDerivAt Q_A 0 τ := by
      intro τ hτ
      let z_τ := mkZ4 0 τ y φ
      have hz_τ : z_τ ∈ V_box := hmk_mem 0 τ y φ hτ hy
      have hx_Ω : Ψ_aff τ q ∈ Ω := hΨ_Ω τ hτ q hq_sh'
      have hΞ_zτ : Ξ_aff z_τ = Ψ_aff τ q := hΞ_at_v0 τ hτ y hy φ
      have hd_QA := hpderiv_along_r (hG_sm 1 A) 0 τ y φ hτ hy
      -- Show pderiv4 1 (fun w => G_aff w 1 A) z_τ = 0 via geodesic acceleration + ∂_A G_{11} = 0
      have hp1_J1 : ∀ σ : Fin 4,
          pderiv4 1 (fun w => jacobianMat4 Ξ_aff w σ 1) z_τ =
            -(∑ μ : Fin 4, ∑ ν : Fin 4,
              christoffel4 g (Ψ_aff τ q) σ μ ν * V_aff τ q μ * V_aff τ q ν) := by
        intro σ
        have hd1 := hpderiv_along_r (hJ_sm σ 1) 0 τ y φ hτ hy
        have hev : (fun t : ℝ => jacobianMat4 Ξ_aff (mkZ4 0 t y φ) σ 1) =ᶠ[𝓝 τ]
            fun t : ℝ => V_aff t q σ := by
          filter_upwards [isOpen_Ioo.mem_nhds hτ] with t ht
          rw [hJ_col_eq _ (hmk_mem 0 t y φ ht hy) 1 σ, (hcols_v0 t ht y hy φ).1]
        exact ((hd1.congr_of_eventuallyEq hev.symm).unique ((hode_both τ hτ q hq_sh').2 σ))
      have hJ1_val : ∀ μ : Fin 4, jacobianMat4 Ξ_aff z_τ μ 1 = V_aff τ q μ := by
        intro μ; rw [hJ_col_eq z_τ hz_τ 1 μ, (hcols_v0 τ hτ y hy φ).1]
      have hp1_JA : ∀ ν : Fin 4,
          pderiv4 1 (fun w => jacobianMat4 Ξ_aff w ν A) z_τ =
            pderiv4 A (fun w => jacobianMat4 Ξ_aff w ν 1) z_τ :=
        fun ν => pderiv4_jacobianMat4_comm hOpen_V hΞ_sm hz_τ ν 1 A
      have hgd_Ω : ∀ μ ν : Fin 4, DifferentiableAt ℝ (fun x => g x μ ν) (Ξ_aff z_τ) := fun μ ν =>
        ((hData_HI.vacuum.smooth μ ν).contDiffAt
          (hOpen_Ω.mem_nhds (hΞ_maps hz_τ))).differentiableAt (by simp)
      have hgd_V : ∀ μ ν : Fin 4, DifferentiableAt ℝ (fun w => g (Ξ_aff w) μ ν) z_τ := fun μ ν =>
        (((hData_HI.vacuum.smooth μ ν).comp hΞ_sm hΞ_maps).contDiffAt
          (hOpen_V.mem_nhds hz_τ)).differentiableAt (by simp)
      have hJd (μ α : Fin 4) := differentiableComponent4 hOpen_V hz_τ (hJ_sm μ α)
      have hp1_G1A :
          pderiv4 1 (fun w => G_aff w 1 A) z_τ =
            ∑ μ : Fin 4, ∑ ν : Fin 4,
              ((∑ ρ : Fin 4, V_aff τ q ρ * pderiv4 ρ (fun x => g x μ ν) (Ψ_aff τ q)) *
                  V_aff τ q μ * jacobianMat4 Ξ_aff z_τ ν A +
                g (Ψ_aff τ q) μ ν *
                  (-(∑ α : Fin 4, ∑ β : Fin 4,
                    christoffel4 g (Ψ_aff τ q) μ α β * V_aff τ q α * V_aff τ q β)) *
                  jacobianMat4 Ξ_aff z_τ ν A +
                g (Ψ_aff τ q) μ ν * V_aff τ q μ *
                  pderiv4 A (fun w => jacobianMat4 Ξ_aff w ν 1) z_τ) := by
        rw [hG_fn 1 A,
            pderiv4_sum univ (fun μ _ => DifferentiableAt.fun_sum fun ν _ =>
              ((hgd_V μ ν).fun_mul (hJd μ 1)).fun_mul (hJd ν A)) 1]
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [pderiv4_sum univ (fun ν _ =>
              ((hgd_V μ ν).fun_mul (hJd μ 1)).fun_mul (hJd ν A)) 1]
        refine Finset.sum_congr rfl fun ν _ => ?_
        rw [pderiv4_mul ((hgd_V μ ν).fun_mul (hJd μ 1)) (hJd ν A) 1,
            pderiv4_mul (hgd_V μ ν) (hJd μ 1) 1,
            pderiv4_comp_vec4 hOpen_V hΞ_sm hz_τ (hgd_Ω μ ν) 1,
            hp1_J1 μ, hp1_JA ν, hJ1_val μ, hΞ_zτ]
        simp_rw [hJ1_val]; ring
      have hpA_G11_zero : pderiv4 A (fun w => G_aff w 1 1) z_τ = 0 := by
        have hev0 : (fun w => G_aff w 1 1) =ᶠ[𝓝 z_τ] fun _ => (0 : ℝ) := by
          filter_upwards [hOpen_V.mem_nhds hz_τ] with w hw using hG_11 w hw
        unfold pderiv4; rw [hev0.fderiv_eq]; simp
      have hpA_G11_exp :
          pderiv4 A (fun w => G_aff w 1 1) z_τ =
            ∑ μ : Fin 4, ∑ ν : Fin 4,
              ((∑ ρ : Fin 4, jacobianMat4 Ξ_aff z_τ ρ A *
                  pderiv4 ρ (fun x => g x μ ν) (Ψ_aff τ q)) *
                  V_aff τ q μ * V_aff τ q ν +
                g (Ψ_aff τ q) μ ν *
                  pderiv4 A (fun w => jacobianMat4 Ξ_aff w μ 1) z_τ * V_aff τ q ν +
                g (Ψ_aff τ q) μ ν * V_aff τ q μ *
                  pderiv4 A (fun w => jacobianMat4 Ξ_aff w ν 1) z_τ) := by
        rw [hG_fn 1 1,
            pderiv4_sum univ (fun μ _ => DifferentiableAt.fun_sum fun ν _ =>
              ((hgd_V μ ν).fun_mul (hJd μ 1)).fun_mul (hJd ν 1)) A]
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [pderiv4_sum univ (fun ν _ =>
              ((hgd_V μ ν).fun_mul (hJd μ 1)).fun_mul (hJd ν 1)) A]
        refine Finset.sum_congr rfl fun ν _ => ?_
        rw [pderiv4_mul ((hgd_V μ ν).fun_mul (hJd μ 1)) (hJd ν 1) A,
            pderiv4_mul (hgd_V μ ν) (hJd μ 1) A,
            pderiv4_comp_vec4 hOpen_V hΞ_sm hz_τ (hgd_Ω μ ν) A,
            hJ1_val μ, hJ1_val ν, hΞ_zτ]; ring
      have hsym_g : ∀ μ ν : Fin 4, g (Ψ_aff τ q) μ ν = g (Ψ_aff τ q) ν μ :=
        fun μ ν => by
          simpa [Matrix.transpose_apply] using
            congr_fun (congr_fun (hData_HI.vacuum.lorentzian _ hx_Ω).isSymm ν) μ
      have hΓ_low : ∀ ν α β : Fin 4,
          (∑ μ : Fin 4, g (Ψ_aff τ q) ν μ * christoffel4 g (Ψ_aff τ q) μ α β) =
            (1 / 2 : ℝ) *
              (pderiv4 α (fun x => g x β ν) (Ψ_aff τ q) +
               pderiv4 β (fun x => g x α ν) (Ψ_aff τ q) -
               pderiv4 ν (fun x => g x α β) (Ψ_aff τ q)) :=
        fun ν α β => sum_metric_mul_christoffel4 hdet_Ω hx_Ω ν α β
      have hp_sym : ∀ ρ μ ν : Fin 4,
          pderiv4 ρ (fun x => g x ν μ) (Ψ_aff τ q) =
            pderiv4 ρ (fun x => g x μ ν) (Ψ_aff τ q) :=
        fun ρ μ ν => pderiv4_metric_symm hOpen_Ω
          (fun x hx => (hData_HI.vacuum.lorentzian x hx).isSymm) hx_Ω ρ ν μ
      have hdiff_zero :
          pderiv4 1 (fun w => G_aff w 1 A) z_τ -
            (1 / 2 : ℝ) * pderiv4 A (fun w => G_aff w 1 1) z_τ = 0 := by
        rw [hp1_G1A, hpA_G11_exp]
        exact gauss_lemma_4d_cancel (g (Ψ_aff τ q))
          (fun ρ μ ν => pderiv4 ρ (fun x => g x μ ν) (Ψ_aff τ q))
          (christoffel4 g (Ψ_aff τ q))
          (fun μ => V_aff τ q μ)
          (fun ν => jacobianMat4 Ξ_aff z_τ ν A)
          (fun ν => pderiv4 A (fun w => jacobianMat4 Ξ_aff w ν 1) z_τ)
          hsym_g hp_sym hΓ_low
      have hp1_zero : pderiv4 1 (fun w => G_aff w 1 A) z_τ = 0 := by
        linarith [hdiff_zero, hpA_G11_zero]
      rwa [hp1_zero] at hd_QA
    have hQA_const : Q_A r = Q_A 0 := by
      have hdiff_on : DifferentiableOn ℝ Q_A (Ioo (-r_aff0) r_aff0) :=
        fun τ hτ => (hQA_d0 τ hτ).differentiableAt.differentiableWithinAt
      exact (convex_Ioo (-r_aff0) r_aff0).is_const_of_fderivWithin_eq_zero hdiff_on
        (fun τ hτ => ContinuousLinearMap.ext fun c => by
          rw [fderivWithin_eq_fderiv (isOpen_Ioo.uniqueDiffWithinAt hτ)
                (hQA_d0 τ hτ).differentiableAt,
              (hQA_d0 τ hτ).hasFDerivAt.fderiv]
          simp)
        h0_mem_r hr |>.symm
    change Q_A r = 0
    rw [hQA_const, hQA_0]
  have hG_12 : ∀ z ∈ V_box, G_aff z 1 2 = 0 := by
    intro z hz
    let z₀ := mkZ4 0 (z 1) (z 2) (z 3 - Ω_rot * z 0)
    have hz₀_eq : z + helixShift4 Ω_rot (- z 0) = z₀ := by
      ext i; fin_cases i <;> simp [z₀, mkZ4, helixShift4]; ring
    rw [← hG_helix (- z 0) z hz, hz₀_eq]
    exact hG_1A_v0 2 (Or.inl rfl) (z 1) hz.1 (z 2) hz.2 _
  have hG_13 : ∀ z ∈ V_box, G_aff z 1 3 = 0 := by
    intro z hz
    let z₀ := mkZ4 0 (z 1) (z 2) (z 3 - Ω_rot * z 0)
    have hz₀_eq : z + helixShift4 Ω_rot (- z 0) = z₀ := by
      ext i; fin_cases i <;> simp [z₀, mkZ4, helixShift4]; ring
    rw [← hG_helix (- z 0) z hz, hz₀_eq]
    exact hG_1A_v0 3 (Or.inr rfl) (z 1) hz.1 (z 2) hz.2 _
  -- Noether conservation along r for G_aff z 1 0 = 1
  have hG_10_v0 : ∀ r ∈ Ioo (-r_aff0) r_aff0, ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ : ℝ,
      G_aff (mkZ4 0 r y φ) 1 0 = 1 := by
    intro r hr y hy φ
    let s := s_of_y y
    let q := Φ_tilde φ (m s)
    have hms_S2 : m s ∈ unitSphere2 := (hm_frame s).1
    have hq_S2' : q ∈ unitSphere2 := hΦ_S2 φ hms_S2
    have hq_sh' : q ∈ shellO_S2 := unitSphere2_subset_shellO_S2 hq_S2'
    let Q_0 : ℝ → ℝ := fun τ =>
      bilinForm4 (g (Ψ_aff τ q)) (V_aff τ q) (T (Ψ_aff τ q))
    have hG10_eq_Q0 : ∀ τ ∈ Ioo (-r_aff0) r_aff0, G_aff (mkZ4 0 τ y φ) 1 0 = Q_0 τ := by
      intro τ hτ
      have hz_τ : mkZ4 0 τ y φ ∈ V_box := hmk_mem 0 τ y φ hτ hy
      have hc := hcols_v0 τ hτ y hy φ
      have h13 : G_aff (mkZ4 0 τ y φ) 1 3 = 0 := hG_13 _ hz_τ
      rw [hG_bilin _ hz_τ 1 3, hc.1, hc.2.2.1, hΞ_at_v0 τ hτ y hy φ] at h13
      rw [hG_bilin _ hz_τ 1 0, hc.1, hc.2.2.2, hΞ_at_v0 τ hτ y hy φ]
      dsimp only [Q_0, q, s] at h13 ⊢
      have hlin_sub :
          bilinForm4 (g (Ψ_aff τ (Φ_tilde φ (m (s_of_y y)))))
            (V_aff τ (Φ_tilde φ (m (s_of_y y))))
            (T (Ψ_aff τ (Φ_tilde φ (m (s_of_y y)))) -
              Ω_rot • fderiv ℝ (Ψ_aff τ) (Φ_tilde φ (m (s_of_y y)))
                (Z_rad (Φ_tilde φ (m (s_of_y y))))) =
          bilinForm4 (g (Ψ_aff τ (Φ_tilde φ (m (s_of_y y)))))
            (V_aff τ (Φ_tilde φ (m (s_of_y y))))
            (T (Ψ_aff τ (Φ_tilde φ (m (s_of_y y))))) -
          Ω_rot * bilinForm4 (g (Ψ_aff τ (Φ_tilde φ (m (s_of_y y)))))
            (V_aff τ (Φ_tilde φ (m (s_of_y y))))
            (fderiv ℝ (Ψ_aff τ) (Φ_tilde φ (m (s_of_y y)))
              (Z_rad (Φ_tilde φ (m (s_of_y y))))) := by
        unfold bilinForm4
        simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_four]
        ring
      rw [hlin_sub, h13, mul_zero, sub_zero]
    have hQ0_0 : Q_0 0 = 1 := by
      dsimp only [Q_0]
      rw [(h0_val q hq_S2').1, (h0_val q hq_S2').2]
      have hT_decomp : T (ι_HI q) =
          sectionGeneratorVec4 g T ι_HI q +
            fderiv ℝ ι_HI q (sectionShiftParam3 g T ι_HI q) := by
        unfold sectionGeneratorVec4 sectionShiftVec4; abel
      have hsh_orth : @inner ℝ Vec3 _ q (sectionShiftParam3 g T ι_HI q) = 0 := by
        have hz_eq := (hZ_S2 q hq_S2').1
        have h1 : sectionShiftParam3 g T ι_HI q = Ω_rot • Z_rad q := by
          rw [hz_eq, smul_smul, mul_inv_cancel₀ hΩ_ne, one_smul]
        rw [h1, real_inner_smul_right, (hZ_S2 q hq_S2').2, mul_zero]
      have hsym_ι := (hData_HI.vacuum.lorentzian (ι_HI q)
        (hData_HI.section_mapsTo_domain hq_S2')).isSymm
      have hb_gen : bilinForm4 (g (ι_HI q))
          (sectionTransverseNull4 g T f_H ι_HI q) (sectionGeneratorVec4 g T ι_HI q) = 1 := by
        have h1 := (hL0_props.2.2 q hq_S2').2.1
        unfold bilinForm4 at h1 ⊢
        have hs : ∀ μ ν : Fin 4, g (ι_HI q) μ ν = g (ι_HI q) ν μ :=
          fun μ ν => by simpa [Matrix.transpose_apply] using congr_fun (congr_fun hsym_ι ν) μ
        simp only [Fin.sum_univ_four] at h1 ⊢
        simp only [hs 1 0, hs 2 0, hs 3 0, hs 2 1, hs 3 1, hs 3 2] at h1 ⊢
        linarith
      have hb_sh : bilinForm4 (g (ι_HI q))
          (sectionTransverseNull4 g T f_H ι_HI q)
          (fderiv ℝ ι_HI q (sectionShiftParam3 g T ι_HI q)) = 0 :=
        (hL0_props.2.2 q hq_S2').2.2 _ hsh_orth
      rw [hT_decomp]
      have hlin : bilinForm4 (g (ι_HI q)) (sectionTransverseNull4 g T f_H ι_HI q)
          (sectionGeneratorVec4 g T ι_HI q +
            fderiv ℝ ι_HI q (sectionShiftParam3 g T ι_HI q)) =
          bilinForm4 (g (ι_HI q)) (sectionTransverseNull4 g T f_H ι_HI q)
            (sectionGeneratorVec4 g T ι_HI q) +
          bilinForm4 (g (ι_HI q)) (sectionTransverseNull4 g T f_H ι_HI q)
            (fderiv ℝ ι_HI q (sectionShiftParam3 g T ι_HI q)) := by
        unfold bilinForm4
        simp only [PiLp.add_apply, Fin.sum_univ_four]; ring
      rw [hlin, hb_gen, hb_sh, add_zero]
    have hQ0_d0 : ∀ τ ∈ Ioo (-r_aff0) r_aff0, HasDerivAt Q_0 0 τ := by
      intro τ hτ
      have hx_Ω : Ψ_aff τ q ∈ Ω := hΨ_Ω τ hτ q hq_sh'
      have hγ_d := (hode_both τ hτ q hq_sh').1
      have hw_d := (hode_both τ hτ q hq_sh').2
      have hg_d : ∀ α β : Fin 4,
          HasDerivAt (fun t => g (Ψ_aff t q) α β)
            (∑ ρ : Fin 4, V_aff τ q ρ * pderiv4 ρ (fun x => g x α β) (Ψ_aff τ q)) τ := by
        intro α β
        have hgd : DifferentiableAt ℝ (fun x => g x α β) (Ψ_aff τ q) :=
          ((hData_HI.vacuum.smooth α β).contDiffAt (hOpen_Ω.mem_nhds hx_Ω)).differentiableAt
            (by simp)
        exact hasDerivAt_comp_vec4_scalar hgd hγ_d
      have hT_d : ∀ β : Fin 4,
          HasDerivAt (fun t => T (Ψ_aff t q) β)
            (∑ ρ : Fin 4, V_aff τ q ρ * pderiv4 ρ (fun x => T x β) (Ψ_aff τ q)) τ := by
        intro β
        have hTc : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => T x β) Ω :=
          (contDiffOn_const (c := EuclideanSpace.proj (𝕜 := ℝ) β)).clm_apply hData_HI.smooth_T
        have hTd : DifferentiableAt ℝ (fun x => T x β) (Ψ_aff τ q) :=
          (hTc.contDiffAt (hOpen_Ω.mem_nhds hx_Ω)).differentiableAt (by simp)
        exact hasDerivAt_comp_vec4_scalar hTd hγ_d
      have hterm_d : ∀ α β : Fin 4,
          HasDerivAt (fun t => g (Ψ_aff t q) α β * V_aff t q α * T (Ψ_aff t q) β)
            ((∑ ρ : Fin 4, V_aff τ q ρ * pderiv4 ρ (fun x => g x α β) (Ψ_aff τ q)) *
                V_aff τ q α * T (Ψ_aff τ q) β +
              g (Ψ_aff τ q) α β *
                (-(∑ μ : Fin 4, ∑ ν : Fin 4,
                  christoffel4 g (Ψ_aff τ q) α μ ν * V_aff τ q μ * V_aff τ q ν)) *
                T (Ψ_aff τ q) β +
              g (Ψ_aff τ q) α β * V_aff τ q α *
                (∑ ρ : Fin 4, V_aff τ q ρ * pderiv4 ρ (fun x => T x β) (Ψ_aff τ q))) τ := by
        intro α β
        have h12 := (hg_d α β).fun_mul (hw_d α)
        have h123 := h12.fun_mul (hT_d β)
        convert h123 using 1; ring
      have hsum_d : HasDerivAt Q_0
          (∑ α : Fin 4, ∑ β : Fin 4,
            ((∑ ρ : Fin 4, V_aff τ q ρ * pderiv4 ρ (fun x => g x α β) (Ψ_aff τ q)) *
                V_aff τ q α * T (Ψ_aff τ q) β +
              g (Ψ_aff τ q) α β *
                (-(∑ μ : Fin 4, ∑ ν : Fin 4,
                  christoffel4 g (Ψ_aff τ q) α μ ν * V_aff τ q μ * V_aff τ q ν)) *
                T (Ψ_aff τ q) β +
              g (Ψ_aff τ q) α β * V_aff τ q α *
                (∑ ρ : Fin 4, V_aff τ q ρ * pderiv4 ρ (fun x => T x β) (Ψ_aff τ q)))) τ := by
        dsimp only [Q_0, bilinForm4]
        exact HasDerivAt.fun_sum fun α _ => HasDerivAt.fun_sum fun β _ => hterm_d α β
      have hsym_g : ∀ α β : Fin 4, g (Ψ_aff τ q) α β = g (Ψ_aff τ q) β α :=
        fun α β => by
          simpa [Matrix.transpose_apply] using
            congr_fun (congr_fun (hData_HI.vacuum.lorentzian _ hx_Ω).isSymm β) α
      have hΓ_low : ∀ β μ ν : Fin 4,
          (∑ α : Fin 4, g (Ψ_aff τ q) β α * christoffel4 g (Ψ_aff τ q) α μ ν) =
            (1 / 2 : ℝ) *
              (pderiv4 μ (fun x => g x ν β) (Ψ_aff τ q) +
               pderiv4 ν (fun x => g x μ β) (Ψ_aff τ q) -
               pderiv4 β (fun x => g x μ ν) (Ψ_aff τ q)) :=
        fun β μ ν => sum_metric_mul_christoffel4 hdet_Ω hx_Ω β μ ν
      have hp_sym : ∀ ρ α β : Fin 4,
          pderiv4 ρ (fun x => g x β α) (Ψ_aff τ q) =
            pderiv4 ρ (fun x => g x α β) (Ψ_aff τ q) :=
        fun ρ α β => pderiv4_metric_symm hOpen_Ω
          (fun x hx => (hData_HI.vacuum.lorentzian x hx).isSymm) hx_Ω ρ β α
      have hkill_zero :
          (1 / 2 : ℝ) *
            (∑ μ : Fin 4, ∑ ν : Fin 4,
              lieDerivMetric4 T g (Ψ_aff τ q) μ ν * V_aff τ q μ * V_aff τ q ν) = 0 := by
        simp_rw [hData_HI.killing_T (Ψ_aff τ q) hx_Ω, zero_mul, Finset.sum_const_zero, mul_zero]
      have hzero_val :
          (∑ α : Fin 4, ∑ β : Fin 4,
            ((∑ ρ : Fin 4, V_aff τ q ρ * pderiv4 ρ (fun x => g x α β) (Ψ_aff τ q)) *
                V_aff τ q α * T (Ψ_aff τ q) β +
              g (Ψ_aff τ q) α β *
                (-(∑ μ : Fin 4, ∑ ν : Fin 4,
                  christoffel4 g (Ψ_aff τ q) α μ ν * V_aff τ q μ * V_aff τ q ν)) *
                T (Ψ_aff τ q) β +
              g (Ψ_aff τ q) α β * V_aff τ q α *
                (∑ ρ : Fin 4, V_aff τ q ρ * pderiv4 ρ (fun x => T x β) (Ψ_aff τ q)))) = 0 := by
        have hdiff_lie := noether_killing_4d_cancel (g (Ψ_aff τ q))
          (fun ρ α β => pderiv4 ρ (fun x => g x α β) (Ψ_aff τ q))
          (christoffel4 g (Ψ_aff τ q))
          (fun ρ β => pderiv4 ρ (fun x => T x β) (Ψ_aff τ q))
          (fun μ => V_aff τ q μ)
          (fun β => T (Ψ_aff τ q) β)
          hsym_g hp_sym hΓ_low
        unfold lieDerivMetric4 at hkill_zero
        linarith [hdiff_lie, hkill_zero]
      rwa [hzero_val] at hsum_d
    have hQ0_const : Q_0 r = Q_0 0 := by
      have hdiff_on : DifferentiableOn ℝ Q_0 (Ioo (-r_aff0) r_aff0) :=
        fun τ hτ => (hQ0_d0 τ hτ).differentiableAt.differentiableWithinAt
      exact (convex_Ioo (-r_aff0) r_aff0).is_const_of_fderivWithin_eq_zero hdiff_on
        (fun τ hτ => ContinuousLinearMap.ext fun c => by
          rw [fderivWithin_eq_fderiv (isOpen_Ioo.uniqueDiffWithinAt hτ)
                (hQ0_d0 τ hτ).differentiableAt,
              (hQ0_d0 τ hτ).hasFDerivAt.fderiv]
          simp)
        h0_mem_r hr |>.symm
    rw [hG10_eq_Q0 r hr, hQ0_const, hQ0_0]
  have hG_10 : ∀ z ∈ V_box, G_aff z 1 0 = 1 := by
    intro z hz
    let z₀ := mkZ4 0 (z 1) (z 2) (z 3 - Ω_rot * z 0)
    have hz₀_eq : z + helixShift4 Ω_rot (- z 0) = z₀ := by
      ext i; fin_cases i <;> simp [z₀, mkZ4, helixShift4]; ring
    rw [← hG_helix (- z 0) z hz, hz₀_eq]
    exact hG_10_v0 (z 1) hz.1 (z 2) hz.2 _
  have hG_gauge : ∀ z ∈ V_box,
      G_aff z 1 0 = 1 ∧ G_aff z 0 1 = 1 ∧
      G_aff z 1 1 = 0 ∧
      G_aff z 1 2 = 0 ∧ G_aff z 2 1 = 0 ∧
      G_aff z 1 3 = 0 ∧ G_aff z 3 1 = 0 := by
    intro z hz
    have hsym : ∀ α β : Fin 4, G_aff z α β = G_aff z β α :=
      fun α β => by simpa [Matrix.transpose_apply] using congr_fun (congr_fun (hG_symm z hz) β) α
    exact ⟨hG_10 z hz, (hsym 0 1).trans (hG_10 z hz),
      hG_11 z hz,
      hG_12 z hz, (hsym 2 1).trans (hG_12 z hz),
      hG_13 z hz, (hsym 3 1).trans (hG_13 z hz)⟩
  -- Step 5: Horizon boundary values at z ∈ V_box with z 1 = 0
  -- First compute G_aff and ∂_1 G_{00} at z₀ = mkZ4 0 0 y φ, then shift to general z with z 1 = 0
  have hhor_v0 : ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ : ℝ,
      let z₀ := mkZ4 0 0 y φ
      G_aff z₀ 0 0 = 0 ∧
      pderiv4 1 (fun w => G_aff w 0 0) z₀ = 0 ∧
      G_aff z₀ 0 2 = 0 ∧
      G_aff z₀ 0 3 = 0 ∧
      G_aff z₀ 2 2 = R_0_sq / P y ∧
      G_aff z₀ 2 3 = 0 ∧
      G_aff z₀ 3 3 = R_0_sq * P y := by
    intro y hy φ z₀
    have hz₀ : z₀ ∈ V_box := hmk_mem 0 0 y φ h0_mem_r hy
    let s := s_of_y y
    let q := Φ_tilde φ (m s)
    have hs_Ioo : s ∈ Ioo 0 L_mer := hs_maps hy
    have hRs_pos : 0 < R_jac s := hR_pos_Ioo s hs_Ioo
    have hRs_ne : R_jac s ≠ 0 := hRs_pos.ne'
    have hR0_ne : R_0_sq ≠ 0 := hR0_pos.ne'
    have hms_S2 : m s ∈ unitSphere2 := (hm_frame s).1
    have hms_sh : m s ∈ shellO_S2 := unitSphere2_subset_shellO_S2 hms_S2
    have hq_S2' : q ∈ unitSphere2 := hΦ_S2 φ hms_S2
    have hq_sh' : q ∈ shellO_S2 := unitSphere2_subset_shellO_S2 hq_S2'
    have hc := hcols_v0 0 h0_mem_r y hy φ
    have hΞ_0 : Ξ_aff z₀ = ι_HI q := (hΞ_at_v0 0 h0_mem_r y hy φ).trans (h0_val q hq_S2').1
    have hu2_tan : @inner ℝ Vec3 _ q (fderiv ℝ (Φ_tilde φ) (m s) (m' s)) = 0 :=
      hΦ_tan φ hms_S2 (hm_frame s).2.1
    have hu3_tan : @inner ℝ Vec3 _ q (Z_rad q) = 0 := (hZ_S2 q hq_S2').2
    have hcol0_eq : fderiv ℝ Ξ_aff z₀ (basisVec4 0) = sectionGeneratorVec4 g T ι_HI q := by
      rw [hc.2.2.2, (h0_val q hq_S2').1, hΨ0_tan q hq_S2' (Z_rad q) hu3_tan]
      have hsh_eq : Ω_rot • Z_rad q = sectionShiftParam3 g T ι_HI q := by
        rw [(hZ_S2 q hq_S2').1, smul_smul, mul_inv_cancel₀ hΩ_ne, one_smul]
      rw [← map_smul, hsh_eq]
      rfl
    have hcol2_eq : fderiv ℝ Ξ_aff z₀ (basisVec4 2) =
        fderiv ℝ ι_HI q ((R_0_sq / R_jac s) • fderiv ℝ (Φ_tilde φ) (m s) (m' s)) := by
      rw [hc.2.1, hΨ0_tan q hq_S2' _ hu2_tan, map_smul]
    have hcol3_eq : fderiv ℝ Ξ_aff z₀ (basisVec4 3) =
        fderiv ℝ ι_HI q (R_jac s • fderiv ℝ (Φ_tilde φ) (m s) (J_perp s)) := by
      rw [hc.2.2.1, hΨ0_tan q hq_S2' _ hu3_tan, hZ_along_rot φ s]
    have hgen_props := sectionGeneratorVec4_collinear_with_lorentzGrad4_and_null hData_HI hq_S2'
    have hnorm_props := horizon_null_normal_properties_on_section hData_HI hq_S2'
    have hG00 : G_aff z₀ 0 0 = 0 := by
      rw [hG_bilin z₀ hz₀ 0 0, hΞ_0, hcol0_eq]
      exact hgen_props.2
    have hgen_orth : ∀ u : Vec3, @inner ℝ Vec3 _ q u = 0 →
        bilinForm4 (g (ι_HI q)) (sectionGeneratorVec4 g T ι_HI q) (fderiv ℝ ι_HI q u) = 0 := by
      intro u hqu
      rcases hgen_props.1 with ⟨c_q, _, hc_eq⟩
      rw [hc_eq]
      have hlin : bilinForm4 (g (ι_HI q)) (c_q • lorentzGrad4 g f_H (ι_HI q))
          (fderiv ℝ ι_HI q u) =
          c_q * bilinForm4 (g (ι_HI q)) (lorentzGrad4 g f_H (ι_HI q)) (fderiv ℝ ι_HI q u) := by
        unfold bilinForm4; simp only [PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_four]; ring
      rw [hlin, hnorm_props.2.2 u hqu, mul_zero]
    have hG02 : G_aff z₀ 0 2 = 0 := by
      rw [hG_bilin z₀ hz₀ 0 2, hΞ_0, hcol0_eq, hcol2_eq]
      exact hgen_orth _ (by rw [real_inner_smul_right, hu2_tan, mul_zero])
    have hG03 : G_aff z₀ 0 3 = 0 := by
      rw [hG_bilin z₀ hz₀ 0 3, hΞ_0, hcol0_eq, hc.2.2.1, hΨ0_tan q hq_S2' _ hu3_tan]
      exact hgen_orth _ hu3_tan
    have huJ_tan : @inner ℝ Vec3 _ q (fderiv ℝ (Φ_tilde φ) (m s) (J_perp s)) = 0 :=
      hΦ_tan φ hms_S2 (hm_frame s).2.2.1
    have hG22 : G_aff z₀ 2 2 = R_0_sq / P y := by
      rw [hG_bilin z₀ hz₀ 2 2, hΞ_0, hcol2_eq,
          ← bilin3_cylMetricMat3_eq_section_on_unitSphere2 hData_HI.smooth_section hq_S2'
            (by rw [real_inner_smul_right, hu2_tan, mul_zero])
            (by rw [real_inner_smul_right, hu2_tan, mul_zero])]
      have hsm : bilin3 (cylMetricMat3 g ι_HI q)
          ((R_0_sq / R_jac s) • fderiv ℝ (Φ_tilde φ) (m s) (m' s))
          ((R_0_sq / R_jac s) • fderiv ℝ (Φ_tilde φ) (m s) (m' s)) =
          (R_0_sq / R_jac s) ^ 2 *
            bilin3 (cylMetricMat3 g ι_HI q)
              (fderiv ℝ (Φ_tilde φ) (m s) (m' s))
              (fderiv ℝ (Φ_tilde φ) (m s) (m' s)) := by
        unfold bilin3; simp only [PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
      rw [hsm, hΦ_iso φ (m s) hms_sh, (hm_frame s).2.2.2.1, mul_one, (hP_pos y hy).2]
      dsimp only [s]; field_simp [hR0_ne, hRs_ne]
    have hG23 : G_aff z₀ 2 3 = 0 := by
      rw [hG_bilin z₀ hz₀ 2 3, hΞ_0, hcol2_eq, hcol3_eq,
          ← bilin3_cylMetricMat3_eq_section_on_unitSphere2 hData_HI.smooth_section hq_S2'
            (by rw [real_inner_smul_right, hu2_tan, mul_zero])
            (by rw [real_inner_smul_right, huJ_tan, mul_zero])]
      have hsm : bilin3 (cylMetricMat3 g ι_HI q)
          ((R_0_sq / R_jac s) • fderiv ℝ (Φ_tilde φ) (m s) (m' s))
          (R_jac s • fderiv ℝ (Φ_tilde φ) (m s) (J_perp s)) =
          ((R_0_sq / R_jac s) * R_jac s) *
            bilin3 (cylMetricMat3 g ι_HI q)
              (fderiv ℝ (Φ_tilde φ) (m s) (m' s))
              (fderiv ℝ (Φ_tilde φ) (m s) (J_perp s)) := by
        unfold bilin3; simp only [PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
      rw [hsm, hΦ_iso φ (m s) hms_sh, (hm_frame s).2.2.2.2.2.1, mul_zero]
    have hG33 : G_aff z₀ 3 3 = R_0_sq * P y := by
      rw [hG_bilin z₀ hz₀ 3 3, hΞ_0, hcol3_eq,
          ← bilin3_cylMetricMat3_eq_section_on_unitSphere2 hData_HI.smooth_section hq_S2'
            (by rw [real_inner_smul_right, huJ_tan, mul_zero])
            (by rw [real_inner_smul_right, huJ_tan, mul_zero])]
      have hsm : bilin3 (cylMetricMat3 g ι_HI q)
          (R_jac s • fderiv ℝ (Φ_tilde φ) (m s) (J_perp s))
          (R_jac s • fderiv ℝ (Φ_tilde φ) (m s) (J_perp s)) =
          (R_jac s) ^ 2 *
            bilin3 (cylMetricMat3 g ι_HI q)
              (fderiv ℝ (Φ_tilde φ) (m s) (J_perp s))
              (fderiv ℝ (Φ_tilde φ) (m s) (J_perp s)) := by
        unfold bilin3; simp only [PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
      rw [hsm, hΦ_iso φ (m s) hms_sh, (hm_frame s).2.2.2.2.1, mul_one, (hP_pos y hy).2]
      dsimp only [s]; field_simp [hR0_ne]
    -- Vanishing of pderiv4 1 (fun w => G_aff w 0 0) z₀ from sectionGeneratorAccel4 g T ι_HI q = 0
    have hp1_G00 : pderiv4 1 (fun w => G_aff w 0 0) z₀ = 0 := by
      let q_v : ℝ → Vec3 := fun v => Φ_tilde (φ - Ω_rot * v) (m s)
      have hqv_S2 : ∀ v : ℝ, q_v v ∈ unitSphere2 := fun v => hΦ_S2 _ hms_S2
      have hqv_sh : ∀ v : ℝ, q_v v ∈ shellO_S2 := fun v => unitSphere2_subset_shellO_S2 (hqv_S2 v)
      have hqv_0 : q_v 0 = q := by
        dsimp only [q_v, q]; have h0 : φ - Ω_rot * (0 : ℝ) = φ := by ring
        rw [h0]
      have hcol0_v : ∀ v : ℝ,
          fderiv ℝ Ξ_aff (mkZ4 v 0 y φ) (basisVec4 0) =
            fderiv ℝ (ΦT v) (ι_HI (q_v v)) (sectionGeneratorVec4 g T ι_HI (q_v v)) := by
        intro v
        let z_v := mkZ4 v 0 y φ
        have hz_v : z_v ∈ V_box := hmk_mem v 0 y φ h0_mem_r hy
        have hcv := hcol_deriv z_v hz_v 0
        have hzv0 : z_v 0 = v := rfl
        rw [hzv0] at hcv
        let γ_sh : ℝ → Vec4 := fun τ =>
          ΦT τ (ι_HI (Φ_tilde ((φ - Ω_rot * v) - Ω_rot * τ) (m s)))
        have hfn_v : (fun t : ℝ => Ξ_aff (z_v + (t - v) • basisVec4 0)) =
            fun t : ℝ => ΦT v (γ_sh (t - v)) := by
          funext t
          have hvec : z_v + (t - v) • basisVec4 0 = mkZ4 t 0 y φ := by
            ext i; fin_cases i <;> simp [z_v, mkZ4, basisVec4, EuclideanSpace.single]
          rw [hvec]
          have hm0 : (mkZ4 t 0 y φ) 0 = t := rfl
          have hm1 : (mkZ4 t 0 y φ) 1 = 0 := rfl
          have hm2 : (mkZ4 t 0 y φ) 2 = y := rfl
          have hm3 : (mkZ4 t 0 y φ) 3 = φ := rfl
          dsimp only [Ξ_aff, corotAffineMap4, γ_sh]
          rw [hm0, hm1, hm2, hm3]
          have hq_t : Φ_tilde (φ - Ω_rot * t) (m s) ∈ unitSphere2 := hΦ_S2 _ hms_S2
          dsimp only [s] at hq_t ⊢
          rw [(h0_val _ hq_t).1]
          have hang : φ - Ω_rot * t = (φ - Ω_rot * v) - Ω_rot * (t - v) := by ring
          have htv : t = v + (t - v) := by ring
          have h1 := hData_HI.flow_add v (t - v)
            (ι_HI (Φ_tilde ((φ - Ω_rot * v) - Ω_rot * (t - v)) (m (s_of_y y))))
            (hData_HI.section_mapsTo_domain (by rwa [← hang]))
          rw [← htv] at h1
          conv at h1 => lhs; rw [← hang]
          exact h1
        rw [hfn_v] at hcv
        have hlin_d : HasDerivAt (fun τ : ℝ => (φ - Ω_rot * v) - Ω_rot * τ) (-Ω_rot) 0 := by
          have h1 : HasDerivAt (fun τ : ℝ => Ω_rot * τ) (Ω_rot * 1) 0 :=
            (hasDerivAt_id (0 : ℝ)).const_mul Ω_rot
          have h2 := (hasDerivAt_const (0 : ℝ) (φ - Ω_rot * v)).sub h1
          convert h2 using 1; ring
        have hdΦ_τ : HasDerivAt (fun τ : ℝ => Φ_tilde ((φ - Ω_rot * v) - Ω_rot * τ) (m s))
            ((-Ω_rot) • Z_rad (q_v v)) 0 := by
          have h0_ang : (φ - Ω_rot * v) - Ω_rot * (0 : ℝ) = φ - Ω_rot * v := by ring
          have hd_b : HasDerivAt (fun θ : ℝ => Φ_tilde θ (m s)) (Z_rad (q_v v))
              ((φ - Ω_rot * v) - Ω_rot * 0) := by
            rw [h0_ang]; exact hΦ_deriv (φ - Ω_rot * v) (m s) hms_sh
          exact hd_b.scomp 0 hlin_d
        have hι_diff_qv : DifferentiableAt ℝ ι_HI (Φ_tilde ((φ - Ω_rot * v) - Ω_rot * 0) (m s)) :=
          hData_HI.smooth_section.differentiable (by simp) _
        have hdι_τ : HasDerivAt (fun τ : ℝ => ι_HI (Φ_tilde ((φ - Ω_rot * v) - Ω_rot * τ) (m s)))
            (-(fderiv ℝ ι_HI (q_v v) (sectionShiftParam3 g T ι_HI (q_v v)))) 0 := by
          have h1 := hι_diff_qv.hasFDerivAt.comp_hasDerivAt 0 hdΦ_τ
          have h0_ang : (φ - Ω_rot * v) - Ω_rot * (0 : ℝ) = φ - Ω_rot * v := by ring
          have hsh_v : Ω_rot • Z_rad (q_v v) = sectionShiftParam3 g T ι_HI (q_v v) := by
            rw [(hZ_S2 (q_v v) (hqv_S2 v)).1, smul_smul, mul_inv_cancel₀ hΩ_ne, one_smul]
          rw [h0_ang] at h1
          change HasDerivAt (fun τ : ℝ => ι_HI (Φ_tilde ((φ - Ω_rot * v) - Ω_rot * τ) (m s)))
            (fderiv ℝ ι_HI (q_v v) ((-Ω_rot) • Z_rad (q_v v))) 0 at h1
          rwa [neg_smul, map_neg, hsh_v] at h1
        have hγ_sh0 : ι_HI (Φ_tilde ((φ - Ω_rot * v) - Ω_rot * 0) (m s)) = ι_HI (q_v v) := by
          have h0_ang : (φ - Ω_rot * v) - Ω_rot * (0 : ℝ) = φ - Ω_rot * v := by ring
          rw [h0_ang]
        have hd_γsh : HasDerivAt γ_sh (sectionGeneratorVec4 g T ι_HI (q_v v)) 0 := by
          have h1 := hasDerivAt_flow_comp_zero hData_HI
            (hData_HI.section_mapsTo_domain (hqv_S2 v)) hγ_sh0 hdι_τ
          rw [← sub_eq_add_neg] at h1
          exact h1
        have hΦv_sm : ContDiffOn ℝ (⊤ : ℕ∞) (ΦT v) Ω :=
          hData_HI.smooth_flow_T.comp (contDiffOn_const.prodMk contDiffOn_id)
            fun x hx => ⟨trivial, hx⟩
        have hΦv_diff : DifferentiableAt ℝ (ΦT v) (γ_sh (v - v)) := by
          rw [sub_self]
          have h00 : γ_sh 0 = ι_HI (q_v v) := by
            dsimp only [γ_sh]; rw [hγ_sh0]
            exact hData_HI.flow_zero _ (hData_HI.section_mapsTo_domain (hqv_S2 v))
          rw [h00]
          exact (hΦv_sm.contDiffAt (hOpen_Ω.mem_nhds
            (hData_HI.section_mapsTo_domain (hqv_S2 v)))).differentiableAt (by simp)
        have hsub_d : HasDerivAt (fun t : ℝ => t - v) 1 v := by
          simpa using (hasDerivAt_id v).sub_const v
        have hd_γ_tv : HasDerivAt (γ_sh ∘ fun t : ℝ => t - v)
            (sectionGeneratorVec4 g T ι_HI (q_v v)) v := by
          have hd_f : HasFDerivAt γ_sh
              (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
                (sectionGeneratorVec4 g T ι_HI (q_v v))) (v - v) := by
            rw [sub_self]; exact hd_γsh.hasFDerivAt
          have h1 := HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => t - v) v hd_f hsub_d
          simpa only [ContinuousLinearMap.smulRight_apply,
            one_apply_eq_self, one_smul] using h1
        have hd_comp_v := hΦv_diff.hasFDerivAt.comp_hasDerivAt v hd_γ_tv
        have h00 : γ_sh (v - v) = ι_HI (q_v v) := by
          rw [sub_self]; dsimp only [γ_sh]; rw [hγ_sh0]
          exact hData_HI.flow_zero _ (hData_HI.section_mapsTo_domain (hqv_S2 v))
        rw [h00] at hd_comp_v
        exact hcv.unique hd_comp_v
      -- Differentiate v ↦ jacobianMat4 Ξ_aff (mkZ4 v 0 y φ) σ 0 at v = 0
      have hp0_J0 : ∀ σ : Fin 4,
          pderiv4 0 (fun w => jacobianMat4 Ξ_aff w σ 0) z₀ +
            (∑ μ : Fin 4, ∑ ν : Fin 4,
              christoffel4 g (ι_HI q) σ μ ν *
                sectionGeneratorVec4 g T ι_HI q μ *
                sectionGeneratorVec4 g T ι_HI q ν) = 0 := by
        intro σ
        have hd_lhs : HasDerivAt (fun v : ℝ => jacobianMat4 Ξ_aff (mkZ4 v 0 y φ) σ 0)
            (pderiv4 0 (fun w => jacobianMat4 Ξ_aff w σ 0) z₀) 0 := by
          have hJ_diff : DifferentiableAt ℝ (fun w => jacobianMat4 Ξ_aff w σ 0) z₀ :=
            ((hJ_sm σ 0).contDiffAt (hOpen_V.mem_nhds hz₀)).differentiableAt (by simp)
          have hγv_d : HasDerivAt (fun v : ℝ => mkZ4 v 0 y φ) (basisVec4 0) 0 := by
            apply hasDerivAt_vec4_of_coords
            intro μ; fin_cases μ
            · exact hasDerivAt_id 0
            · exact hasDerivAt_const 0 0
            · exact hasDerivAt_const 0 y
            · exact hasDerivAt_const 0 φ
          have hc_v := hasDerivAt_comp_vec4_scalar
            (g := fun w => jacobianMat4 Ξ_aff w σ 0) (γ := fun v : ℝ => mkZ4 v 0 y φ)
            hJ_diff hγv_d
          convert hc_v using 1
          simp only [Fin.sum_univ_four, basisVec4, EuclideanSpace.single]
          change pderiv4 0 (fun w => jacobianMat4 Ξ_aff w σ 0) z₀ =
            (if (0 : Fin 4) = 0 then (1 : ℝ) else 0) * pderiv4 0 _ z₀ +
            (if (1 : Fin 4) = 0 then (1 : ℝ) else 0) * pderiv4 1 _ z₀ +
            (if (2 : Fin 4) = 0 then (1 : ℝ) else 0) * pderiv4 2 _ z₀ +
            (if (3 : Fin 4) = 0 then (1 : ℝ) else 0) * pderiv4 3 _ z₀
          norm_num
        have hJ_v_exp : ∀ v : ℝ,
            jacobianMat4 Ξ_aff (mkZ4 v 0 y φ) σ 0 =
              ∑ μ : Fin 4,
                sectionGeneratorVec4 g T ι_HI (q_v v) μ *
                  pderiv4 μ (fun x => ΦT v x σ) (ι_HI (q_v v)) := by
          intro v
          rw [hJ_col_eq _ (hmk_mem v 0 y φ h0_mem_r hy) 0 σ, hcol0_v v]
          have hΦv_sm : ContDiffOn ℝ (⊤ : ℕ∞) (ΦT v) Ω :=
            hData_HI.smooth_flow_T.comp (contDiffOn_const.prodMk contDiffOn_id)
              fun x hx => ⟨trivial, hx⟩
          have hΦv_diff : DifferentiableAt ℝ (ΦT v) (ι_HI (q_v v)) :=
            (hΦv_sm.contDiffAt (hOpen_Ω.mem_nhds
              (hData_HI.section_mapsTo_domain (hqv_S2 v)))).differentiableAt (by simp)
          rw [fderiv_apply_eq_jacobianMat4_mulVec hΦv_diff]
          refine Finset.sum_congr rfl fun μ _ => mul_comm _ _
        have hqv_deriv0 : HasDerivAt q_v (-(sectionShiftParam3 g T ι_HI q)) 0 := by
          have hlin_d : HasDerivAt (fun v : ℝ => φ - Ω_rot * v) (-Ω_rot) 0 := by
            have h1 : HasDerivAt (fun v : ℝ => Ω_rot * v) (Ω_rot * 1) 0 :=
              (hasDerivAt_id (0 : ℝ)).const_mul Ω_rot
            have h2 := (hasDerivAt_const (0 : ℝ) φ).sub h1
            convert h2 using 1; ring
          have h0_ang : φ - Ω_rot * (0 : ℝ) = φ := by ring
          have hd_b : HasDerivAt (fun θ : ℝ => Φ_tilde θ (m s)) (Z_rad q) (φ - Ω_rot * 0) := by
            rw [h0_ang]; exact hΦ_deriv φ (m s) hms_sh
          have hd1 := hd_b.scomp 0 hlin_d
          have hsh_q : Ω_rot • Z_rad q = sectionShiftParam3 g T ι_HI q := by
            rw [(hZ_S2 q hq_S2').1, smul_smul, mul_inv_cancel₀ hΩ_ne, one_smul]
          rwa [neg_smul, hsh_q] at hd1
        have hdn_v : ∀ μ : Fin 4,
            HasDerivAt (fun v : ℝ => sectionGeneratorVec4 g T ι_HI (q_v v) μ)
              (-(fderiv ℝ (fun w => sectionGeneratorVec4 g T ι_HI w μ) q
                  (sectionShiftParam3 g T ι_HI q))) 0 := by
          intro μ
          have hn_at0 : DifferentiableAt ℝ (fun w => sectionGeneratorVec4 g T ι_HI w μ) (q_v 0) := by
            rw [hqv_0]; exact differentiableAt_sectionGeneratorVec4_coord hData_HI hq_S2' μ
          have hc_n := hn_at0.hasFDerivAt.comp_hasDerivAt 0 hqv_deriv0
          rwa [hqv_0, map_neg] at hc_n
        have hιqv_d : HasDerivAt (fun v : ℝ => ι_HI (q_v v))
            (-(fderiv ℝ ι_HI q (sectionShiftParam3 g T ι_HI q))) 0 := by
          have hι_at0 : DifferentiableAt ℝ ι_HI (q_v 0) :=
            hData_HI.smooth_section.differentiable (by simp) _
          have h1 := hι_at0.hasFDerivAt.comp_hasDerivAt 0 hqv_deriv0
          rwa [hqv_0, map_neg] at h1
        have hd_pΦ : ∀ μ : Fin 4,
            HasDerivAt (fun v : ℝ => pderiv4 μ (fun x => ΦT v x σ) (ι_HI (q_v v)))
              (pderiv4 μ (fun x => T x σ) (ι_HI q)) 0 :=
          fun μ => hasDerivAt_pderiv4_flow_along_curve hData_HI
            (fun v => hData_HI.section_mapsTo_domain (hqv_S2 v))
            (congr_arg ι_HI hqv_0) hιqv_d σ μ
        have hpΦ_0 : ∀ μ : Fin 4,
            pderiv4 μ (fun x => ΦT 0 x σ) (ι_HI q) = if σ = μ then 1 else 0 := by
          intro μ
          have hev_id : (fun y : Vec4 => ΦT 0 y σ) =ᶠ[𝓝 (ι_HI q)]
              fun y : Vec4 => (EuclideanSpace.proj (𝕜 := ℝ) σ) y := by
            filter_upwards [hOpen_Ω.mem_nhds (hData_HI.section_mapsTo_domain hq_S2')] with y hy
            exact congr_arg (fun w : Vec4 => w σ) (hData_HI.flow_zero y hy)
          unfold pderiv4
          rw [hev_id.fderiv_eq, (EuclideanSpace.proj (𝕜 := ℝ) σ).fderiv]
          fin_cases σ <;> fin_cases μ <;> simp [basisVec4, EuclideanSpace.single]
        have hd_rhs_sum : HasDerivAt
            (fun v : ℝ => ∑ μ : Fin 4,
              sectionGeneratorVec4 g T ι_HI (q_v v) μ *
                pderiv4 μ (fun x => ΦT v x σ) (ι_HI (q_v v)))
            (∑ μ : Fin 4,
              ((-(fderiv ℝ (fun w => sectionGeneratorVec4 g T ι_HI w μ) q
                  (sectionShiftParam3 g T ι_HI q))) *
                (if σ = μ then (1 : ℝ) else 0) +
               sectionGeneratorVec4 g T ι_HI q μ *
                pderiv4 μ (fun x => T x σ) (ι_HI q))) 0 := by
          refine HasDerivAt.fun_sum fun μ _ => ?_
          have h1 := (hdn_v μ).fun_mul (hd_pΦ μ)
          rwa [hqv_0, hpΦ_0 μ] at h1
        have hfn_J : (fun v : ℝ => jacobianMat4 Ξ_aff (mkZ4 v 0 y φ) σ 0) =
            fun v : ℝ => ∑ μ : Fin 4,
              sectionGeneratorVec4 g T ι_HI (q_v v) μ *
                pderiv4 μ (fun x => ΦT v x σ) (ι_HI (q_v v)) := funext hJ_v_exp
        rw [← hfn_J] at hd_rhs_sum
        have hp0_eq := hd_lhs.unique hd_rhs_sum
        have hacc0 : sectionGeneratorAccel4 g T ι_HI q σ = 0 := by
          rw [hzero_acc q hq_S2']; rfl
        unfold sectionGeneratorAccel4 at hacc0
        simp only [WithLp.equiv_symm_apply] at hacc0
        have hdf_T : fderiv ℝ (fun z => T z σ) (ι_HI q) (sectionGeneratorVec4 g T ι_HI q) =
            ∑ μ : Fin 4, sectionGeneratorVec4 g T ι_HI q μ *
              pderiv4 μ (fun x => T x σ) (ι_HI q) := by
          conv_lhs => rw [vec4_eq_sum_basis (sectionGeneratorVec4 g T ι_HI q)]
          rw [map_sum]
          refine Finset.sum_congr rfl fun μ _ => ?_
          rw [map_smul, smul_eq_mul]; rfl
        rw [hdf_T] at hacc0
        have hsum_if :
            (∑ μ : Fin 4,
              ((-(fderiv ℝ (fun w => sectionGeneratorVec4 g T ι_HI w μ) q
                  (sectionShiftParam3 g T ι_HI q))) *
                (if σ = μ then (1 : ℝ) else 0) +
               sectionGeneratorVec4 g T ι_HI q μ *
                pderiv4 μ (fun x => T x σ) (ι_HI q))) =
            (∑ μ : Fin 4, sectionGeneratorVec4 g T ι_HI q μ *
              pderiv4 μ (fun x => T x σ) (ι_HI q)) -
            fderiv ℝ (fun w => sectionGeneratorVec4 g T ι_HI w σ) q
              (sectionShiftParam3 g T ι_HI q) := by
          fin_cases σ <;> simp [Fin.sum_univ_four] <;> ring
        rw [hsum_if] at hp0_eq
        linarith [hp0_eq, hacc0]
      -- Now deduce pderiv4 1 (fun w => G_aff w 0 0) z₀ = 0 from hp0_J0 + pderiv4 0 (G_aff · 1 0) = 0
      have hx_Ω : ι_HI q ∈ Ω := hData_HI.section_mapsTo_domain hq_S2'
      have hJ0_val : ∀ μ : Fin 4,
          jacobianMat4 Ξ_aff z₀ μ 0 = sectionGeneratorVec4 g T ι_HI q μ := by
        intro μ; rw [hJ_col_eq z₀ hz₀ 0 μ, hcol0_eq]
      have hgd_Ω : ∀ μ ν : Fin 4, DifferentiableAt ℝ (fun x => g x μ ν) (Ξ_aff z₀) := fun μ ν =>
        ((hData_HI.vacuum.smooth μ ν).contDiffAt
          (hOpen_Ω.mem_nhds (hΞ_maps hz₀))).differentiableAt (by simp)
      have hgd_V : ∀ μ ν : Fin 4, DifferentiableAt ℝ (fun w => g (Ξ_aff w) μ ν) z₀ := fun μ ν =>
        (((hData_HI.vacuum.smooth μ ν).comp hΞ_sm hΞ_maps).contDiffAt
          (hOpen_V.mem_nhds hz₀)).differentiableAt (by simp)
      have hJd (μ α : Fin 4) := differentiableComponent4 hOpen_V hz₀ (hJ_sm μ α)
      have hp0_G10_zero : pderiv4 0 (fun w => G_aff w 1 0) z₀ = 0 := by
        have hev1 : (fun w => G_aff w 1 0) =ᶠ[𝓝 z₀] fun _ => (1 : ℝ) := by
          filter_upwards [hOpen_V.mem_nhds hz₀] with w hw using hG_10 w hw
        unfold pderiv4; rw [hev1.fderiv_eq]; simp
      have hp1_J0_comm : ∀ ν : Fin 4,
          pderiv4 1 (fun w => jacobianMat4 Ξ_aff w ν 0) z₀ =
            pderiv4 0 (fun w => jacobianMat4 Ξ_aff w ν 1) z₀ :=
        fun ν => pderiv4_jacobianMat4_comm hOpen_V hΞ_sm hz₀ ν 1 0
      have hp1_G00_exp :
          pderiv4 1 (fun w => G_aff w 0 0) z₀ =
            ∑ μ : Fin 4, ∑ ν : Fin 4,
              ((∑ ρ : Fin 4, jacobianMat4 Ξ_aff z₀ ρ 1 *
                  pderiv4 ρ (fun x => g x μ ν) (ι_HI q)) *
                  sectionGeneratorVec4 g T ι_HI q μ *
                  sectionGeneratorVec4 g T ι_HI q ν +
                g (ι_HI q) μ ν *
                  pderiv4 0 (fun w => jacobianMat4 Ξ_aff w μ 1) z₀ *
                  sectionGeneratorVec4 g T ι_HI q ν +
                g (ι_HI q) μ ν *
                  sectionGeneratorVec4 g T ι_HI q μ *
                  pderiv4 0 (fun w => jacobianMat4 Ξ_aff w ν 1) z₀) := by
        rw [hG_fn 0 0,
            pderiv4_sum univ (fun μ _ => DifferentiableAt.fun_sum fun ν _ =>
              ((hgd_V μ ν).fun_mul (hJd μ 0)).fun_mul (hJd ν 0)) 1]
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [pderiv4_sum univ (fun ν _ =>
              ((hgd_V μ ν).fun_mul (hJd μ 0)).fun_mul (hJd ν 0)) 1]
        refine Finset.sum_congr rfl fun ν _ => ?_
        rw [pderiv4_mul ((hgd_V μ ν).fun_mul (hJd μ 0)) (hJd ν 0) 1,
            pderiv4_mul (hgd_V μ ν) (hJd μ 0) 1,
            pderiv4_comp_vec4 hOpen_V hΞ_sm hz₀ (hgd_Ω μ ν) 1,
            hp1_J0_comm μ, hp1_J0_comm ν, hJ0_val μ, hJ0_val ν, hΞ_0]; ring
      have hp0_G10_exp :
          pderiv4 0 (fun w => G_aff w 1 0) z₀ =
            ∑ μ : Fin 4, ∑ ν : Fin 4,
              ((∑ ρ : Fin 4, sectionGeneratorVec4 g T ι_HI q ρ *
                  pderiv4 ρ (fun x => g x μ ν) (ι_HI q)) *
                  jacobianMat4 Ξ_aff z₀ μ 1 *
                  sectionGeneratorVec4 g T ι_HI q ν +
                g (ι_HI q) μ ν *
                  pderiv4 0 (fun w => jacobianMat4 Ξ_aff w μ 1) z₀ *
                  sectionGeneratorVec4 g T ι_HI q ν +
                g (ι_HI q) μ ν *
                  jacobianMat4 Ξ_aff z₀ μ 1 *
                  (-(∑ α : Fin 4, ∑ β : Fin 4,
                    christoffel4 g (ι_HI q) ν α β *
                      sectionGeneratorVec4 g T ι_HI q α *
                      sectionGeneratorVec4 g T ι_HI q β))) := by
        rw [hG_fn 1 0,
            pderiv4_sum univ (fun μ _ => DifferentiableAt.fun_sum fun ν _ =>
              ((hgd_V μ ν).fun_mul (hJd μ 1)).fun_mul (hJd ν 0)) 0]
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [pderiv4_sum univ (fun ν _ =>
              ((hgd_V μ ν).fun_mul (hJd μ 1)).fun_mul (hJd ν 0)) 0]
        refine Finset.sum_congr rfl fun ν _ => ?_
        have hp0_ν : pderiv4 0 (fun w => jacobianMat4 Ξ_aff w ν 0) z₀ =
            -(∑ α : Fin 4, ∑ β : Fin 4,
              christoffel4 g (ι_HI q) ν α β *
                sectionGeneratorVec4 g T ι_HI q α *
                sectionGeneratorVec4 g T ι_HI q β) := by
          linarith [hp0_J0 ν]
        rw [pderiv4_mul ((hgd_V μ ν).fun_mul (hJd μ 1)) (hJd ν 0) 0,
            pderiv4_mul (hgd_V μ ν) (hJd μ 1) 0,
            pderiv4_comp_vec4 hOpen_V hΞ_sm hz₀ (hgd_Ω μ ν) 0,
            hp0_ν, hJ0_val ν, hΞ_0]
        simp_rw [hJ0_val]; ring
      have hsym_g : ∀ μ ν : Fin 4, g (ι_HI q) μ ν = g (ι_HI q) ν μ :=
        fun μ ν => by
          simpa [Matrix.transpose_apply] using
            congr_fun (congr_fun (hData_HI.vacuum.lorentzian _ hx_Ω).isSymm ν) μ
      have hΓ_low : ∀ μ α β : Fin 4,
          (∑ ν : Fin 4, g (ι_HI q) μ ν * christoffel4 g (ι_HI q) ν α β) =
            (1 / 2 : ℝ) *
              (pderiv4 α (fun x => g x β μ) (ι_HI q) +
               pderiv4 β (fun x => g x α μ) (ι_HI q) -
               pderiv4 μ (fun x => g x α β) (ι_HI q)) :=
        fun μ α β => sum_metric_mul_christoffel4 hdet_Ω hx_Ω μ α β
      have hp_sym : ∀ ρ μ ν : Fin 4,
          pderiv4 ρ (fun x => g x ν μ) (ι_HI q) =
            pderiv4 ρ (fun x => g x μ ν) (ι_HI q) :=
        fun ρ μ ν => pderiv4_metric_symm hOpen_Ω
          (fun x hx => (hData_HI.vacuum.lorentzian x hx).isSymm) hx_Ω ρ ν μ
      have hcomb :
          pderiv4 1 (fun w => G_aff w 0 0) z₀ -
            2 * pderiv4 0 (fun w => G_aff w 1 0) z₀ = 0 := by
        rw [hp1_G00_exp, hp0_G10_exp]
        exact accel_g00_4d_cancel (g (ι_HI q))
          (fun ρ μ ν => pderiv4 ρ (fun x => g x μ ν) (ι_HI q))
          (christoffel4 g (ι_HI q))
          (fun μ => jacobianMat4 Ξ_aff z₀ μ 1)
          (fun μ => sectionGeneratorVec4 g T ι_HI q μ)
          (fun μ => pderiv4 0 (fun w => jacobianMat4 Ξ_aff w μ 1) z₀)
          hsym_g hp_sym hΓ_low
      linarith [hcomb, hp0_G10_zero]
    exact ⟨hG00, hp1_G00, hG02, hG03, hG22, hG23, hG33⟩
  -- Lift Step 5 to arbitrary z ∈ V_box with z 1 = 0 and deduce det(jacobianMat4 Ξ_aff z) ≠ 0
  refine ⟨hΞ_sm, hΞ_maps, hG_sm, hG_symm, hG_helix, hG_per, hG_gauge, ?_⟩
  intro z hz hz1
  let z₀ := mkZ4 0 0 (z 2) (z 3 - Ω_rot * z 0)
  have hz_shift : z + helixShift4 Ω_rot (- z 0) = z₀ := by
    ext i; fin_cases i <;> simp [z₀, mkZ4, helixShift4, hz1]; ring
  have hv0 := hhor_v0 (z 2) hz.2 (z 3 - Ω_rot * z 0)
  have hG_eq : G_aff z = G_aff z₀ := by
    rw [← hG_helix (- z 0) z hz, hz_shift]
  have hp1_shift : pderiv4 1 (fun w => G_aff w 0 0) z =
      pderiv4 1 (fun w => G_aff w 0 0) z₀ := by
    have h1 := iterPderiv4_add_const_of_inv hOpen_V (hhelix_mem (- z 0)) (hG_sm 0 0)
      (fun w hw => congr_fun (congr_fun (hG_helix (- z 0) w hw) 0) 0) [1] z hz
    rw [hz_shift] at h1
    exact h1.symm
  have hsym : ∀ α β : Fin 4, G_aff z α β = G_aff z β α :=
    fun α β => by simpa [Matrix.transpose_apply] using congr_fun (congr_fun (hG_symm z hz) β) α
  have h00 : G_aff z 0 0 = 0 := by rw [hG_eq]; exact hv0.1
  have hp00 : pderiv4 1 (fun w => G_aff w 0 0) z = 0 := by rw [hp1_shift]; exact hv0.2.1
  have h02 : G_aff z 0 2 = 0 := by rw [hG_eq]; exact hv0.2.2.1
  have h03 : G_aff z 0 3 = 0 := by rw [hG_eq]; exact hv0.2.2.2.1
  have h22 : G_aff z 2 2 = R_0_sq / P (z 2) := by rw [hG_eq]; exact hv0.2.2.2.2.1
  have h23 : G_aff z 2 3 = 0 := by rw [hG_eq]; exact hv0.2.2.2.2.2.1
  have h33 : G_aff z 3 3 = R_0_sq * P (z 2) := by rw [hG_eq]; exact hv0.2.2.2.2.2.2
  have hg_z := hG_gauge z hz
  have hG_eq_mat : G_aff z =
      boostedGncMat4 1 1 0 0 0 (R_0_sq / P (z 2)) 0 (R_0_sq * P (z 2)) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [boostedGncMat4, h00, h02, h03, h22, h23, h33,
        hg_z.1, hg_z.2.1, hg_z.2.2.1, hg_z.2.2.2.1, hg_z.2.2.2.2.1,
        hg_z.2.2.2.2.2.1, hg_z.2.2.2.2.2.2,
        hsym 2 0, hsym 3 0, hsym 3 2]
  have hG_det_ne : (G_aff z).det ≠ 0 := by
    rw [hG_eq_mat, boostedGncMat4_det]
    have hPy_ne : P (z 2) ≠ 0 := (hP_pos (z 2) hz.2).1.ne'
    have hR0_ne : R_0_sq ≠ 0 := hR0_pos.ne'
    have hval : -(1 : ℝ) ^ 2 * ((R_0_sq / P (z 2)) * (R_0_sq * P (z 2)) - 0 ^ 2) =
        -(R_0_sq ^ 2) := by
      field_simp [hPy_ne]; ring
    rw [hval]
    exact neg_ne_zero.mpr (pow_ne_zero 2 hR0_ne)
  have hJ_det_ne : (jacobianMat4 Ξ_aff z).det ≠ 0 := by
    intro h0
    have hdet_prod : (G_aff z).det =
        (jacobianMat4 Ξ_aff z).det * (g (Ξ_aff z)).det * (jacobianMat4 Ξ_aff z).det := by
      dsimp only [G_aff, pullbackSym2_4]
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    rw [h0, zero_mul, zero_mul] at hdet_prod
    exact hG_det_ne hdet_prod
  exact ⟨h00, hp00, h02, (hsym 2 0).trans h02, h03, (hsym 3 0).trans h03,
    h22, h23, (hsym 3 2).trans h23, h33, hJ_det_ne⟩

end TruthMines.Results.RotatingDegenerateHawkingRigidity
