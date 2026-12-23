module

public import TruthMines.RotatingDegenerateHawkingRigidity.BoostedCollarGeometry
public import TruthMines.RotatingDegenerateHawkingRigidity.HorizonFoundation

/-!
# Step 1B-1: Pure-Vacuum Horizon Raychaudhuri Zero-Shear, Intrinsic Shift Isometry Flow, and `2π`-Periodic Horizon Rotation

Establishes from `RotatingMeanDegenerateHorizonData4` (`0 sorry`) that:
1. **Global `C^∞` Radial-Tangent Shift Flow (`exists_section_shift_flow`)**:
   the pole-free section shift parameter `sectionShiftParam3 g T ι` extends to a radial-tangent
   `C^∞` vector field `sectionShiftTan3 g T ι` on an open spherical shell around `unitSphere2`,
   generating a complete norm-preserving `C^∞` flow `ψ_shift : ℝ → Vec3 → Vec3` on `unitSphere2`.
2. **4D Pure-Vacuum Horizon Raychaudhuri Zero-Shear Theorem (`horizon_second_fundamental_form_zero`,
   `shift_flow_preserves_section_metric`)**:
   using `Ric(g) = 0`, `non_expanding`, and stationary isometry invariance of `f_H`, the entire
   symmetric null second fundamental form `B_{ℓ_H}` vanishes identically on `T_{ι(q)} Σ₀` for every
   `q ∈ unitSphere2`, forcing `(ψ_shift τ)^* γ_ι = γ_ι` for all `τ ∈ ℝ`.
3. **2D Koszul ODE Clopen Isometry Rigidity (`section_isometry_eq_id_of_fix_and_deriv_id`)**:
   any smooth `γ_ι`-isometry of connected `unitSphere2` fixing a point `q₀ ∈ unitSphere2` with
   identity differential on `T_{q₀} S²` is the identity everywhere on `unitSphere2`.
4. **Pole Linearization, Nonzero Angular Velocity `Ω_rot ≠ 0`, and Minimal-Period `2π` Circle Action
   (`exists_periodic_section_killing_flow`)**:
   combining `exists_zero_of_smooth_tangent_field_on_unitSphere2` with
   `exists_nonzero_sectionShiftVec4_of_rotating` produces a pole `p_- ∈ unitSphere2`, a nonzero
   constant angular velocity `Ω_rot ≠ 0`, and a complete `C^∞` effective `2π`-periodic `γ_ι`-isometry
   group `Φ_S2 θ q := ψ_shift (θ / Ω_rot) q` on `unitSphere2`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Filter Finset Function intervalIntegral Matrix MeasureTheory Metric Set
open scoped ContDiff NNReal Pointwise Real Topology

namespace TruthMines.RotatingDegenerateHawkingRigidity

/-! ### Part 1: `C^∞` Radial-Tangent Shift Vector Field and Complete Norm-Preserving Flow (`0 sorry`) -/

/-- Radial-tangent extension of `sectionShiftParam3 g T ι` off `unitSphere2`:
`u_tan(q) = u_s(q) - (⟨q, u_s(q)⟩ / ‖q‖²) q`, agreeing identically with `sectionShiftParam3 g T ι`
on `unitSphere2` and satisfying `⟨q, u_tan(q)⟩ = 0` for all `q ≠ 0`. -/
def sectionShiftTan3 (g : Sym2Field4) (T : VecField4) (ι : Vec3 → Vec4) (q : Vec3) : Vec3 :=
  let u := sectionShiftParam3 g T ι q
  u - ((@inner ℝ Vec3 _ q u) / ‖q‖ ^ 2) • q

lemma sectionShiftTan3_orthog {g : Sym2Field4} {T : VecField4} {ι : Vec3 → Vec4}
    {q : Vec3} (hq : q ≠ 0) :
    @inner ℝ Vec3 _ q (sectionShiftTan3 g T ι q) = 0 := by
  have hnorm2 : ‖q‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hq)
  dsimp [sectionShiftTan3]
  rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    div_mul_cancel₀ _ hnorm2, sub_self]

lemma sectionShiftTan3_eq_on_unitSphere2
    {g : Sym2Field4} {T : VecField4} {ΦT : ℝ → Vec4 → Vec4}
    {Ω H : Set Vec4} {f_H : Vec4 → ℝ} {ι : Vec3 → Vec4}
    (hData : RotatingMeanDegenerateHorizonData4 g T ΦT Ω H f_H ι)
    {q : Vec3} (hq : q ∈ unitSphere2) :
    sectionShiftTan3 g T ι q = sectionShiftParam3 g T ι q := by
  have hp_Ω : ι q ∈ Ω := hData.section_mapsTo_domain hq
  have hLor := hData.vacuum.lorentzian (ι q) hp_Ω
  have horth : @inner ℝ Vec3 _ q (sectionShiftParam3 g T ι q) = 0 :=
    (sectionGeneratorVec4_orthog_and_ne_zero hq hLor.isSymm
      (hData.section_spacelike q hq) (hData.slicing_transverse q hq)).1
  dsimp [sectionShiftTan3]
  rw [horth, zero_div, zero_smul, sub_zero]

lemma isConnected_unitSphere2 : IsConnected unitSphere2 := by
  have heq : unitSphere2 = sphere (0 : Vec3) 1 := by
    ext q; simp [unitSphere2]
  rw [heq]
  have hr : (1 : Cardinal) < Module.rank ℝ Vec3 := by
    rw [← Module.finrank_eq_rank]
    simp [Vec3]
  exact isConnected_sphere hr (0 : Vec3) (by norm_num)

lemma isCompact_unitSphere2 : IsCompact unitSphere2 := by
  have heq : unitSphere2 = sphere (0 : Vec3) 1 := by
    ext q; simp [unitSphere2]
  rw [heq]
  exact isCompact_sphere (0 : Vec3) 1

private lemma contDiff_sphereTangentProj3_const (v : Vec3) :
    ContDiff ℝ (⊤ : ℕ∞) (fun q : Vec3 => sphereTangentProj3 q v) := by
  have h_in : ContDiff ℝ (⊤ : ℕ∞) (fun q : Vec3 => @inner ℝ Vec3 _ q v) :=
    contDiff_id.inner ℝ contDiff_const
  exact contDiff_const.sub (h_in.smul contDiff_id)

private lemma contDiffOn_sectionGramMat3_entry
    {g : Sym2Field4} {Ω : Set Vec4} {ι : Vec3 → Vec4}
    (hg_sm : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x μ ν) Ω)
    (hι_sm : ContDiff ℝ (⊤ : ℕ∞) ι)
    (i j : Fin 3) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun q : Vec3 => sectionGramMat3 g ι q i j) (ι ⁻¹' Ω) := by
  have hqi : ContDiff ℝ (⊤ : ℕ∞) (fun q : Vec3 => q i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  have hqj : ContDiff ℝ (⊤ : ℕ∞) (fun q : Vec3 => q j) :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff
  have hdfι : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ ι) :=
    hι_sm.fderiv_right (m := (⊤ : ℕ∞)) (by simp)
  have hVi : ContDiff ℝ (⊤ : ℕ∞)
      (fun q : Vec3 => fderiv ℝ ι q (sphereTangentProj3 q (basisVec3 i))) :=
    hdfι.clm_apply (contDiff_sphereTangentProj3_const (basisVec3 i))
  have hVj : ContDiff ℝ (⊤ : ℕ∞)
      (fun q : Vec3 => fderiv ℝ ι q (sphereTangentProj3 q (basisVec3 j))) :=
    hdfι.clm_apply (contDiff_sphereTangentProj3_const (basisVec3 j))
  have hVi_c : ∀ μ : Fin 4, ContDiff ℝ (⊤ : ℕ∞)
      (fun q : Vec3 => fderiv ℝ ι q (sphereTangentProj3 q (basisVec3 i)) μ) :=
    fun μ => (EuclideanSpace.proj (𝕜 := ℝ) μ).contDiff.comp hVi
  have hVj_c : ∀ ν : Fin 4, ContDiff ℝ (⊤ : ℕ∞)
      (fun q : Vec3 => fderiv ℝ ι q (sphereTangentProj3 q (basisVec3 j)) ν) :=
    fun ν => (EuclideanSpace.proj (𝕜 := ℝ) ν).contDiff.comp hVj
  have hg_comp : ∀ μ ν : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun q : Vec3 => g (ι q) μ ν) (ι ⁻¹' Ω) :=
    fun μ ν => (hg_sm μ ν).comp hι_sm.contDiffOn (mapsTo_preimage ι Ω)
  have hbilin : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : Vec3 =>
        bilinForm4 (g (ι q))
          (fderiv ℝ ι q (sphereTangentProj3 q (basisVec3 i)))
          (fderiv ℝ ι q (sphereTangentProj3 q (basisVec3 j)))) (ι ⁻¹' Ω) := by
    unfold bilinForm4
    exact ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ =>
      ((hg_comp μ ν).mul (hVi_c μ).contDiffOn).mul (hVj_c ν).contDiffOn
  exact (hqi.mul hqj).contDiffOn.add hbilin

private lemma contDiffOn_sectionGramMat3_det
    {g : Sym2Field4} {Ω : Set Vec4} {ι : Vec3 → Vec4}
    (hg_sm : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x μ ν) Ω)
    (hι_sm : ContDiff ℝ (⊤ : ℕ∞) ι) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun q : Vec3 => (sectionGramMat3 g ι q).det) (ι ⁻¹' Ω) := by
  have he := contDiffOn_sectionGramMat3_entry hg_sm hι_sm
  have hfn : (fun q : Vec3 => (sectionGramMat3 g ι q).det) = fun q =>
      sectionGramMat3 g ι q 0 0 * sectionGramMat3 g ι q 1 1 * sectionGramMat3 g ι q 2 2 -
      sectionGramMat3 g ι q 0 0 * sectionGramMat3 g ι q 1 2 * sectionGramMat3 g ι q 2 1 -
      sectionGramMat3 g ι q 0 1 * sectionGramMat3 g ι q 1 0 * sectionGramMat3 g ι q 2 2 +
      sectionGramMat3 g ι q 0 1 * sectionGramMat3 g ι q 1 2 * sectionGramMat3 g ι q 2 0 +
      sectionGramMat3 g ι q 0 2 * sectionGramMat3 g ι q 1 0 * sectionGramMat3 g ι q 2 1 -
      sectionGramMat3 g ι q 0 2 * sectionGramMat3 g ι q 1 1 * sectionGramMat3 g ι q 2 0 := by
    ext q; exact Matrix.det_fin_three (sectionGramMat3 g ι q)
  rw [hfn]
  exact ((((((he 0 0).mul (he 1 1)).mul (he 2 2)).sub
    (((he 0 0).mul (he 1 2)).mul (he 2 1))).sub
    (((he 0 1).mul (he 1 0)).mul (he 2 2)) |>.add
    (((he 0 1).mul (he 1 2)).mul (he 2 0)) |>.add
    (((he 0 2).mul (he 1 0)).mul (he 2 1))).sub
    (((he 0 2).mul (he 1 1)).mul (he 2 0)))

private lemma contDiffOn_sectionGramMat3_inv_entry
    {g : Sym2Field4} {Ω : Set Vec4} {ι : Vec3 → Vec4} {U₃ : Set Vec3}
    (hU_sub : U₃ ⊆ ι ⁻¹' Ω)
    (hdet_ne : ∀ q ∈ U₃, (sectionGramMat3 g ι q).det ≠ 0)
    (hg_sm : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x μ ν) Ω)
    (hι_sm : ContDiff ℝ (⊤ : ℕ∞) ι)
    (i j : Fin 3) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun q : Vec3 => (sectionGramMat3 g ι q)⁻¹ i j) U₃ := by
  have he : ∀ a b : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun q => sectionGramMat3 g ι q a b) U₃ :=
    fun a b => (contDiffOn_sectionGramMat3_entry hg_sm hι_sm a b).mono hU_sub
  have hdet_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun q => (sectionGramMat3 g ι q).det) U₃ :=
    (contDiffOn_sectionGramMat3_det hg_sm hι_sm).mono hU_sub
  have hadj : ContDiffOn ℝ (⊤ : ℕ∞) (fun q => (sectionGramMat3 g ι q).adjugate i j) U₃ := by
    fin_cases i <;> fin_cases j
    · refine (((he 1 1).mul (he 2 2)).sub ((he 1 2).mul (he 2 1))).congr fun q _ => ?_
      rw [Matrix.adjugate_fin_three]; rfl
    · refine (((he 0 1).mul (he 2 2)).neg.add ((he 0 2).mul (he 2 1))).congr fun q _ => ?_
      rw [Matrix.adjugate_fin_three]; rfl
    · refine (((he 0 1).mul (he 1 2)).sub ((he 0 2).mul (he 1 1))).congr fun q _ => ?_
      rw [Matrix.adjugate_fin_three]; rfl
    · refine (((he 1 0).mul (he 2 2)).neg.add ((he 1 2).mul (he 2 0))).congr fun q _ => ?_
      rw [Matrix.adjugate_fin_three]; rfl
    · refine (((he 0 0).mul (he 2 2)).sub ((he 0 2).mul (he 2 0))).congr fun q _ => ?_
      rw [Matrix.adjugate_fin_three]; rfl
    · refine (((he 0 0).mul (he 1 2)).neg.add ((he 0 2).mul (he 1 0))).congr fun q _ => ?_
      rw [Matrix.adjugate_fin_three]; rfl
    · refine (((he 1 0).mul (he 2 1)).sub ((he 1 1).mul (he 2 0))).congr fun q _ => ?_
      rw [Matrix.adjugate_fin_three]; rfl
    · refine (((he 0 0).mul (he 2 1)).neg.add ((he 0 1).mul (he 2 0))).congr fun q _ => ?_
      rw [Matrix.adjugate_fin_three]; rfl
    · refine (((he 0 0).mul (he 1 1)).sub ((he 0 1).mul (he 1 0))).congr fun q _ => ?_
      rw [Matrix.adjugate_fin_three]; rfl
  refine (hadj.div hdet_sm hdet_ne).congr fun q _ => ?_
  change (sectionGramMat3 g ι q)⁻¹ i j =
    (sectionGramMat3 g ι q).adjugate i j / (sectionGramMat3 g ι q).det
  rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul, div_eq_inv_mul]

lemma contDiffOn_sectionShiftParam3
    {g : Sym2Field4} {T : VecField4} {Ω : Set Vec4} {ι : Vec3 → Vec4} {U₃ : Set Vec3}
    (hU_sub : U₃ ⊆ ι ⁻¹' Ω)
    (hdet_ne : ∀ q ∈ U₃, (sectionGramMat3 g ι q).det ≠ 0)
    (hg_sm : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x μ ν) Ω)
    (hT_sm : ContDiffOn ℝ (⊤ : ℕ∞) T Ω)
    (hι_sm : ContDiff ℝ (⊤ : ℕ∞) ι) :
    ContDiffOn ℝ (⊤ : ℕ∞) (sectionShiftParam3 g T ι) U₃ := by
  have hGinv := contDiffOn_sectionGramMat3_inv_entry hU_sub hdet_ne hg_sm hι_sm
  have hdfι : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ ι) :=
    hι_sm.fderiv_right (m := (⊤ : ℕ∞)) (by simp)
  have hT_comp : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : Vec3 => T (ι q)) U₃ :=
    hT_sm.comp hι_sm.contDiffOn (mapsTo_preimage ι Ω |>.mono_left hU_sub)
  have hb : ∀ j : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : Vec3 =>
        bilinForm4 (g (ι q)) (T (ι q)) (fderiv ℝ ι q (sphereTangentProj3 q (basisVec3 j)))) U₃ := by
    intro j
    have hVj : ContDiff ℝ (⊤ : ℕ∞)
        (fun q : Vec3 => fderiv ℝ ι q (sphereTangentProj3 q (basisVec3 j))) :=
      hdfι.clm_apply (contDiff_sphereTangentProj3_const (basisVec3 j))
    unfold bilinForm4
    exact ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ =>
      (((hg_sm μ ν).comp hι_sm.contDiffOn (mapsTo_preimage ι Ω |>.mono_left hU_sub)).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) μ).contDiff.comp_contDiffOn hT_comp)).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) ν).contDiff.comp hVj).contDiffOn
  unfold sectionShiftParam3
  exact ContDiffOn.sum fun i _ =>
    (ContDiffOn.sum fun j _ => (hGinv i j).mul (hb j)).smul
      (contDiff_sphereTangentProj3_const (basisVec3 i)).contDiffOn

lemma contDiffOn_sectionShiftTan3
    {g : Sym2Field4} {T : VecField4} {Ω : Set Vec4} {ι : Vec3 → Vec4} {U₃ : Set Vec3}
    (hU_sub : U₃ ⊆ ι ⁻¹' Ω)
    (hU_nz : ∀ q ∈ U₃, q ≠ 0)
    (hdet_ne : ∀ q ∈ U₃, (sectionGramMat3 g ι q).det ≠ 0)
    (hg_sm : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x μ ν) Ω)
    (hT_sm : ContDiffOn ℝ (⊤ : ℕ∞) T Ω)
    (hι_sm : ContDiff ℝ (⊤ : ℕ∞) ι) :
    ContDiffOn ℝ (⊤ : ℕ∞) (sectionShiftTan3 g T ι) U₃ := by
  have hu := contDiffOn_sectionShiftParam3 hU_sub hdet_ne hg_sm hT_sm hι_sm
  have hnorm_sq : ContDiff ℝ (⊤ : ℕ∞) (fun q : Vec3 => ‖q‖ ^ 2) := by
    have hfn : (fun q : Vec3 => ‖q‖ ^ 2) = fun q : Vec3 => @inner ℝ Vec3 _ q q := by
      ext q; exact (real_inner_self_eq_norm_sq q).symm
    rw [hfn]
    exact contDiff_id.inner ℝ contDiff_id
  have hin : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : Vec3 => @inner ℝ Vec3 _ q (sectionShiftParam3 g T ι q)) U₃ :=
    contDiffOn_id.inner ℝ hu
  have hdiv : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : Vec3 => (@inner ℝ Vec3 _ q (sectionShiftParam3 g T ι q)) / ‖q‖ ^ 2) U₃ :=
    hin.div hnorm_sq.contDiffOn (fun q hq => pow_ne_zero 2 (norm_ne_zero_iff.mpr (hU_nz q hq)))
  exact hu.sub (hdiv.smul contDiffOn_id)

/-- **Complete Global Norm-Preserving `C^∞` Flow of `sectionShiftTan3` Around `unitSphere2`
(`0 sorry`)**:
There exist `δ_sh ∈ (0, 1/2)`, an open spherical shell
`U_sh = {q : Vec3 | 1 - δ_sh < ‖q‖ ∧ ‖q‖ < 1 + δ_sh} ⊆ ι ⁻¹' Ω`, and a global `C^∞` flow
`ψ_shift : ℝ → Vec3 → Vec3` on `univ ×ˢ U_sh` generated by `sectionShiftTan3 g T ι` that preserves
Euclidean norm `‖ψ_shift τ q‖ = ‖q‖` (in particular, mapping `unitSphere2` to `unitSphere2`). -/
theorem exists_section_shift_flow
    {g : Sym2Field4} {T : VecField4} {ΦT : ℝ → Vec4 → Vec4}
    {Ω H : Set Vec4} {f_H : Vec4 → ℝ} {ι : Vec3 → Vec4}
    (hData : RotatingMeanDegenerateHorizonData4 g T ΦT Ω H f_H ι) :
    ∃ (δ_sh : ℝ) (U_sh : Set Vec3) (ψ_shift : ℝ → Vec3 → Vec3),
      0 < δ_sh ∧ δ_sh < 1 / 2 ∧
      U_sh = {q : Vec3 | 1 - δ_sh < ‖q‖ ∧ ‖q‖ < 1 + δ_sh} ∧
      IsOpen U_sh ∧
      unitSphere2 ⊆ U_sh ∧
      U_sh ⊆ ι ⁻¹' Ω ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (sectionShiftTan3 g T ι) U_sh ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry ψ_shift) ((Set.univ : Set ℝ) ×ˢ U_sh) ∧
      (∀ τ : ℝ, ∀ q ∈ U_sh, ψ_shift τ q ∈ U_sh) ∧
      (∀ τ : ℝ, ∀ q ∈ U_sh, ‖ψ_shift τ q‖ = ‖q‖) ∧
      (∀ τ : ℝ, MapsTo (ψ_shift τ) unitSphere2 unitSphere2) ∧
      (∀ q ∈ U_sh, ψ_shift 0 q = q) ∧
      (∀ τ : ℝ, ∀ q ∈ U_sh,
        HasDerivAt (fun s => ψ_shift s q) (sectionShiftTan3 g T ι (ψ_shift τ q)) τ) ∧
      (∀ τ s : ℝ, ∀ q ∈ U_sh, ψ_shift (τ + s) q = ψ_shift τ (ψ_shift s q)) := by
  have hOpen_pre : IsOpen (ι ⁻¹' Ω) :=
    hData.vacuum.isOpen_domain.preimage hData.smooth_section.continuous
  have hdet_cont : ContinuousOn (fun q : Vec3 => (sectionGramMat3 g ι q).det) (ι ⁻¹' Ω) :=
    (contDiffOn_sectionGramMat3_det hData.vacuum.smooth hData.smooth_section).continuousOn
  have hOpen_det : IsOpen {q ∈ ι ⁻¹' Ω | (sectionGramMat3 g ι q).det ≠ 0} :=
    hdet_cont.isOpen_inter_preimage hOpen_pre isOpen_compl_singleton
  let Ω_gram : Set Vec3 :=
    {q ∈ ι ⁻¹' Ω | (sectionGramMat3 g ι q).det ≠ 0} ∩ {q : Vec3 | (1 / 4 : ℝ) < ‖q‖}
  have hOpen_gram : IsOpen Ω_gram :=
    hOpen_det.inter (isOpen_lt continuous_const continuous_norm)
  have hS2_sub_gram : unitSphere2 ⊆ Ω_gram := by
    intro q hq
    have hp_Ω : ι q ∈ Ω := hData.section_mapsTo_domain hq
    have hLor := hData.vacuum.lorentzian (ι q) hp_Ω
    have hdet_pos := sectionGramMat3_det_pos hq hLor.isSymm (hData.section_spacelike q hq)
    have hq_norm : ‖q‖ = 1 := hq
    exact ⟨⟨hp_Ω, hdet_pos.ne'⟩, by change (1 / 4 : ℝ) < ‖q‖; rw [hq_norm]; norm_num⟩
  rcases isCompact_unitSphere2.exists_thickening_subset_open hOpen_gram hS2_sub_gram with
    ⟨δ₀, hδ₀_pos, hthick_sub⟩
  let δ_sh : ℝ := min (δ₀ / 3) (1 / 4)
  have hδ_pos : 0 < δ_sh := lt_min (by linarith) (by norm_num)
  have hδ_lt_half : δ_sh < 1 / 2 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  let K_sh : Set Vec3 :=
    closedBall (0 : Vec3) (1 + δ_sh) ∩ (ball (0 : Vec3) (1 - δ_sh))ᶜ
  have hK_comp : IsCompact K_sh :=
    (isCompact_closedBall (0 : Vec3) (1 + δ_sh)).inter_right isOpen_ball.isClosed_compl
  have hK_sub_gram : K_sh ⊆ Ω_gram := by
    intro q hq
    have hq_hi : ‖q‖ ≤ 1 + δ_sh := by simpa [mem_closedBall_zero_iff] using hq.1
    have hq_lo : 1 - δ_sh ≤ ‖q‖ := by
      have h1 : q ∉ ball (0 : Vec3) (1 - δ_sh) := hq.2
      simpa [mem_ball_zero_iff] using h1
    have hq_pos : 0 < ‖q‖ := by linarith
    have hq_ne : q ≠ 0 := norm_ne_zero_iff.mp hq_pos.ne'
    let q_hat : Vec3 := ‖q‖⁻¹ • q
    have hqhat_S2 : q_hat ∈ unitSphere2 := by
      change ‖‖q‖⁻¹ • q‖ = 1
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hq_pos.ne']
    have hdist_lt : dist q q_hat < δ₀ := by
      have hdiff : q - q_hat = (‖q‖ - 1) • q_hat := by
        dsimp [q_hat]
        rw [sub_smul, one_smul, smul_smul, mul_inv_cancel₀ hq_pos.ne', one_smul]
      rw [dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs]
      have hnorm1 : ‖q_hat‖ = 1 := hqhat_S2
      rw [hnorm1, mul_one]
      have habs : |‖q‖ - 1| ≤ δ_sh := abs_le.mpr ⟨by linarith, by linarith⟩
      have hδ_le : δ_sh ≤ δ₀ / 3 := min_le_left _ _
      linarith
    exact hthick_sub (mem_thickening_iff.mpr ⟨q_hat, hqhat_S2, hdist_lt⟩)
  let U_sh : Set Vec3 := {q : Vec3 | 1 - δ_sh < ‖q‖ ∧ ‖q‖ < 1 + δ_sh}
  have hOpen_U : IsOpen U_sh :=
    (isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)
  have hS2_U : unitSphere2 ⊆ U_sh := by
    intro q hq
    have hqn : ‖q‖ = 1 := hq
    exact ⟨by linarith, by linarith⟩
  have hU_sub_K : U_sh ⊆ K_sh := by
    intro q hq
    refine ⟨?_, ?_⟩
    · rw [mem_closedBall_zero_iff]; exact hq.2.le
    · rw [mem_compl_iff, mem_ball_zero_iff, not_lt]; exact hq.1.le
  have hF_sm : ContDiffOn ℝ (⊤ : ℕ∞) (sectionShiftTan3 g T ι) Ω_gram :=
    contDiffOn_sectionShiftTan3
      (fun q hq => hq.1.1)
      (fun q hq => norm_ne_zero_iff.mp (by have hqn : (1 / 4 : ℝ) < ‖q‖ := hq.2; linarith))
      (fun q hq => hq.1.2)
      hData.vacuum.smooth hData.smooth_T hData.smooth_section
  have hnorm_const : ∀ {a b : ℝ} {γ : ℝ → Vec3}, (0 : ℝ) ∈ Ioo a b →
      (∀ t ∈ Ioo a b, γ t ∈ Ω_gram ∧
        HasDerivAt γ (sectionShiftTan3 g T ι (γ t)) t) →
      ∀ t ∈ Ioo a b, ‖γ t‖ = ‖γ 0‖ := by
    intro a b γ h0 hγ t ht
    let N_sq : ℝ → ℝ := fun s => @inner ℝ Vec3 _ (γ s) (γ s)
    have hN_deriv : ∀ s ∈ Ioo a b, HasDerivAt N_sq 0 s := by
      intro s hs
      have hd := (hγ s hs).2.inner ℝ (hγ s hs).2
      have hne : γ s ≠ 0 := norm_ne_zero_iff.mp
        (by have hqn : (1 / 4 : ℝ) < ‖γ s‖ := (hγ s hs).1.2; linarith)
      have horth := sectionShiftTan3_orthog (g := g) (T := T) (ι := ι) hne
      have h0_val : @inner ℝ Vec3 _ (γ s) (sectionShiftTan3 g T ι (γ s)) +
          @inner ℝ Vec3 _ (sectionShiftTan3 g T ι (γ s)) (γ s) = 0 := by
        linarith [horth, real_inner_comm (γ s) (sectionShiftTan3 g T ι (γ s))]
      rwa [h0_val] at hd
    have hdiff_N : DifferentiableOn ℝ N_sq (Ioo a b) :=
      fun s hs => (hN_deriv s hs).differentiableAt.differentiableWithinAt
    have hfderiv_N : ∀ s ∈ Ioo a b, fderivWithin ℝ N_sq (Ioo a b) s = 0 := by
      intro s hs
      rw [fderivWithin_of_isOpen isOpen_Ioo hs]
      ext
      rw [(hN_deriv s hs).hasFDerivAt.fderiv]
      simp
    have hsq_eq : N_sq t = N_sq 0 :=
      (convex_Ioo a b).is_const_of_fderivWithin_eq_zero hdiff_N hfderiv_N ht h0
    dsimp [N_sq] at hsq_eq
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hsq_eq
    nlinarith [norm_nonneg (γ t), norm_nonneg (γ 0), hsq_eq]
  have hInv : ∀ {a b : ℝ} {γ : ℝ → Vec3}, (0 : ℝ) ∈ Ioo a b → γ 0 ∈ U_sh →
      (∀ t ∈ Ioo a b, γ t ∈ Ω_gram ∧
        HasDerivAt γ (sectionShiftTan3 g T ι (γ t)) t) →
      ∀ t ∈ Ioo a b, γ t ∈ U_sh := by
    intro a b γ h0 hγ0 hγ t ht
    have hneq := hnorm_const h0 hγ t ht
    exact ⟨by rw [hneq]; exact hγ0.1, by rw [hneq]; exact hγ0.2⟩
  rcases exists_global_contDiffOn_ode_flow_on_open_invariant hOpen_gram hK_comp hK_sub_gram
      hOpen_U hU_sub_K hF_sm hInv with
    ⟨ψ_shift, hψ_sm, hψ_mem, hψ_zero, hψ_ode, hψ_grp⟩
  have hψ_norm : ∀ τ : ℝ, ∀ q ∈ U_sh, ‖ψ_shift τ q‖ = ‖q‖ := by
    intro τ q hq
    have h0_in : (0 : ℝ) ∈ Ioo (min (-1) (τ - 1)) (max 1 (τ + 1)) :=
      ⟨lt_of_le_of_lt (min_le_left _ _) (by norm_num),
       lt_of_lt_of_le (by norm_num) (le_max_left _ _)⟩
    have hτ_in : τ ∈ Ioo (min (-1) (τ - 1)) (max 1 (τ + 1)) :=
      ⟨lt_of_le_of_lt (min_le_right _ _) (by linarith),
       lt_of_lt_of_le (by linarith) (le_max_right _ _)⟩
    have h1 := hnorm_const h0_in
      (fun s _ => ⟨hK_sub_gram (hU_sub_K (hψ_mem s q hq)), hψ_ode s q hq⟩) τ hτ_in
    rwa [hψ_zero q hq] at h1
  have hψ_S2 : ∀ τ : ℝ, MapsTo (ψ_shift τ) unitSphere2 unitSphere2 := by
    intro τ q hq
    change ‖ψ_shift τ q‖ = 1
    rw [hψ_norm τ q (hS2_U hq)]
    exact hq
  exact ⟨δ_sh, U_sh, ψ_shift, hδ_pos, hδ_lt_half, rfl, hOpen_U, hS2_U,
    Subset.trans hU_sub_K (Subset.trans hK_sub_gram (fun _ h => h.1.1)),
    hF_sm.mono (Subset.trans hU_sub_K hK_sub_gram),
    hψ_sm, hψ_mem, hψ_norm, hψ_S2, hψ_zero, hψ_ode, hψ_grp⟩

/-! ### Part 2: Stationary Flow Isometry, Horizon Tangent Derivatives, and Pure-Vacuum Raychaudhuri Zero-Shear (`0 sorry`) -/

/-- Every stationary diffeomorphism `ΦT s` is an exact metric isometry of `(Ω, g)` (`0 sorry`). -/
theorem stationary_flow_isometry
    {g : Sym2Field4} {T : VecField4} {ΦT : ℝ → Vec4 → Vec4}
    {Ω H : Set Vec4} {f_H : Vec4 → ℝ} {ι : Vec3 → Vec4}
    (hData : RotatingMeanDegenerateHorizonData4 g T ΦT Ω H f_H ι) :
    ∀ s : ℝ, ∀ x ∈ Ω, pullbackSym2_4 (ΦT s) g x = g x :=
  pullbackSym2_4_eq_of_isKillingField4 hData.vacuum.isOpen_domain hData.smooth_flow_T
    hData.flow_mapsTo hData.flow_zero hData.flow_add hData.flow_generator
    (fun μ ν => (hData.vacuum.smooth μ ν).differentiableOn (by simp)) hData.killing_T

lemma stationary_flow_contDiffOn
    {g : Sym2Field4} {T : VecField4} {ΦT : ℝ → Vec4 → Vec4}
    {Ω H : Set Vec4} {f_H : Vec4 → ℝ} {ι : Vec3 → Vec4}
    (hData : RotatingMeanDegenerateHorizonData4 g T ΦT Ω H f_H ι) (s : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (ΦT s) Ω :=
  hData.smooth_flow_T.comp (contDiff_const.contDiffOn.prodMk contDiffOn_id)
    (fun _ hx => ⟨trivial, hx⟩)

lemma fderiv_apply_eq_jacobianMat4_mulVec
    {Φ : Vec4 → Vec4} {x : Vec4} (hdiff : DifferentiableAt ℝ Φ x) (v : Vec4) (μ : Fin 4) :
    fderiv ℝ Φ x v μ = ∑ ν : Fin 4, jacobianMat4 Φ x μ ν * v ν := by
  have hv := vec4_eq_sum_basis v
  have hcoord : fderiv ℝ (fun z => Φ z μ) x v = fderiv ℝ Φ x v μ := by
    let proj : Vec4 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) μ
    have hc : HasFDerivAt (proj ∘ Φ) (proj.comp (fderiv ℝ Φ x)) x :=
      proj.hasFDerivAt.comp x hdiff.hasFDerivAt
    exact congr_arg (fun L => L v) hc.fderiv
  rw [← hcoord]
  conv_lhs => rw [hv]
  rw [map_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm]
  rfl

lemma bilinForm4_pullbackSym2_4_eq
    {Φ : Vec4 → Vec4} {M : Sym2Field4} {x : Vec4}
    (hdiff : DifferentiableAt ℝ Φ x) (u v : Vec4) :
    bilinForm4 (M (Φ x)) (fderiv ℝ Φ x u) (fderiv ℝ Φ x v) =
      bilinForm4 (pullbackSym2_4 Φ M x) u v := by
  unfold bilinForm4 pullbackSym2_4
  simp only [fderiv_apply_eq_jacobianMat4_mulVec hdiff, Matrix.mul_apply,
    Matrix.transpose_apply, Fin.sum_univ_four]
  ring

/-- `ΦT s` preserves the horizon null gradient `lorentzGrad4 g f_H` everywhere on `Ω`:
`d(ΦT s)_x (lorentzGrad4 g f_H x) = lorentzGrad4 g f_H (ΦT s x)` (`0 sorry`). -/
theorem stationary_flow_preserves_lorentzGrad_fH
    {g : Sym2Field4} {T : VecField4} {ΦT : ℝ → Vec4 → Vec4}
    {Ω H : Set Vec4} {f_H : Vec4 → ℝ} {ι : Vec3 → Vec4}
    (hData : RotatingMeanDegenerateHorizonData4 g T ΦT Ω H f_H ι)
    (s : ℝ) {x : Vec4} (hx : x ∈ Ω) :
    fderiv ℝ (ΦT s) x (lorentzGrad4 g f_H x) = lorentzGrad4 g f_H (ΦT s x) := by
  have hy : ΦT s x ∈ Ω := hData.flow_mapsTo s hx
  have hOpen := hData.vacuum.isOpen_domain
  have hΦs_diff : DifferentiableAt ℝ (ΦT s) x :=
    ((stationary_flow_contDiffOn hData s).contDiffAt (hOpen.mem_nhds hx)).differentiableAt (by simp)
  have hΦms_diff : DifferentiableAt ℝ (ΦT (-s)) (ΦT s x) :=
    ((stationary_flow_contDiffOn hData (-s)).contDiffAt (hOpen.mem_nhds hy)).differentiableAt
      (by simp)
  have hinv_comp : (ΦT s ∘ ΦT (-s)) =ᶠ[𝓝 (ΦT s x)] id := by
    filter_upwards [hOpen.mem_nhds hy] with z hz
    dsimp only [Function.comp_apply, id_eq]
    rw [← hData.flow_add s (-s) z hz, add_neg_cancel, hData.flow_zero z hz]
  have hinv_comp2 : (ΦT (-s) ∘ ΦT s) =ᶠ[𝓝 x] id := by
    filter_upwards [hOpen.mem_nhds hx] with z hz
    dsimp only [Function.comp_apply, id_eq]
    rw [← hData.flow_add (-s) s z hz, neg_add_cancel, hData.flow_zero z hz]
  have hcomp_id : (fderiv ℝ (ΦT s) (ΦT (-s) (ΦT s x))).comp (fderiv ℝ (ΦT (-s)) (ΦT s x)) =
      ContinuousLinearMap.id ℝ Vec4 := by
    rw [← fderiv_comp (ΦT s x)
      (((stationary_flow_contDiffOn hData s).contDiffAt
        (hOpen.mem_nhds (hData.flow_mapsTo (-s) hy))).differentiableAt (by simp))
      hΦms_diff, hinv_comp.fderiv_eq, fderiv_id]
  have hms_s : ΦT (-s) (ΦT s x) = x := by
    rw [← hData.flow_add (-s) s x hx, neg_add_cancel, hData.flow_zero x hx]
  rw [hms_s] at hcomp_id
  have hLor_x := hData.vacuum.lorentzian x hx
  have hLor_y := hData.vacuum.lorentzian (ΦT s x) hy
  -- Show g_{ΦT s x}(dΦT_s (ℓ x) - ℓ (ΦT s x), w) = 0 for all w : Vec4
  have hpair_zero : ∀ w : Vec4,
      bilinForm4 (g (ΦT s x))
        (fderiv ℝ (ΦT s) x (lorentzGrad4 g f_H x) - lorentzGrad4 g f_H (ΦT s x)) w = 0 := by
    intro w
    let u : Vec4 := fderiv ℝ (ΦT (-s)) (ΦT s x) w
    have hdu : fderiv ℝ (ΦT s) x u = w := by
      have h1 := ContinuousLinearMap.ext_iff.mp hcomp_id w
      simpa [u] using h1
    rw [← hdu, bilinForm4_sub_left,
        bilinForm4_pullbackSym2_4_eq hΦs_diff (lorentzGrad4 g f_H x) u,
        stationary_flow_isometry hData s x hx,
        bilinForm4_lorentzGrad4_left_gnj hLor_x.isSymm hLor_x.det_neg.ne u,
        bilinForm4_lorentzGrad4_left_gnj hLor_y.isSymm hLor_y.det_neg.ne (fderiv ℝ (ΦT s) x u)]
    have hf_x : DifferentiableAt ℝ f_H x :=
      (hData.smooth_fH.contDiffAt (hOpen.mem_nhds hx)).differentiableAt (by simp)
    have hf_y : DifferentiableAt ℝ f_H (ΦT s x) :=
      (hData.smooth_fH.contDiffAt (hOpen.mem_nhds hy)).differentiableAt (by simp)
    have hgrad_sum : ∀ {z : Vec4} (v : Vec4),
        (∑ ν : Fin 4, pderiv4 ν f_H z * v ν) = fderiv ℝ f_H z v := by
      intro z v
      have hv := vec4_eq_sum_basis v
      conv_rhs => rw [hv]
      rw [map_sum]
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]; rfl
    rw [hgrad_sum u, hgrad_sum (fderiv ℝ (ΦT s) x u)]
    have hcomp_f : fderiv ℝ (f_H ∘ ΦT s) x u = fderiv ℝ f_H (ΦT s x) (fderiv ℝ (ΦT s) x u) := by
      rw [fderiv_comp x hf_y hΦs_diff]; rfl
    have hev_f : (f_H ∘ ΦT s) =ᶠ[𝓝 x] f_H := by
      filter_upwards [hOpen.mem_nhds hx] with z hz
      exact hData.fH_stationary s z hz
    rw [← hcomp_f, hev_f.fderiv_eq, sub_self]
  -- Nondegeneracy of g (ΦT s x) forces the difference vector to vanish
  let Δv := fderiv ℝ (ΦT s) x (lorentzGrad4 g f_H x) - lorentzGrad4 g f_H (ΦT s x)
  have hmul0 : (g (ΦT s x)).mulVec (fun ν => Δv ν) = 0 := by
    ext μ
    have hb : bilinForm4 (g (ΦT s x)) Δv (basisVec4 μ) = 0 := hpair_zero (basisVec4 μ)
    rw [bilinForm4_symm hLor_y.isSymm] at hb
    unfold bilinForm4 at hb
    dsimp only [Matrix.mulVec, dotProduct]
    fin_cases μ <;> simpa [Fin.sum_univ_four, basisVec4, EuclideanSpace.single] using hb
  have hinv_mul := congr_arg (fun w => ((g (ΦT s x))⁻¹).mulVec w) hmul0
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hLor_y.det_neg.ne),
    Matrix.one_mulVec, Matrix.mulVec_zero] at hinv_mul
  have hΔ0 : Δv = 0 := by
    ext ν; exact congr_fun hinv_mul ν
  exact sub_eq_zero.mp hΔ0

/-- **Horizon Tangent Directional-Derivative Principle (`0 sorry`)**:
If a function `φ : Vec4 → ℝ` is differentiable at `p ∈ H` and vanishes on `H ∩ W` for a neighborhood
`W ∈ 𝓝 p`, then `fderiv ℝ φ p v = 0` for every vector `v : Vec4` orthogonal to `df_H(p)`
(`∑_μ pderiv4 μ f_H p * v μ = 0`). -/
theorem fderiv_eq_zero_of_zero_on_horizon_and_orthog
    {g : Sym2Field4} {T : VecField4} {ΦT : ℝ → Vec4 → Vec4}
    {Ω H : Set Vec4} {f_H φ : Vec4 → ℝ} {ι : Vec3 → Vec4}
    (hData : RotatingMeanDegenerateHorizonData4 g T ΦT Ω H f_H ι)
    {p : Vec4} (hp_H : p ∈ H)
    (hφ_diff : DifferentiableAt ℝ φ p)
    {W : Set Vec4} (hW : W ∈ 𝓝 p)
    (hφ_zero : ∀ x ∈ H ∩ W, φ x = 0)
    {v : Vec4} (hv_orth : ∑ μ : Fin 4, pderiv4 μ f_H p * v μ = 0) :
    fderiv ℝ φ p v = 0 := by
  have hp_slice : p ∈ {z : Vec4 | ∃ s : ℝ, ∃ q ∈ unitSphere2, ΦT s (ι q) = z} := by
    rwa [← hData.horizon_slicing]
  rcases hp_slice with ⟨s₀, q₀, hq₀, hΦ_eq⟩
  have hOpen := hData.vacuum.isOpen_domain
  have hq₀_Ω : ι q₀ ∈ Ω := hData.section_mapsTo_domain hq₀
  have hp_Ω : p ∈ Ω := hData.horizon_subset_domain hp_H
  -- 1. Directional derivative along T p = d(ΦT s₀)_{ι q₀} (T (ι q₀)) vanishes
  have hφ_Tp : fderiv ℝ φ p (T p) = 0 := by
    have hγ_deriv : HasDerivAt (fun t => ΦT t p) (T p) 0 :=
      hasDerivAt_vec4_of_coords (hData.flow_generator p hp_Ω)
    have hγ0 : ΦT 0 p = p := hData.flow_zero p hp_Ω
    have hγ_H : ∀ t : ℝ, ΦT t p ∈ H := by
      intro t
      rw [hData.horizon_slicing]
      refine ⟨t + s₀, q₀, hq₀, ?_⟩
      rw [hData.flow_add t s₀ (ι q₀) hq₀_Ω, hΦ_eq]
    have hcomp : HasDerivAt (fun t => φ (ΦT t p)) (fderiv ℝ φ p (T p)) 0 := by
      have hf : HasFDerivAt φ (fderiv ℝ φ p) (ΦT 0 p) := by
        rw [hγ0]; exact hφ_diff.hasFDerivAt
      exact hf.comp_hasDerivAt 0 hγ_deriv
    have hev0 : (fun t => φ (ΦT t p)) =ᶠ[𝓝 (0 : ℝ)] fun _ => (0 : ℝ) := by
      have hW_nhds : W ∈ 𝓝 (ΦT 0 p) := by rwa [hγ0]
      filter_upwards [hγ_deriv.continuousAt.preimage_mem_nhds hW_nhds] with t ht
      exact hφ_zero (ΦT t p) ⟨hγ_H t, ht⟩
    exact hcomp.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hev0)
  -- Check T p = fderiv ℝ (ΦT s₀) (ι q₀) (T (ι q₀))
  have hΦs_diff : DifferentiableAt ℝ (ΦT s₀) (ι q₀) :=
    ((stationary_flow_contDiffOn hData s₀).contDiffAt (hOpen.mem_nhds hq₀_Ω)).differentiableAt
      (by simp)
  have hTp_push : fderiv ℝ (ΦT s₀) (ι q₀) (T (ι q₀)) = T p := by
    have hγ1 : HasDerivAt (fun t => ΦT t (ι q₀)) (T (ι q₀)) 0 :=
      hasDerivAt_vec4_of_coords (hData.flow_generator (ι q₀) hq₀_Ω)
    have hcomp1 : HasDerivAt (fun t => ΦT s₀ (ΦT t (ι q₀)))
        (fderiv ℝ (ΦT s₀) (ι q₀) (T (ι q₀))) 0 := by
      have hf1 : HasFDerivAt (ΦT s₀) (fderiv ℝ (ΦT s₀) (ι q₀)) (ΦT 0 (ι q₀)) := by
        rw [hData.flow_zero (ι q₀) hq₀_Ω]; exact hΦs_diff.hasFDerivAt
      exact hf1.comp_hasDerivAt 0 hγ1
    have hγ2 : HasDerivAt (fun t => ΦT t p) (T p) 0 :=
      hasDerivAt_vec4_of_coords (hData.flow_generator p hp_Ω)
    have heq_fn : (fun t => ΦT s₀ (ΦT t (ι q₀))) = fun t => ΦT t p := by
      ext t
      rw [← hData.flow_add s₀ t (ι q₀) hq₀_Ω, add_comm,
          hData.flow_add t s₀ (ι q₀) hq₀_Ω, hΦ_eq]
    rw [heq_fn] at hcomp1
    exact hcomp1.unique hγ2
  -- 2. Directional derivative along d(ΦT s₀)_{ι q₀} (dι_{q₀} u) vanishes for all u ∈ T_{q₀} S²
  have hφ_sec : ∀ u : Vec3, @inner ℝ Vec3 _ q₀ u = 0 →
      fderiv ℝ φ p (fderiv ℝ (ΦT s₀) (ι q₀) (fderiv ℝ ι q₀ u)) = 0 := by
    intro u hqu
    by_cases hu0 : u = 0
    · rw [hu0, map_zero, map_zero, map_zero]
    · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
      let u_hat : Vec3 := (1 / ‖u‖) • u
      have hq_uhat : @inner ℝ Vec3 _ q₀ u_hat = 0 := by
        dsimp [u_hat]; rw [real_inner_smul_right, hqu, mul_zero]
      have huhat_sq : @inner ℝ Vec3 _ u_hat u_hat = 1 := by
        dsimp [u_hat]
        rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
        field_simp [hu_pos.ne']
      let c_sph : ℝ → Vec3 := fun t => Real.cos t • q₀ + Real.sin t • u_hat
      have hc_mem : ∀ t : ℝ, c_sph t ∈ unitSphere2 := by
        intro t
        change ‖c_sph t‖ = 1
        have hqq : ∑ i : Fin 3, q₀ i * q₀ i = 1 := by
          have h := unitSphere2_inner_self hq₀; rwa [vec3_inner_eq_sum] at h
        have hqu' : ∑ i : Fin 3, q₀ i * u_hat i = 0 := by
          have h := hq_uhat; rwa [vec3_inner_eq_sum] at h
        have huu : ∑ i : Fin 3, u_hat i * u_hat i = 1 := by
          have h := huhat_sq; rwa [vec3_inner_eq_sum] at h
        have hsq : ‖c_sph t‖ ^ 2 = 1 := by
          rw [← real_inner_self_eq_norm_sq, vec3_inner_eq_sum]
          dsimp [c_sph]
          simp only [Fin.sum_univ_three] at hqq hqu' huu ⊢
          calc (Real.cos t * q₀ 0 + Real.sin t * u_hat 0) *
                 (Real.cos t * q₀ 0 + Real.sin t * u_hat 0) +
               (Real.cos t * q₀ 1 + Real.sin t * u_hat 1) *
                 (Real.cos t * q₀ 1 + Real.sin t * u_hat 1) +
               (Real.cos t * q₀ 2 + Real.sin t * u_hat 2) *
                 (Real.cos t * q₀ 2 + Real.sin t * u_hat 2)
              = Real.cos t ^ 2 * (q₀ 0 * q₀ 0 + q₀ 1 * q₀ 1 + q₀ 2 * q₀ 2) +
                2 * Real.cos t * Real.sin t *
                  (q₀ 0 * u_hat 0 + q₀ 1 * u_hat 1 + q₀ 2 * u_hat 2) +
                Real.sin t ^ 2 *
                  (u_hat 0 * u_hat 0 + u_hat 1 * u_hat 1 + u_hat 2 * u_hat 2) := by ring
            _ = Real.cos t ^ 2 * 1 + 2 * Real.cos t * Real.sin t * 0 + Real.sin t ^ 2 * 1 := by
                rw [hqq, hqu', huu]
            _ = 1 := by linarith [Real.cos_sq_add_sin_sq t]
        nlinarith [norm_nonneg (c_sph t), hsq]
      have hc0 : c_sph 0 = q₀ := by dsimp [c_sph]; simp
      have hc_deriv : HasDerivAt c_sph u_hat 0 := by
        apply hasDerivAt_vec3_of_coords
        intro i
        have hcos : HasDerivAt (fun z : ℝ => Real.cos z * q₀ i) (-Real.sin 0 * q₀ i) 0 :=
          (Real.hasDerivAt_cos 0).mul_const (q₀ i)
        have hsin : HasDerivAt (fun z : ℝ => Real.sin z * u_hat i) (Real.cos 0 * u_hat i) 0 :=
          (Real.hasDerivAt_sin 0).mul_const (u_hat i)
        have h1 := hcos.fun_add hsin
        have hval : -Real.sin 0 * q₀ i + Real.cos 0 * u_hat i = u_hat i := by simp
        rwa [hval] at h1
      let γ : ℝ → Vec4 := fun t => ΦT s₀ (ι (c_sph t))
      have hγ0 : γ 0 = p := by dsimp [γ]; rw [hc0, hΦ_eq]
      have hι_diff : DifferentiableAt ℝ ι q₀ :=
        hData.smooth_section.contDiffAt.differentiableAt (by simp)
      have hγ_deriv : HasDerivAt γ (fderiv ℝ (ΦT s₀) (ι q₀) (fderiv ℝ ι q₀ u_hat)) 0 := by
        have h1 : HasFDerivAt ι (fderiv ℝ ι q₀) (c_sph 0) := by
          rw [hc0]; exact hι_diff.hasFDerivAt
        have h2 : HasFDerivAt (ΦT s₀) (fderiv ℝ (ΦT s₀) (ι q₀)) (ι (c_sph 0)) := by
          rw [hc0]; exact hΦs_diff.hasFDerivAt
        exact h2.comp_hasDerivAt 0 (h1.comp_hasDerivAt 0 hc_deriv)
      have hcomp : HasDerivAt (fun t => φ (γ t))
          (fderiv ℝ φ p (fderiv ℝ (ΦT s₀) (ι q₀) (fderiv ℝ ι q₀ u_hat))) 0 := by
        have hf : HasFDerivAt φ (fderiv ℝ φ p) (γ 0) := by
          rw [hγ0]; exact hφ_diff.hasFDerivAt
        exact hf.comp_hasDerivAt 0 hγ_deriv
      have hev0 : (fun t => φ (γ t)) =ᶠ[𝓝 (0 : ℝ)] fun _ => (0 : ℝ) := by
        have hW_nhds : W ∈ 𝓝 (γ 0) := by rwa [hγ0]
        filter_upwards [hγ_deriv.continuousAt.preimage_mem_nhds hW_nhds] with t ht
        refine hφ_zero (γ t) ⟨?_, ht⟩
        rw [hData.horizon_slicing]
        exact ⟨s₀, c_sph t, hc_mem t, rfl⟩
      have hd_uhat : fderiv ℝ φ p (fderiv ℝ (ΦT s₀) (ι q₀) (fderiv ℝ ι q₀ u_hat)) = 0 :=
        hcomp.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hev0)
      have hu_eq : u = ‖u‖ • u_hat := by
        dsimp [u_hat]; rw [smul_smul]; field_simp [hu_pos.ne']; simp
      rw [hu_eq, map_smul, map_smul, map_smul, hd_uhat, smul_zero]
  -- 3. Decompose v in the 4D basis (F₁, F₂, n_p, L_trans) at p
  have hLor_q := hData.vacuum.lorentzian (ι q₀) hq₀_Ω
  have hLor_p := hData.vacuum.lorentzian p hp_Ω
  -- Pick g(ι q₀)-orthogonal nonzero vectors V₁ = dι u₁, V₂ = dι w₂ in T_{ι q₀} Σ₀
  have hframe : ∃ u₁ w₂ : Vec3,
      @inner ℝ Vec3 _ q₀ u₁ = 0 ∧ @inner ℝ Vec3 _ q₀ w₂ = 0 ∧
      0 < quadForm4 (g (ι q₀)) (fderiv ℝ ι q₀ u₁) ∧
      0 < quadForm4 (g (ι q₀)) (fderiv ℝ ι q₀ w₂) ∧
      bilinForm4 (g (ι q₀)) (fderiv ℝ ι q₀ u₁) (fderiv ℝ ι q₀ w₂) = 0 := by
    have h1 : ∃ u₁ u₂ : Vec3,
        @inner ℝ Vec3 _ q₀ u₁ = 0 ∧ @inner ℝ Vec3 _ q₀ u₂ = 0 ∧
        u₁ ≠ 0 ∧ @inner ℝ Vec3 _ u₁ u₂ = 0 ∧ @inner ℝ Vec3 _ u₂ u₂ = 1 := by
      by_cases h01 : (q₀ 0) ^ 2 + (q₀ 1) ^ 2 = 0
      · have hq0 : q₀ 0 = 0 := by nlinarith [sq_nonneg (q₀ 0), sq_nonneg (q₀ 1)]
        have hq1 : q₀ 1 = 0 := by nlinarith [sq_nonneg (q₀ 0), sq_nonneg (q₀ 1)]
        refine ⟨mkVec3 1 0 0, mkVec3 0 1 0, ?_, ?_, ?_, ?_, ?_⟩
        · rw [vec3_inner_eq_sum]; simp [Fin.sum_univ_three, hq0, hq1]
        · rw [vec3_inner_eq_sum]; simp [Fin.sum_univ_three, hq0, hq1]
        · intro h0; have hc := congr_arg (fun w : Vec3 => w 0) h0; simp at hc
        · rw [vec3_inner_eq_sum]; simp [Fin.sum_univ_three]
        · rw [vec3_inner_eq_sum]; simp [Fin.sum_univ_three]
      · have h01_pos : 0 < (q₀ 0) ^ 2 + (q₀ 1) ^ 2 :=
          lt_of_le_of_ne (by positivity) (Ne.symm h01)
        let r := Real.sqrt ((q₀ 0) ^ 2 + (q₀ 1) ^ 2)
        have hr_pos : 0 < r := Real.sqrt_pos.mpr h01_pos
        have hr_sq : r ^ 2 = (q₀ 0) ^ 2 + (q₀ 1) ^ 2 := Real.sq_sqrt h01_pos.le
        refine ⟨mkVec3 (-q₀ 2 * q₀ 0 / r) (-q₀ 2 * q₀ 1 / r) r,
                mkVec3 (-q₀ 1 / r) (q₀ 0 / r) 0, ?_, ?_, ?_, ?_, ?_⟩
        · rw [vec3_inner_eq_sum]; simp only [Fin.sum_univ_three, mkVec3_zero, mkVec3_one, mkVec3_two]
          field_simp [hr_pos.ne']; linear_combination q₀ 2 * hr_sq
        · rw [vec3_inner_eq_sum]; simp only [Fin.sum_univ_three, mkVec3_zero, mkVec3_one, mkVec3_two]
          field_simp [hr_pos.ne']; ring
        · intro h0; have hc := congr_arg (fun w : Vec3 => w 2) h0; simp at hc; linarith
        · rw [vec3_inner_eq_sum]; simp only [Fin.sum_univ_three, mkVec3_zero, mkVec3_one, mkVec3_two]
          field_simp [hr_pos.ne']; ring
        · rw [vec3_inner_eq_sum]; simp only [Fin.sum_univ_three, mkVec3_zero, mkVec3_one, mkVec3_two]
          field_simp [hr_pos.ne']; nlinarith [hr_sq]
    rcases h1 with ⟨u₁, u₂, hqu₁, hqu₂, hu₁_ne, hu₁₂, hu₂_norm⟩
    let V₁ := fderiv ℝ ι q₀ u₁
    have hg11 : 0 < quadForm4 (g (ι q₀)) V₁ := hData.section_spacelike q₀ hq₀ u₁ hqu₁ hu₁_ne
    let g11 := quadForm4 (g (ι q₀)) V₁
    let g12 := bilinForm4 (g (ι q₀)) V₁ (fderiv ℝ ι q₀ u₂)
    let w₂ : Vec3 := u₂ - (g12 / g11) • u₁
    have hqw₂ : @inner ℝ Vec3 _ q₀ w₂ = 0 := by
      dsimp [w₂]; rw [inner_sub_right, real_inner_smul_right, hqu₂, hqu₁]; ring
    have hw₂_ne : w₂ ≠ 0 := by
      intro h0
      have hdot : @inner ℝ Vec3 _ u₂ w₂ = 0 := by rw [h0, inner_zero_right]
      dsimp [w₂] at hdot
      rw [inner_sub_right, real_inner_smul_right, hu₂_norm,
          show @inner ℝ Vec3 _ u₂ u₁ = 0 by rw [real_inner_comm, hu₁₂]] at hdot
      linarith
    have hg22 : 0 < quadForm4 (g (ι q₀)) (fderiv ℝ ι q₀ w₂) :=
      hData.section_spacelike q₀ hq₀ w₂ hqw₂ hw₂_ne
    have horth : bilinForm4 (g (ι q₀)) V₁ (fderiv ℝ ι q₀ w₂) = 0 := by
      dsimp [w₂]
      rw [map_sub, map_smul, bilinForm4_symm hLor_q.isSymm, bilinForm4_sub_left,
          bilinForm4_smul_left, bilinForm4_symm hLor_q.isSymm (fderiv ℝ ι q₀ u₂) V₁]
      change g12 - (g12 / g11) * g11 = 0
      rw [div_mul_cancel₀ _ hg11.ne', sub_self]
    exact ⟨u₁, w₂, hqu₁, hqw₂, hg11, hg22, horth⟩
  rcases hframe with ⟨u₁, w₂, hqu₁, hqw₂, hg11, hg22, horth12⟩
  let F₁ : Vec4 := fderiv ℝ (ΦT s₀) (ι q₀) (fderiv ℝ ι q₀ u₁)
  let F₂ : Vec4 := fderiv ℝ (ΦT s₀) (ι q₀) (fderiv ℝ ι q₀ w₂)
  let ℓ_p : Vec4 := lorentzGrad4 g f_H p
  -- n_p := d(ΦT s₀) (n₀ q₀) = c • ℓ_p lies in span {T p, d(ΦT s₀)(dι(T S²))}
  rcases (sectionGeneratorVec4_collinear_with_lorentzGrad4_and_null hData hq₀).1 with
    ⟨c₀, hc₀_ne, hn₀_eq⟩
  have hℓ_push := stationary_flow_preserves_lorentzGrad_fH hData s₀ hq₀_Ω
  rw [hΦ_eq] at hℓ_push
  have hφ_ℓp : fderiv ℝ φ p ℓ_p = 0 := by
    have hn_push : fderiv ℝ (ΦT s₀) (ι q₀) (sectionGeneratorVec4 g T ι q₀) = c₀ • ℓ_p := by
      rw [hn₀_eq, map_smul, hℓ_push]
    have hn_def : fderiv ℝ (ΦT s₀) (ι q₀) (sectionGeneratorVec4 g T ι q₀) =
        T p - fderiv ℝ (ΦT s₀) (ι q₀) (fderiv ℝ ι q₀ (sectionShiftParam3 g T ι q₀)) := by
      unfold sectionGeneratorVec4 sectionShiftVec4
      rw [map_sub, hTp_push]
    have hshift_orth : @inner ℝ Vec3 _ q₀ (sectionShiftParam3 g T ι q₀) = 0 :=
      (sectionGeneratorVec4_orthog_and_ne_zero hq₀ hLor_q.isSymm
        (hData.section_spacelike q₀ hq₀) (hData.slicing_transverse q₀ hq₀)).1
    have hφ_np : fderiv ℝ φ p (c₀ • ℓ_p) = 0 := by
      rw [← hn_push, hn_def, map_sub, hφ_Tp,
        hφ_sec (sectionShiftParam3 g T ι q₀) hshift_orth, sub_self]
    rw [map_smul, smul_eq_mul] at hφ_np
    exact (mul_eq_zero.mp hφ_np).resolve_left hc₀_ne
  -- Pushforward isometry properties at p
  have hF1_pos : 0 < quadForm4 (g p) F₁ := by
    dsimp [F₁]; rw [← hΦ_eq]
    unfold quadForm4
    rw [bilinForm4_pullbackSym2_4_eq hΦs_diff, stationary_flow_isometry hData s₀ (ι q₀) hq₀_Ω]
    exact hg11
  have hF2_pos : 0 < quadForm4 (g p) F₂ := by
    dsimp [F₂]; rw [← hΦ_eq]
    unfold quadForm4
    rw [bilinForm4_pullbackSym2_4_eq hΦs_diff, stationary_flow_isometry hData s₀ (ι q₀) hq₀_Ω]
    exact hg22
  have hF12_orth : bilinForm4 (g p) F₁ F₂ = 0 := by
    dsimp [F₁, F₂]; rw [← hΦ_eq]
    rw [bilinForm4_pullbackSym2_4_eq hΦs_diff, stationary_flow_isometry hData s₀ (ι q₀) hq₀_Ω]
    exact horth12
  have hℓ_F1 : bilinForm4 (g p) ℓ_p F₁ = 0 := by
    dsimp [ℓ_p, F₁]; rw [← hℓ_push, ← hΦ_eq]
    rw [bilinForm4_pullbackSym2_4_eq hΦs_diff, stationary_flow_isometry hData s₀ (ι q₀) hq₀_Ω]
    exact (horizon_null_normal_properties_on_section hData hq₀).2.2 u₁ hqu₁
  have hℓ_F2 : bilinForm4 (g p) ℓ_p F₂ = 0 := by
    dsimp [ℓ_p, F₂]; rw [← hℓ_push, ← hΦ_eq]
    rw [bilinForm4_pullbackSym2_4_eq hΦs_diff, stationary_flow_isometry hData s₀ (ι q₀) hq₀_Ω]
    exact (horizon_null_normal_properties_on_section hData hq₀).2.2 w₂ hqw₂
  have hℓ_null : quadForm4 (g p) ℓ_p = 0 := by
    dsimp [ℓ_p]; rw [← hℓ_push, ← hΦ_eq]
    unfold quadForm4
    rw [bilinForm4_pullbackSym2_4_eq hΦs_diff, stationary_flow_isometry hData s₀ (ι q₀) hq₀_Ω]
    exact (horizon_null_normal_properties_on_section hData hq₀).2.1
  -- Transverse vector L_p with g_p(ℓ_p, L_p) = 1
  rcases hData.fH_regular p hp_H with ⟨μ₀, hμ₀⟩
  let L_raw : Vec4 := (pderiv4 μ₀ f_H p)⁻¹ • basisVec4 μ₀
  have hℓ_Lraw : bilinForm4 (g p) ℓ_p L_raw = 1 := by
    rw [bilinForm4_lorentzGrad4_left_gnj hLor_p.isSymm hLor_p.det_neg.ne L_raw]
    dsimp [L_raw]
    have hsum : (∑ ν : Fin 4, pderiv4 ν f_H p * ((pderiv4 μ₀ f_H p)⁻¹ * basisVec4 μ₀ ν)) =
        pderiv4 μ₀ f_H p * (pderiv4 μ₀ f_H p)⁻¹ := by
      fin_cases μ₀ <;> simp [basisVec4, EuclideanSpace.single]
    rw [hsum, mul_inv_cancel₀ hμ₀]
  let a₁ : ℝ := bilinForm4 (g p) v F₁ / quadForm4 (g p) F₁
  let a₂ : ℝ := bilinForm4 (g p) v F₂ / quadForm4 (g p) F₂
  let w_rem : Vec4 := v - a₁ • F₁ - a₂ • F₂
  have hw_ℓ : bilinForm4 (g p) ℓ_p w_rem = 0 := by
    dsimp only [w_rem]
    rw [bilinForm4_symm hLor_p.isSymm, bilinForm4_sub_left, bilinForm4_sub_left,
        bilinForm4_smul_left, bilinForm4_smul_left,
        bilinForm4_symm hLor_p.isSymm v ℓ_p,
        bilinForm4_lorentzGrad4_left_gnj hLor_p.isSymm hLor_p.det_neg.ne v,
        hv_orth,
        bilinForm4_symm hLor_p.isSymm F₁ ℓ_p, hℓ_F1,
        bilinForm4_symm hLor_p.isSymm F₂ ℓ_p, hℓ_F2]
    ring
  have hw_F1 : bilinForm4 (g p) w_rem F₁ = 0 := by
    dsimp only [w_rem, a₁]
    rw [bilinForm4_sub_left, bilinForm4_sub_left, bilinForm4_smul_left, bilinForm4_smul_left,
        show bilinForm4 (g p) F₂ F₁ = 0 by rw [bilinForm4_symm hLor_p.isSymm, hF12_orth]]
    change bilinForm4 (g p) v F₁ -
      (bilinForm4 (g p) v F₁ / quadForm4 (g p) F₁) * quadForm4 (g p) F₁ - a₂ * 0 = 0
    rw [div_mul_cancel₀ _ hF1_pos.ne']; ring
  have hw_F2 : bilinForm4 (g p) w_rem F₂ = 0 := by
    dsimp only [w_rem, a₂]
    rw [bilinForm4_sub_left, bilinForm4_sub_left, bilinForm4_smul_left, bilinForm4_smul_left,
        hF12_orth]
    change bilinForm4 (g p) v F₂ - a₁ * 0 -
      (bilinForm4 (g p) v F₂ / quadForm4 (g p) F₂) * quadForm4 (g p) F₂ = 0
    rw [div_mul_cancel₀ _ hF2_pos.ne']; ring
  -- Now w_rem is orthogonal to ℓ_p, F₁, F₂; check w_rem = c_rem • ℓ_p by pairing with basis (F₁, F₂, ℓ_p, L_raw)
  let c₁_L : ℝ := bilinForm4 (g p) L_raw F₁ / quadForm4 (g p) F₁
  let c₂_L : ℝ := bilinForm4 (g p) L_raw F₂ / quadForm4 (g p) F₂
  let c₃_L : ℝ := (1 / 2 : ℝ) * quadForm4 (g p) (L_raw - c₁_L • F₁ - c₂_L • F₂)
  let L_orth : Vec4 := L_raw - c₁_L • F₁ - c₂_L • F₂ - c₃_L • ℓ_p
  have hℓ_Lorth : bilinForm4 (g p) ℓ_p L_orth = 1 := by
    change bilinForm4 (g p) ℓ_p (L_raw - c₁_L • F₁ - c₂_L • F₂ - c₃_L • ℓ_p) = 1
    rw [bilinForm4_symm hLor_p.isSymm, bilinForm4_sub_left, bilinForm4_sub_left,
        bilinForm4_sub_left,
        bilinForm4_smul_left _ c₁_L, bilinForm4_smul_left _ c₂_L, bilinForm4_smul_left _ c₃_L,
        bilinForm4_symm hLor_p.isSymm L_raw ℓ_p, hℓ_Lraw,
        bilinForm4_symm hLor_p.isSymm F₁ ℓ_p, hℓ_F1,
        bilinForm4_symm hLor_p.isSymm F₂ ℓ_p, hℓ_F2]
    change 1 - c₁_L * 0 - c₂_L * 0 - c₃_L * quadForm4 (g p) ℓ_p = 1
    rw [hℓ_null]; ring
  have hLorth_F1 : bilinForm4 (g p) L_orth F₁ = 0 := by
    change bilinForm4 (g p) (L_raw - c₁_L • F₁ - c₂_L • F₂ - c₃_L • ℓ_p) F₁ = 0
    rw [bilinForm4_sub_left, bilinForm4_sub_left, bilinForm4_sub_left,
        bilinForm4_smul_left _ c₁_L, bilinForm4_smul_left _ c₂_L, bilinForm4_smul_left _ c₃_L,
        show bilinForm4 (g p) F₂ F₁ = 0 by rw [bilinForm4_symm hLor_p.isSymm, hF12_orth],
        hℓ_F1]
    change bilinForm4 (g p) L_raw F₁ -
      (bilinForm4 (g p) L_raw F₁ / quadForm4 (g p) F₁) * quadForm4 (g p) F₁ -
      c₂_L * 0 - c₃_L * 0 = 0
    rw [div_mul_cancel₀ _ hF1_pos.ne']; ring
  have hLorth_F2 : bilinForm4 (g p) L_orth F₂ = 0 := by
    change bilinForm4 (g p) (L_raw - c₁_L • F₁ - c₂_L • F₂ - c₃_L • ℓ_p) F₂ = 0
    rw [bilinForm4_sub_left, bilinForm4_sub_left, bilinForm4_sub_left,
        bilinForm4_smul_left _ c₁_L, bilinForm4_smul_left _ c₂_L, bilinForm4_smul_left _ c₃_L,
        hF12_orth, hℓ_F2]
    change bilinForm4 (g p) L_raw F₂ - c₁_L * 0 -
      (bilinForm4 (g p) L_raw F₂ / quadForm4 (g p) F₂) * quadForm4 (g p) F₂ -
      c₃_L * 0 = 0
    rw [div_mul_cancel₀ _ hF2_pos.ne']; ring
  let c_rem : ℝ := bilinForm4 (g p) w_rem L_orth
  have hw_eq : w_rem = c_rem • ℓ_p := by
    let Δw : Vec4 := w_rem - c_rem • ℓ_p
    -- Δw is g_p-orthogonal to all 4 linearly independent vectors F₁, F₂, ℓ_p, L_orth
    have hΔ_F1 : bilinForm4 (g p) Δw F₁ = 0 := by
      dsimp only [Δw]; rw [bilinForm4_sub_left, bilinForm4_smul_left, hw_F1, hℓ_F1]; ring
    have hΔ_F2 : bilinForm4 (g p) Δw F₂ = 0 := by
      dsimp only [Δw]; rw [bilinForm4_sub_left, bilinForm4_smul_left, hw_F2, hℓ_F2]; ring
    have hΔ_ℓ : bilinForm4 (g p) Δw ℓ_p = 0 := by
      dsimp only [Δw]
      rw [bilinForm4_sub_left, bilinForm4_smul_left,
          show bilinForm4 (g p) w_rem ℓ_p = 0 by rw [bilinForm4_symm hLor_p.isSymm, hw_ℓ]]
      change 0 - c_rem * quadForm4 (g p) ℓ_p = 0
      rw [hℓ_null]; ring
    have hΔ_L : bilinForm4 (g p) Δw L_orth = 0 := by
      dsimp only [Δw, c_rem]
      rw [bilinForm4_sub_left, bilinForm4_smul_left, hℓ_Lorth]; ring
    -- The 4×4 frame B = [F₁, F₂, ℓ_p, L_orth] satisfies det(Bᵀ (g p) B) = -g11 * g22 ≠ 0
    let cols : Fin 4 → Vec4 := ![F₁, F₂, ℓ_p, L_orth]
    let B : Matrix (Fin 4) (Fin 4) ℝ := fun μ j => cols j μ
    have hB_gram : (B.transpose * g p * B).det = -(quadForm4 (g p) F₁ * quadForm4 (g p) F₂) := by
      let M4 : Matrix (Fin 4) (Fin 4) ℝ := B.transpose * g p * B
      have hentry : ∀ i j : Fin 4, M4 i j = bilinForm4 (g p) (cols i) (cols j) := by
        intro i j
        change ∑ a : Fin 4, (∑ b : Fin 4, B.transpose i b * g p b a) * B a j =
          bilinForm4 (g p) (cols i) (cols j)
        simp only [Matrix.transpose_apply]
        unfold bilinForm4
        dsimp only [B]
        simp only [Fin.sum_univ_four]; ring
      have h01 : M4 0 1 = 0 := by rw [hentry 0 1]; exact hF12_orth
      have h02 : M4 0 2 = 0 := by
        rw [hentry 0 2]; dsimp only [cols]; rw [bilinForm4_symm hLor_p.isSymm]; exact hℓ_F1
      have h03 : M4 0 3 = 0 := by
        rw [hentry 0 3]; dsimp only [cols]; rw [bilinForm4_symm hLor_p.isSymm]; exact hLorth_F1
      have h12 : M4 1 2 = 0 := by
        rw [hentry 1 2]; dsimp only [cols]; rw [bilinForm4_symm hLor_p.isSymm]; exact hℓ_F2
      have h21 : M4 2 1 = 0 := by rw [hentry 2 1]; exact hℓ_F2
      have h13 : M4 1 3 = 0 := by
        rw [hentry 1 3]; dsimp only [cols]; rw [bilinForm4_symm hLor_p.isSymm]; exact hLorth_F2
      have h31 : M4 3 1 = 0 := by rw [hentry 3 1]; exact hLorth_F2
      have h22 : M4 2 2 = 0 := by rw [hentry 2 2]; exact hℓ_null
      have h23 : M4 2 3 = 1 := by rw [hentry 2 3]; exact hℓ_Lorth
      have h32 : M4 3 2 = 1 := by
        rw [hentry 3 2]; dsimp only [cols]; rw [bilinForm4_symm hLor_p.isSymm]; exact hℓ_Lorth
      have h00 : M4 0 0 = quadForm4 (g p) F₁ := hentry 0 0
      have h11 : M4 1 1 = quadForm4 (g p) F₂ := hentry 1 1
      change M4.det = _
      rw [Matrix.det_succ_row_zero]
      simp only [Fin.sum_univ_four, Fin.succAbove_zero]
      rw [h00, h01, h02, h03, mul_zero, zero_mul, mul_zero, zero_mul, mul_zero, zero_mul,
          add_zero, add_zero, add_zero, Matrix.det_fin_three]
      simp only [Matrix.submatrix_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
      change (-1 : ℝ) ^ ((0 : Fin 4) : ℕ) * quadForm4 (g p) F₁ *
          (M4 1 1 * M4 2 2 * M4 3 3 - M4 1 1 * M4 2 3 * M4 3 2 -
           M4 1 2 * M4 2 1 * M4 3 3 + M4 1 2 * M4 2 3 * M4 3 1 +
           M4 1 3 * M4 2 1 * M4 3 2 - M4 1 3 * M4 2 2 * M4 3 1) = _
      rw [h11, h12, h13, h21, h22, h23, h31, h32]
      simp only [Fin.val_zero, pow_zero, one_mul]
      ring
    have hB_det_ne : B.det ≠ 0 := by
      intro hB0
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hB0, zero_mul, zero_mul] at hB_gram
      have hpos : 0 < quadForm4 (g p) F₁ * quadForm4 (g p) F₂ := mul_pos hF1_pos hF2_pos
      linarith
    have hBt_det_ne : B.transpose.det ≠ 0 := by rwa [Matrix.det_transpose]
    have hmul_gB : (B.transpose * g p).mulVec (fun μ => Δw μ) = 0 := by
      ext j
      have hj : bilinForm4 (g p) (cols j) Δw = 0 := by
        rw [bilinForm4_symm hLor_p.isSymm]
        fin_cases j
        · exact hΔ_F1
        · exact hΔ_F2
        · exact hΔ_ℓ
        · exact hΔ_L
      change ∑ ν : Fin 4, (∑ μ : Fin 4, B.transpose j μ * g p μ ν) * Δw ν = 0
      unfold bilinForm4 at hj
      simp only [Matrix.transpose_apply, Fin.sum_univ_four] at hj ⊢
      dsimp only [B]
      linarith
    have hgB_det_ne : (B.transpose * g p).det ≠ 0 := by
      rw [Matrix.det_mul]
      exact mul_ne_zero hBt_det_ne hLor_p.det_neg.ne
    have hinv := congr_arg (fun w => ((B.transpose * g p)⁻¹).mulVec w) hmul_gB
    rw [Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hgB_det_ne),
      Matrix.one_mulVec, Matrix.mulVec_zero] at hinv
    have hΔ0 : Δw = 0 := by ext μ; exact congr_fun hinv μ
    exact sub_eq_zero.mp hΔ0
  have hv_decomp : v = a₁ • F₁ + a₂ • F₂ + c_rem • ℓ_p := by
    dsimp only [w_rem] at hw_eq
    calc v = (v - a₁ • F₁ - a₂ • F₂) + a₁ • F₁ + a₂ • F₂ := by abel
      _ = a₁ • F₁ + a₂ • F₂ + c_rem • ℓ_p := by rw [hw_eq]; abel
  rw [hv_decomp, map_add, map_add, map_smul, map_smul, map_smul,
    hφ_sec u₁ hqu₁, hφ_sec w₂ hqw₂, hφ_ℓp, smul_zero, smul_zero, smul_zero, add_zero, add_zero]


private lemma pderiv4_add_hsi {f₁ f₂ : Vec4 → ℝ} {x : Vec4}
    (hf₁ : DifferentiableAt ℝ f₁ x) (hf₂ : DifferentiableAt ℝ f₂ x) (α : Fin 4) :
    pderiv4 α (fun z => f₁ z + f₂ z) x = pderiv4 α f₁ x + pderiv4 α f₂ x := by
  unfold pderiv4
  rw [(hf₁.hasFDerivAt.fun_add hf₂.hasFDerivAt).fderiv]
  simp

private lemma fderiv_real_apply_eq_sum_pderiv4 {φ : Vec4 → ℝ} {x : Vec4} (v : Vec4) :
    fderiv ℝ φ x v = ∑ μ : Fin 4, v μ * pderiv4 μ φ x := by
  have hv := vec4_eq_sum_basis v
  conv_lhs => rw [hv]
  rw [map_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [map_smul, smul_eq_mul]; rfl

/-- Explicit Hessian coordinate formula for `g_x(∇_u (∇^♯ f)(x), v)` (`0 sorry`). -/
lemma bilinForm4_covDerivAlongVec4_lorentzGrad4_eq_hessian
    {U : Set Vec4} (hOpen : IsOpen U) {g : Sym2Field4} {f : Vec4 → ℝ}
    (hg : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z μ ν) U)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U)
    (hSymm : ∀ z ∈ U, (g z).IsSymm)
    (hdet : ∀ z ∈ U, (g z).det ≠ 0)
    {x : Vec4} (hx : x ∈ U) (u v : Vec4) :
    bilinForm4 (g x) (covDerivAlongVec4 g u (lorentzGrad4 g f) x) v =
      ∑ μ : Fin 4, ∑ ν : Fin 4, u μ * v ν *
        (pderiv4 μ (pderiv4 ν f) x - ∑ σ : Fin 4, christoffel4 g x σ μ ν * pderiv4 σ f x) := by
  have hgid : ∀ σ ρ : Fin 4, DifferentiableAt ℝ (fun z => (g z)⁻¹ σ ρ) x := fun σ ρ =>
    ((contDiffOn_matrix4_inv hg hdet σ ρ).contDiffAt (hOpen.mem_nhds hx)).differentiableAt
      (by simp)
  have hpfd : ∀ ρ : Fin 4, DifferentiableAt ℝ (pderiv4 ρ f) x := fun ρ =>
    (((contDiffOn_iterPderiv4 hOpen hf [ρ]).contDiffAt (hOpen.mem_nhds hx)).differentiableAt
      (by simp))
  have hp_ell : ∀ μ σ : Fin 4,
      pderiv4 μ (fun z => lorentzGrad4 g f z σ) x =
        ∑ ρ : Fin 4,
          ((-(∑ lam : Fin 4, christoffel4 g x σ μ lam * (g x)⁻¹ lam ρ) -
             (∑ lam : Fin 4, christoffel4 g x ρ μ lam * (g x)⁻¹ σ lam)) * pderiv4 ρ f x +
           (g x)⁻¹ σ ρ * pderiv4 μ (pderiv4 ρ f) x) := by
    intro μ σ
    have hfn : (fun z => lorentzGrad4 g f z σ) =
        fun z => ∑ ρ : Fin 4, (g z)⁻¹ σ ρ * pderiv4 ρ f z := by
      ext z; rfl
    rw [hfn, pderiv4_sum univ (f := fun ρ z => (g z)⁻¹ σ ρ * pderiv4 ρ f z)
      (fun ρ _ => (hgid σ ρ).fun_mul (hpfd ρ)) μ]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [pderiv4_mul (hgid σ ρ) (hpfd ρ) μ, pderiv4_inv_metric4_eq hOpen hg hSymm hdet hx μ σ ρ]
  have hcov : ∀ σ : Fin 4,
      covDerivAlongVec4 g u (lorentzGrad4 g f) x σ =
        ∑ μ : Fin 4, u μ * ∑ ρ : Fin 4, (g x)⁻¹ σ ρ *
          (pderiv4 μ (pderiv4 ρ f) x - ∑ lam : Fin 4, christoffel4 g x lam μ ρ * pderiv4 lam f x) := by
    intro σ
    unfold covDerivAlongVec4
    simp only [WithLp.equiv_symm_apply]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [hp_ell μ σ]
    congr 1
    unfold lorentzGrad4
    simp only [WithLp.equiv_symm_apply, Fin.sum_univ_four]
    ring
  have hinv_r : g x * (g x)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv (g x) (isUnit_iff_ne_zero.mpr (hdet x hx))
  have hgs : ∀ a b : Fin 4, g x a b = g x b a := fun a b => by
    simpa [Matrix.transpose_apply] using congr_fun (congr_fun (hSymm x hx) b) a
  have hginv_sum : ∀ τ ρ : Fin 4,
      (∑ σ : Fin 4, g x σ τ * (g x)⁻¹ σ ρ) = (1 : Matrix (Fin 4) (Fin 4) ℝ) τ ρ := by
    intro τ ρ
    rw [← hinv_r]
    change ∑ σ : Fin 4, g x σ τ * (g x)⁻¹ σ ρ = ∑ σ : Fin 4, g x τ σ * (g x)⁻¹ σ ρ
    exact Finset.sum_congr rfl fun σ _ => by rw [hgs σ τ]
  unfold bilinForm4
  simp_rw [hcov]
  calc ∑ σ : Fin 4, ∑ τ : Fin 4,
          g x σ τ * (∑ μ : Fin 4, u μ * ∑ ρ : Fin 4, (g x)⁻¹ σ ρ *
            (pderiv4 μ (pderiv4 ρ f) x - ∑ lam : Fin 4, christoffel4 g x lam μ ρ * pderiv4 lam f x)) *
            v τ
      = ∑ μ : Fin 4, ∑ τ : Fin 4, u μ * v τ *
          ∑ ρ : Fin 4, (∑ σ : Fin 4, g x σ τ * (g x)⁻¹ σ ρ) *
            (pderiv4 μ (pderiv4 ρ f) x - ∑ lam : Fin 4, christoffel4 g x lam μ ρ * pderiv4 lam f x) := by
        simp only [Fin.sum_univ_four]; ring
    _ = ∑ μ : Fin 4, ∑ τ : Fin 4, u μ * v τ *
          (pderiv4 μ (pderiv4 τ f) x - ∑ lam : Fin 4, christoffel4 g x lam μ τ * pderiv4 lam f x) := by
        refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun τ _ => ?_
        congr 1
        simp_rw [hginv_sum τ]
        simp [Matrix.one_apply]

/-- Hessian symmetry of the Lorentzian gradient:
`g_x(∇_u (∇^♯ f)(x), v) = g_x(∇_v (∇^♯ f)(x), u)` (`0 sorry`). -/
theorem bilinForm4_covDerivAlongVec4_lorentzGrad4_symm
    {U : Set Vec4} (hOpen : IsOpen U) {g : Sym2Field4} {f : Vec4 → ℝ}
    (hg : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z μ ν) U)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U)
    (hSymm : ∀ z ∈ U, (g z).IsSymm)
    (hdet : ∀ z ∈ U, (g z).det ≠ 0)
    {x : Vec4} (hx : x ∈ U) (u v : Vec4) :
    bilinForm4 (g x) (covDerivAlongVec4 g u (lorentzGrad4 g f) x) v =
      bilinForm4 (g x) (covDerivAlongVec4 g v (lorentzGrad4 g f) x) u := by
  rw [bilinForm4_covDerivAlongVec4_lorentzGrad4_eq_hessian hOpen hg hf hSymm hdet hx u v,
      bilinForm4_covDerivAlongVec4_lorentzGrad4_eq_hessian hOpen hg hf hSymm hdet hx v u,
      Finset.sum_comm]
  refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun μ _ => ?_
  rw [pderiv4_comm_of_contDiffOn hOpen hf hx μ ν]
  have hcs : (∑ σ : Fin 4, christoffel4 g x σ μ ν * pderiv4 σ f x) =
      ∑ σ : Fin 4, christoffel4 g x σ ν μ * pderiv4 σ f x :=
    Finset.sum_congr rfl fun σ _ => by rw [christoffel4_symm hOpen hSymm hx σ μ ν]
  rw [hcs]; ring

/-- `ΦT s` preserves the Hessian form `g(∇_u ℓ_H, v)` of `ℓ_H = lorentzGrad4 g f_H` (`0 sorry`). -/
theorem stationary_flow_preserves_hessian_lorentzGrad_fH
    {g : Sym2Field4} {T : VecField4} {ΦT : ℝ → Vec4 → Vec4}
    {Ω H : Set Vec4} {f_H : Vec4 → ℝ} {ι : Vec3 → Vec4}
    (hData : RotatingMeanDegenerateHorizonData4 g T ΦT Ω H f_H ι)
    (s : ℝ) {x : Vec4} (hx : x ∈ Ω) (u v : Vec4) :
    bilinForm4 (g (ΦT s x))
      (covDerivAlongVec4 g (fderiv ℝ (ΦT s) x u) (lorentzGrad4 g f_H) (ΦT s x))
      (fderiv ℝ (ΦT s) x v) =
      bilinForm4 (g x) (covDerivAlongVec4 g u (lorentzGrad4 g f_H) x) v := by
  have hOpen := hData.vacuum.isOpen_domain
  have hy : ΦT s x ∈ Ω := hData.flow_mapsTo s hx
  have hΦs_sm := stationary_flow_contDiffOn hData s
  have hΦms_sm := stationary_flow_contDiffOn hData (-s)
  have hΦs_diff : DifferentiableAt ℝ (ΦT s) x :=
    (hΦs_sm.contDiffAt (hOpen.mem_nhds hx)).differentiableAt (by simp)
  -- Jacobian invertibility of ΦT s on Ω
  have hJ_mul_id : ∀ z ∈ Ω, jacobianMat4 (ΦT (-s)) (ΦT s z) * jacobianMat4 (ΦT s) z = 1 := by
    intro z hz
    have hzs : ΦT s z ∈ Ω := hData.flow_mapsTo s hz
    have hd_z : DifferentiableAt ℝ (ΦT s) z :=
      (hΦs_sm.contDiffAt (hOpen.mem_nhds hz)).differentiableAt (by simp)
    have hd_ms : DifferentiableAt ℝ (ΦT (-s)) (ΦT s z) :=
      (hΦms_sm.contDiffAt (hOpen.mem_nhds hzs)).differentiableAt (by simp)
    have hev : (ΦT (-s) ∘ ΦT s) =ᶠ[𝓝 z] id := by
      filter_upwards [hOpen.mem_nhds hz] with w hw
      dsimp only [Function.comp_apply, id_eq]
      rw [← hData.flow_add (-s) s w hw, neg_add_cancel, hData.flow_zero w hw]
    have hcomp : (fderiv ℝ (ΦT (-s)) (ΦT s z)).comp (fderiv ℝ (ΦT s) z) =
        ContinuousLinearMap.id ℝ Vec4 := by
      rw [← fderiv_comp z hd_ms hd_z, hev.fderiv_eq, fderiv_id]
    ext a b
    have happ := congr_arg (fun w : Vec4 => w a)
      (ContinuousLinearMap.ext_iff.mp hcomp (basisVec4 b))
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at happ
    rw [fderiv_apply_eq_jacobianMat4_mulVec hd_ms _ a] at happ
    have hsum_eq : (∑ ν : Fin 4, jacobianMat4 (ΦT (-s)) (ΦT s z) a ν *
        fderiv ℝ (ΦT s) z (basisVec4 b) ν) =
        (jacobianMat4 (ΦT (-s)) (ΦT s z) * jacobianMat4 (ΦT s) z) a b := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [fderiv_apply_eq_jacobianMat4_mulVec hd_z (basisVec4 b) ν]
      congr 1
      simp [basisVec4, EuclideanSpace.single]
    rw [← hsum_eq, happ]
    simp [Matrix.one_apply, basisVec4, EuclideanSpace.single]
  have hdet_J : ∀ z ∈ Ω, (jacobianMat4 (ΦT s) z).det ≠ 0 := by
    intro z hz h0
    have hm := congr_arg Matrix.det (hJ_mul_id z hz)
    rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at hm
    exact zero_ne_one hm
  -- Smoothness of ℓ_H on Ω
  let ℓ_H : VecField4 := lorentzGrad4 g f_H
  have hSymm : ∀ z ∈ Ω, (g z).IsSymm := fun z hz => (hData.vacuum.lorentzian z hz).isSymm
  have hdet_g : ∀ z ∈ Ω, (g z).det ≠ 0 := fun z hz => (hData.vacuum.lorentzian z hz).det_neg.ne
  have hℓ_sm : ContDiffOn ℝ (⊤ : ℕ∞) ℓ_H Ω := by
    rw [contDiffOn_euclidean]
    intro μ
    have hfn : (fun z => (ℓ_H z).ofLp μ) =
        fun z => ∑ ν : Fin 4, (g z)⁻¹ μ ν * pderiv4 ν f_H z := by
      ext z; rfl
    rw [hfn]
    exact ContDiffOn.sum fun ν _ =>
      (contDiffOn_matrix4_inv hData.vacuum.smooth hdet_g μ ν).mul
        (contDiffOn_iterPderiv4 hOpen hData.smooth_fH [ν])
  -- On Ω, pullbackVec4 (ΦT s) ℓ_H = ℓ_H and pullbackSym2_4 (ΦT s) g = g
  have hpb_ℓ : ∀ z ∈ Ω, pullbackVec4 (ΦT s) ℓ_H z = ℓ_H z := by
    intro z hz
    have hpush := stationary_flow_preserves_lorentzGrad_fH hData s hz
    have hd_z : DifferentiableAt ℝ (ΦT s) z :=
      (hΦs_sm.contDiffAt (hOpen.mem_nhds hz)).differentiableAt (by simp)
    have hinv_J : (jacobianMat4 (ΦT s) z)⁻¹ * jacobianMat4 (ΦT s) z = 1 :=
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hdet_J z hz))
    ext e
    change ∑ σ : Fin 4, (jacobianMat4 (ΦT s) z)⁻¹ e σ * ℓ_H (ΦT s z) σ = ℓ_H z e
    have hcoord : ∀ σ : Fin 4, ℓ_H (ΦT s z) σ =
        ∑ ν : Fin 4, jacobianMat4 (ΦT s) z σ ν * ℓ_H z ν := by
      intro σ
      dsimp only [ℓ_H]
      rw [← hpush]
      exact fderiv_apply_eq_jacobianMat4_mulVec hd_z (lorentzGrad4 g f_H z) σ
    simp_rw [hcoord]
    calc ∑ σ : Fin 4, (jacobianMat4 (ΦT s) z)⁻¹ e σ *
            (∑ ν : Fin 4, jacobianMat4 (ΦT s) z σ ν * ℓ_H z ν)
        = ∑ ν : Fin 4, ((jacobianMat4 (ΦT s) z)⁻¹ * jacobianMat4 (ΦT s) z) e ν * ℓ_H z ν := by
          simp only [Matrix.mul_apply, Fin.sum_univ_four]; ring
      _ = ℓ_H z e := by rw [hinv_J]; simp [Matrix.one_apply]
  have hcov_pb : ∀ c e : Fin 4,
      covDerivVec10_4 (pullbackSym2_4 (ΦT s) g) (pullbackVec4 (ΦT s) ℓ_H) x c e =
        covDerivVec10_4 g ℓ_H x c e := by
    intro c e
    unfold covDerivVec10_4
    have hev_ℓ : (fun z => pullbackVec4 (ΦT s) ℓ_H z e) =ᶠ[𝓝 x] (fun z => ℓ_H z e) := by
      filter_upwards [hOpen.mem_nhds hx] with z hz using congr_arg (fun w => w e) (hpb_ℓ z hz)
    have hp_eq : pderiv4 c (fun z => pullbackVec4 (ΦT s) ℓ_H z e) x =
        pderiv4 c (fun z => ℓ_H z e) x := by
      unfold pderiv4; rw [hev_ℓ.fderiv_eq]
    have hΓ_eq : ∀ lam : Fin 4,
        christoffel4 (pullbackSym2_4 (ΦT s) g) x e c lam = christoffel4 g x e c lam := by
      intro lam
      unfold christoffel4
      rw [stationary_flow_isometry hData s x hx]
      congr 1
      refine Finset.sum_congr rfl fun ρ _ => ?_
      have hev_g : ∀ a b : Fin 4,
          (fun z => pullbackSym2_4 (ΦT s) g z a b) =ᶠ[𝓝 x] (fun z => g z a b) := by
        intro a b
        filter_upwards [hOpen.mem_nhds hx] with z hz
          using congr_fun (congr_fun (stationary_flow_isometry hData s z hz) a) b
      have hpg : ∀ d a b : Fin 4,
          pderiv4 d (fun z => pullbackSym2_4 (ΦT s) g z a b) x =
            pderiv4 d (fun z => g z a b) x := by
        intro d a b; unfold pderiv4; rw [(hev_g a b).fderiv_eq]
      rw [hpg c lam ρ, hpg lam c ρ, hpg ρ c lam]
    rw [hp_eq, hpb_ℓ x hx]
    congr 1
    exact Finset.sum_congr rfl fun lam _ => by rw [hΓ_eq lam]
  -- Push forward covDerivAlongVec4 g u ℓ_H x
  have hpush_cov :
      fderiv ℝ (ΦT s) x (covDerivAlongVec4 g u ℓ_H x) =
        covDerivAlongVec4 g (fderiv ℝ (ΦT s) x u) ℓ_H (ΦT s x) := by
    let J := jacobianMat4 (ΦT s) x
    have hmul_J : J * J⁻¹ = 1 :=
      Matrix.mul_nonsing_inv J (isUnit_iff_ne_zero.mpr (hdet_J x hx))
    ext τ
    rw [fderiv_apply_eq_jacobianMat4_mulVec hΦs_diff _ τ]
    unfold covDerivAlongVec4
    simp only [WithLp.equiv_symm_apply]
    have h1 : ∀ e : Fin 4,
        ∑ c : Fin 4, u c * (pderiv4 c (fun z => ℓ_H z e) x +
          ∑ ν : Fin 4, christoffel4 g x e c ν * ℓ_H x ν) =
        ∑ c : Fin 4, u c *
          (∑ α : Fin 4, ∑ σ : Fin 4, J α c * J⁻¹ e σ * covDerivVec10_4 g ℓ_H (ΦT s x) α σ) := by
      intro e
      refine Finset.sum_congr rfl fun c _ => ?_
      congr 1
      change covDerivVec10_4 g ℓ_H x c e = _
      rw [← hcov_pb c e]
      exact covDerivVec10_pullbackSym2_4_eq hOpen hOpen hΦs_sm (hData.flow_mapsTo s)
        hData.vacuum.smooth hSymm hdet_g hℓ_sm hx (hdet_J x hx) c e
    simp_rw [h1, fderiv_apply_eq_jacobianMat4_mulVec hΦs_diff u]
    calc ∑ e : Fin 4, J τ e * ∑ c : Fin 4, u c *
            (∑ α : Fin 4, ∑ σ : Fin 4, J α c * J⁻¹ e σ * covDerivVec10_4 g ℓ_H (ΦT s x) α σ)
        = ∑ α : Fin 4, (∑ c : Fin 4, J α c * u c) *
            ∑ σ : Fin 4, (J * J⁻¹) τ σ * covDerivVec10_4 g ℓ_H (ΦT s x) α σ := by
          simp only [Matrix.mul_apply, Fin.sum_univ_four]; ring
      _ = ∑ α : Fin 4, (∑ c : Fin 4, J α c * u c) *
            (pderiv4 α (fun z => ℓ_H z τ) (ΦT s x) +
             ∑ ν : Fin 4, christoffel4 g (ΦT s x) τ α ν * ℓ_H (ΦT s x) ν) := by
          rw [hmul_J]
          refine Finset.sum_congr rfl fun α _ => ?_
          congr 1
          simp [Matrix.one_apply, covDerivVec10_4]
  rw [← hpush_cov, bilinForm4_pullbackSym2_4_eq hΦs_diff, stationary_flow_isometry hData s x hx]

/-- Metric compatibility for vector fields along any tangent vector `u` (`0 sorry`). -/
lemma fderiv_bilinForm4_eq_covDerivAlongVec4
    {U : Set Vec4} (hOpen : IsOpen U) {g : Sym2Field4} {V W : VecField4}
    (hg : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z μ ν) U)
    (hSymm : ∀ z ∈ U, (g z).IsSymm)
    (hdet : ∀ z ∈ U, (g z).det ≠ 0)
    {x : Vec4} (hx : x ∈ U)
    (hV : DifferentiableAt ℝ V x) (hW : DifferentiableAt ℝ W x) (u : Vec4) :
    fderiv ℝ (fun z => bilinForm4 (g z) (V z) (W z)) x u =
      bilinForm4 (g x) (covDerivAlongVec4 g u V x) (W x) +
      bilinForm4 (g x) (V x) (covDerivAlongVec4 g u W x) := by
  have hgd : ∀ μ ν : Fin 4, DifferentiableAt ℝ (fun z => g z μ ν) x := fun μ ν =>
    ((hg μ ν).contDiffAt (hOpen.mem_nhds hx)).differentiableAt (by simp)
  have hVd : ∀ μ : Fin 4, DifferentiableAt ℝ (fun z => V z μ) x := fun μ =>
    (EuclideanSpace.proj (𝕜 := ℝ) μ).differentiableAt.comp x hV
  have hWd : ∀ ν : Fin 4, DifferentiableAt ℝ (fun z => W z ν) x := fun ν =>
    (EuclideanSpace.proj (𝕜 := ℝ) ν).differentiableAt.comp x hW
  rw [fderiv_real_apply_eq_sum_pderiv4]
  have hp_bilin : ∀ α : Fin 4,
      pderiv4 α (fun z => bilinForm4 (g z) (V z) (W z)) x =
        ∑ μ : Fin 4, ∑ ν : Fin 4,
          (((∑ lam : Fin 4, christoffel4 g x lam α μ * g x lam ν) +
            (∑ lam : Fin 4, christoffel4 g x lam α ν * g x μ lam)) * V x μ * W x ν +
           g x μ ν * pderiv4 α (fun z => V z μ) x * W x ν +
           g x μ ν * V x μ * pderiv4 α (fun z => W z ν) x) := by
    intro α
    unfold bilinForm4
    rw [pderiv4_sum univ (f := fun μ z => ∑ ν : Fin 4, g z μ ν * V z μ * W z ν)
      (fun μ _ => DifferentiableAt.fun_sum fun ν _ =>
        ((hgd μ ν).fun_mul (hVd μ)).fun_mul (hWd ν)) α]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [pderiv4_sum univ (f := fun ν z => g z μ ν * V z μ * W z ν)
      (fun ν _ => ((hgd μ ν).fun_mul (hVd μ)).fun_mul (hWd ν)) α]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [pderiv4_mul ((hgd μ ν).fun_mul (hVd μ)) (hWd ν) α,
        pderiv4_mul (hgd μ ν) (hVd μ) α]
    have hmc := covDerivSym2_4_metric_eq_zero hOpen hSymm hdet hx α μ ν
    unfold covDerivSym2_4 at hmc
    have hpg : pderiv4 α (fun z => g z μ ν) x =
        (∑ lam : Fin 4, christoffel4 g x lam α μ * g x lam ν) +
        (∑ lam : Fin 4, christoffel4 g x lam α ν * g x μ lam) := by linarith
    rw [hpg]; ring
  simp_rw [hp_bilin]
  unfold bilinForm4 covDerivAlongVec4
  simp only [WithLp.equiv_symm_apply, Fin.sum_univ_four]
  ring

/-- Torsion-freeness of the Levi-Civita connection:
`∇_U V - ∇_V U = [U, V]` (`0 sorry`). -/
lemma covDerivVec4_sub_eq_lieBracket4
    {U : Set Vec4} (hOpen : IsOpen U) {g : Sym2Field4}
    (hSymm : ∀ z ∈ U, (g z).IsSymm)
    {x : Vec4} (hx : x ∈ U) (X Y : VecField4) :
    covDerivVec4 g X Y x - covDerivVec4 g Y X x = lieBracket4 X Y x := by
  have hcs : ∀ σ μ ν : Fin 4, christoffel4 g x σ μ ν = christoffel4 g x σ ν μ :=
    fun σ μ ν => christoffel4_symm hOpen hSymm hx σ μ ν
  ext σ
  unfold covDerivVec4 covDerivAlongVec4 lieBracket4
  simp only [PiLp.sub_apply, WithLp.equiv_symm_apply, Fin.sum_univ_four]
  simp only [hcs σ 1 0, hcs σ 2 0, hcs σ 3 0, hcs σ 2 1, hcs σ 3 1, hcs σ 3 2]
  ring

/-- Vector-field Riemann curvature commutator identity:
`(∇_X ∇_Y W - ∇_Y ∇_X W - ∇_{[X, Y]} W)^σ = ∑_{ρ,μ,ν} R^σ_{ρμν} W^ρ X^μ Y^ν` (`0 sorry`). -/
theorem covDerivVec4_comm_eq_riemann4
    {U : Set Vec4} (hOpen : IsOpen U) {g : Sym2Field4} {X Y W : VecField4}
    (hg : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z μ ν) U)
    (hX : ContDiffOn ℝ (⊤ : ℕ∞) X U)
    (hY : ContDiffOn ℝ (⊤ : ℕ∞) Y U)
    (hW : ContDiffOn ℝ (⊤ : ℕ∞) W U)
    (hdet : ∀ z ∈ U, (g z).det ≠ 0)
    {x : Vec4} (hx : x ∈ U) (σ : Fin 4) :
    (covDerivVec4 g X (covDerivVec4 g Y W) x -
     covDerivVec4 g Y (covDerivVec4 g X W) x -
     covDerivVec4 g (lieBracket4 X Y) W x) σ =
      ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
        riemann4 g x σ ρ μ ν * W x ρ * X x μ * Y x ν := by
  have hΓ_sm : ∀ s a b : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => christoffel4 g z s a b) U :=
    fun s a b => contDiffOn_christoffel4 hOpen hg hdet s a b
  have hXc : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => X z μ) U := fun μ =>
    (contDiffOn_const (c := EuclideanSpace.proj (𝕜 := ℝ) μ)).clm_apply hX
  have hYc : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => Y z μ) U := fun μ =>
    (contDiffOn_const (c := EuclideanSpace.proj (𝕜 := ℝ) μ)).clm_apply hY
  have hWc : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => W z μ) U := fun μ =>
    (contDiffOn_const (c := EuclideanSpace.proj (𝕜 := ℝ) μ)).clm_apply hW
  have hXd : ∀ μ : Fin 4, DifferentiableAt ℝ (fun z => X z μ) x := fun μ =>
    ((hXc μ).contDiffAt (hOpen.mem_nhds hx)).differentiableAt (by simp)
  have hYd : ∀ μ : Fin 4, DifferentiableAt ℝ (fun z => Y z μ) x := fun μ =>
    ((hYc μ).contDiffAt (hOpen.mem_nhds hx)).differentiableAt (by simp)
  have hWd : ∀ μ : Fin 4, DifferentiableAt ℝ (fun z => W z μ) x := fun μ =>
    ((hWc μ).contDiffAt (hOpen.mem_nhds hx)).differentiableAt (by simp)
  have hpWd : ∀ ν lam : Fin 4, DifferentiableAt ℝ (pderiv4 ν (fun z => W z lam)) x := fun ν lam =>
    ((contDiffOn_iterPderiv4 hOpen (hWc lam) [ν]).contDiffAt (hOpen.mem_nhds hx)).differentiableAt
      (by simp)
  have hΓd : ∀ s a b : Fin 4, DifferentiableAt ℝ (fun z => christoffel4 g z s a b) x :=
    fun s a b => ((hΓ_sm s a b).contDiffAt (hOpen.mem_nhds hx)).differentiableAt (by simp)
  have hp_cov : ∀ (A : VecField4),
      (∀ ν : Fin 4, DifferentiableAt ℝ (fun z => A z ν) x) →
      ∀ μ : Fin 4,
      pderiv4 μ (fun z => covDerivVec4 g A W z σ) x =
        ∑ ν : Fin 4,
          (pderiv4 μ (fun z => A z ν) x *
            (pderiv4 ν (fun z => W z σ) x + ∑ ρ : Fin 4, christoffel4 g x σ ν ρ * W x ρ) +
           A x ν *
            (pderiv4 μ (pderiv4 ν (fun z => W z σ)) x +
             ∑ ρ : Fin 4,
               (pderiv4 μ (fun z => christoffel4 g z σ ν ρ) x * W x ρ +
                christoffel4 g x σ ν ρ * pderiv4 μ (fun z => W z ρ) x))) := by
    intro A hAd μ
    have hfn : (fun z => covDerivVec4 g A W z σ) =
        fun z => ∑ ν : Fin 4, A z ν *
          (pderiv4 ν (fun w => W w σ) z + ∑ ρ : Fin 4, christoffel4 g z σ ν ρ * W z ρ) := by
      ext z; rfl
    rw [hfn, pderiv4_sum univ (f := fun ν z => A z ν *
      (pderiv4 ν (fun w => W w σ) z + ∑ ρ : Fin 4, christoffel4 g z σ ν ρ * W z ρ))
      (fun ν _ => (hAd ν).fun_mul ((hpWd ν σ).fun_add
        (DifferentiableAt.fun_sum fun ρ _ => (hΓd σ ν ρ).fun_mul (hWd ρ)))) μ]
    refine Finset.sum_congr rfl fun ν _ => ?_
    have hsum_d : DifferentiableAt ℝ (fun z => ∑ ρ : Fin 4, christoffel4 g z σ ν ρ * W z ρ) x :=
      DifferentiableAt.fun_sum fun ρ _ => (hΓd σ ν ρ).fun_mul (hWd ρ)
    rw [pderiv4_mul (hAd ν) ((hpWd ν σ).fun_add hsum_d) μ,
        pderiv4_add_hsi (hpWd ν σ) hsum_d μ,
        pderiv4_sum univ (f := fun ρ z => christoffel4 g z σ ν ρ * W z ρ)
          (fun ρ _ => (hΓd σ ν ρ).fun_mul (hWd ρ)) μ]
    congr 1; congr 1; congr 1
    exact Finset.sum_congr rfl fun ρ _ => pderiv4_mul (hΓd σ ν ρ) (hWd ρ) μ
  have hpW_comm : ∀ μ ν : Fin 4,
      pderiv4 μ (pderiv4 ν (fun z => W z σ)) x = pderiv4 ν (pderiv4 μ (fun z => W z σ)) x :=
    fun μ ν => pderiv4_comm_of_contDiffOn hOpen (hWc σ) hx μ ν
  simp only [PiLp.sub_apply]
  change covDerivAlongVec4 g (X x) (covDerivVec4 g Y W) x σ -
      covDerivAlongVec4 g (Y x) (covDerivVec4 g X W) x σ -
      covDerivAlongVec4 g (lieBracket4 X Y x) W x σ = _
  unfold covDerivAlongVec4
  simp only [WithLp.equiv_symm_apply]
  simp_rw [hp_cov Y hYd, hp_cov X hXd]
  unfold covDerivVec4 covDerivAlongVec4 lieBracket4 riemann4
  simp only [WithLp.equiv_symm_apply, Fin.sum_univ_four]
  rw [hpW_comm 1 0, hpW_comm 2 0, hpW_comm 3 0, hpW_comm 2 1, hpW_comm 3 1, hpW_comm 3 2]
  ring


/-- Every point `q₀ ∈ unitSphere2` admits a `γ_ι`-orthonormal tangent basis `(e₁, e₂)` of
`T_{q₀} S²` (`⟨q₀, e_a⟩ = 0`, `g(dι e_a, dι e_b) = δ_{ab}`) (`0 sorry`). -/
lemma exists_section_orthonormal_frame
    {g : Sym2Field4} {T : VecField4} {ΦT : ℝ → Vec4 → Vec4}
    {Ω H : Set Vec4} {f_H : Vec4 → ℝ} {ι : Vec3 → Vec4}
    (hData : RotatingMeanDegenerateHorizonData4 g T ΦT Ω H f_H ι)
    {q₀ : Vec3} (hq₀ : q₀ ∈ unitSphere2) :
    ∃ e₁ e₂ : Vec3,
      @inner ℝ Vec3 _ q₀ e₁ = 0 ∧
      @inner ℝ Vec3 _ q₀ e₂ = 0 ∧
      quadForm4 (g (ι q₀)) (fderiv ℝ ι q₀ e₁) = 1 ∧
      quadForm4 (g (ι q₀)) (fderiv ℝ ι q₀ e₂) = 1 ∧
      bilinForm4 (g (ι q₀)) (fderiv ℝ ι q₀ e₁) (fderiv ℝ ι q₀ e₂) = 0 := by
  have hLor_q := hData.vacuum.lorentzian (ι q₀) (hData.section_mapsTo_domain hq₀)
  have h1 : ∃ u₁ u₂ : Vec3,
      @inner ℝ Vec3 _ q₀ u₁ = 0 ∧ @inner ℝ Vec3 _ q₀ u₂ = 0 ∧
      u₁ ≠ 0 ∧ @inner ℝ Vec3 _ u₁ u₂ = 0 ∧ @inner ℝ Vec3 _ u₂ u₂ = 1 := by
    by_cases h01 : (q₀ 0) ^ 2 + (q₀ 1) ^ 2 = 0
    · have hq0 : q₀ 0 = 0 := by nlinarith [sq_nonneg (q₀ 0), sq_nonneg (q₀ 1)]
      have hq1 : q₀ 1 = 0 := by nlinarith [sq_nonneg (q₀ 0), sq_nonneg (q₀ 1)]
      refine ⟨mkVec3 1 0 0, mkVec3 0 1 0, ?_, ?_, ?_, ?_, ?_⟩
      · rw [vec3_inner_eq_sum]; simp [Fin.sum_univ_three, hq0, hq1]
      · rw [vec3_inner_eq_sum]; simp [Fin.sum_univ_three, hq0, hq1]
      · intro h0; have hc := congr_arg (fun w : Vec3 => w 0) h0; simp at hc
      · rw [vec3_inner_eq_sum]; simp [Fin.sum_univ_three]
      · rw [vec3_inner_eq_sum]; simp [Fin.sum_univ_three]
    · have h01_pos : 0 < (q₀ 0) ^ 2 + (q₀ 1) ^ 2 :=
        lt_of_le_of_ne (by positivity) (Ne.symm h01)
      let r := Real.sqrt ((q₀ 0) ^ 2 + (q₀ 1) ^ 2)
      have hr_pos : 0 < r := Real.sqrt_pos.mpr h01_pos
      have hr_sq : r ^ 2 = (q₀ 0) ^ 2 + (q₀ 1) ^ 2 := Real.sq_sqrt h01_pos.le
      refine ⟨mkVec3 (-q₀ 2 * q₀ 0 / r) (-q₀ 2 * q₀ 1 / r) r,
              mkVec3 (-q₀ 1 / r) (q₀ 0 / r) 0, ?_, ?_, ?_, ?_, ?_⟩
      · rw [vec3_inner_eq_sum]; simp only [Fin.sum_univ_three, mkVec3_zero, mkVec3_one, mkVec3_two]
        field_simp [hr_pos.ne']; linear_combination q₀ 2 * hr_sq
      · rw [vec3_inner_eq_sum]; simp only [Fin.sum_univ_three, mkVec3_zero, mkVec3_one, mkVec3_two]
        field_simp [hr_pos.ne']; ring
      · intro h0; have hc := congr_arg (fun w : Vec3 => w 2) h0; simp at hc; linarith
      · rw [vec3_inner_eq_sum]; simp only [Fin.sum_univ_three, mkVec3_zero, mkVec3_one, mkVec3_two]
        field_simp [hr_pos.ne']; ring
      · rw [vec3_inner_eq_sum]; simp only [Fin.sum_univ_three, mkVec3_zero, mkVec3_one, mkVec3_two]
        field_simp [hr_pos.ne']; nlinarith [hr_sq]
  rcases h1 with ⟨u₁, u₂, hqu₁, hqu₂, hu₁_ne, hu₁₂, hu₂_norm⟩
  let V₁ := fderiv ℝ ι q₀ u₁
  have hg11 : 0 < quadForm4 (g (ι q₀)) V₁ := hData.section_spacelike q₀ hq₀ u₁ hqu₁ hu₁_ne
  let g11 := quadForm4 (g (ι q₀)) V₁
  let g12 := bilinForm4 (g (ι q₀)) V₁ (fderiv ℝ ι q₀ u₂)
  let w₂ : Vec3 := u₂ - (g12 / g11) • u₁
  have hqw₂ : @inner ℝ Vec3 _ q₀ w₂ = 0 := by
    dsimp [w₂]; rw [inner_sub_right, real_inner_smul_right, hqu₂, hqu₁]; ring
  have hw₂_ne : w₂ ≠ 0 := by
    intro h0
    have hdot : @inner ℝ Vec3 _ u₂ w₂ = 0 := by rw [h0, inner_zero_right]
    dsimp [w₂] at hdot
    rw [inner_sub_right, real_inner_smul_right, hu₂_norm,
        show @inner ℝ Vec3 _ u₂ u₁ = 0 by rw [real_inner_comm, hu₁₂]] at hdot
    linarith
  have hg22 : 0 < quadForm4 (g (ι q₀)) (fderiv ℝ ι q₀ w₂) :=
    hData.section_spacelike q₀ hq₀ w₂ hqw₂ hw₂_ne
  let g22 := quadForm4 (g (ι q₀)) (fderiv ℝ ι q₀ w₂)
  have horth : bilinForm4 (g (ι q₀)) V₁ (fderiv ℝ ι q₀ w₂) = 0 := by
    dsimp [w₂]
    rw [map_sub, map_smul, bilinForm4_symm hLor_q.isSymm, bilinForm4_sub_left,
        bilinForm4_smul_left, bilinForm4_symm hLor_q.isSymm (fderiv ℝ ι q₀ u₂) V₁]
    change g12 - (g12 / g11) * g11 = 0
    rw [div_mul_cancel₀ _ hg11.ne']; ring
  let s₁ := (Real.sqrt g11)⁻¹
  let s₂ := (Real.sqrt g22)⁻¹
  have hs₁_pos : 0 < Real.sqrt g11 := Real.sqrt_pos.mpr hg11
  have hs₂_pos : 0 < Real.sqrt g22 := Real.sqrt_pos.mpr hg22
  refine ⟨s₁ • u₁, s₂ • w₂, ?_, ?_, ?_, ?_, ?_⟩
  · rw [real_inner_smul_right, hqu₁, mul_zero]
  · rw [real_inner_smul_right, hqw₂, mul_zero]
  · rw [map_smul]
    change bilinForm4 (g (ι q₀)) (s₁ • V₁) (s₁ • V₁) = 1
    rw [bilinForm4_smul_left, bilinForm4_symm hLor_q.isSymm, bilinForm4_smul_left]
    change s₁ * (s₁ * g11) = 1
    dsimp [s₁]
    field_simp [hs₁_pos.ne']
    exact (Real.sq_sqrt hg11.le).symm
  · rw [map_smul]
    change bilinForm4 (g (ι q₀)) (s₂ • fderiv ℝ ι q₀ w₂) (s₂ • fderiv ℝ ι q₀ w₂) = 1
    rw [bilinForm4_smul_left, bilinForm4_symm hLor_q.isSymm, bilinForm4_smul_left]
    change s₂ * (s₂ * g22) = 1
    dsimp [s₂]
    field_simp [hs₂_pos.ne']
    exact (Real.sq_sqrt hg22.le).symm
  · rw [map_smul, map_smul, bilinForm4_smul_left, bilinForm4_symm hLor_q.isSymm,
        bilinForm4_smul_left, bilinForm4_symm hLor_q.isSymm, horth, mul_zero, mul_zero]

/-- Existence of a null-orthonormal frame `(E₁, E₂, ℓ_p, L₀)` at any horizon point `p = ΦT s (ι q)`
with `E_a = d(ΦT s)_{ι q}(dι_q e_a)` and `df_H(p)(L₀) = 1` (`0 sorry`). -/
lemma exists_horizon_null_orthonormal_frame
    {g : Sym2Field4} {T : VecField4} {ΦT : ℝ → Vec4 → Vec4}
    {Ω H : Set Vec4} {f_H : Vec4 → ℝ} {ι : Vec3 → Vec4}
    (hData : RotatingMeanDegenerateHorizonData4 g T ΦT Ω H f_H ι)
    (s : ℝ) {q : Vec3} (hq : q ∈ unitSphere2)
    {e₁ e₂ : Vec3} (hqe₁ : @inner ℝ Vec3 _ q e₁ = 0) (hqe₂ : @inner ℝ Vec3 _ q e₂ = 0)
    (hn₁ : quadForm4 (g (ι q)) (fderiv ℝ ι q e₁) = 1)
    (hn₂ : quadForm4 (g (ι q)) (fderiv ℝ ι q e₂) = 1)
    (h₁₂ : bilinForm4 (g (ι q)) (fderiv ℝ ι q e₁) (fderiv ℝ ι q e₂) = 0) :
    let p := ΦT s (ι q)
    let E₁ := fderiv ℝ (ΦT s) (ι q) (fderiv ℝ ι q e₁)
    let E₂ := fderiv ℝ (ΦT s) (ι q) (fderiv ℝ ι q e₂)
    let ℓ_p := lorentzGrad4 g f_H p
    ∃ L₀ : Vec4,
      quadForm4 (g p) E₁ = 1 ∧
      quadForm4 (g p) E₂ = 1 ∧
      bilinForm4 (g p) E₁ E₂ = 0 ∧
      quadForm4 (g p) ℓ_p = 0 ∧
      quadForm4 (g p) L₀ = 0 ∧
      bilinForm4 (g p) ℓ_p L₀ = 1 ∧
      bilinForm4 (g p) ℓ_p E₁ = 0 ∧
      bilinForm4 (g p) ℓ_p E₂ = 0 ∧
      bilinForm4 (g p) L₀ E₁ = 0 ∧
      bilinForm4 (g p) L₀ E₂ = 0 ∧
      (∑ μ : Fin 4, pderiv4 μ f_H p * L₀ μ) = 1 := by
  intro p E₁ E₂ ℓ_p
  have hOpen := hData.vacuum.isOpen_domain
  have hq_Ω : ι q ∈ Ω := hData.section_mapsTo_domain hq
  have hp_H : p ∈ H := by
    rw [hData.horizon_slicing]; exact ⟨s, q, hq, rfl⟩
  have hp_Ω : p ∈ Ω := hData.flow_mapsTo s hq_Ω
  have hLor_q := hData.vacuum.lorentzian (ι q) hq_Ω
  have hLor_p := hData.vacuum.lorentzian p hp_Ω
  have hΦs_diff : DifferentiableAt ℝ (ΦT s) (ι q) :=
    ((stationary_flow_contDiffOn hData s).contDiffAt (hOpen.mem_nhds hq_Ω)).differentiableAt
      (by simp)
  have hE1_norm : quadForm4 (g p) E₁ = 1 := by
    dsimp only [E₁, quadForm4]
    rw [bilinForm4_pullbackSym2_4_eq hΦs_diff, stationary_flow_isometry hData s (ι q) hq_Ω]
    exact hn₁
  have hE2_norm : quadForm4 (g p) E₂ = 1 := by
    dsimp only [E₂, quadForm4]
    rw [bilinForm4_pullbackSym2_4_eq hΦs_diff, stationary_flow_isometry hData s (ι q) hq_Ω]
    exact hn₂
  have hE12_orth : bilinForm4 (g p) E₁ E₂ = 0 := by
    dsimp only [E₁, E₂]
    rw [bilinForm4_pullbackSym2_4_eq hΦs_diff, stationary_flow_isometry hData s (ι q) hq_Ω]
    exact h₁₂
  rcases (sectionGeneratorVec4_collinear_with_lorentzGrad4_and_null hData hq).1 with
    ⟨c₀, hc₀_ne, hn₀_eq⟩
  have hℓ_push : fderiv ℝ (ΦT s) (ι q) (lorentzGrad4 g f_H (ι q)) = ℓ_p :=
    stationary_flow_preserves_lorentzGrad_fH hData s hq_Ω
  have hℓ_orth_sec : ∀ u : Vec3, @inner ℝ Vec3 _ q u = 0 →
      bilinForm4 (g p) ℓ_p (fderiv ℝ (ΦT s) (ι q) (fderiv ℝ ι q u)) = 0 := by
    intro u hqu
    rw [← hℓ_push, bilinForm4_pullbackSym2_4_eq hΦs_diff,
        stationary_flow_isometry hData s (ι q) hq_Ω]
    have horth_n := (sectionGeneratorVec4_orthog_and_ne_zero hq hLor_q.isSymm
      (hData.section_spacelike q hq) (hData.slicing_transverse q hq)).2.1 u hqu
    rw [hn₀_eq, bilinForm4_smul_left] at horth_n
    exact (mul_eq_zero.mp horth_n).resolve_left hc₀_ne
  have hℓ_E1 : bilinForm4 (g p) ℓ_p E₁ = 0 := hℓ_orth_sec e₁ hqe₁
  have hℓ_E2 : bilinForm4 (g p) ℓ_p E₂ = 0 := hℓ_orth_sec e₂ hqe₂
  have hℓ_null : quadForm4 (g p) ℓ_p = 0 := by
    dsimp only [quadForm4]
    rw [← hℓ_push, bilinForm4_pullbackSym2_4_eq hΦs_diff,
        stationary_flow_isometry hData s (ι q) hq_Ω]
    have hnull_n := (sectionGeneratorVec4_collinear_with_lorentzGrad4_and_null hData hq).2
    dsimp only [quadForm4] at hnull_n
    rw [hn₀_eq, bilinForm4_smul_left, bilinForm4_symm hLor_q.isSymm, bilinForm4_smul_left] at hnull_n
    have hc2 : c₀ * c₀ ≠ 0 := mul_ne_zero hc₀_ne hc₀_ne
    have hmul : (c₀ * c₀) * bilinForm4 (g (ι q)) (lorentzGrad4 g f_H (ι q))
        (lorentzGrad4 g f_H (ι q)) = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left hc2
  rcases hData.fH_regular p hp_H with ⟨μ₀, hμ₀⟩
  let L_raw : Vec4 := (pderiv4 μ₀ f_H p)⁻¹ • basisVec4 μ₀
  have hℓ_Lraw : bilinForm4 (g p) ℓ_p L_raw = 1 := by
    rw [bilinForm4_lorentzGrad4_left_gnj hLor_p.isSymm hLor_p.det_neg.ne L_raw]
    dsimp [L_raw, basisVec4, EuclideanSpace.single]
    simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
    exact mul_inv_cancel₀ hμ₀
  let c₁ : ℝ := bilinForm4 (g p) L_raw E₁
  let c₂ : ℝ := bilinForm4 (g p) L_raw E₂
  let L_mid : Vec4 := L_raw - c₁ • E₁ - c₂ • E₂
  let c₃ : ℝ := (1 / 2 : ℝ) * quadForm4 (g p) L_mid
  let L₀ : Vec4 := L_mid - c₃ • ℓ_p
  have hLmid_E1 : bilinForm4 (g p) L_mid E₁ = 0 := by
    change bilinForm4 (g p) (L_raw - c₁ • E₁ - c₂ • E₂) E₁ = 0
    rw [bilinForm4_sub_left, bilinForm4_sub_left,
        bilinForm4_smul_left _ c₁, bilinForm4_smul_left _ c₂,
        show bilinForm4 (g p) E₂ E₁ = 0 by rw [bilinForm4_symm hLor_p.isSymm, hE12_orth]]
    change c₁ - c₁ * quadForm4 (g p) E₁ - c₂ * 0 = 0
    rw [hE1_norm]; ring
  have hLmid_E2 : bilinForm4 (g p) L_mid E₂ = 0 := by
    change bilinForm4 (g p) (L_raw - c₁ • E₁ - c₂ • E₂) E₂ = 0
    rw [bilinForm4_sub_left, bilinForm4_sub_left,
        bilinForm4_smul_left _ c₁, bilinForm4_smul_left _ c₂, hE12_orth]
    change c₂ - c₁ * 0 - c₂ * quadForm4 (g p) E₂ = 0
    rw [hE2_norm]; ring
  have hℓ_Lmid : bilinForm4 (g p) ℓ_p L_mid = 1 := by
    change bilinForm4 (g p) ℓ_p (L_raw - c₁ • E₁ - c₂ • E₂) = 1
    rw [bilinForm4_symm hLor_p.isSymm, bilinForm4_sub_left, bilinForm4_sub_left,
        bilinForm4_smul_left _ c₁, bilinForm4_smul_left _ c₂,
        bilinForm4_symm hLor_p.isSymm L_raw ℓ_p, hℓ_Lraw,
        bilinForm4_symm hLor_p.isSymm E₁ ℓ_p, hℓ_E1,
        bilinForm4_symm hLor_p.isSymm E₂ ℓ_p, hℓ_E2]
    ring
  have hℓ_L0 : bilinForm4 (g p) ℓ_p L₀ = 1 := by
    change bilinForm4 (g p) ℓ_p (L_mid - c₃ • ℓ_p) = 1
    rw [bilinForm4_symm hLor_p.isSymm, bilinForm4_sub_left, bilinForm4_smul_left _ c₃,
        bilinForm4_symm hLor_p.isSymm L_mid ℓ_p, hℓ_Lmid]
    change 1 - c₃ * quadForm4 (g p) ℓ_p = 1
    rw [hℓ_null]; ring
  have hL0_E1 : bilinForm4 (g p) L₀ E₁ = 0 := by
    change bilinForm4 (g p) (L_mid - c₃ • ℓ_p) E₁ = 0
    rw [bilinForm4_sub_left, bilinForm4_smul_left _ c₃, hLmid_E1, hℓ_E1]; ring
  have hL0_E2 : bilinForm4 (g p) L₀ E₂ = 0 := by
    change bilinForm4 (g p) (L_mid - c₃ • ℓ_p) E₂ = 0
    rw [bilinForm4_sub_left, bilinForm4_smul_left _ c₃, hLmid_E2, hℓ_E2]; ring
  have hL0_null : quadForm4 (g p) L₀ = 0 := by
    have hr1 : bilinForm4 (g p) (L_mid - c₃ • ℓ_p) L₀ =
        bilinForm4 (g p) L_mid L₀ - c₃ * bilinForm4 (g p) ℓ_p L₀ := by
      unfold bilinForm4
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_four]
      ring
    have hr2 : bilinForm4 (g p) (L_mid - c₃ • ℓ_p) L_mid =
        quadForm4 (g p) L_mid - c₃ * bilinForm4 (g p) ℓ_p L_mid := by
      unfold quadForm4 bilinForm4
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_four]
      ring
    change bilinForm4 (g p) (L_mid - c₃ • ℓ_p) L₀ = 0
    rw [hr1, hℓ_L0, bilinForm4_symm hLor_p.isSymm L_mid L₀]
    change bilinForm4 (g p) (L_mid - c₃ • ℓ_p) L_mid - c₃ * 1 = 0
    rw [hr2, hℓ_Lmid]
    dsimp only [c₃]; ring
  have hdf_L0 : (∑ μ : Fin 4, pderiv4 μ f_H p * L₀ μ) = 1 := by
    rw [← bilinForm4_lorentzGrad4_left_gnj hLor_p.isSymm hLor_p.det_neg.ne L₀]
    exact hℓ_L0
  exact ⟨L₀, hE1_norm, hE2_norm, hE12_orth, hℓ_null, hL0_null, hℓ_L0,
    hℓ_E1, hℓ_E2, hL0_E1, hL0_E2, hdf_L0⟩

/-- On the horizon `H`, `∇_v ℓ_H` is `g`-orthogonal to `ℓ_H` for all `v ∈ ker(df_H(x))`, and
`ℓ_H` is pre-geodesic (`∇_{ℓ_H} ℓ_H(x) = κ_x • ℓ_H(x)`) (`0 sorry`). -/
lemma horizon_lorentzGrad_geodesic_and_orthog_hessian
    {g : Sym2Field4} {T : VecField4} {ΦT : ℝ → Vec4 → Vec4}
    {Ω H : Set Vec4} {f_H : Vec4 → ℝ} {ι : Vec3 → Vec4}
    (hData : RotatingMeanDegenerateHorizonData4 g T ΦT Ω H f_H ι)
    {x : Vec4} (hx : x ∈ H) :
    let ℓ_H := lorentzGrad4 g f_H
    (∀ v : Vec4, (∑ μ : Fin 4, pderiv4 μ f_H x * v μ = 0) →
      bilinForm4 (g x) (covDerivAlongVec4 g v ℓ_H x) (ℓ_H x) = 0) ∧
    (∀ L₀ : Vec4, (∑ μ : Fin 4, pderiv4 μ f_H x * L₀ μ) ≠ 0 →
      covDerivVec4 g ℓ_H ℓ_H x =
        (bilinForm4 (g x) (covDerivVec4 g ℓ_H ℓ_H x) L₀ /
          (∑ μ : Fin 4, pderiv4 μ f_H x * L₀ μ)) • ℓ_H x) := by
  intro ℓ_H
  have hOpen := hData.vacuum.isOpen_domain
  have hx_Ω : x ∈ Ω := by rw [hData.horizon_def] at hx; exact hx.1
  have hLor_x := hData.vacuum.lorentzian x hx_Ω
  have hSymm : ∀ z ∈ Ω, (g z).IsSymm := fun z hz => (hData.vacuum.lorentzian z hz).isSymm
  have hdet_g : ∀ z ∈ Ω, (g z).det ≠ 0 := fun z hz => (hData.vacuum.lorentzian z hz).det_neg.ne
  have hℓ_sm : ContDiffOn ℝ (⊤ : ℕ∞) ℓ_H Ω := by
    rw [contDiffOn_euclidean]
    intro μ
    have hfn : (fun z => (ℓ_H z).ofLp μ) =
        fun z => ∑ ν : Fin 4, (g z)⁻¹ μ ν * pderiv4 ν f_H z := by ext z; rfl
    rw [hfn]
    exact ContDiffOn.sum fun ν _ =>
      (contDiffOn_matrix4_inv hData.vacuum.smooth hdet_g μ ν).mul
        (contDiffOn_iterPderiv4 hOpen hData.smooth_fH [ν])
  have hℓ_d : DifferentiableAt ℝ ℓ_H x :=
    (hℓ_sm.contDiffAt (hOpen.mem_nhds hx_Ω)).differentiableAt (by simp)
  -- gradNormSq4 g f_H agrees with bilinForm4 (g z) (ℓ_H z) (ℓ_H z) on Ω
  have hnorm_eq : ∀ z ∈ Ω, bilinForm4 (g z) (ℓ_H z) (ℓ_H z) = gradNormSq4 g f_H z := by
    intro z hz
    have hLz := hData.vacuum.lorentzian z hz
    rw [bilinForm4_lorentzGrad4_left_gnj hLz.isSymm hLz.det_neg.ne (ℓ_H z)]
    dsimp only [ℓ_H, lorentzGrad4, gradNormSq4]
    simp only [WithLp.equiv_symm_apply]
    have hginv_symm : ∀ μ ν : Fin 4, (g z)⁻¹ ν μ = (g z)⁻¹ μ ν := fun μ ν => by
      have hs := hLz.isSymm.inv
      simpa [Matrix.transpose_apply] using congr_fun (congr_fun hs μ) ν
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
    rw [hginv_symm μ ν]; ring
  have hφ_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun z => bilinForm4 (g z) (ℓ_H z) (ℓ_H z)) Ω := by
    unfold bilinForm4
    refine ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ => ?_
    exact ((hData.vacuum.smooth μ ν).mul
      ((contDiffOn_const (c := EuclideanSpace.proj (𝕜 := ℝ) μ)).clm_apply hℓ_sm)).mul
      ((contDiffOn_const (c := EuclideanSpace.proj (𝕜 := ℝ) ν)).clm_apply hℓ_sm)
  have hφ_d : DifferentiableAt ℝ (fun z => bilinForm4 (g z) (ℓ_H z) (ℓ_H z)) x :=
    (hφ_sm.contDiffAt (hOpen.mem_nhds hx_Ω)).differentiableAt (by simp)
  have horth : ∀ v : Vec4, (∑ μ : Fin 4, pderiv4 μ f_H x * v μ = 0) →
      bilinForm4 (g x) (covDerivAlongVec4 g v ℓ_H x) (ℓ_H x) = 0 := by
    intro v hv
    have hf0 := fderiv_eq_zero_of_zero_on_horizon_and_orthog hData hx hφ_d (W := Ω)
      (hOpen.mem_nhds hx_Ω)
      (fun z hz => by rw [hnorm_eq z hz.2]; exact hData.fH_null z hz.1) hv
    rw [fderiv_bilinForm4_eq_covDerivAlongVec4 hOpen hData.vacuum.smooth hSymm hdet_g
      hx_Ω hℓ_d hℓ_d v,
      bilinForm4_symm hLor_x.isSymm (ℓ_H x) (covDerivAlongVec4 g v ℓ_H x)] at hf0
    linarith
  refine ⟨horth, ?_⟩
  intro L₀ hL₀_ne
  let denom := ∑ μ : Fin 4, pderiv4 μ f_H x * L₀ μ
  let κ_x := bilinForm4 (g x) (covDerivVec4 g ℓ_H ℓ_H x) L₀ / denom
  let Δ := covDerivVec4 g ℓ_H ℓ_H x - κ_x • ℓ_H x
  have hpair_zero : ∀ v : Vec4, bilinForm4 (g x) Δ v = 0 := by
    intro v
    let c_v := (∑ μ : Fin 4, pderiv4 μ f_H x * v μ) / denom
    let v' := v - c_v • L₀
    have hv'_orth : ∑ μ : Fin 4, pderiv4 μ f_H x * v' μ = 0 := by
      dsimp only [v']
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      calc ∑ μ : Fin 4, pderiv4 μ f_H x * (v μ - c_v * L₀ μ)
          = (∑ μ : Fin 4, pderiv4 μ f_H x * v μ) - c_v * denom := by
            dsimp only [denom]; simp only [Fin.sum_univ_four]; ring
        _ = 0 := by dsimp only [c_v]; rw [div_mul_cancel₀ _ hL₀_ne, sub_self]
    have hΔ_v' : bilinForm4 (g x) Δ v' = 0 := by
      dsimp only [Δ, covDerivVec4]
      rw [bilinForm4_sub_left, bilinForm4_smul_left,
          bilinForm4_covDerivAlongVec4_lorentzGrad4_symm hOpen hData.vacuum.smooth hData.smooth_fH
            hSymm hdet_g hx_Ω (ℓ_H x) v',
          horth v' hv'_orth,
          bilinForm4_lorentzGrad4_left_gnj hLor_x.isSymm hLor_x.det_neg.ne v', hv'_orth]
      ring
    have hΔ_L0 : bilinForm4 (g x) Δ L₀ = 0 := by
      dsimp only [Δ]
      rw [bilinForm4_sub_left, bilinForm4_smul_left,
          bilinForm4_lorentzGrad4_left_gnj hLor_x.isSymm hLor_x.det_neg.ne L₀]
      dsimp only [κ_x, denom]
      rw [div_mul_cancel₀ _ hL₀_ne, sub_self]
    have hv_eq : v = v' + c_v • L₀ := by dsimp only [v']; abel
    rw [hv_eq, bilinForm4_symm hLor_x.isSymm, bilinForm4_add_left, bilinForm4_smul_left,
        bilinForm4_symm hLor_x.isSymm v' Δ, hΔ_v',
        bilinForm4_symm hLor_x.isSymm L₀ Δ, hΔ_L0]
    ring
  have hmul0 : (g x).mulVec (fun ν => Δ ν) = 0 := by
    ext μ
    have hb : bilinForm4 (g x) Δ (basisVec4 μ) = 0 := hpair_zero (basisVec4 μ)
    rw [bilinForm4_symm hLor_x.isSymm] at hb
    unfold bilinForm4 at hb
    dsimp only [Matrix.mulVec, dotProduct]
    fin_cases μ <;> simpa [Fin.sum_univ_four, basisVec4, EuclideanSpace.single] using hb
  have hinv_mul := congr_arg (fun w => ((g x)⁻¹).mulVec w) hmul0
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hLor_x.det_neg.ne),
    Matrix.one_mulVec, Matrix.mulVec_zero] at hinv_mul
  have hΔ0 : Δ = 0 := by ext ν; exact congr_fun hinv_mul ν
  exact sub_eq_zero.mp hΔ0

/-- Inverse metric formula, vector expansion, and pure-vacuum null-null Riemann trace identity in a
null-orthonormal frame `(E₁, E₂, ℓ₀, L₀)` (`0 sorry`). -/
lemma null_orthonormal_frame_inv_metric_and_ricci_null
    {Ω : Set Vec4} {g : Sym2Field4} (hVac : SatisfiesEinsteinVacuum4 g Ω)
    {p₀ : Vec4} (hp₀ : p₀ ∈ Ω)
    {E₁ E₂ ℓ₀ L₀ : Vec4}
    (hE1 : quadForm4 (g p₀) E₁ = 1)
    (hE2 : quadForm4 (g p₀) E₂ = 1)
    (hE12 : bilinForm4 (g p₀) E₁ E₂ = 0)
    (hℓ : quadForm4 (g p₀) ℓ₀ = 0)
    (hL : quadForm4 (g p₀) L₀ = 0)
    (hℓL : bilinForm4 (g p₀) ℓ₀ L₀ = 1)
    (hℓ1 : bilinForm4 (g p₀) ℓ₀ E₁ = 0)
    (hℓ2 : bilinForm4 (g p₀) ℓ₀ E₂ = 0)
    (hL1 : bilinForm4 (g p₀) L₀ E₁ = 0)
    (hL2 : bilinForm4 (g p₀) L₀ E₂ = 0) :
    (∀ μ ν : Fin 4,
      (g p₀)⁻¹ μ ν = E₁ μ * E₁ ν + E₂ μ * E₂ ν + ℓ₀ μ * L₀ ν + L₀ μ * ℓ₀ ν) ∧
    (∀ w : Vec4,
      w = bilinForm4 (g p₀) w E₁ • E₁ + bilinForm4 (g p₀) w E₂ • E₂ +
          bilinForm4 (g p₀) w L₀ • ℓ₀ + bilinForm4 (g p₀) w ℓ₀ • L₀) ∧
    ((∑ τ : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
        riemannLow4 g p₀ τ ρ μ ν * E₁ τ * ℓ₀ ρ * ℓ₀ μ * E₁ ν) +
     (∑ τ : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
        riemannLow4 g p₀ τ ρ μ ν * E₂ τ * ℓ₀ ρ * ℓ₀ μ * E₂ ν) = 0) := by
  have hLor := hVac.lorentzian p₀ hp₀
  let cols : Fin 4 → Vec4 := ![E₁, E₂, ℓ₀, L₀]
  let B : Matrix (Fin 4) (Fin 4) ℝ := fun μ j => cols j μ
  let J_gram : Matrix (Fin 4) (Fin 4) ℝ :=
    !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 0, 1; 0, 0, 1, 0]
  have hJ_sq : J_gram * J_gram = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [J_gram, Matrix.mul_apply, Fin.sum_univ_four]
  have hGram : B.transpose * g p₀ * B = J_gram := by
    ext i j
    have hentry : (B.transpose * g p₀ * B) i j = bilinForm4 (g p₀) (cols i) (cols j) := by
      change ∑ a : Fin 4, (∑ b : Fin 4, B.transpose i b * g p₀ b a) * B a j =
        bilinForm4 (g p₀) (cols i) (cols j)
      simp only [Matrix.transpose_apply]
      unfold bilinForm4
      dsimp only [B]
      simp only [Fin.sum_univ_four]; ring
    rw [hentry]
    fin_cases i <;> fin_cases j
    · exact hE1
    · exact hE12
    · dsimp only [cols]; rw [bilinForm4_symm hLor.isSymm]; exact hℓ1
    · dsimp only [cols]; rw [bilinForm4_symm hLor.isSymm]; exact hL1
    · dsimp only [cols]; rw [bilinForm4_symm hLor.isSymm]; exact hE12
    · exact hE2
    · dsimp only [cols]; rw [bilinForm4_symm hLor.isSymm]; exact hℓ2
    · dsimp only [cols]; rw [bilinForm4_symm hLor.isSymm]; exact hL2
    · exact hℓ1
    · exact hℓ2
    · exact hℓ
    · exact hℓL
    · exact hL1
    · exact hL2
    · dsimp only [cols]; rw [bilinForm4_symm hLor.isSymm]; exact hℓL
    · exact hL
  have hJ_det : J_gram.det = -1 := by
    rw [Matrix.det_succ_row_zero]
    simp only [Fin.sum_univ_four, Fin.succAbove_zero, Matrix.det_fin_three]
    norm_num [J_gram]
  have hB_det_ne : B.det ≠ 0 := by
    intro h0
    have hd := congr_arg Matrix.det hGram
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, h0, zero_mul, zero_mul, hJ_det] at hd
    norm_num at hd
  have hBt_det_ne : B.transpose.det ≠ 0 := by rwa [Matrix.det_transpose]
  let M_inv : Matrix (Fin 4) (Fin 4) ℝ := B * J_gram * B.transpose
  have hM_entry : ∀ μ ν : Fin 4,
      M_inv μ ν = E₁ μ * E₁ ν + E₂ μ * E₂ ν + ℓ₀ μ * L₀ ν + L₀ μ * ℓ₀ ν := by
    intro μ ν
    change ∑ a : Fin 4, (∑ b : Fin 4, cols b μ * J_gram b a) * cols a ν = _
    simp only [Fin.sum_univ_four, J_gram, cols]
    norm_num
    ring
  have hg_mul_M : g p₀ * M_inv = 1 := by
    have h1 : B.transpose * (g p₀ * M_inv) = B.transpose := by
      dsimp only [M_inv]
      calc B.transpose * (g p₀ * (B * J_gram * B.transpose))
          = ((B.transpose * g p₀ * B) * J_gram) * B.transpose := by
            simp only [Matrix.mul_assoc]
        _ = (1 : Matrix (Fin 4) (Fin 4) ℝ) * B.transpose := by rw [hGram, hJ_sq]
        _ = B.transpose := Matrix.one_mul _
    calc g p₀ * M_inv
        = ((B.transpose)⁻¹ * B.transpose) * (g p₀ * M_inv) := by
          rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hBt_det_ne), Matrix.one_mul]
      _ = (B.transpose)⁻¹ * (B.transpose * (g p₀ * M_inv)) := by rw [Matrix.mul_assoc]
      _ = (B.transpose)⁻¹ * B.transpose := by rw [h1]
      _ = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hBt_det_ne)
  have hinv_eq : (g p₀)⁻¹ = M_inv := by
    calc (g p₀)⁻¹ = (g p₀)⁻¹ * (g p₀ * M_inv) := by rw [hg_mul_M, Matrix.mul_one]
      _ = ((g p₀)⁻¹ * g p₀) * M_inv := by rw [← Matrix.mul_assoc]
      _ = M_inv := by
          rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hLor.det_neg.ne), Matrix.one_mul]
  have hinv_entry : ∀ μ ν : Fin 4,
      (g p₀)⁻¹ μ ν = E₁ μ * E₁ ν + E₂ μ * E₂ ν + ℓ₀ μ * L₀ ν + L₀ μ * ℓ₀ ν := by
    intro μ ν; rw [hinv_eq, hM_entry]
  have hw_decomp : ∀ w : Vec4,
      w = bilinForm4 (g p₀) w E₁ • E₁ + bilinForm4 (g p₀) w E₂ • E₂ +
          bilinForm4 (g p₀) w L₀ • ℓ₀ + bilinForm4 (g p₀) w ℓ₀ • L₀ := by
    intro w
    have hM_mul_g : M_inv * g p₀ = 1 := by
      rw [← hinv_eq]
      exact Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hLor.det_neg.ne)
    ext μ
    have hw_id : w μ = ∑ ν : Fin 4, (M_inv * g p₀) μ ν * w ν := by
      rw [hM_mul_g]; simp [Matrix.one_apply]
    have hgs : ∀ a b : Fin 4, g p₀ a b = g p₀ b a := fun a b => by
      simpa [Matrix.transpose_apply] using congr_fun (congr_fun hLor.isSymm b) a
    conv_lhs => rw [hw_id]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.mul_apply]
    simp_rw [hM_entry]
    unfold bilinForm4
    simp only [Fin.sum_univ_four]
    simp only [hgs 1 0, hgs 2 0, hgs 3 0, hgs 2 1, hgs 3 1, hgs 3 2]
    ring
  -- Pure-vacuum null-null Ricci contraction
  have hSymm_Ω : ∀ z ∈ Ω, (g z).IsSymm := fun z hz => (hVac.lorentzian z hz).isSymm
  have hdet_Ω : ∀ z ∈ Ω, (g z).det ≠ 0 := fun z hz => (hVac.lorentzian z hz).det_neg.ne
  have hsymm_R := riemann4_algebraic_symmetries hVac.isOpen_domain hVac.smooth hSymm_Ω hdet_Ω hp₀
  have hR_inv : ∀ σ ρ μ ν : Fin 4,
      riemann4 g p₀ σ ρ μ ν = ∑ τ : Fin 4, (g p₀)⁻¹ σ τ * riemannLow4 g p₀ τ ρ μ ν := by
    intro σ ρ μ ν
    unfold riemannLow4
    have hmul_inv : (g p₀)⁻¹ * g p₀ = 1 :=
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hLor.det_neg.ne)
    calc riemann4 g p₀ σ ρ μ ν
        = ∑ lam : Fin 4, ((g p₀)⁻¹ * g p₀) σ lam * riemann4 g p₀ lam ρ μ ν := by
          rw [hmul_inv]; simp [Matrix.one_apply]
      _ = ∑ τ : Fin 4, (g p₀)⁻¹ σ τ * ∑ lam : Fin 4, g p₀ τ lam * riemann4 g p₀ lam ρ μ ν := by
          simp only [Matrix.mul_apply, Fin.sum_univ_four]; ring
  have hric0 : ∑ ρ : Fin 4, ∑ ν : Fin 4, ricci4 g p₀ ρ ν * ℓ₀ ρ * ℓ₀ ν = 0 := by
    convert Finset.sum_const_zero with ρ _
    convert Finset.sum_const_zero with ν _
    rw [hVac.ricci_zero p₀ hp₀ ρ ν, zero_mul, zero_mul]
  unfold ricci4 at hric0
  simp_rw [hR_inv, hinv_entry] at hric0
  -- Null contractions vanish by skew-symmetry of R_{τρσν}
  have hnull_last :
      ∑ ρ : Fin 4, ∑ ν : Fin 4, ∑ σ : Fin 4, ∑ τ : Fin 4,
        ℓ₀ σ * L₀ τ * riemannLow4 g p₀ τ ρ σ ν * ℓ₀ ρ * ℓ₀ ν = 0 := by
    convert Finset.sum_const_zero with ρ _
    have hinner :
        (∑ ν : Fin 4, ∑ σ : Fin 4, ∑ τ : Fin 4,
          ℓ₀ σ * L₀ τ * riemannLow4 g p₀ τ ρ σ ν * ℓ₀ ρ * ℓ₀ ν) =
        -(∑ ν : Fin 4, ∑ σ : Fin 4, ∑ τ : Fin 4,
          ℓ₀ σ * L₀ τ * riemannLow4 g p₀ τ ρ σ ν * ℓ₀ ρ * ℓ₀ ν) := by
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [hsymm_R.2.1 τ ρ ν σ]; ring
    linarith
  have hnull_first :
      ∑ ρ : Fin 4, ∑ ν : Fin 4, ∑ σ : Fin 4, ∑ τ : Fin 4,
        L₀ σ * ℓ₀ τ * riemannLow4 g p₀ τ ρ σ ν * ℓ₀ ρ * ℓ₀ ν = 0 := by
    have hcomm1 :
        (∑ ρ : Fin 4, ∑ ν : Fin 4, ∑ σ : Fin 4, ∑ τ : Fin 4,
          L₀ σ * ℓ₀ τ * riemannLow4 g p₀ τ ρ σ ν * ℓ₀ ρ * ℓ₀ ν) =
        (∑ ν : Fin 4, ∑ σ : Fin 4, ∑ ρ : Fin 4, ∑ τ : Fin 4,
          L₀ σ * ℓ₀ τ * riemannLow4 g p₀ τ ρ σ ν * ℓ₀ ρ * ℓ₀ ν) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [Finset.sum_comm]
    rw [hcomm1]
    convert Finset.sum_const_zero with ν _
    convert Finset.sum_const_zero with σ _
    have hinner :
        (∑ ρ : Fin 4, ∑ τ : Fin 4,
          L₀ σ * ℓ₀ τ * riemannLow4 g p₀ τ ρ σ ν * ℓ₀ ρ * ℓ₀ ν) =
        -(∑ ρ : Fin 4, ∑ τ : Fin 4,
          L₀ σ * ℓ₀ τ * riemannLow4 g p₀ τ ρ σ ν * ℓ₀ ρ * ℓ₀ ν) := by
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [hsymm_R.2.2.1 ρ τ σ ν]; ring
    linarith
  have hE_sign : ∀ (E : Vec4),
      (∑ τ : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
        riemannLow4 g p₀ τ ρ μ ν * E τ * ℓ₀ ρ * ℓ₀ μ * E ν) =
      -(∑ ρ : Fin 4, ∑ ν : Fin 4, ∑ σ : Fin 4, ∑ τ : Fin 4,
        E σ * E τ * riemannLow4 g p₀ τ ρ σ ν * ℓ₀ ρ * ℓ₀ ν) := by
    intro E
    have hreord :
        (∑ ρ : Fin 4, ∑ ν : Fin 4, ∑ σ : Fin 4, ∑ τ : Fin 4,
          E σ * E τ * riemannLow4 g p₀ τ ρ σ ν * ℓ₀ ρ * ℓ₀ ν) =
        (∑ τ : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
          E ν * E τ * riemannLow4 g p₀ τ ρ ν μ * ℓ₀ ρ * ℓ₀ μ) := by
      have hc1 : ∀ ρ : Fin 4,
          (∑ ν : Fin 4, ∑ σ : Fin 4, ∑ τ : Fin 4,
            E σ * E τ * riemannLow4 g p₀ τ ρ σ ν * ℓ₀ ρ * ℓ₀ ν) =
          (∑ τ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
            E ν * E τ * riemannLow4 g p₀ τ ρ ν μ * ℓ₀ ρ * ℓ₀ μ) := by
        intro ρ
        have ha : ∀ μ : Fin 4,
            (∑ σ : Fin 4, ∑ τ : Fin 4,
              E σ * E τ * riemannLow4 g p₀ τ ρ σ μ * ℓ₀ ρ * ℓ₀ μ) =
            (∑ τ : Fin 4, ∑ ν : Fin 4,
              E ν * E τ * riemannLow4 g p₀ τ ρ ν μ * ℓ₀ ρ * ℓ₀ μ) :=
          fun _ => Finset.sum_comm
        simp_rw [ha]
        exact Finset.sum_comm
      simp_rw [hc1]
      exact Finset.sum_comm
    rw [hreord, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [hsymm_R.2.1 τ ρ ν μ]; ring
  have hsplit :
      (∑ ρ : Fin 4, ∑ ν : Fin 4,
        (∑ σ : Fin 4, ∑ τ : Fin 4,
          (E₁ σ * E₁ τ + E₂ σ * E₂ τ + ℓ₀ σ * L₀ τ + L₀ σ * ℓ₀ τ) *
            riemannLow4 g p₀ τ ρ σ ν) * ℓ₀ ρ * ℓ₀ ν) =
      (∑ ρ : Fin 4, ∑ ν : Fin 4, ∑ σ : Fin 4, ∑ τ : Fin 4,
        E₁ σ * E₁ τ * riemannLow4 g p₀ τ ρ σ ν * ℓ₀ ρ * ℓ₀ ν) +
      (∑ ρ : Fin 4, ∑ ν : Fin 4, ∑ σ : Fin 4, ∑ τ : Fin 4,
        E₂ σ * E₂ τ * riemannLow4 g p₀ τ ρ σ ν * ℓ₀ ρ * ℓ₀ ν) +
      (∑ ρ : Fin 4, ∑ ν : Fin 4, ∑ σ : Fin 4, ∑ τ : Fin 4,
        ℓ₀ σ * L₀ τ * riemannLow4 g p₀ τ ρ σ ν * ℓ₀ ρ * ℓ₀ ν) +
      (∑ ρ : Fin 4, ∑ ν : Fin 4, ∑ σ : Fin 4, ∑ τ : Fin 4,
        L₀ σ * ℓ₀ τ * riemannLow4 g p₀ τ ρ σ ν * ℓ₀ ρ * ℓ₀ ν) := by
    simp_rw [Finset.sum_mul, add_mul, Finset.sum_add_distrib]
  refine ⟨hinv_entry, hw_decomp, ?_⟩
  rw [hE_sign E₁, hE_sign E₂]
  rw [hsplit, hnull_last, hnull_first] at hric0
  linarith

/-- Vanishing of the unnormalized screen expansion numerator
`G₂₂ B₁₁ + G₁₁ B₂₂ - 2 G₁₂ B₁₂ = 0` at every horizon point `x ∈ H` for any two tangent vectors
`Y₁, Y₂ ∈ ker(df_H(x))` (`0 sorry`). -/
lemma horizon_expansion_numerator_zero_on_horizon
    {g : Sym2Field4} {T : VecField4} {ΦT : ℝ → Vec4 → Vec4}
    {Ω H : Set Vec4} {f_H : Vec4 → ℝ} {ι : Vec3 → Vec4}
    (hData : RotatingMeanDegenerateHorizonData4 g T ΦT Ω H f_H ι)
    {x : Vec4} (hx : x ∈ H)
    {Y₁ Y₂ : Vec4}
    (hY₁ : ∑ μ : Fin 4, pderiv4 μ f_H x * Y₁ μ = 0)
    (hY₂ : ∑ μ : Fin 4, pderiv4 μ f_H x * Y₂ μ = 0) :
    let ℓ_H := lorentzGrad4 g f_H
    let G11 := quadForm4 (g x) Y₁
    let G22 := quadForm4 (g x) Y₂
    let G12 := bilinForm4 (g x) Y₁ Y₂
    let B11 := bilinForm4 (g x) (covDerivAlongVec4 g Y₁ ℓ_H x) Y₁
    let B22 := bilinForm4 (g x) (covDerivAlongVec4 g Y₂ ℓ_H x) Y₂
    let B12 := bilinForm4 (g x) (covDerivAlongVec4 g Y₁ ℓ_H x) Y₂
    G22 * B11 + G11 * B22 - 2 * G12 * B12 = 0 := by
  intro ℓ_H G11 G22 G12 B11 B22 B12
  have hOpen := hData.vacuum.isOpen_domain
  have hx_Ω : x ∈ Ω := by rw [hData.horizon_def] at hx; exact hx.1
  have hLor_x := hData.vacuum.lorentzian x hx_Ω
  have hSymm : ∀ z ∈ Ω, (g z).IsSymm := fun z hz => (hData.vacuum.lorentzian z hz).isSymm
  have hdet_g : ∀ z ∈ Ω, (g z).det ≠ 0 := fun z hz => (hData.vacuum.lorentzian z hz).det_neg.ne
  have hx_sl : x ∈ {p : Vec4 | ∃ s : ℝ, ∃ q ∈ unitSphere2, ΦT s (ι q) = p} := by
    rwa [← hData.horizon_slicing]
  rcases hx_sl with ⟨s, q, hq, hΦ_eq⟩
  have hq_Ω : ι q ∈ Ω := hData.section_mapsTo_domain hq
  rcases exists_section_orthonormal_frame hData hq with
    ⟨e₁, e₂, hqe₁, hqe₂, hn₁, hn₂, h₁₂⟩
  rcases exists_horizon_null_orthonormal_frame hData s hq hqe₁ hqe₂ hn₁ hn₂ h₁₂ with
    ⟨L₀, hE1, hE2, hE12, hℓ_null, hL_null, hℓL, hℓ1, hℓ2, hL1, hL2, _⟩
  let E₁ := fderiv ℝ (ΦT s) (ι q) (fderiv ℝ ι q e₁)
  let E₂ := fderiv ℝ (ΦT s) (ι q) (fderiv ℝ ι q e₂)
  change quadForm4 (g (ΦT s (ι q))) E₁ = 1 at hE1
  change quadForm4 (g (ΦT s (ι q))) E₂ = 1 at hE2
  change bilinForm4 (g (ΦT s (ι q))) E₁ E₂ = 0 at hE12
  change quadForm4 (g (ΦT s (ι q))) (ℓ_H (ΦT s (ι q))) = 0 at hℓ_null
  change quadForm4 (g (ΦT s (ι q))) L₀ = 0 at hL_null
  change bilinForm4 (g (ΦT s (ι q))) (ℓ_H (ΦT s (ι q))) L₀ = 1 at hℓL
  change bilinForm4 (g (ΦT s (ι q))) (ℓ_H (ΦT s (ι q))) E₁ = 0 at hℓ1
  change bilinForm4 (g (ΦT s (ι q))) (ℓ_H (ΦT s (ι q))) E₂ = 0 at hℓ2
  change bilinForm4 (g (ΦT s (ι q))) L₀ E₁ = 0 at hL1
  change bilinForm4 (g (ΦT s (ι q))) L₀ E₂ = 0 at hL2
  rw [hΦ_eq] at hE1 hE2 hE12 hℓ_null hL_null hℓL hℓ1 hℓ2 hL1 hL2
  -- Orthonormal trace b11 + b22 = 0 at x by stationary_flow_preserves_hessian_lorentzGrad_fH + non_expanding
  let b11 := bilinForm4 (g x) (covDerivAlongVec4 g E₁ ℓ_H x) E₁
  let b22 := bilinForm4 (g x) (covDerivAlongVec4 g E₂ ℓ_H x) E₂
  let b12 := bilinForm4 (g x) (covDerivAlongVec4 g E₁ ℓ_H x) E₂
  have hb_tr : b11 + b22 = 0 := by
    dsimp only [b11, b22, E₁, E₂, ℓ_H]
    rw [← hΦ_eq,
        stationary_flow_preserves_hessian_lorentzGrad_fH hData s hq_Ω,
        stationary_flow_preserves_hessian_lorentzGrad_fH hData s hq_Ω]
    exact hData.non_expanding q hq (fderiv ℝ ι q e₁) (fderiv ℝ ι q e₂)
      ⟨e₁, hqe₁, rfl⟩ ⟨e₂, hqe₂, rfl⟩ hn₁ hn₂ h₁₂
  have hb_symm : bilinForm4 (g x) (covDerivAlongVec4 g E₂ ℓ_H x) E₁ = b12 :=
    bilinForm4_covDerivAlongVec4_lorentzGrad4_symm hOpen hData.vacuum.smooth hData.smooth_fH
      hSymm hdet_g hx_Ω E₂ E₁
  -- Decompose Y₁ and Y₂ in (E₁, E₂, ℓ_H x, L₀)
  have hdecomp := (null_orthonormal_frame_inv_metric_and_ricci_null hData.vacuum hx_Ω
    hE1 hE2 hE12 hℓ_null hL_null hℓL hℓ1 hℓ2 hL1 hL2).2.1
  have hY1_ℓ : bilinForm4 (g x) Y₁ (ℓ_H x) = 0 := by
    rw [bilinForm4_symm hLor_x.isSymm,
        bilinForm4_lorentzGrad4_left_gnj hLor_x.isSymm hLor_x.det_neg.ne Y₁, hY₁]
  have hY2_ℓ : bilinForm4 (g x) Y₂ (ℓ_H x) = 0 := by
    rw [bilinForm4_symm hLor_x.isSymm,
        bilinForm4_lorentzGrad4_left_gnj hLor_x.isSymm hLor_x.det_neg.ne Y₂, hY₂]
  let c11 := bilinForm4 (g x) Y₁ E₁
  let c12 := bilinForm4 (g x) Y₁ E₂
  let c10 := bilinForm4 (g x) Y₁ L₀
  let c21 := bilinForm4 (g x) Y₂ E₁
  let c22 := bilinForm4 (g x) Y₂ E₂
  let c20 := bilinForm4 (g x) Y₂ L₀
  have hY1_eq : Y₁ = c11 • E₁ + c12 • E₂ + c10 • ℓ_H x := by
    have hd := hdecomp Y₁
    rw [hY1_ℓ, zero_smul, add_zero] at hd
    exact hd
  have hY2_eq : Y₂ = c21 • E₁ + c22 • E₂ + c20 • ℓ_H x := by
    have hd := hdecomp Y₂
    rw [hY2_ℓ, zero_smul, add_zero] at hd
    exact hd
  -- Covariant derivative linearity in direction vector and orthogonality of ∇_{ℓ_H} ℓ_H to E_a, ℓ_H
  have horth_hess := (horizon_lorentzGrad_geodesic_and_orthog_hessian hData hx).1
  have hdf_E1 : ∑ μ : Fin 4, pderiv4 μ f_H x * E₁ μ = 0 := by
    rw [← bilinForm4_lorentzGrad4_left_gnj hLor_x.isSymm hLor_x.det_neg.ne E₁]; exact hℓ1
  have hdf_E2 : ∑ μ : Fin 4, pderiv4 μ f_H x * E₂ μ = 0 := by
    rw [← bilinForm4_lorentzGrad4_left_gnj hLor_x.isSymm hLor_x.det_neg.ne E₂]; exact hℓ2
  have hdf_ℓ : ∑ μ : Fin 4, pderiv4 μ f_H x * (ℓ_H x) μ = 0 := by
    rw [← bilinForm4_lorentzGrad4_left_gnj hLor_x.isSymm hLor_x.det_neg.ne (ℓ_H x)]; exact hℓ_null
  have hB_lin : ∀ (a₁ a₂ a₀ d₁ d₂ d₀ : ℝ),
      bilinForm4 (g x) (covDerivAlongVec4 g (a₁ • E₁ + a₂ • E₂ + a₀ • ℓ_H x) ℓ_H x)
        (d₁ • E₁ + d₂ • E₂ + d₀ • ℓ_H x) =
        a₁ * d₁ * b11 + (a₁ * d₂ + a₂ * d₁) * b12 + a₂ * d₂ * b22 := by
    intro a₁ a₂ a₀ d₁ d₂ d₀
    have hcov_lin :
        covDerivAlongVec4 g (a₁ • E₁ + a₂ • E₂ + a₀ • ℓ_H x) ℓ_H x =
          a₁ • covDerivAlongVec4 g E₁ ℓ_H x + a₂ • covDerivAlongVec4 g E₂ ℓ_H x +
          a₀ • covDerivAlongVec4 g (ℓ_H x) ℓ_H x := by
      ext σ
      unfold covDerivAlongVec4
      simp only [WithLp.equiv_symm_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        Fin.sum_univ_four]
      ring
    have h_ell_E1 : bilinForm4 (g x) (covDerivAlongVec4 g (ℓ_H x) ℓ_H x) E₁ = 0 := by
      rw [bilinForm4_covDerivAlongVec4_lorentzGrad4_symm hOpen hData.vacuum.smooth hData.smooth_fH
        hSymm hdet_g hx_Ω (ℓ_H x) E₁]
      exact horth_hess E₁ hdf_E1
    have h_ell_E2 : bilinForm4 (g x) (covDerivAlongVec4 g (ℓ_H x) ℓ_H x) E₂ = 0 := by
      rw [bilinForm4_covDerivAlongVec4_lorentzGrad4_symm hOpen hData.vacuum.smooth hData.smooth_fH
        hSymm hdet_g hx_Ω (ℓ_H x) E₂]
      exact horth_hess E₂ hdf_E2
    have h_E1_ell : bilinForm4 (g x) (covDerivAlongVec4 g E₁ ℓ_H x) (ℓ_H x) = 0 :=
      horth_hess E₁ hdf_E1
    have h_E2_ell : bilinForm4 (g x) (covDerivAlongVec4 g E₂ ℓ_H x) (ℓ_H x) = 0 :=
      horth_hess E₂ hdf_E2
    have h_ell_ell : bilinForm4 (g x) (covDerivAlongVec4 g (ℓ_H x) ℓ_H x) (ℓ_H x) = 0 :=
      horth_hess (ℓ_H x) hdf_ℓ
    rw [hcov_lin]
    simp only [bilinForm4_add_left, bilinForm4_smul_left]
    have hr : ∀ V : Vec4,
        bilinForm4 (g x) V (d₁ • E₁ + d₂ • E₂ + d₀ • ℓ_H x) =
          d₁ * bilinForm4 (g x) V E₁ + d₂ * bilinForm4 (g x) V E₂ +
          d₀ * bilinForm4 (g x) V (ℓ_H x) := by
      intro V
      rw [bilinForm4_symm hLor_x.isSymm, bilinForm4_add_left, bilinForm4_add_left,
          bilinForm4_smul_left, bilinForm4_smul_left, bilinForm4_smul_left,
          bilinForm4_symm hLor_x.isSymm E₁ V,
          bilinForm4_symm hLor_x.isSymm E₂ V,
          bilinForm4_symm hLor_x.isSymm (ℓ_H x) V]
    rw [hr, hr, hr, hb_symm, h_ell_E1, h_ell_E2, h_E1_ell, h_E2_ell, h_ell_ell]
    dsimp only [b11, b22, b12]
    ring
  have hG_lin : ∀ (a₁ a₂ a₀ d₁ d₂ d₀ : ℝ),
      bilinForm4 (g x) (a₁ • E₁ + a₂ • E₂ + a₀ • ℓ_H x) (d₁ • E₁ + d₂ • E₂ + d₀ • ℓ_H x) =
        a₁ * d₁ + a₂ * d₂ := by
    intro a₁ a₂ a₀ d₁ d₂ d₀
    simp only [bilinForm4_add_left, bilinForm4_smul_left]
    have hr : ∀ V : Vec4,
        bilinForm4 (g x) V (d₁ • E₁ + d₂ • E₂ + d₀ • ℓ_H x) =
          d₁ * bilinForm4 (g x) V E₁ + d₂ * bilinForm4 (g x) V E₂ +
          d₀ * bilinForm4 (g x) V (ℓ_H x) := by
      intro V
      rw [bilinForm4_symm hLor_x.isSymm, bilinForm4_add_left, bilinForm4_add_left,
          bilinForm4_smul_left, bilinForm4_smul_left, bilinForm4_smul_left,
          bilinForm4_symm hLor_x.isSymm E₁ V,
          bilinForm4_symm hLor_x.isSymm E₂ V,
          bilinForm4_symm hLor_x.isSymm (ℓ_H x) V]
    rw [hr, hr, hr,
        show bilinForm4 (g x) E₁ E₁ = 1 from hE1,
        show bilinForm4 (g x) E₂ E₂ = 1 from hE2,
        hE12,
        show bilinForm4 (g x) E₂ E₁ = 0 by rw [bilinForm4_symm hLor_x.isSymm, hE12],
        show bilinForm4 (g x) E₁ (ℓ_H x) = 0 by rw [bilinForm4_symm hLor_x.isSymm, hℓ1],
        show bilinForm4 (g x) E₂ (ℓ_H x) = 0 by rw [bilinForm4_symm hLor_x.isSymm, hℓ2],
        hℓ1, hℓ2,
        show bilinForm4 (g x) (ℓ_H x) (ℓ_H x) = 0 from hℓ_null]
    ring
  have hG11 : G11 = c11 * c11 + c12 * c12 := by
    dsimp only [G11, quadForm4]; conv_lhs => rw [hY1_eq]; exact hG_lin c11 c12 c10 c11 c12 c10
  have hG22 : G22 = c21 * c21 + c22 * c22 := by
    dsimp only [G22, quadForm4]; conv_lhs => rw [hY2_eq]; exact hG_lin c21 c22 c20 c21 c22 c20
  have hG12 : G12 = c11 * c21 + c12 * c22 := by
    dsimp only [G12]; conv_lhs => rw [hY1_eq, hY2_eq]; exact hG_lin c11 c12 c10 c21 c22 c20
  have hB11 : B11 = c11 * c11 * b11 + (c11 * c12 + c12 * c11) * b12 + c12 * c12 * b22 := by
    dsimp only [B11]; conv_lhs => rw [hY1_eq]; exact hB_lin c11 c12 c10 c11 c12 c10
  have hB22 : B22 = c21 * c21 * b11 + (c21 * c22 + c22 * c21) * b12 + c22 * c22 * b22 := by
    dsimp only [B22]; conv_lhs => rw [hY2_eq]; exact hB_lin c21 c22 c20 c21 c22 c20
  have hB12 : B12 = c11 * c21 * b11 + (c11 * c22 + c12 * c21) * b12 + c12 * c22 * b22 := by
    dsimp only [B12]; conv_lhs => rw [hY1_eq, hY2_eq]; exact hB_lin c11 c12 c10 c21 c22 c20
  rw [hG11, hG22, hG12, hB11, hB22, hB12]
  linear_combination (c11 * c22 - c12 * c21) ^ 2 * hb_tr


/-- Euclidean cross product `a × b` on `Vec3`. -/
def crossVec3 (a b : Vec3) : Vec3 :=
  mkVec3 (a 1 * b 2 - a 2 * b 1) (a 2 * b 0 - a 0 * b 2) (a 0 * b 1 - a 1 * b 0)

lemma tangent_vec3_mem_span_of_lin_indep
    {q₀ e₁ e₂ u : Vec3} (hq₀ : q₀ ∈ unitSphere2)
    (hqe₁ : @inner ℝ Vec3 _ q₀ e₁ = 0)
    (hqe₂ : @inner ℝ Vec3 _ q₀ e₂ = 0)
    (hqu : @inner ℝ Vec3 _ q₀ u = 0)
    (hindep : ∀ a₁ a₂ : ℝ, a₁ • e₁ + a₂ • e₂ = 0 → a₁ = 0 ∧ a₂ = 0) :
    ∃ c₁ c₂ : ℝ, u = c₁ • e₁ + c₂ • e₂ := by
  have hq_sq : @inner ℝ Vec3 _ q₀ q₀ = 1 := by
    have hn : ‖q₀‖ = 1 := hq₀
    rw [real_inner_self_eq_norm_sq, hn]; norm_num
  have hq_norm : (q₀ 0) ^ 2 + (q₀ 1) ^ 2 + (q₀ 2) ^ 2 = 1 := by
    have h1 := hq_sq; rw [vec3_inner_eq_sum] at h1; simp only [Fin.sum_univ_three] at h1; linarith
  have he₁_ne : e₁ ≠ 0 := by
    intro h0; have h := (hindep 1 0 (by rw [h0]; simp)).1; norm_num at h
  let S : ℝ := @inner ℝ Vec3 _ e₁ e₁
  have hS_pos : 0 < S := real_inner_self_pos.mpr he₁_ne
  let w : Vec3 := crossVec3 q₀ e₁
  have hw_sq : @inner ℝ Vec3 _ w w = S := by
    dsimp only [S]
    have hqe1' := hqe₁
    rw [vec3_inner_eq_sum] at hqe1' ⊢
    rw [vec3_inner_eq_sum e₁ e₁]
    simp only [Fin.sum_univ_three, w, crossVec3, mkVec3_zero, mkVec3_one, mkVec3_two] at hqe1' ⊢
    linear_combination ((e₁ 0) ^ 2 + (e₁ 1) ^ 2 + (e₁ 2) ^ 2) * hq_norm -
      (q₀ 0 * e₁ 0 + q₀ 1 * e₁ 1 + q₀ 2 * e₁ 2) * hqe1'
  have hqw : @inner ℝ Vec3 _ q₀ w = 0 := by
    rw [vec3_inner_eq_sum]
    simp only [Fin.sum_univ_three, w, crossVec3, mkVec3_zero, mkVec3_one, mkVec3_two]; ring
  have he₁w : @inner ℝ Vec3 _ e₁ w = 0 := by
    rw [vec3_inner_eq_sum]
    simp only [Fin.sum_univ_three, w, crossVec3, mkVec3_zero, mkVec3_one, mkVec3_two]; ring
  let cols3 : Fin 3 → Vec3 := ![q₀, e₁, w]
  let M₃ : Matrix (Fin 3) (Fin 3) ℝ := fun i j => cols3 j i
  let D_inv : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, S⁻¹, 0; 0, 0, S⁻¹]
  have hGram3 : M₃.transpose * M₃ = !![1, 0, 0; 0, S, 0; 0, 0, S] := by
    ext i j
    have hent : (M₃.transpose * M₃) i j = @inner ℝ Vec3 _ (cols3 i) (cols3 j) := by
      rw [vec3_inner_eq_sum]
      change ∑ k : Fin 3, cols3 i k * cols3 j k = ∑ k : Fin 3, cols3 i k * cols3 j k
      rfl
    rw [hent]
    fin_cases i <;> fin_cases j
    · exact hq_sq
    · exact hqe₁
    · exact hqw
    · rw [real_inner_comm]; exact hqe₁
    · rfl
    · exact he₁w
    · rw [real_inner_comm]; exact hqw
    · rw [real_inner_comm]; exact he₁w
    · exact hw_sq
  have hD_mul : (!![1, 0, 0; 0, S, 0; 0, 0, S] : Matrix (Fin 3) (Fin 3) ℝ) * D_inv = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [D_inv, Matrix.mul_apply, Fin.sum_univ_three, mul_inv_cancel₀ hS_pos.ne']
  have hMt_det_ne : M₃.transpose.det ≠ 0 := by
    intro h0
    have hd := congr_arg Matrix.det hGram3
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_fin_three] at hd
    norm_num at hd
    nlinarith [hS_pos]
  have hM_right_inv : M₃ * (D_inv * M₃.transpose) = 1 := by
    have h1 : M₃.transpose * (M₃ * (D_inv * M₃.transpose)) = M₃.transpose := by
      calc M₃.transpose * (M₃ * (D_inv * M₃.transpose))
          = ((M₃.transpose * M₃) * D_inv) * M₃.transpose := by simp only [Matrix.mul_assoc]
        _ = (1 : Matrix (Fin 3) (Fin 3) ℝ) * M₃.transpose := by rw [hGram3, hD_mul]
        _ = M₃.transpose := Matrix.one_mul _
    calc M₃ * (D_inv * M₃.transpose)
        = ((M₃.transpose)⁻¹ * M₃.transpose) * (M₃ * (D_inv * M₃.transpose)) := by
          rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hMt_det_ne), Matrix.one_mul]
      _ = (M₃.transpose)⁻¹ * (M₃.transpose * (M₃ * (D_inv * M₃.transpose))) := by
          rw [Matrix.mul_assoc]
      _ = 1 := by
          rw [h1, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hMt_det_ne)]
  have hMDM : ∀ i k : Fin 3,
      (M₃ * (D_inv * M₃.transpose)) i k =
        q₀ i * q₀ k + S⁻¹ * e₁ i * e₁ k + S⁻¹ * w i * w k := by
    intro i k
    change ∑ a : Fin 3, cols3 a i * (∑ b : Fin 3, D_inv a b * cols3 b k) = _
    simp only [Fin.sum_univ_three, D_inv, cols3]
    norm_num
    ring
  have horth_decomp : ∀ z : Vec3, @inner ℝ Vec3 _ q₀ z = 0 →
      z = (@inner ℝ Vec3 _ e₁ z / S) • e₁ + (@inner ℝ Vec3 _ w z / S) • w := by
    intro z hqz
    ext i
    have hz_id : z i = ∑ k : Fin 3, (M₃ * (D_inv * M₃.transpose)) i k * z k := by
      rw [hM_right_inv]; simp [Matrix.one_apply]
    conv_lhs => rw [hz_id]
    simp_rw [hMDM]
    rw [vec3_inner_eq_sum] at hqz
    rw [vec3_inner_eq_sum e₁ z, vec3_inner_eq_sum w z]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, div_eq_inv_mul,
      Fin.sum_univ_three] at hqz ⊢
    linear_combination q₀ i * hqz
  have he₂_eq := horth_decomp e₂ hqe₂
  let α₂ := @inner ℝ Vec3 _ e₁ e₂ / S
  let β₂ := @inner ℝ Vec3 _ w e₂ / S
  change e₂ = α₂ • e₁ + β₂ • w at he₂_eq
  have hβ₂_ne : β₂ ≠ 0 := by
    intro h0
    rw [h0, zero_smul, add_zero] at he₂_eq
    have hi := hindep (-α₂) 1 (by rw [he₂_eq]; module)
    norm_num at hi
  have hw_eq : w = β₂⁻¹ • e₂ - (β₂⁻¹ * α₂) • e₁ := by
    calc w = β₂⁻¹ • (β₂ • w) := by rw [smul_smul, inv_mul_cancel₀ hβ₂_ne, one_smul]
      _ = β₂⁻¹ • (e₂ - α₂ • e₁) := by
          congr 1; rw [he₂_eq]; abel
      _ = β₂⁻¹ • e₂ - (β₂⁻¹ * α₂) • e₁ := by rw [smul_sub, smul_smul]
  have hu_eq := horth_decomp u hqu
  let α_u := @inner ℝ Vec3 _ e₁ u / S
  let β_u := @inner ℝ Vec3 _ w u / S
  change u = α_u • e₁ + β_u • w at hu_eq
  refine ⟨α_u - β_u * (β₂⁻¹ * α₂), β_u * β₂⁻¹, ?_⟩
  rw [hu_eq, hw_eq]
  module

private lemma raychaudhuri_trace_algebra
    {b11 b22 b12 κ w11 w12 w21 w22 r1 r2 : ℝ}
    (htr : b11 + b22 = 0)
    (hric : r1 + r2 = 0)
    (hd : (2 * w22) * b11 +
      ((κ * b11 + (b11 * w11 + b12 * w12) - (b11 ^ 2 + b12 ^ 2) + r1) +
        (b11 * w11 + b12 * w12)) +
      (2 * w11) * b22 +
      ((κ * b22 + (b12 * w21 + b22 * w22) - (b12 ^ 2 + b22 ^ 2) + r2) +
        (b12 * w21 + b22 * w22)) -
      2 * (w12 + w21) * b12 = 0) :
    b11 ^ 2 + 2 * b12 ^ 2 + b22 ^ 2 = 0 := by
  linear_combination -hd + (κ + 2 * w11 + 2 * w22) * htr + hric

private lemma eq_zero_of_sum_sq_zero {a b c : ℝ} (h : a ^ 2 + 2 * b ^ 2 + c ^ 2 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 :=
  ⟨by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c],
   by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c],
   by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]⟩

/-- **4D Pure-Vacuum Horizon Raychaudhuri Zero-Shear Theorem (`0 sorry`)**:
On every compact `S²` cross-section `Σ₀ = ι '' unitSphere2` of a smooth stationary pure-vacuum
non-expanding horizon `H`, the entire null second fundamental form
`B_{ℓ_H}(dι u, dι v) = g(∇_{dι u} ℓ_H, dι v)` vanishes identically for all `q₀ ∈ unitSphere2` and
all `u, v ∈ T_{q₀} S²`. -/
theorem horizon_second_fundamental_form_zero
    {g : Sym2Field4} {T : VecField4} {ΦT : ℝ → Vec4 → Vec4}
    {Ω H : Set Vec4} {f_H : Vec4 → ℝ} {ι : Vec3 → Vec4}
    (hData : RotatingMeanDegenerateHorizonData4 g T ΦT Ω H f_H ι)
    {q₀ : Vec3} (hq₀ : q₀ ∈ unitSphere2)
    {u v : Vec3} (hqu : @inner ℝ Vec3 _ q₀ u = 0) (hqv : @inner ℝ Vec3 _ q₀ v = 0) :
    bilinForm4 (g (ι q₀))
      (covDerivAlongVec4 g (fderiv ℝ ι q₀ u) (lorentzGrad4 g f_H) (ι q₀))
      (fderiv ℝ ι q₀ v) = 0 := by
  have hOpen := hData.vacuum.isOpen_domain
  let p₀ : Vec4 := ι q₀
  have hp₀_H : p₀ ∈ H := hData.section_mapsTo hq₀
  have hp₀_Ω : p₀ ∈ Ω := hData.section_mapsTo_domain hq₀
  have hLor₀ := hData.vacuum.lorentzian p₀ hp₀_Ω
  have hSymm : ∀ z ∈ Ω, (g z).IsSymm := fun z hz => (hData.vacuum.lorentzian z hz).isSymm
  have hdet_g : ∀ z ∈ Ω, (g z).det ≠ 0 := fun z hz => (hData.vacuum.lorentzian z hz).det_neg.ne
  rcases exists_section_orthonormal_frame hData hq₀ with
    ⟨e₁, e₂, hqe₁, hqe₂, hn₁, hn₂, h₁₂⟩
  rcases exists_horizon_null_orthonormal_frame hData 0 hq₀ hqe₁ hqe₂ hn₁ hn₂ h₁₂ with
    ⟨L₀, hE1_0, hE2_0, hE12_0, hℓ_null_0, hL_null_0, hℓL_0, hℓ1_0, hℓ2_0, hL1_0, hL2_0, hdf_L0_0⟩
  have hΦ0_eq : ΦT 0 (ι q₀) = p₀ := hData.flow_zero p₀ hp₀_Ω
  have hΦ0_fderiv : fderiv ℝ (ΦT 0) (ι q₀) = ContinuousLinearMap.id ℝ Vec4 := by
    have hev : ΦT 0 =ᶠ[𝓝 (ι q₀)] id := by
      filter_upwards [hOpen.mem_nhds hp₀_Ω] with z hz using hData.flow_zero z hz
    rw [hev.fderiv_eq, fderiv_id]
  let E₁ : Vec4 := fderiv ℝ ι q₀ e₁
  let E₂ : Vec4 := fderiv ℝ ι q₀ e₂
  let ℓ_H : VecField4 := lorentzGrad4 g f_H
  let ℓ₀ : Vec4 := ℓ_H p₀
  have hE1 : quadForm4 (g p₀) E₁ = 1 := hn₁
  have hE2 : quadForm4 (g p₀) E₂ = 1 := hn₂
  have hE12 : bilinForm4 (g p₀) E₁ E₂ = 0 := h₁₂
  change quadForm4 (g (ΦT 0 (ι q₀))) (ℓ_H (ΦT 0 (ι q₀))) = 0 at hℓ_null_0
  change quadForm4 (g (ΦT 0 (ι q₀))) L₀ = 0 at hL_null_0
  change bilinForm4 (g (ΦT 0 (ι q₀))) (ℓ_H (ΦT 0 (ι q₀))) L₀ = 1 at hℓL_0
  change bilinForm4 (g (ΦT 0 (ι q₀))) (ℓ_H (ΦT 0 (ι q₀)))
    (fderiv ℝ (ΦT 0) (ι q₀) E₁) = 0 at hℓ1_0
  change bilinForm4 (g (ΦT 0 (ι q₀))) (ℓ_H (ΦT 0 (ι q₀)))
    (fderiv ℝ (ΦT 0) (ι q₀) E₂) = 0 at hℓ2_0
  change bilinForm4 (g (ΦT 0 (ι q₀))) L₀ (fderiv ℝ (ΦT 0) (ι q₀) E₁) = 0 at hL1_0
  change bilinForm4 (g (ΦT 0 (ι q₀))) L₀ (fderiv ℝ (ΦT 0) (ι q₀) E₂) = 0 at hL2_0
  change (∑ μ : Fin 4, pderiv4 μ f_H (ΦT 0 (ι q₀)) * L₀ μ) = 1 at hdf_L0_0
  rw [hΦ0_eq] at hℓ_null_0 hL_null_0 hℓL_0 hℓ1_0 hℓ2_0 hL1_0 hL2_0 hdf_L0_0
  rw [hΦ0_fderiv] at hℓ1_0 hℓ2_0 hL1_0 hL2_0
  simp only [ContinuousLinearMap.id_apply] at hℓ1_0 hℓ2_0 hL1_0 hL2_0
  -- Open neighborhood W₀ = {x ∈ Ω | df_H(x)(L₀) ≠ 0} around p₀
  let dfL : Vec4 → ℝ := fun x => ∑ μ : Fin 4, pderiv4 μ f_H x * L₀ μ
  have hdfL_sm : ContDiffOn ℝ (⊤ : ℕ∞) dfL Ω :=
    ContDiffOn.sum fun μ _ =>
      (contDiffOn_iterPderiv4 hOpen hData.smooth_fH [μ]).mul contDiffOn_const
  let W₀ : Set Vec4 := {x ∈ Ω | dfL x ≠ 0}
  have hOpen_W₀ : IsOpen W₀ := by
    rw [isOpen_iff_mem_nhds]
    rintro x ⟨hxΩ, hxne⟩
    have hc : ContinuousAt dfL x := (hdfL_sm.contDiffAt (hOpen.mem_nhds hxΩ)).continuousAt
    exact Filter.inter_mem (hOpen.mem_nhds hxΩ) (hc.eventually_ne hxne)
  have hp₀_W₀ : p₀ ∈ W₀ := ⟨hp₀_Ω, by dsimp [dfL]; rw [hdf_L0_0]; exact one_ne_zero⟩
  have hW₀_sub : W₀ ⊆ Ω := fun _ hx => hx.1
  -- Tangent vector fields X₁, X₂ on W₀ with df_H(x)(X_a x) = 0 everywhere on W₀
  let X₁ : VecField4 := fun x => E₁ - ((∑ μ : Fin 4, pderiv4 μ f_H x * E₁ μ) / dfL x) • L₀
  let X₂ : VecField4 := fun x => E₂ - ((∑ μ : Fin 4, pderiv4 μ f_H x * E₂ μ) / dfL x) • L₀
  have hdf_E1_0 : (∑ μ : Fin 4, pderiv4 μ f_H p₀ * E₁ μ) = 0 := by
    rw [← bilinForm4_lorentzGrad4_left_gnj hLor₀.isSymm hLor₀.det_neg.ne E₁]; exact hℓ1_0
  have hdf_E2_0 : (∑ μ : Fin 4, pderiv4 μ f_H p₀ * E₂ μ) = 0 := by
    rw [← bilinForm4_lorentzGrad4_left_gnj hLor₀.isSymm hLor₀.det_neg.ne E₂]; exact hℓ2_0
  have hX1_0 : X₁ p₀ = E₁ := by dsimp [X₁]; rw [hdf_E1_0, zero_div, zero_smul, sub_zero]
  have hX2_0 : X₂ p₀ = E₂ := by dsimp [X₂]; rw [hdf_E2_0, zero_div, zero_smul, sub_zero]
  have hX_orth : ∀ x ∈ W₀,
      (∑ μ : Fin 4, pderiv4 μ f_H x * X₁ x μ = 0) ∧
      (∑ μ : Fin 4, pderiv4 μ f_H x * X₂ x μ = 0) := by
    intro x hx
    constructor
    · dsimp only [X₁]
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      calc ∑ μ : Fin 4, pderiv4 μ f_H x *
              (E₁ μ - ((∑ ν : Fin 4, pderiv4 ν f_H x * E₁ ν) / dfL x) * L₀ μ)
          = (∑ μ : Fin 4, pderiv4 μ f_H x * E₁ μ) -
              ((∑ ν : Fin 4, pderiv4 ν f_H x * E₁ ν) / dfL x) * dfL x := by
            dsimp only [dfL]; simp only [Fin.sum_univ_four]; ring
        _ = 0 := by rw [div_mul_cancel₀ _ hx.2, sub_self]
    · dsimp only [X₂]
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      calc ∑ μ : Fin 4, pderiv4 μ f_H x *
              (E₂ μ - ((∑ ν : Fin 4, pderiv4 ν f_H x * E₂ ν) / dfL x) * L₀ μ)
          = (∑ μ : Fin 4, pderiv4 μ f_H x * E₂ μ) -
              ((∑ ν : Fin 4, pderiv4 ν f_H x * E₂ ν) / dfL x) * dfL x := by
            dsimp only [dfL]; simp only [Fin.sum_univ_four]; ring
        _ = 0 := by rw [div_mul_cancel₀ _ hx.2, sub_self]
  -- Smoothness of ℓ_H, X₁, X₂, and covDerivVec4 on W₀
  have hℓ_sm : ContDiffOn ℝ (⊤ : ℕ∞) ℓ_H Ω := by
    rw [contDiffOn_euclidean]; intro μ
    have hfn : (fun z => (ℓ_H z).ofLp μ) =
        fun z => ∑ ν : Fin 4, (g z)⁻¹ μ ν * pderiv4 ν f_H z := by ext z; rfl
    rw [hfn]
    exact ContDiffOn.sum fun ν _ =>
      (contDiffOn_matrix4_inv hData.vacuum.smooth hdet_g μ ν).mul
        (contDiffOn_iterPderiv4 hOpen hData.smooth_fH [ν])
  have hX_sm : ∀ (E : Vec4),
      ContDiffOn ℝ (⊤ : ℕ∞)
        (fun x : Vec4 => E - ((∑ μ : Fin 4, pderiv4 μ f_H x * E μ) / dfL x) • L₀) W₀ := by
    intro E
    have hc : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => (∑ μ : Fin 4, pderiv4 μ f_H x * E μ) / dfL x) W₀ :=
      ((ContDiffOn.sum fun μ _ =>
        (contDiffOn_iterPderiv4 hOpen hData.smooth_fH [μ]).mul contDiffOn_const).mono hW₀_sub).div
        (hdfL_sm.mono hW₀_sub) (fun _ hx => hx.2)
    exact contDiffOn_const.sub (hc.smul contDiffOn_const)
  have hX1_sm : ContDiffOn ℝ (⊤ : ℕ∞) X₁ W₀ := hX_sm E₁
  have hX2_sm : ContDiffOn ℝ (⊤ : ℕ∞) X₂ W₀ := hX_sm E₂
  have hcov_sm : ∀ {A B : VecField4},
      ContDiffOn ℝ (⊤ : ℕ∞) A W₀ → ContDiffOn ℝ (⊤ : ℕ∞) B W₀ →
      ContDiffOn ℝ (⊤ : ℕ∞) (covDerivVec4 g A B) W₀ := by
    intro A B hA hB
    rw [contDiffOn_euclidean]; intro σ
    have hfn : (fun z => (covDerivVec4 g A B z).ofLp σ) =
        fun z => ∑ μ : Fin 4, A z μ *
          (pderiv4 μ (fun w => B w σ) z + ∑ ν : Fin 4, christoffel4 g z σ μ ν * B z ν) := by
      ext z; rfl
    rw [hfn]
    refine ContDiffOn.sum fun μ _ => ?_
    have hAc := (contDiffOn_const (c := EuclideanSpace.proj (𝕜 := ℝ) μ)).clm_apply hA
    have hBσ := (contDiffOn_const (c := EuclideanSpace.proj (𝕜 := ℝ) σ)).clm_apply hB
    refine hAc.mul ((contDiffOn_iterPderiv4 hOpen_W₀ hBσ [μ]).add
      (ContDiffOn.sum fun ν _ => ?_))
    exact ((contDiffOn_christoffel4 hOpen hData.vacuum.smooth hdet_g σ μ ν).mono hW₀_sub).mul
      ((contDiffOn_const (c := EuclideanSpace.proj (𝕜 := ℝ) ν)).clm_apply hB)
  have hbilin_sm : ∀ {A B : VecField4},
      ContDiffOn ℝ (⊤ : ℕ∞) A W₀ → ContDiffOn ℝ (⊤ : ℕ∞) B W₀ →
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z => bilinForm4 (g z) (A z) (B z)) W₀ := by
    intro A B hA hB
    unfold bilinForm4
    refine ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ => ?_
    exact (((hData.vacuum.smooth μ ν).mono hW₀_sub).mul
      ((contDiffOn_const (c := EuclideanSpace.proj (𝕜 := ℝ) μ)).clm_apply hA)).mul
      ((contDiffOn_const (c := EuclideanSpace.proj (𝕜 := ℝ) ν)).clm_apply hB)
  -- Metric and second-fundamental-form components on W₀
  let G11 : Vec4 → ℝ := fun z => bilinForm4 (g z) (X₁ z) (X₁ z)
  let G22 : Vec4 → ℝ := fun z => bilinForm4 (g z) (X₂ z) (X₂ z)
  let G12 : Vec4 → ℝ := fun z => bilinForm4 (g z) (X₁ z) (X₂ z)
  let B11 : Vec4 → ℝ := fun z => bilinForm4 (g z) (covDerivVec4 g X₁ ℓ_H z) (X₁ z)
  let B22 : Vec4 → ℝ := fun z => bilinForm4 (g z) (covDerivVec4 g X₂ ℓ_H z) (X₂ z)
  let B12 : Vec4 → ℝ := fun z => bilinForm4 (g z) (covDerivVec4 g X₁ ℓ_H z) (X₂ z)
  let Num : Vec4 → ℝ := fun z => G22 z * B11 z + G11 z * B22 z - (2 : ℝ) * (G12 z * B12 z)
  have hG11_d : DifferentiableAt ℝ G11 p₀ :=
    ((hbilin_sm hX1_sm hX1_sm).contDiffAt (hOpen_W₀.mem_nhds hp₀_W₀)).differentiableAt (by simp)
  have hG22_d : DifferentiableAt ℝ G22 p₀ :=
    ((hbilin_sm hX2_sm hX2_sm).contDiffAt (hOpen_W₀.mem_nhds hp₀_W₀)).differentiableAt (by simp)
  have hG12_d : DifferentiableAt ℝ G12 p₀ :=
    ((hbilin_sm hX1_sm hX2_sm).contDiffAt (hOpen_W₀.mem_nhds hp₀_W₀)).differentiableAt (by simp)
  have hB11_d : DifferentiableAt ℝ B11 p₀ :=
    ((hbilin_sm (hcov_sm hX1_sm (hℓ_sm.mono hW₀_sub)) hX1_sm).contDiffAt
      (hOpen_W₀.mem_nhds hp₀_W₀)).differentiableAt (by simp)
  have hB22_d : DifferentiableAt ℝ B22 p₀ :=
    ((hbilin_sm (hcov_sm hX2_sm (hℓ_sm.mono hW₀_sub)) hX2_sm).contDiffAt
      (hOpen_W₀.mem_nhds hp₀_W₀)).differentiableAt (by simp)
  have hB12_d : DifferentiableAt ℝ B12 p₀ :=
    ((hbilin_sm (hcov_sm hX1_sm (hℓ_sm.mono hW₀_sub)) hX2_sm).contDiffAt
      (hOpen_W₀.mem_nhds hp₀_W₀)).differentiableAt (by simp)
  have hNum_d : DifferentiableAt ℝ Num p₀ :=
    ((hG22_d.fun_mul hB11_d).fun_add (hG11_d.fun_mul hB22_d)).fun_sub
      ((differentiableAt_const (2 : ℝ)).fun_mul (hG12_d.fun_mul hB12_d))
  -- Directional derivative of Num along ℓ₀ vanishes because Num = 0 on H ∩ W₀
  have hdf_ℓ₀ : ∑ μ : Fin 4, pderiv4 μ f_H p₀ * ℓ₀ μ = 0 := by
    rw [← bilinForm4_lorentzGrad4_left_gnj hLor₀.isSymm hLor₀.det_neg.ne ℓ₀]; exact hℓ_null_0
  have hNum_deriv0 : fderiv ℝ Num p₀ ℓ₀ = 0 :=
    fderiv_eq_zero_of_zero_on_horizon_and_orthog hData hp₀_H hNum_d
      (hOpen_W₀.mem_nhds hp₀_W₀)
      (fun x hx => by
        dsimp only [Num]
        have h0 := horizon_expansion_numerator_zero_on_horizon hData hx.1
          (hX_orth x hx.2).1 (hX_orth x hx.2).2
        dsimp only [G11, G22, G12, B11, B22, B12, covDerivVec4, quadForm4] at h0 ⊢
        linarith)
      hdf_ℓ₀
  -- Values at p₀
  have hG11_0 : G11 p₀ = 1 := by dsimp [G11]; rw [hX1_0]; exact hE1
  have hG22_0 : G22 p₀ = 1 := by dsimp [G22]; rw [hX2_0]; exact hE2
  have hG12_0 : G12 p₀ = 0 := by dsimp [G12]; rw [hX1_0, hX2_0]; exact hE12
  let b11 := B11 p₀
  let b22 := B22 p₀
  let b12 := B12 p₀
  have hb_tr : b11 + b22 = 0 := by
    dsimp [b11, b22, B11, B22, covDerivVec4]; rw [hX1_0, hX2_0]
    exact hData.non_expanding q₀ hq₀ E₁ E₂ ⟨e₁, hqe₁, rfl⟩ ⟨e₂, hqe₂, rfl⟩ hE1 hE2 hE12
  have hb21_eq : bilinForm4 (g p₀) (covDerivVec4 g X₂ ℓ_H p₀) E₁ = b12 := by
    dsimp [b12, B12, covDerivVec4]; rw [hX1_0, hX2_0]
    exact bilinForm4_covDerivAlongVec4_lorentzGrad4_symm hOpen hData.vacuum.smooth hData.smooth_fH
      hSymm hdet_g hp₀_Ω E₂ E₁
  -- Expand fderiv ℝ Num p₀ ℓ₀
  have hNum_exp :
      fderiv ℝ Num p₀ ℓ₀ =
        fderiv ℝ G22 p₀ ℓ₀ * b11 + fderiv ℝ B11 p₀ ℓ₀ +
        fderiv ℝ G11 p₀ ℓ₀ * b22 + fderiv ℝ B22 p₀ ℓ₀ -
        2 * fderiv ℝ G12 p₀ ℓ₀ * b12 := by
    have hd1 := hG22_d.hasFDerivAt.fun_mul hB11_d.hasFDerivAt
    have hd2 := hG11_d.hasFDerivAt.fun_mul hB22_d.hasFDerivAt
    have hd3 := (hG12_d.hasFDerivAt.fun_mul hB12_d.hasFDerivAt).const_mul (2 : ℝ)
    have hd_all := (hd1.fun_add hd2).fun_sub hd3
    change HasFDerivAt Num _ p₀ at hd_all
    rw [hd_all.fderiv]
    simp only [_root_.sub_apply, _root_.add_apply, _root_.smul_apply, smul_eq_mul,
      hG11_0, hG22_0, hG12_0]
    dsimp only [b11, b22, b12]
    ring
  -- Differentiate G_ab and B_aa along ℓ₀ via metric compatibility
  have hX1_d : DifferentiableAt ℝ X₁ p₀ :=
    (hX1_sm.contDiffAt (hOpen_W₀.mem_nhds hp₀_W₀)).differentiableAt (by simp)
  have hX2_d : DifferentiableAt ℝ X₂ p₀ :=
    (hX2_sm.contDiffAt (hOpen_W₀.mem_nhds hp₀_W₀)).differentiableAt (by simp)
  have hℓ_d : DifferentiableAt ℝ ℓ_H p₀ :=
    (hℓ_sm.contDiffAt (hOpen.mem_nhds hp₀_Ω)).differentiableAt (by simp)
  have hcov1_d : DifferentiableAt ℝ (covDerivVec4 g X₁ ℓ_H) p₀ :=
    ((hcov_sm hX1_sm (hℓ_sm.mono hW₀_sub)).contDiffAt
      (hOpen_W₀.mem_nhds hp₀_W₀)).differentiableAt (by simp)
  have hcov2_d : DifferentiableAt ℝ (covDerivVec4 g X₂ ℓ_H) p₀ :=
    ((hcov_sm hX2_sm (hℓ_sm.mono hW₀_sub)).contDiffAt
      (hOpen_W₀.mem_nhds hp₀_W₀)).differentiableAt (by simp)
  let w₁ : Vec4 := covDerivVec4 g ℓ_H X₁ p₀
  let w₂ : Vec4 := covDerivVec4 g ℓ_H X₂ p₀
  have hdG11 : fderiv ℝ G11 p₀ ℓ₀ = 2 * bilinForm4 (g p₀) w₁ E₁ := by
    have h := fderiv_bilinForm4_eq_covDerivAlongVec4 hOpen hData.vacuum.smooth hSymm hdet_g
      hp₀_Ω hX1_d hX1_d ℓ₀
    change fderiv ℝ G11 p₀ ℓ₀ = bilinForm4 (g p₀) w₁ (X₁ p₀) + bilinForm4 (g p₀) (X₁ p₀) w₁ at h
    rw [hX1_0, bilinForm4_symm hLor₀.isSymm E₁ w₁] at h; linarith
  have hdG22 : fderiv ℝ G22 p₀ ℓ₀ = 2 * bilinForm4 (g p₀) w₂ E₂ := by
    have h := fderiv_bilinForm4_eq_covDerivAlongVec4 hOpen hData.vacuum.smooth hSymm hdet_g
      hp₀_Ω hX2_d hX2_d ℓ₀
    change fderiv ℝ G22 p₀ ℓ₀ = bilinForm4 (g p₀) w₂ (X₂ p₀) + bilinForm4 (g p₀) (X₂ p₀) w₂ at h
    rw [hX2_0, bilinForm4_symm hLor₀.isSymm E₂ w₂] at h; linarith
  have hdG12 : fderiv ℝ G12 p₀ ℓ₀ = bilinForm4 (g p₀) w₁ E₂ + bilinForm4 (g p₀) w₂ E₁ := by
    have h := fderiv_bilinForm4_eq_covDerivAlongVec4 hOpen hData.vacuum.smooth hSymm hdet_g
      hp₀_Ω hX1_d hX2_d ℓ₀
    change fderiv ℝ G12 p₀ ℓ₀ = bilinForm4 (g p₀) w₁ (X₂ p₀) + bilinForm4 (g p₀) (X₁ p₀) w₂ at h
    rw [hX1_0, hX2_0, bilinForm4_symm hLor₀.isSymm E₁ w₂] at h; linarith
  have hdB11 : fderiv ℝ B11 p₀ ℓ₀ =
      bilinForm4 (g p₀) (covDerivVec4 g ℓ_H (covDerivVec4 g X₁ ℓ_H) p₀) E₁ +
      bilinForm4 (g p₀) (covDerivAlongVec4 g E₁ ℓ_H p₀) w₁ := by
    have h := fderiv_bilinForm4_eq_covDerivAlongVec4 hOpen hData.vacuum.smooth hSymm hdet_g
      hp₀_Ω hcov1_d hX1_d ℓ₀
    change fderiv ℝ B11 p₀ ℓ₀ =
      bilinForm4 (g p₀) (covDerivVec4 g ℓ_H (covDerivVec4 g X₁ ℓ_H) p₀) (X₁ p₀) +
      bilinForm4 (g p₀) (covDerivAlongVec4 g (X₁ p₀) ℓ_H p₀) w₁ at h
    rwa [hX1_0] at h
  have hdB22 : fderiv ℝ B22 p₀ ℓ₀ =
      bilinForm4 (g p₀) (covDerivVec4 g ℓ_H (covDerivVec4 g X₂ ℓ_H) p₀) E₂ +
      bilinForm4 (g p₀) (covDerivAlongVec4 g E₂ ℓ_H p₀) w₂ := by
    have h := fderiv_bilinForm4_eq_covDerivAlongVec4 hOpen hData.vacuum.smooth hSymm hdet_g
      hp₀_Ω hcov2_d hX2_d ℓ₀
    change fderiv ℝ B22 p₀ ℓ₀ =
      bilinForm4 (g p₀) (covDerivVec4 g ℓ_H (covDerivVec4 g X₂ ℓ_H) p₀) (X₂ p₀) +
      bilinForm4 (g p₀) (covDerivAlongVec4 g (X₂ p₀) ℓ_H p₀) w₂ at h
    rwa [hX2_0] at h
  -- Tangential derivative of ∇_{ℓ_H} ℓ_H along E_a
  let κ_fn : Vec4 → ℝ := fun z => bilinForm4 (g z) (covDerivVec4 g ℓ_H ℓ_H z) L₀ / dfL z
  have hκ_sm : ContDiffOn ℝ (⊤ : ℕ∞) κ_fn W₀ := by
    refine (hbilin_sm (hcov_sm (hℓ_sm.mono hW₀_sub) (hℓ_sm.mono hW₀_sub))
      contDiffOn_const).div (hdfL_sm.mono hW₀_sub) (fun _ hx => hx.2)
  have hcov_geod_E : ∀ (E : Vec4),
      (∑ μ : Fin 4, pderiv4 μ f_H p₀ * E μ = 0) →
      bilinForm4 (g p₀) E ℓ₀ = 0 →
      bilinForm4 (g p₀) (covDerivAlongVec4 g E (covDerivVec4 g ℓ_H ℓ_H) p₀) E =
        κ_fn p₀ * bilinForm4 (g p₀) (covDerivAlongVec4 g E ℓ_H p₀) E := by
    intro E hdfE hE_ℓ
    let Y_diff : VecField4 := fun z => covDerivVec4 g ℓ_H ℓ_H z - κ_fn z • ℓ_H z
    have hY_sm : ContDiffOn ℝ (⊤ : ℕ∞) Y_diff W₀ :=
      (hcov_sm (hℓ_sm.mono hW₀_sub) (hℓ_sm.mono hW₀_sub)).sub (hκ_sm.smul (hℓ_sm.mono hW₀_sub))
    have hY_zero_H : ∀ z ∈ H ∩ W₀, Y_diff z = 0 := by
      intro z hz
      exact sub_eq_zero.mpr
        ((horizon_lorentzGrad_geodesic_and_orthog_hessian hData hz.1).2 L₀ hz.2.2)
    have hY_p0 : Y_diff p₀ = 0 := hY_zero_H p₀ ⟨hp₀_H, hp₀_W₀⟩
    have hcov_Y0 : covDerivAlongVec4 g E Y_diff p₀ = 0 := by
      ext σ
      unfold covDerivAlongVec4
      simp only [WithLp.equiv_symm_apply, PiLp.zero_apply]
      have hfderiv_σ : fderiv ℝ (fun z => Y_diff z σ) p₀ E = 0 := by
        have hd_σ : DifferentiableAt ℝ (fun z => Y_diff z σ) p₀ :=
          (((contDiffOn_const (c := EuclideanSpace.proj (𝕜 := ℝ) σ)).clm_apply hY_sm).contDiffAt
            (hOpen_W₀.mem_nhds hp₀_W₀)).differentiableAt (by simp)
        exact fderiv_eq_zero_of_zero_on_horizon_and_orthog hData hp₀_H hd_σ
          (hOpen_W₀.mem_nhds hp₀_W₀)
          (fun z hz => by rw [hY_zero_H z hz]; rfl) hdfE
      rw [fderiv_real_apply_eq_sum_pderiv4] at hfderiv_σ
      calc ∑ μ : Fin 4, E μ *
              (pderiv4 μ (fun z => Y_diff z σ) p₀ +
               ∑ ν : Fin 4, christoffel4 g p₀ σ μ ν * Y_diff p₀ ν)
          = ∑ μ : Fin 4, E μ * pderiv4 μ (fun z => Y_diff z σ) p₀ := by
            refine Finset.sum_congr rfl fun μ _ => ?_
            rw [hY_p0]; simp
        _ = 0 := hfderiv_σ
    have hκ_d : DifferentiableAt ℝ κ_fn p₀ :=
      (hκ_sm.contDiffAt (hOpen_W₀.mem_nhds hp₀_W₀)).differentiableAt (by simp)
    have hcov_split :
        covDerivAlongVec4 g E (covDerivVec4 g ℓ_H ℓ_H) p₀ =
          (fderiv ℝ κ_fn p₀ E) • ℓ₀ + κ_fn p₀ • covDerivAlongVec4 g E ℓ_H p₀ := by
      have hsub : covDerivAlongVec4 g E (covDerivVec4 g ℓ_H ℓ_H) p₀ -
          covDerivAlongVec4 g E (fun z => κ_fn z • ℓ_H z) p₀ =
          covDerivAlongVec4 g E Y_diff p₀ := by
        ext σ
        have hd_A : DifferentiableAt ℝ (fun z => covDerivVec4 g ℓ_H ℓ_H z σ) p₀ :=
          (((contDiffOn_const (c := EuclideanSpace.proj (𝕜 := ℝ) σ)).clm_apply
            (hcov_sm (hℓ_sm.mono hW₀_sub) (hℓ_sm.mono hW₀_sub))).contDiffAt
            (hOpen_W₀.mem_nhds hp₀_W₀)).differentiableAt (by simp)
        have hd_ℓσ : DifferentiableAt ℝ (fun z => ℓ_H z σ) p₀ :=
          (EuclideanSpace.proj (𝕜 := ℝ) σ).differentiableAt.comp p₀ hℓ_d
        unfold covDerivAlongVec4
        simp only [PiLp.sub_apply, WithLp.equiv_symm_apply]
        have hp_sub : ∀ μ : Fin 4,
            pderiv4 μ (fun z => Y_diff z σ) p₀ =
              pderiv4 μ (fun z => covDerivVec4 g ℓ_H ℓ_H z σ) p₀ -
              pderiv4 μ (fun z => κ_fn z * ℓ_H z σ) p₀ :=
          fun μ => pderiv4_sub hd_A (hκ_d.fun_mul hd_ℓσ) μ
        simp_rw [hp_sub]
        dsimp only [Y_diff]
        simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_four]; ring
      rw [hcov_Y0] at hsub
      rw [sub_eq_zero.mp hsub]
      ext σ
      have hd_ℓσ : DifferentiableAt ℝ (fun z => ℓ_H z σ) p₀ :=
        (EuclideanSpace.proj (𝕜 := ℝ) σ).differentiableAt.comp p₀ hℓ_d
      unfold covDerivAlongVec4
      simp only [WithLp.equiv_symm_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rw [fderiv_real_apply_eq_sum_pderiv4]
      have hp_mul : ∀ μ : Fin 4,
          pderiv4 μ (fun z => κ_fn z * ℓ_H z σ) p₀ =
            pderiv4 μ κ_fn p₀ * ℓ₀ σ + κ_fn p₀ * pderiv4 μ (fun z => ℓ_H z σ) p₀ :=
        fun μ => pderiv4_mul hκ_d hd_ℓσ μ
      simp_rw [hp_mul]
      dsimp only [ℓ₀]
      simp only [Fin.sum_univ_four]; ring
    rw [hcov_split, bilinForm4_add_left, bilinForm4_smul_left, bilinForm4_smul_left,
        show bilinForm4 (g p₀) ℓ₀ E = 0 by rw [bilinForm4_symm hLor₀.isSymm]; exact hE_ℓ]
    ring
  -- Null-frame identities at p₀
  have hnf := null_orthonormal_frame_inv_metric_and_ricci_null hData.vacuum hp₀_Ω
    hE1 hE2 hE12 hℓ_null_0 hL_null_0 hℓL_0 hℓ1_0 hℓ2_0 hL1_0 hL2_0
  -- Orthogonality g(w_a, ℓ₀) = 0 from g(X_a, ℓ_H) = 0 on all of W₀
  have hw_orth_ℓ : ∀ {X : VecField4} {E : Vec4},
      ContDiffOn ℝ (⊤ : ℕ∞) X W₀ →
      X p₀ = E →
      (∀ z ∈ W₀, ∑ μ : Fin 4, pderiv4 μ f_H z * X z μ = 0) →
      bilinForm4 (g p₀) E ℓ₀ = 0 →
      bilinForm4 (g p₀) (covDerivVec4 g ℓ_H X p₀) ℓ₀ = 0 := by
    intro X E hX_s hX0 hX_ker hE_ℓ
    have hX_diff : DifferentiableAt ℝ X p₀ :=
      (hX_s.contDiffAt (hOpen_W₀.mem_nhds hp₀_W₀)).differentiableAt (by simp)
    have hzero_W0 : (fun z => bilinForm4 (g z) (X z) (ℓ_H z)) =ᶠ[𝓝 p₀] fun _ => (0 : ℝ) := by
      filter_upwards [hOpen_W₀.mem_nhds hp₀_W₀] with z hz
      have hLz := hData.vacuum.lorentzian z hz.1
      rw [bilinForm4_symm hLz.isSymm,
          bilinForm4_lorentzGrad4_left_gnj hLz.isSymm hLz.det_neg.ne (X z)]
      exact hX_ker z hz
    have hdf0 : fderiv ℝ (fun z => bilinForm4 (g z) (X z) (ℓ_H z)) p₀ ℓ₀ = 0 := by
      rw [hzero_W0.fderiv_eq]; simp
    rw [fderiv_bilinForm4_eq_covDerivAlongVec4 hOpen hData.vacuum.smooth hSymm hdet_g
      hp₀_Ω hX_diff hℓ_d ℓ₀] at hdf0
    have hgeod := (horizon_lorentzGrad_geodesic_and_orthog_hessian hData hp₀_H).2 L₀ hp₀_W₀.2
    change covDerivAlongVec4 g ℓ₀ ℓ_H p₀ = κ_fn p₀ • ℓ₀ at hgeod
    rw [hX0, hgeod, bilinForm4_symm hLor₀.isSymm E (κ_fn p₀ • ℓ₀),
        bilinForm4_smul_left, bilinForm4_symm hLor₀.isSymm ℓ₀ E, hE_ℓ] at hdf0
    change bilinForm4 (g p₀) (covDerivVec4 g ℓ_H X p₀) ℓ₀ + κ_fn p₀ * 0 = 0 at hdf0
    linarith
  have hw1_ℓ : bilinForm4 (g p₀) w₁ ℓ₀ = 0 :=
    hw_orth_ℓ hX1_sm hX1_0 (fun z hz => (hX_orth z hz).1)
      (by rw [bilinForm4_symm hLor₀.isSymm]; exact hℓ1_0)
  have hw2_ℓ : bilinForm4 (g p₀) w₂ ℓ₀ = 0 :=
    hw_orth_ℓ hX2_sm hX2_0 (fun z hz => (hX_orth z hz).2)
      (by rw [bilinForm4_symm hLor₀.isSymm]; exact hℓ2_0)
  -- Curvature commutator expansion for g(∇_{ℓ_H} ∇_{X_a} ℓ_H p₀, E_a)
  have hcurv_B : ∀ {X : VecField4} {E : Vec4},
      ContDiffOn ℝ (⊤ : ℕ∞) X W₀ →
      X p₀ = E →
      (∑ μ : Fin 4, pderiv4 μ f_H p₀ * E μ = 0) →
      bilinForm4 (g p₀) E ℓ₀ = 0 →
      bilinForm4 (g p₀) (covDerivVec4 g ℓ_H (covDerivVec4 g X ℓ_H) p₀) E =
        κ_fn p₀ * bilinForm4 (g p₀) (covDerivAlongVec4 g E ℓ_H p₀) E +
        bilinForm4 (g p₀) (covDerivAlongVec4 g E ℓ_H p₀) (covDerivVec4 g ℓ_H X p₀) -
        quadForm4 (g p₀) (covDerivAlongVec4 g E ℓ_H p₀) +
        ∑ τ : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
          riemannLow4 g p₀ τ ρ μ ν * E τ * ℓ₀ ρ * ℓ₀ μ * E ν := by
    intro X E hXs hX0 hdfE hE_ℓ
    have hcomm :
        covDerivVec4 g ℓ_H (covDerivVec4 g X ℓ_H) p₀ =
          covDerivAlongVec4 g E (covDerivVec4 g ℓ_H ℓ_H) p₀ +
          covDerivAlongVec4 g (covDerivVec4 g ℓ_H X p₀) ℓ_H p₀ -
          covDerivAlongVec4 g (covDerivAlongVec4 g E ℓ_H p₀) ℓ_H p₀ +
          (WithLp.equiv 2 (Fin 4 → ℝ)).symm (fun σ =>
            ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
              riemann4 g p₀ σ ρ μ ν * ℓ₀ ρ * ℓ₀ μ * E ν) := by
      have htors := covDerivVec4_sub_eq_lieBracket4 hOpen hSymm hp₀_Ω ℓ_H X
      ext σ
      have hrc := covDerivVec4_comm_eq_riemann4 hOpen_W₀
        (fun μ ν => (hData.vacuum.smooth μ ν).mono hW₀_sub)
        (hℓ_sm.mono hW₀_sub) hXs (hℓ_sm.mono hW₀_sub)
        (fun z hz => hdet_g z hz.1) hp₀_W₀ σ
      have hbr : covDerivVec4 g (lieBracket4 ℓ_H X) ℓ_H p₀ σ =
          covDerivAlongVec4 g (covDerivVec4 g ℓ_H X p₀) ℓ_H p₀ σ -
          covDerivAlongVec4 g (covDerivAlongVec4 g E ℓ_H p₀) ℓ_H p₀ σ := by
        change covDerivAlongVec4 g (lieBracket4 ℓ_H X p₀) ℓ_H p₀ σ = _
        rw [← htors]
        unfold covDerivVec4 covDerivAlongVec4
        rw [hX0]
        simp only [WithLp.equiv_symm_apply, PiLp.sub_apply, Fin.sum_univ_four]; ring
      have hYX : covDerivVec4 g X (covDerivVec4 g ℓ_H ℓ_H) p₀ σ =
          covDerivAlongVec4 g E (covDerivVec4 g ℓ_H ℓ_H) p₀ σ := by
        unfold covDerivVec4; rw [hX0]
      simp only [PiLp.add_apply, PiLp.sub_apply, WithLp.equiv_symm_apply] at hrc ⊢
      rw [hYX, hbr] at hrc
      dsimp only [ℓ₀]
      rw [hX0] at hrc
      linarith
    have hR_pair :
        bilinForm4 (g p₀) ((WithLp.equiv 2 (Fin 4 → ℝ)).symm (fun σ =>
          ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
            riemann4 g p₀ σ ρ μ ν * ℓ₀ ρ * ℓ₀ μ * E ν)) E =
        ∑ τ : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
          riemannLow4 g p₀ τ ρ μ ν * E τ * ℓ₀ ρ * ℓ₀ μ * E ν := by
      rw [bilinForm4_symm hLor₀.isSymm]
      unfold bilinForm4 riemannLow4
      simp only [WithLp.equiv_symm_apply]
      refine Finset.sum_congr rfl fun τ _ => ?_
      simp only [Fin.sum_univ_four]; ring
    rw [hcomm, bilinForm4_add_left, bilinForm4_sub_left, bilinForm4_add_left,
        hcov_geod_E E hdfE hE_ℓ,
        bilinForm4_covDerivAlongVec4_lorentzGrad4_symm hOpen hData.vacuum.smooth hData.smooth_fH
          hSymm hdet_g hp₀_Ω (covDerivVec4 g ℓ_H X p₀) E,
        bilinForm4_covDerivAlongVec4_lorentzGrad4_symm hOpen hData.vacuum.smooth hData.smooth_fH
          hSymm hdet_g hp₀_Ω (covDerivAlongVec4 g E ℓ_H p₀) E,
        hR_pair]
    rfl
  -- Evaluate pairing g(∇_{E_a} ℓ_H, w) and quadForm4 g (∇_{E_a} ℓ_H) via null-frame expansion
  have horth_hess := (horizon_lorentzGrad_geodesic_and_orthog_hessian hData hp₀_H).1
  let v₁ := covDerivAlongVec4 g E₁ ℓ_H p₀
  let v₂ := covDerivAlongVec4 g E₂ ℓ_H p₀
  have hv1_ℓ : bilinForm4 (g p₀) v₁ ℓ₀ = 0 := horth_hess E₁ hdf_E1_0
  have hv2_ℓ : bilinForm4 (g p₀) v₂ ℓ₀ = 0 := horth_hess E₂ hdf_E2_0
  have hv_pair : ∀ (v_a w : Vec4),
      bilinForm4 (g p₀) v_a ℓ₀ = 0 →
      bilinForm4 (g p₀) w ℓ₀ = 0 →
      bilinForm4 (g p₀) v_a w =
        bilinForm4 (g p₀) v_a E₁ * bilinForm4 (g p₀) w E₁ +
        bilinForm4 (g p₀) v_a E₂ * bilinForm4 (g p₀) w E₂ := by
    intro v_a w hva_ℓ hw_ℓ
    have hdw := hnf.2.1 w
    rw [hw_ℓ, zero_smul, add_zero] at hdw
    conv_lhs => rw [hdw]
    rw [bilinForm4_symm hLor₀.isSymm, bilinForm4_add_left, bilinForm4_add_left,
        bilinForm4_smul_left, bilinForm4_smul_left, bilinForm4_smul_left,
        bilinForm4_symm hLor₀.isSymm E₁ v_a,
        bilinForm4_symm hLor₀.isSymm E₂ v_a,
        bilinForm4_symm hLor₀.isSymm ℓ₀ v_a, hva_ℓ]
    ring
  have hv1_w1 : bilinForm4 (g p₀) v₁ w₁ =
      b11 * bilinForm4 (g p₀) w₁ E₁ + b12 * bilinForm4 (g p₀) w₁ E₂ := by
    rw [hv_pair v₁ w₁ hv1_ℓ hw1_ℓ]
    dsimp [v₁, b11, b12, B11, B12, covDerivVec4]; rw [hX1_0, hX2_0]
  have hv2_w2 : bilinForm4 (g p₀) v₂ w₂ =
      b12 * bilinForm4 (g p₀) w₂ E₁ + b22 * bilinForm4 (g p₀) w₂ E₂ := by
    rw [hv_pair v₂ w₂ hv2_ℓ hw2_ℓ]
    have hv2_E1 : bilinForm4 (g p₀) v₂ E₁ = b12 := by
      dsimp [v₂, covDerivVec4] at hb21_eq ⊢; rw [hX2_0] at hb21_eq; exact hb21_eq
    have hv2_E2 : bilinForm4 (g p₀) v₂ E₂ = b22 := by
      dsimp [v₂, b22, B22, covDerivVec4]; rw [hX2_0]
    rw [hv2_E1, hv2_E2]
  have hv1_sq : quadForm4 (g p₀) v₁ = b11 ^ 2 + b12 ^ 2 := by
    dsimp only [quadForm4]
    rw [hv_pair v₁ v₁ hv1_ℓ hv1_ℓ]
    dsimp [v₁, b11, b12, B11, B12, covDerivVec4]; rw [hX1_0, hX2_0]; ring
  have hv2_sq : quadForm4 (g p₀) v₂ = b12 ^ 2 + b22 ^ 2 := by
    dsimp only [quadForm4]
    rw [hv_pair v₂ v₂ hv2_ℓ hv2_ℓ]
    have hv2_E1 : bilinForm4 (g p₀) v₂ E₁ = b12 := by
      dsimp [v₂, covDerivVec4] at hb21_eq ⊢; rw [hX2_0] at hb21_eq; exact hb21_eq
    have hv2_E2 : bilinForm4 (g p₀) v₂ E₂ = b22 := by
      dsimp [v₂, b22, B22, covDerivVec4]; rw [hX2_0]
    rw [hv2_E1, hv2_E2]; ring
  have hc1 := hcurv_B hX1_sm hX1_0 hdf_E1_0
    (by rw [bilinForm4_symm hLor₀.isSymm]; exact hℓ1_0)
  have hc2 := hcurv_B hX2_sm hX2_0 hdf_E2_0
    (by rw [bilinForm4_symm hLor₀.isSymm]; exact hℓ2_0)
  change bilinForm4 (g p₀) (covDerivVec4 g ℓ_H (covDerivVec4 g X₁ ℓ_H) p₀) E₁ =
    κ_fn p₀ * bilinForm4 (g p₀) v₁ E₁ + bilinForm4 (g p₀) v₁ w₁ - quadForm4 (g p₀) v₁ + _ at hc1
  change bilinForm4 (g p₀) (covDerivVec4 g ℓ_H (covDerivVec4 g X₂ ℓ_H) p₀) E₂ =
    κ_fn p₀ * bilinForm4 (g p₀) v₂ E₂ + bilinForm4 (g p₀) v₂ w₂ - quadForm4 (g p₀) v₂ + _ at hc2
  have hv1_E1 : bilinForm4 (g p₀) v₁ E₁ = b11 := by
    dsimp [v₁, b11, B11, covDerivVec4]; rw [hX1_0]
  have hv2_E2 : bilinForm4 (g p₀) v₂ E₂ = b22 := by
    dsimp [v₂, b22, B22, covDerivVec4]; rw [hX2_0]
  rw [hNum_exp, hdG11, hdG22, hdG12, hdB11, hdB22, hc1, hc2,
      hv1_E1, hv2_E2, hv1_w1, hv2_w2, hv1_sq, hv2_sq] at hNum_deriv0
  have hsum_sq_zero : b11 ^ 2 + 2 * b12 ^ 2 + b22 ^ 2 = 0 :=
    raychaudhuri_trace_algebra hb_tr hnf.2.2 hNum_deriv0
  rcases eq_zero_of_sum_sq_zero hsum_sq_zero with ⟨hb11_0, hb12_0, hb22_0⟩
  -- Conclude for arbitrary u, v ∈ T_{q₀} S² by spanning {e₁, e₂}
  have hindep : ∀ a₁ a₂ : ℝ, a₁ • e₁ + a₂ • e₂ = 0 → a₁ = 0 ∧ a₂ = 0 := by
    intro a₁ a₂ h0
    have hd0 : a₁ • E₁ + a₂ • E₂ = 0 := by
      dsimp only [E₁, E₂]; rw [← map_smul, ← map_smul, ← map_add, h0, map_zero]
    have hp1 : bilinForm4 (g p₀) (a₁ • E₁ + a₂ • E₂) E₁ = 0 := by
      rw [hd0]; unfold bilinForm4; simp
    have hp2 : bilinForm4 (g p₀) (a₁ • E₁ + a₂ • E₂) E₂ = 0 := by
      rw [hd0]; unfold bilinForm4; simp
    rw [bilinForm4_add_left, bilinForm4_smul_left, bilinForm4_smul_left,
        show bilinForm4 (g p₀) E₁ E₁ = 1 from hE1,
        show bilinForm4 (g p₀) E₂ E₁ = 0 by rw [bilinForm4_symm hLor₀.isSymm, hE12]] at hp1
    rw [bilinForm4_add_left, bilinForm4_smul_left, bilinForm4_smul_left, hE12,
        show bilinForm4 (g p₀) E₂ E₂ = 1 from hE2] at hp2
    exact ⟨by linarith, by linarith⟩
  rcases tangent_vec3_mem_span_of_lin_indep hq₀ hqe₁ hqe₂ hqu hindep with ⟨u₁, u₂, hu_eq⟩
  rcases tangent_vec3_mem_span_of_lin_indep hq₀ hqe₁ hqe₂ hqv hindep with ⟨v₁', v₂', hv_eq⟩
  rw [hu_eq, hv_eq, map_add, map_add, map_smul, map_smul, map_smul, map_smul]
  change bilinForm4 (g p₀) (covDerivAlongVec4 g (u₁ • E₁ + u₂ • E₂) ℓ_H p₀)
    (v₁' • E₁ + v₂' • E₂) = 0
  have hcov_lin :
      covDerivAlongVec4 g (u₁ • E₁ + u₂ • E₂) ℓ_H p₀ =
        u₁ • covDerivAlongVec4 g E₁ ℓ_H p₀ + u₂ • covDerivAlongVec4 g E₂ ℓ_H p₀ := by
    ext σ
    unfold covDerivAlongVec4
    simp only [WithLp.equiv_symm_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Fin.sum_univ_four]; ring
  rw [hcov_lin, bilinForm4_add_left, bilinForm4_smul_left, bilinForm4_smul_left]
  have hr : ∀ V : Vec4,
      bilinForm4 (g p₀) V (v₁' • E₁ + v₂' • E₂) =
        v₁' * bilinForm4 (g p₀) V E₁ + v₂' * bilinForm4 (g p₀) V E₂ := by
    intro V
    rw [bilinForm4_symm hLor₀.isSymm, bilinForm4_add_left, bilinForm4_smul_left,
        bilinForm4_smul_left, bilinForm4_symm hLor₀.isSymm E₁ V,
        bilinForm4_symm hLor₀.isSymm E₂ V]
  rw [hr, hr]
  have h11 : bilinForm4 (g p₀) (covDerivAlongVec4 g E₁ ℓ_H p₀) E₁ = 0 := by
    dsimp [b11, B11, covDerivVec4] at hb11_0; rwa [hX1_0] at hb11_0
  have h12 : bilinForm4 (g p₀) (covDerivAlongVec4 g E₁ ℓ_H p₀) E₂ = 0 := by
    dsimp [b12, B12, covDerivVec4] at hb12_0; rwa [hX1_0, hX2_0] at hb12_0
  have h21 : bilinForm4 (g p₀) (covDerivAlongVec4 g E₂ ℓ_H p₀) E₁ = 0 := by
    dsimp [covDerivVec4] at hb21_eq; rw [hX2_0] at hb21_eq; rw [hb21_eq, hb12_0]
  have h22 : bilinForm4 (g p₀) (covDerivAlongVec4 g E₂ ℓ_H p₀) E₂ = 0 := by
    dsimp [b22, B22, covDerivVec4] at hb22_0; rwa [hX2_0] at hb22_0
  rw [h11, h12, h21, h22]; ring


/-- Mixed-partial derivative at `h = 0` of `h ↦ fderiv ℝ (ι ∘ ψ_shift h) q' u'` along a unit-sphere
tangent vector `u' ∈ T_{q'} S²` (`0 sorry`). -/
private lemma hasDerivAt_fderiv_section_shift_at_zero
    {g : Sym2Field4} {T : VecField4} {ΦT : ℝ → Vec4 → Vec4}
    {Ω H : Set Vec4} {f_H : Vec4 → ℝ} {ι : Vec3 → Vec4}
    (hData : RotatingMeanDegenerateHorizonData4 g T ΦT Ω H f_H ι)
    {U_sh : Set Vec3} {ψ_shift : ℝ → Vec3 → Vec3}
    (hOpen_U : IsOpen U_sh)
    (hS2_U : unitSphere2 ⊆ U_sh)
    (hutan_sm : ContDiffOn ℝ (⊤ : ℕ∞) (sectionShiftTan3 g T ι) U_sh)
    (hψ_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry ψ_shift) ((Set.univ : Set ℝ) ×ˢ U_sh))
    (hψ_zero : ∀ q ∈ U_sh, ψ_shift 0 q = q)
    (hψ_deriv : ∀ τ : ℝ, ∀ q ∈ U_sh,
      HasDerivAt (fun s => ψ_shift s q) (sectionShiftTan3 g T ι (ψ_shift τ q)) τ)
    {q' : Vec3} (hq' : q' ∈ unitSphere2) (u' : Vec3) :
    let S_ext : Vec3 → Vec4 := fun z => fderiv ℝ ι z (sectionShiftTan3 g T ι z)
    HasDerivAt (fun h : ℝ => fderiv ℝ ι (ψ_shift h q') (fderiv ℝ (ψ_shift h) q' u'))
      (fderiv ℝ S_ext q' u') 0 := by
  intro S_ext
  have hq'_U : q' ∈ U_sh := hS2_U hq'
  have hdfι : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ ι) :=
    hData.smooth_section.fderiv_right (m := (⊤ : ℕ∞)) (by simp)
  have hS_sm : ContDiffOn ℝ (⊤ : ℕ∞) S_ext U_sh :=
    hdfι.contDiffOn.clm_apply hutan_sm
  -- 2-parameter map F_map (h, s) = ι (ψ_shift h (q' + s • u'))
  let line_u : ℝ → Vec3 := fun s => q' + s • u'
  have hline_sm : ContDiff ℝ (⊤ : ℕ∞) line_u :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  have hline_0 : line_u 0 = q' := by simp [line_u]
  let V_pair : Set (ℝ × ℝ) := (Set.univ : Set ℝ) ×ˢ (line_u ⁻¹' U_sh)
  have hOpen_V : IsOpen V_pair :=
    isOpen_univ.prod (hOpen_U.preimage hline_sm.continuous)
  have h00_V : ((0 : ℝ), (0 : ℝ)) ∈ V_pair := ⟨trivial, by simpa [hline_0] using hq'_U⟩
  let F_map : ℝ × ℝ → Vec4 := fun p => ι (ψ_shift p.1 (line_u p.2))
  have hF_sm : ContDiffOn ℝ (⊤ : ℕ∞) F_map V_pair := by
    have harg : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => (p.1, line_u p.2)) V_pair :=
      contDiff_fst.contDiffOn.prodMk (hline_sm.comp contDiff_snd).contDiffOn
    exact hData.smooth_section.comp_contDiffOn
      (hψ_sm.comp harg (fun p hp => ⟨trivial, hp.2⟩))
  -- Coordinatewise symmetry of mixed partial derivatives at (0, 0)
  refine hasDerivAt_vec4_of_coords fun μ => ?_
  let Fμ : ℝ × ℝ → ℝ := fun p => F_map p μ
  have hFμ_sm : ContDiffOn ℝ (⊤ : ℕ∞) Fμ V_pair :=
    (EuclideanSpace.proj (𝕜 := ℝ) μ).contDiff.comp_contDiffOn hF_sm
  have hFμ_c2 : ContDiffAt ℝ 2 Fμ (0, 0) :=
    (hFμ_sm.contDiffAt (hOpen_V.mem_nhds h00_V)).of_le (by simp)
  have hsymm := hFμ_c2.isSymmSndFDerivAt (by norm_num) ((1 : ℝ), (0 : ℝ)) ((0 : ℝ), (1 : ℝ))
  -- Identify ∂_s Fμ (h, 0) = (fderiv ℝ ι (ψ_shift h q') (fderiv ℝ (ψ_shift h) q' u')) μ
  have hline_d : HasDerivAt line_u u' 0 := by
    have h0 := (hasDerivAt_const (0 : ℝ) q').fun_add ((hasDerivAt_id (0 : ℝ)).smul_const u')
    dsimp only [id_eq] at h0
    rwa [zero_add, one_smul] at h0
  have hds : ∀ h : ℝ,
      fderiv ℝ Fμ (h, 0) (0, 1) =
        (fderiv ℝ ι (ψ_shift h q') (fderiv ℝ (ψ_shift h) q' u')) μ := by
    intro h
    have hh0_V : (h, (0 : ℝ)) ∈ V_pair := ⟨trivial, by simpa [hline_0] using hq'_U⟩
    have hdFμ : DifferentiableAt ℝ Fμ (h, 0) :=
      (hFμ_sm.contDiffAt (hOpen_V.mem_nhds hh0_V)).differentiableAt (by simp)
    have hemb : HasDerivAt (fun s : ℝ => (h, s)) ((0 : ℝ), (1 : ℝ)) 0 :=
      (hasDerivAt_const (0 : ℝ) h).prodMk (hasDerivAt_id (0 : ℝ))
    have h1 : HasDerivAt (fun s : ℝ => Fμ (h, s)) (fderiv ℝ Fμ (h, 0) (0, 1)) 0 :=
      HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (h, s)) 0 hdFμ.hasFDerivAt hemb
    have hψh_sm : ContDiffOn ℝ (⊤ : ℕ∞) (ψ_shift h) U_sh :=
      hψ_sm.comp (contDiff_const.contDiffOn.prodMk contDiffOn_id) (fun _ hz => ⟨trivial, hz⟩)
    have hcomp_vec : HasDerivAt (fun s : ℝ => ι (ψ_shift h (line_u s)))
        (fderiv ℝ ι (ψ_shift h q') (fderiv ℝ (ψ_shift h) q' u')) 0 := by
      have hψh_hf : HasFDerivAt (ψ_shift h) (fderiv ℝ (ψ_shift h) q') (line_u 0) := by
        rw [hline_0]
        exact ((hψh_sm.contDiffAt (hOpen_U.mem_nhds hq'_U)).differentiableAt (by simp)).hasFDerivAt
      have hc1 : HasDerivAt (fun s : ℝ => ψ_shift h (line_u s))
          (fderiv ℝ (ψ_shift h) q' u') 0 :=
        HasFDerivAt.comp_hasDerivAt (f := line_u) 0 hψh_hf hline_d
      have hι_hf : HasFDerivAt ι (fderiv ℝ ι (ψ_shift h q')) (ψ_shift h (line_u 0)) := by
        rw [hline_0]
        exact (hData.smooth_section.differentiable (by simp) (ψ_shift h q')).hasFDerivAt
      exact HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => ψ_shift h (line_u s)) 0 hι_hf hc1
    have h2 : HasDerivAt (fun s : ℝ => Fμ (h, s))
        ((fderiv ℝ ι (ψ_shift h q') (fderiv ℝ (ψ_shift h) q' u')) μ) 0 :=
      hasDerivAt_vec4_coord hcomp_vec μ
    exact h1.unique h2
  -- Identify ∂_h Fμ (0, s) = S_ext (line_u s) μ for s near 0
  have hdh_ev : (fun s : ℝ => fderiv ℝ Fμ (0, s) (1, 0)) =ᶠ[𝓝 (0 : ℝ)]
      fun s : ℝ => (S_ext (line_u s)) μ := by
    filter_upwards [hline_sm.continuous.continuousAt.preimage_mem_nhds
      (hOpen_U.mem_nhds (by simpa [hline_0] using hq'_U))] with s hs_U
    have h0s_V : ((0 : ℝ), s) ∈ V_pair := ⟨trivial, hs_U⟩
    have hdFμ : DifferentiableAt ℝ Fμ (0, s) :=
      (hFμ_sm.contDiffAt (hOpen_V.mem_nhds h0s_V)).differentiableAt (by simp)
    have hemb : HasDerivAt (fun h : ℝ => (h, s)) ((1 : ℝ), (0 : ℝ)) 0 :=
      (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) s)
    have h1 : HasDerivAt (fun h : ℝ => Fμ (h, s)) (fderiv ℝ Fμ (0, s) (1, 0)) 0 :=
      HasFDerivAt.comp_hasDerivAt (f := fun h : ℝ => (h, s)) 0 hdFμ.hasFDerivAt hemb
    have hψ0_s : ψ_shift 0 (line_u s) = line_u s := hψ_zero (line_u s) hs_U
    have hc_vec : HasDerivAt (fun h : ℝ => ι (ψ_shift h (line_u s))) (S_ext (line_u s)) 0 := by
      have hd_ψ := hψ_deriv 0 (line_u s) hs_U
      rw [hψ0_s] at hd_ψ
      have hd_ι : HasFDerivAt ι (fderiv ℝ ι (line_u s)) (ψ_shift 0 (line_u s)) := by
        rw [hψ0_s]
        exact (hData.smooth_section.differentiable (by simp) (line_u s)).hasFDerivAt
      exact HasFDerivAt.comp_hasDerivAt (f := fun h : ℝ => ψ_shift h (line_u s)) 0 hd_ι hd_ψ
    have h2 : HasDerivAt (fun h : ℝ => Fμ (h, s)) ((S_ext (line_u s)) μ) 0 :=
      hasDerivAt_vec4_coord hc_vec μ
    exact h1.unique h2
  -- Relate the two second derivatives to hds and hdh_ev
  have hd_fderiv : DifferentiableAt ℝ (fderiv ℝ Fμ) (0, 0) :=
    (hFμ_c2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hlhs : HasDerivAt (fun h : ℝ => fderiv ℝ Fμ (h, 0) (0, 1))
      (fderiv ℝ (fderiv ℝ Fμ) (0, 0) (1, 0) (0, 1)) 0 := by
    let eval01 : (ℝ × ℝ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))
    have hc1 : HasFDerivAt (fun p : ℝ × ℝ => fderiv ℝ Fμ p (0, 1))
        (eval01.comp (fderiv ℝ (fderiv ℝ Fμ) (0, 0))) (0, 0) :=
      eval01.hasFDerivAt.comp (0, 0) hd_fderiv.hasFDerivAt
    have hemb : HasDerivAt (fun h : ℝ => (h, (0 : ℝ))) ((1 : ℝ), (0 : ℝ)) 0 :=
      (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) 0)
    exact HasFDerivAt.comp_hasDerivAt (f := fun h : ℝ => (h, (0 : ℝ))) 0 hc1 hemb
  have hrhs : HasDerivAt (fun s : ℝ => fderiv ℝ Fμ (0, s) (1, 0))
      (fderiv ℝ (fderiv ℝ Fμ) (0, 0) (0, 1) (1, 0)) 0 := by
    let eval10 : (ℝ × ℝ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))
    have hc1 : HasFDerivAt (fun p : ℝ × ℝ => fderiv ℝ Fμ p (1, 0))
        (eval10.comp (fderiv ℝ (fderiv ℝ Fμ) (0, 0))) (0, 0) :=
      eval10.hasFDerivAt.comp (0, 0) hd_fderiv.hasFDerivAt
    have hemb : HasDerivAt (fun s : ℝ => ((0 : ℝ), s)) ((0 : ℝ), (1 : ℝ)) 0 :=
      (hasDerivAt_const (0 : ℝ) 0).prodMk (hasDerivAt_id (0 : ℝ))
    exact HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => ((0 : ℝ), s)) 0 hc1 hemb
  have hS_deriv : HasDerivAt (fun s : ℝ => (S_ext (line_u s)) μ) ((fderiv ℝ S_ext q' u') μ) 0 := by
    have hS_hf : HasFDerivAt S_ext (fderiv ℝ S_ext q') (line_u 0) := by
      rw [hline_0]
      exact ((hS_sm.contDiffAt (hOpen_U.mem_nhds hq'_U)).differentiableAt (by simp)).hasFDerivAt
    have hc : HasDerivAt (fun s : ℝ => S_ext (line_u s)) (fderiv ℝ S_ext q' u') 0 :=
      HasFDerivAt.comp_hasDerivAt (f := line_u) 0 hS_hf hline_d
    exact hasDerivAt_vec4_coord hc μ
  have hrhs_eq : fderiv ℝ (fderiv ℝ Fμ) (0, 0) (0, 1) (1, 0) = (fderiv ℝ S_ext q' u') μ :=
    (hrhs.congr_of_eventuallyEq hdh_ev.symm).unique hS_deriv
  have hgoal_eq : (fun h : ℝ => (fderiv ℝ ι (ψ_shift h q') (fderiv ℝ (ψ_shift h) q' u')) μ) =
      fun h : ℝ => fderiv ℝ Fμ (h, 0) (0, 1) := by
    ext h; exact (hds h).symm
  rw [hgoal_eq, ← hrhs_eq, ← hsymm]
  exact hlhs


/-- Infinitesimal Killing property at `h = 0` of the section shift flow `ψ_shift`:
`(d/dh)|_{h=0} g_{ι(ψ_shift h q')}(d(ι ∘ ψ_shift h) v', d(ι ∘ ψ_shift h) w') = 0`
for all `q' ∈ unitSphere2` and `v', w' ∈ T_{q'} S²` (`0 sorry`). -/
private lemma hasDerivAt_shift_metric_at_zero
    {g : Sym2Field4} {T : VecField4} {ΦT : ℝ → Vec4 → Vec4}
    {Ω H : Set Vec4} {f_H : Vec4 → ℝ} {ι : Vec3 → Vec4}
    (hData : RotatingMeanDegenerateHorizonData4 g T ΦT Ω H f_H ι)
    {U_sh : Set Vec3} {ψ_shift : ℝ → Vec3 → Vec3}
    (hOpen_U : IsOpen U_sh)
    (hS2_U : unitSphere2 ⊆ U_sh)
    (hutan_sm : ContDiffOn ℝ (⊤ : ℕ∞) (sectionShiftTan3 g T ι) U_sh)
    (hψ_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry ψ_shift) ((Set.univ : Set ℝ) ×ˢ U_sh))
    (hψ_zero : ∀ q ∈ U_sh, ψ_shift 0 q = q)
    (hψ_deriv : ∀ τ : ℝ, ∀ q ∈ U_sh,
      HasDerivAt (fun s => ψ_shift s q) (sectionShiftTan3 g T ι (ψ_shift τ q)) τ)
    {q' v' w' : Vec3} (hq' : q' ∈ unitSphere2)
    (hqv' : @inner ℝ Vec3 _ q' v' = 0)
    (hqw' : @inner ℝ Vec3 _ q' w' = 0) :
    HasDerivAt
      (fun h : ℝ => bilinForm4 (g (ι (ψ_shift h q')))
        (fderiv ℝ ι (ψ_shift h q') (fderiv ℝ (ψ_shift h) q' v'))
        (fderiv ℝ ι (ψ_shift h q') (fderiv ℝ (ψ_shift h) q' w')))
      0 0 := by
  have hOpen := hData.vacuum.isOpen_domain
  have hq'_U : q' ∈ U_sh := hS2_U hq'
  let p' : Vec4 := ι q'
  have hp'_H : p' ∈ H := hData.section_mapsTo hq'
  have hp'_Ω : p' ∈ Ω := hData.section_mapsTo_domain hq'
  have hLor' := hData.vacuum.lorentzian p' hp'_Ω
  have hSymm : ∀ z ∈ Ω, (g z).IsSymm := fun z hz => (hData.vacuum.lorentzian z hz).isSymm
  have hdet_g : ∀ z ∈ Ω, (g z).det ≠ 0 := fun z hz => (hData.vacuum.lorentzian z hz).det_neg.ne
  let ℓ_H : VecField4 := lorentzGrad4 g f_H
  have hℓ_sm : ContDiffOn ℝ (⊤ : ℕ∞) ℓ_H Ω := by
    rw [contDiffOn_euclidean]; intro μ
    have hfn : (fun z => (ℓ_H z).ofLp μ) =
        fun z => ∑ ν : Fin 4, (g z)⁻¹ μ ν * pderiv4 ν f_H z := by ext z; rfl
    rw [hfn]
    exact ContDiffOn.sum fun ν _ =>
      (contDiffOn_matrix4_inv hData.vacuum.smooth hdet_g μ ν).mul
        (contDiffOn_iterPderiv4 hOpen hData.smooth_fH [ν])
  let S_ext : Vec3 → Vec4 := fun z => fderiv ℝ ι z (sectionShiftTan3 g T ι z)
  have hdfι : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ ι) :=
    hData.smooth_section.fderiv_right (m := (⊤ : ℕ∞)) (by simp)
  have hS_sm : ContDiffOn ℝ (⊤ : ℕ∞) S_ext U_sh :=
    hdfι.contDiffOn.clm_apply hutan_sm
  -- Evaluate fderiv ℝ S_ext q' u' along unitSphere2 curve β_u s = (1 + s² ‖u'‖²)^{-1/2} (q' + s • u')
  rcases hData.fH_regular p' hp'_H with ⟨μ₀, hμ₀⟩
  let L_raw : Vec4 := (pderiv4 μ₀ f_H p')⁻¹ • basisVec4 μ₀
  have hℓ_Lraw : bilinForm4 (g p') (ℓ_H p') L_raw = 1 := by
    rw [bilinForm4_lorentzGrad4_left_gnj hLor'.isSymm hLor'.det_neg.ne L_raw]
    dsimp [L_raw, basisVec4, EuclideanSpace.single]
    simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
    exact mul_inv_cancel₀ hμ₀
  rcases (sectionGeneratorVec4_collinear_with_lorentzGrad4_and_null hData hq').1 with
    ⟨c₀, hc₀_ne, hn₀_eq⟩
  have hc₀_val : bilinForm4 (g p') (sectionGeneratorVec4 g T ι q') L_raw = c₀ := by
    rw [hn₀_eq, bilinForm4_smul_left, hℓ_Lraw, mul_one]
  -- Smoothness of sectionGeneratorVec4 on a neighborhood of q'
  have hOpen_pre : IsOpen (ι ⁻¹' Ω) := hOpen.preimage hData.smooth_section.continuous
  have hdet_cont : ContinuousOn (fun z : Vec3 => (sectionGramMat3 g ι z).det) (ι ⁻¹' Ω) :=
    (contDiffOn_sectionGramMat3_det hData.vacuum.smooth hData.smooth_section).continuousOn
  let W_gram : Set Vec3 := {z ∈ ι ⁻¹' Ω | (sectionGramMat3 g ι z).det ≠ 0}
  have hOpen_Wg : IsOpen W_gram :=
    hdet_cont.isOpen_inter_preimage hOpen_pre isOpen_compl_singleton
  have hq'_Wg : q' ∈ W_gram :=
    ⟨hp'_Ω, (sectionGramMat3_det_pos hq' hLor'.isSymm (hData.section_spacelike q' hq')).ne'⟩
  have hngen_sm : ContDiffOn ℝ (⊤ : ℕ∞) (sectionGeneratorVec4 g T ι) W_gram := by
    have hsp := contDiffOn_sectionShiftParam3 (U₃ := W_gram)
      (fun _ hz => hz.1) (fun _ hz => hz.2)
      hData.vacuum.smooth hData.smooth_T hData.smooth_section
    have hT_comp := hData.smooth_T.comp hData.smooth_section.contDiffOn
      (fun _ (hz : _ ∈ W_gram) => hz.1)
    exact hT_comp.sub (hdfι.contDiffOn.clm_apply hsp)
  have hdS_formula : ∀ {u' : Vec3}, @inner ℝ Vec3 _ q' u' = 0 →
      ∃ c'_u : ℝ,
        fderiv ℝ S_ext q' u' =
          fderiv ℝ T p' (fderiv ℝ ι q' u') - c'_u • ℓ_H p' -
          c₀ • fderiv ℝ ℓ_H p' (fderiv ℝ ι q' u') := by
    intro u' hqu'
    let β : ℝ → Vec3 := fun s => (Real.sqrt (1 + s ^ 2 * ‖u'‖ ^ 2))⁻¹ • (q' + s • u')
    have hβ_0 : β 0 = q' := by simp [β]
    have hβ_S2 : ∀ s : ℝ, β s ∈ unitSphere2 := by
      intro s
      have hpos : 0 < 1 + s ^ 2 * ‖u'‖ ^ 2 := by positivity
      have hsq : ‖q' + s • u'‖ ^ 2 = 1 + s ^ 2 * ‖u'‖ ^ 2 := by
        have hq1 : ‖q'‖ = 1 := hq'
        rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
            real_inner_smul_right, real_inner_smul_left, real_inner_smul_left,
            real_inner_smul_right, hqu',
            show @inner ℝ Vec3 _ u' q' = 0 by rw [real_inner_comm, hqu'],
            real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hq1]
        ring
      have hnorm : ‖q' + s • u'‖ = Real.sqrt (1 + s ^ 2 * ‖u'‖ ^ 2) := by
        rw [← Real.sqrt_sq (norm_nonneg _), hsq]
      change ‖β s‖ = 1
      dsimp only [β]
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (Real.sqrt_pos.mpr hpos), hnorm,
          inv_mul_cancel₀ (Real.sqrt_pos.mpr hpos).ne']
    have hβ_deriv : HasDerivAt β u' 0 := by
      have hpoly : HasDerivAt (fun s : ℝ => 1 + s ^ 2 * ‖u'‖ ^ 2) 0 0 := by
        have h1 := ((hasDerivAt_id (0 : ℝ)).fun_pow 2).mul_const (‖u'‖ ^ 2)
        have h2 := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add h1
        dsimp only [id_eq] at h2
        convert h2 using 1; ring
      have hsqrt : HasDerivAt (fun s : ℝ => Real.sqrt (1 + s ^ 2 * ‖u'‖ ^ 2)) 0 0 := by
        have hs := hpoly.sqrt (by norm_num : (1 + (0 : ℝ) ^ 2 * ‖u'‖ ^ 2) ≠ 0)
        convert hs using 1; ring
      have hinv : HasDerivAt (fun s : ℝ => (Real.sqrt (1 + s ^ 2 * ‖u'‖ ^ 2))⁻¹) 0 0 := by
        have hi := hsqrt.inv (by norm_num : Real.sqrt (1 + (0 : ℝ) ^ 2 * ‖u'‖ ^ 2) ≠ 0)
        convert hi using 1; ring
      have hlin : HasDerivAt (fun s : ℝ => q' + s • u') u' 0 := by
        have h0 := (hasDerivAt_const (0 : ℝ) q').fun_add ((hasDerivAt_id (0 : ℝ)).smul_const u')
        dsimp only [id_eq] at h0; rwa [zero_add, one_smul] at h0
      have hsm := hinv.smul hlin
      change HasDerivAt β
        ((Real.sqrt (1 + (0 : ℝ) ^ 2 * ‖u'‖ ^ 2))⁻¹ • u' + (0 : ℝ) • (q' + (0 : ℝ) • u')) 0 at hsm
      have hval : ((Real.sqrt (1 + (0 : ℝ) ^ 2 * ‖u'‖ ^ 2))⁻¹ • u' +
          (0 : ℝ) • (q' + (0 : ℝ) • u')) = u' := by simp
      rwa [hval] at hsm
    -- Smoothness of denom_s and num_s along β near s = 0
    let denom_z : Vec3 → ℝ := fun z => bilinForm4 (g (ι z)) (ℓ_H (ι z)) L_raw
    let num_z : Vec3 → ℝ := fun z => bilinForm4 (g (ι z)) (sectionGeneratorVec4 g T ι z) L_raw
    have hdenom_sm : ContDiffOn ℝ (⊤ : ℕ∞) denom_z W_gram := by
      unfold denom_z bilinForm4
      refine ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ => ?_
      have hg_c := (hData.vacuum.smooth μ ν).comp hData.smooth_section.contDiffOn
        (fun _ (hz : _ ∈ W_gram) => hz.1)
      have hℓ_c := ((contDiffOn_const (c := EuclideanSpace.proj (𝕜 := ℝ) μ)).clm_apply hℓ_sm).comp
        hData.smooth_section.contDiffOn (fun _ (hz : _ ∈ W_gram) => hz.1)
      exact (hg_c.mul hℓ_c).mul contDiffOn_const
    have hnum_sm : ContDiffOn ℝ (⊤ : ℕ∞) num_z W_gram := by
      unfold num_z bilinForm4
      refine ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ => ?_
      have hg_c := (hData.vacuum.smooth μ ν).comp hData.smooth_section.contDiffOn
        (fun _ (hz : _ ∈ W_gram) => hz.1)
      have hn_c := (contDiffOn_const (c := EuclideanSpace.proj (𝕜 := ℝ) μ)).clm_apply hngen_sm
      exact (hg_c.mul hn_c).mul contDiffOn_const
    have hdenom_0 : denom_z q' = 1 := hℓ_Lraw
    have hnum_0 : num_z q' = c₀ := hc₀_val
    have hdenom_d : DifferentiableAt ℝ denom_z q' :=
      (hdenom_sm.contDiffAt (hOpen_Wg.mem_nhds hq'_Wg)).differentiableAt (by simp)
    let c_z : Vec3 → ℝ := fun z => num_z z / denom_z z
    have hc_z0 : c_z q' = c₀ := by dsimp [c_z]; rw [hnum_0, hdenom_0, div_one]
    have hden_ne0 : denom_z q' ≠ 0 := by rw [hdenom_0]; exact one_ne_zero
    have hc_zd : DifferentiableAt ℝ c_z q' :=
      (((hnum_sm.contDiffAt (hOpen_Wg.mem_nhds hq'_Wg)).div
        (hdenom_sm.contDiffAt (hOpen_Wg.mem_nhds hq'_Wg)) hden_ne0)).differentiableAt (by simp)
    have hc_β_d : HasDerivAt (fun s : ℝ => c_z (β s)) (fderiv ℝ c_z q' u') 0 := by
      have hf : HasFDerivAt c_z (fderiv ℝ c_z q') (β 0) := by
        rw [hβ_0]; exact hc_zd.hasFDerivAt
      exact HasFDerivAt.comp_hasDerivAt (f := β) 0 hf hβ_deriv
    -- Derivatives of S_ext ∘ β, T ∘ ι ∘ β, and ℓ_H ∘ ι ∘ β at s = 0
    have hι_β_d : HasDerivAt (fun s : ℝ => ι (β s)) (fderiv ℝ ι q' u') 0 := by
      have hf : HasFDerivAt ι (fderiv ℝ ι q') (β 0) := by
        rw [hβ_0]; exact (hData.smooth_section.differentiable (by simp) q').hasFDerivAt
      exact HasFDerivAt.comp_hasDerivAt (f := β) 0 hf hβ_deriv
    have hS_β_d : HasDerivAt (fun s : ℝ => S_ext (β s)) (fderiv ℝ S_ext q' u') 0 := by
      have hf : HasFDerivAt S_ext (fderiv ℝ S_ext q') (β 0) := by
        rw [hβ_0]; exact ((hS_sm.contDiffAt (hOpen_U.mem_nhds hq'_U)).differentiableAt (by simp)).hasFDerivAt
      exact HasFDerivAt.comp_hasDerivAt (f := β) 0 hf hβ_deriv
    have hT_β_d : HasDerivAt (fun s : ℝ => T (ι (β s))) (fderiv ℝ T p' (fderiv ℝ ι q' u')) 0 := by
      have hf : HasFDerivAt T (fderiv ℝ T p') (ι (β 0)) := by
        rw [hβ_0]
        exact ((hData.smooth_T.contDiffAt (hOpen.mem_nhds hp'_Ω)).differentiableAt (by simp)).hasFDerivAt
      exact HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => ι (β s)) 0 hf hι_β_d
    have hℓ_β_d : HasDerivAt (fun s : ℝ => ℓ_H (ι (β s)))
        (fderiv ℝ ℓ_H p' (fderiv ℝ ι q' u')) 0 := by
      have hf : HasFDerivAt ℓ_H (fderiv ℝ ℓ_H p') (ι (β 0)) := by
        rw [hβ_0]
        exact ((hℓ_sm.contDiffAt (hOpen.mem_nhds hp'_Ω)).differentiableAt (by simp)).hasFDerivAt
      exact HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => ι (β s)) 0 hf hι_β_d
    have hsmul_d : HasDerivAt (fun s : ℝ => c_z (β s) • ℓ_H (ι (β s)))
        (c₀ • fderiv ℝ ℓ_H p' (fderiv ℝ ι q' u') + fderiv ℝ c_z q' u' • ℓ_H p') 0 := by
      have hs := hc_β_d.smul hℓ_β_d
      change HasDerivAt (fun s : ℝ => c_z (β s) • ℓ_H (ι (β s))) _ 0 at hs
      rwa [hβ_0, hc_z0] at hs
    have hrhs_d : HasDerivAt (fun s : ℝ => T (ι (β s)) - c_z (β s) • ℓ_H (ι (β s)))
        (fderiv ℝ T p' (fderiv ℝ ι q' u') -
          (c₀ • fderiv ℝ ℓ_H p' (fderiv ℝ ι q' u') + fderiv ℝ c_z q' u' • ℓ_H p')) 0 :=
      hT_β_d.fun_sub hsmul_d
    -- Eventual equality S_ext (β s) = T (ι (β s)) - c_z (β s) • ℓ_H (ι (β s)) near s = 0
    have hβ_cont : ContinuousAt β 0 := hβ_deriv.continuousAt
    have hdenom_ne_nhds : ∀ᶠ s in 𝓝 (0 : ℝ), denom_z (β s) ≠ 0 := by
      have hc_den : ContinuousAt (fun s : ℝ => denom_z (β s)) 0 := by
        have hd0 : ContinuousAt denom_z (β 0) := by
          rw [hβ_0]; exact hdenom_d.continuousAt
        exact ContinuousAt.comp (f := β) hd0 hβ_cont
      exact hc_den.eventually_ne (by dsimp; rw [hβ_0, hdenom_0]; exact one_ne_zero)
    have hev_eq : (fun s : ℝ => T (ι (β s)) - c_z (β s) • ℓ_H (ι (β s))) =ᶠ[𝓝 (0 : ℝ)]
        fun s : ℝ => S_ext (β s) := by
      filter_upwards [hdenom_ne_nhds] with s hden_ne
      have hs_S2 : β s ∈ unitSphere2 := hβ_S2 s
      rcases (sectionGeneratorVec4_collinear_with_lorentzGrad4_and_null hData hs_S2).1 with
        ⟨cs, _, hns_eq⟩
      have hnum_eq : num_z (β s) = cs * denom_z (β s) := by
        dsimp only [num_z, denom_z]
        rw [hns_eq, bilinForm4_smul_left]
      have hcs_eq : c_z (β s) = cs := by
        dsimp only [c_z]; rw [hnum_eq, mul_div_cancel_right₀ _ hden_ne]
      dsimp only [S_ext]
      rw [sectionShiftTan3_eq_on_unitSphere2 hData hs_S2, hcs_eq, ← hns_eq]
      unfold sectionGeneratorVec4 sectionShiftVec4
      abel
    refine ⟨fderiv ℝ c_z q' u', ?_⟩
    have hun := hS_β_d.unique (hrhs_d.congr_of_eventuallyEq hev_eq.symm)
    rw [hun]; abel
  -- Differentiate M₀(h) = bilinForm4 (g (γ h)) (V_v h) (V_w h) at h = 0
  rcases hdS_formula hqv' with ⟨cv', hdS_v⟩
  rcases hdS_formula hqw' with ⟨cw', hdS_w⟩
  let γ : ℝ → Vec4 := fun h => ι (ψ_shift h q')
  let V_v : ℝ → Vec4 := fun h => fderiv ℝ ι (ψ_shift h q') (fderiv ℝ (ψ_shift h) q' v')
  let V_w : ℝ → Vec4 := fun h => fderiv ℝ ι (ψ_shift h q') (fderiv ℝ (ψ_shift h) q' w')
  have hψ0_eq : ψ_shift 0 q' = q' := hψ_zero q' hq'_U
  have hψ0_id : fderiv ℝ (ψ_shift 0) q' = ContinuousLinearMap.id ℝ Vec3 := by
    have hev : ψ_shift 0 =ᶠ[𝓝 q'] id := by
      filter_upwards [hOpen_U.mem_nhds hq'_U] with z hz using hψ_zero z hz
    rw [hev.fderiv_eq, fderiv_id]
  let E_v : Vec4 := fderiv ℝ ι q' v'
  let E_w : Vec4 := fderiv ℝ ι q' w'
  have hγ_0 : γ 0 = p' := by dsimp [γ, p']; rw [hψ0_eq]
  have hVv_0 : V_v 0 = E_v := by dsimp [V_v, E_v]; rw [hψ0_eq, hψ0_id]; simp
  have hVw_0 : V_w 0 = E_w := by dsimp [V_w, E_w]; rw [hψ0_eq, hψ0_id]; simp
  have hSq' : S_ext q' = T p' - c₀ • ℓ_H p' := by
    dsimp only [S_ext, p']
    rw [sectionShiftTan3_eq_on_unitSphere2 hData hq']
    have h1 : sectionGeneratorVec4 g T ι q' = T (ι q') - fderiv ℝ ι q' (sectionShiftParam3 g T ι q') := rfl
    rw [hn₀_eq] at h1
    calc fderiv ℝ ι q' (sectionShiftParam3 g T ι q')
        = T (ι q') - (T (ι q') - fderiv ℝ ι q' (sectionShiftParam3 g T ι q')) := by abel
      _ = T (ι q') - c₀ • ℓ_H (ι q') := by rw [← h1]
  have hγ_d : HasDerivAt γ (T p' - c₀ • ℓ_H p') 0 := by
    rw [← hSq']
    have hd_ψ := hψ_deriv 0 q' hq'_U
    rw [hψ0_eq] at hd_ψ
    have hd_ι : HasFDerivAt ι (fderiv ℝ ι q') (ψ_shift 0 q') := by
      rw [hψ0_eq]; exact (hData.smooth_section.differentiable (by simp) q').hasFDerivAt
    exact HasFDerivAt.comp_hasDerivAt (f := fun h => ψ_shift h q') 0 hd_ι hd_ψ
  have hVv_d : HasDerivAt V_v (fderiv ℝ S_ext q' v') 0 :=
    hasDerivAt_fderiv_section_shift_at_zero hData hOpen_U hS2_U hutan_sm hψ_sm hψ_zero hψ_deriv hq' v'
  have hVw_d : HasDerivAt V_w (fderiv ℝ S_ext q' w') 0 :=
    hasDerivAt_fderiv_section_shift_at_zero hData hOpen_U hS2_U hutan_sm hψ_sm hψ_zero hψ_deriv hq' w'
  have hgγ_d : ∀ μ ν : Fin 4,
      HasDerivAt (fun h : ℝ => g (γ h) μ ν)
        (∑ σ : Fin 4, (T p' σ - c₀ * ℓ_H p' σ) * pderiv4 σ (fun x => g x μ ν) p') 0 := by
    intro μ ν
    have hgd : HasFDerivAt (fun x => g x μ ν) (fderiv ℝ (fun x => g x μ ν) p') (γ 0) := by
      rw [hγ_0]
      exact (((hData.vacuum.smooth μ ν).contDiffAt (hOpen.mem_nhds hp'_Ω)).differentiableAt
        (by simp)).hasFDerivAt
    have hc : HasDerivAt (fun h : ℝ => g (γ h) μ ν)
        (fderiv ℝ (fun x => g x μ ν) p' (T p' - c₀ • ℓ_H p')) 0 :=
      HasFDerivAt.comp_hasDerivAt (f := γ) 0 hgd hγ_d
    have hval : fderiv ℝ (fun x => g x μ ν) p' (T p' - c₀ • ℓ_H p') =
        ∑ σ : Fin 4, (T p' σ - c₀ * ℓ_H p' σ) * pderiv4 σ (fun x => g x μ ν) p' := by
      rw [fderiv_real_apply_eq_sum_pderiv4]
      simp [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    rwa [hval] at hc
  -- Sum over μ, ν ∈ Fin 4
  have hsum_d :
      HasDerivAt
        (fun h : ℝ => ∑ μ : Fin 4, ∑ ν : Fin 4, g (γ h) μ ν * V_v h μ * V_w h ν)
        (∑ μ : Fin 4, ∑ ν : Fin 4,
          (((∑ σ : Fin 4, (T p' σ - c₀ * ℓ_H p' σ) * pderiv4 σ (fun x => g x μ ν) p') *
              E_v μ +
            g p' μ ν * (fderiv ℝ S_ext q' v') μ) * E_w ν +
           (g p' μ ν * E_v μ) * (fderiv ℝ S_ext q' w') ν)) 0 := by
    have hs := HasDerivAt.sum (u := (univ : Finset (Fin 4)))
      (A := fun (μ : Fin 4) (h : ℝ) => ∑ ν : Fin 4, g (γ h) μ ν * V_v h μ * V_w h ν)
      fun μ _ => by
        have hs2 := HasDerivAt.sum (u := (univ : Finset (Fin 4)))
          (A := fun (ν : Fin 4) (h : ℝ) => g (γ h) μ ν * V_v h μ * V_w h ν)
          fun ν _ => by
            have hm1 := (hgγ_d μ ν).mul (hasDerivAt_vec4_coord hVv_d μ)
            have hm2 := hm1.mul (hasDerivAt_vec4_coord hVw_d ν)
            simp only [Pi.mul_apply] at hm2
            rwa [hγ_0, hVv_0, hVw_0] at hm2
        simpa [Finset.sum_fn] using hs2
    simpa [Finset.sum_fn] using hs
  -- Show the derivative sum equals 0 using Killing equation for T, orthogonality of ℓ_H, and B_{ℓ_H} = 0
  have hT_d : DifferentiableAt ℝ T p' :=
    (hData.smooth_T.contDiffAt (hOpen.mem_nhds hp'_Ω)).differentiableAt (by simp)
  have hℓ_d : DifferentiableAt ℝ ℓ_H p' :=
    (hℓ_sm.contDiffAt (hOpen.mem_nhds hp'_Ω)).differentiableAt (by simp)
  have hdfT : ∀ u : Vec4, ∀ σ : Fin 4,
      (fderiv ℝ T p' u) σ = ∑ μ : Fin 4, u μ * pderiv4 μ (fun x => T x σ) p' := by
    intro u σ
    rw [fderiv_apply_eq_jacobianMat4_mulVec hT_d u σ]
    exact Finset.sum_congr rfl fun μ _ => mul_comm _ _
  have hdfℓ : ∀ u : Vec4, ∀ σ : Fin 4,
      (fderiv ℝ ℓ_H p' u) σ = ∑ μ : Fin 4, u μ * pderiv4 μ (fun x => ℓ_H x σ) p' := by
    intro u σ
    rw [fderiv_apply_eq_jacobianMat4_mulVec hℓ_d u σ]
    exact Finset.sum_congr rfl fun μ _ => mul_comm _ _
  have hℓ_orth_u : ∀ {u' : Vec3}, @inner ℝ Vec3 _ q' u' = 0 →
      bilinForm4 (g p') (ℓ_H p') (fderiv ℝ ι q' u') = 0 := by
    intro u' hqu'
    have horth_n := (sectionGeneratorVec4_orthog_and_ne_zero hq' hLor'.isSymm
      (hData.section_spacelike q' hq') (hData.slicing_transverse q' hq')).2.1 u' hqu'
    rw [hn₀_eq, bilinForm4_smul_left] at horth_n
    exact (mul_eq_zero.mp horth_n).resolve_left hc₀_ne
  have hℓ_Ev : bilinForm4 (g p') E_v (ℓ_H p') = 0 := by
    rw [bilinForm4_symm hLor'.isSymm]; exact hℓ_orth_u hqv'
  have hℓ_Ew : bilinForm4 (g p') (ℓ_H p') E_w = 0 := hℓ_orth_u hqw'
  have hlie_T : bilinForm4 (lieDerivMetric4 T g p') E_v E_w = 0 := by
    unfold bilinForm4
    convert Finset.sum_const_zero with μ _
    convert Finset.sum_const_zero with ν _
    rw [hData.killing_T p' hp'_Ω μ ν, zero_mul, zero_mul]
  have hlie_ℓ : bilinForm4 (lieDerivMetric4 ℓ_H g p') E_v E_w = 0 := by
    rw [← killing_covDerivAlongVec4_eq_lieDerivMetric4 hOpen hSymm hdet_g hp'_Ω E_v E_w,
        horizon_second_fundamental_form_zero hData hq' hqv' hqw',
        horizon_second_fundamental_form_zero hData hq' hqw' hqv', add_zero]
  have hval_zero :
      (∑ μ : Fin 4, ∑ ν : Fin 4,
        (((∑ σ : Fin 4, (T p' σ - c₀ * ℓ_H p' σ) * pderiv4 σ (fun x => g x μ ν) p') *
            E_v μ +
          g p' μ ν * (fderiv ℝ S_ext q' v') μ) * E_w ν +
         (g p' μ ν * E_v μ) * (fderiv ℝ S_ext q' w') ν)) = 0 := by
    have hcalc :
        (∑ μ : Fin 4, ∑ ν : Fin 4,
          (((∑ σ : Fin 4, (T p' σ - c₀ * ℓ_H p' σ) * pderiv4 σ (fun x => g x μ ν) p') *
              E_v μ +
            g p' μ ν * (fderiv ℝ S_ext q' v') μ) * E_w ν +
           (g p' μ ν * E_v μ) * (fderiv ℝ S_ext q' w') ν)) =
        bilinForm4 (lieDerivMetric4 T g p') E_v E_w -
        c₀ * bilinForm4 (lieDerivMetric4 ℓ_H g p') E_v E_w -
        cv' * bilinForm4 (g p') (ℓ_H p') E_w -
        cw' * bilinForm4 (g p') E_v (ℓ_H p') := by
      rw [hdS_v, hdS_w]
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hdfT, hdfℓ]
      unfold bilinForm4 lieDerivMetric4
      simp only [Fin.sum_univ_four]
      ring
    rw [hcalc, hlie_T, hlie_ℓ, hℓ_Ew, hℓ_Ev]; ring
  rw [hval_zero] at hsum_d
  exact hsum_d

/-- **Section Shift Isometry Theorem (`0 sorry`)**:
The global norm-preserving shift flow `ψ_shift : ℝ → Vec3 → Vec3` preserves `T S²` and is an exact
Riemannian isometry of the induced section metric `γ_ι = ι^* g` on `unitSphere2` for all `τ ∈ ℝ`. -/
theorem shift_flow_preserves_section_metric
    {g : Sym2Field4} {T : VecField4} {ΦT : ℝ → Vec4 → Vec4}
    {Ω H : Set Vec4} {f_H : Vec4 → ℝ} {ι : Vec3 → Vec4}
    (hData : RotatingMeanDegenerateHorizonData4 g T ΦT Ω H f_H ι)
    {U_sh : Set Vec3} {ψ_shift : ℝ → Vec3 → Vec3}
    (hOpen_U : IsOpen U_sh)
    (hS2_U : unitSphere2 ⊆ U_sh)
    (hutan_sm : ContDiffOn ℝ (⊤ : ℕ∞) (sectionShiftTan3 g T ι) U_sh)
    (hψ_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry ψ_shift) ((Set.univ : Set ℝ) ×ˢ U_sh))
    (hψ_norm : ∀ τ : ℝ, ∀ q ∈ U_sh, ‖ψ_shift τ q‖ = ‖q‖)
    (hψ_S2 : ∀ τ : ℝ, MapsTo (ψ_shift τ) unitSphere2 unitSphere2)
    (hψ_zero : ∀ q ∈ U_sh, ψ_shift 0 q = q)
    (hψ_deriv : ∀ τ : ℝ, ∀ q ∈ U_sh,
      HasDerivAt (fun s => ψ_shift s q) (sectionShiftTan3 g T ι (ψ_shift τ q)) τ)
    (hψ_add : ∀ τ s : ℝ, ∀ q ∈ U_sh, ψ_shift (τ + s) q = ψ_shift τ (ψ_shift s q))
    (τ : ℝ) {q v w : Vec3} (hq : q ∈ unitSphere2)
    (hqv : @inner ℝ Vec3 _ q v = 0) (hqw : @inner ℝ Vec3 _ q w = 0) :
    @inner ℝ Vec3 _ (ψ_shift τ q) (fderiv ℝ (ψ_shift τ) q v) = 0 ∧
    bilinForm4 (g (ι (ψ_shift τ q)))
      (fderiv ℝ ι (ψ_shift τ q) (fderiv ℝ (ψ_shift τ) q v))
      (fderiv ℝ ι (ψ_shift τ q) (fderiv ℝ (ψ_shift τ) q w)) =
      bilinForm4 (g (ι q)) (fderiv ℝ ι q v) (fderiv ℝ ι q w) := by
  have hψt_sm : ∀ t : ℝ, ContDiffOn ℝ (⊤ : ℕ∞) (ψ_shift t) U_sh := fun t =>
    hψ_sm.comp (contDiff_const.contDiffOn.prodMk contDiffOn_id) (fun _ hz => ⟨trivial, hz⟩)
  -- 1. ψ_shift t preserves sphere tangency
  have htan : ∀ t : ℝ, ∀ u : Vec3, @inner ℝ Vec3 _ q u = 0 →
      @inner ℝ Vec3 _ (ψ_shift t q) (fderiv ℝ (ψ_shift t) q u) = 0 := by
    intro t u hqu
    have hq_U : q ∈ U_sh := hS2_U hq
    let γ_u : ℝ → Vec3 := fun s => q + s • u
    have hγu_0 : γ_u 0 = q := by simp [γ_u]
    have hγu_cont : Continuous γ_u :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hγu_d : HasDerivAt γ_u u 0 := by
      have h0 := (hasDerivAt_const (0 : ℝ) q).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const u)
      dsimp only [id_eq] at h0; rwa [zero_add, one_smul] at h0
    have hψ_hf : HasFDerivAt (ψ_shift t) (fderiv ℝ (ψ_shift t) q) (γ_u 0) := by
      rw [hγu_0]
      exact (((hψt_sm t).contDiffAt (hOpen_U.mem_nhds hq_U)).differentiableAt (by simp)).hasFDerivAt
    have hψγ_d : HasDerivAt (fun s : ℝ => ψ_shift t (γ_u s)) (fderiv ℝ (ψ_shift t) q u) 0 :=
      HasFDerivAt.comp_hasDerivAt (f := γ_u) 0 hψ_hf hγu_d
    have hd_lhs := hψγ_d.inner ℝ hψγ_d
    have hd_rhs := hγu_d.inner ℝ hγu_d
    rw [hγu_0] at hd_lhs hd_rhs
    have hev : (fun s : ℝ => @inner ℝ Vec3 _ (ψ_shift t (γ_u s)) (ψ_shift t (γ_u s))) =ᶠ[𝓝 (0 : ℝ)]
        fun s : ℝ => @inner ℝ Vec3 _ (γ_u s) (γ_u s) := by
      filter_upwards [hγu_cont.continuousAt.preimage_mem_nhds
        (hOpen_U.mem_nhds (by simpa [hγu_0] using hq_U))] with s hs_U
      rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hψ_norm t (γ_u s) hs_U]
    have hun := hd_lhs.unique (hd_rhs.congr_of_eventuallyEq hev)
    linarith [hun, hqu,
      real_inner_comm (ψ_shift t q) (fderiv ℝ (ψ_shift t) q u),
      real_inner_comm q u]
  refine ⟨htan τ v hqv, ?_⟩
  -- 2. M(t) has derivative 0 everywhere on ℝ by the flow group law + hasDerivAt_shift_metric_at_zero
  let M : ℝ → ℝ := fun t =>
    bilinForm4 (g (ι (ψ_shift t q)))
      (fderiv ℝ ι (ψ_shift t q) (fderiv ℝ (ψ_shift t) q v))
      (fderiv ℝ ι (ψ_shift t q) (fderiv ℝ (ψ_shift t) q w))
  have hM_deriv : ∀ t : ℝ, HasDerivAt M 0 t := by
    intro t
    have hq_U : q ∈ U_sh := hS2_U hq
    let q' : Vec3 := ψ_shift t q
    have hq'_S2 : q' ∈ unitSphere2 := hψ_S2 t hq
    have hq'_U : q' ∈ U_sh := hS2_U hq'_S2
    let v' : Vec3 := fderiv ℝ (ψ_shift t) q v
    let w' : Vec3 := fderiv ℝ (ψ_shift t) q w
    have hqv' : @inner ℝ Vec3 _ q' v' = 0 := htan t v hqv
    have hqw' : @inner ℝ Vec3 _ q' w' = 0 := htan t w hqw
    have h0 := hasDerivAt_shift_metric_at_zero hData hOpen_U hS2_U hutan_sm hψ_sm hψ_zero hψ_deriv
      hq'_S2 hqv' hqw'
    have hshift_eq : ∀ h : ℝ,
        M (t + h) =
          bilinForm4 (g (ι (ψ_shift h q')))
            (fderiv ℝ ι (ψ_shift h q') (fderiv ℝ (ψ_shift h) q' v'))
            (fderiv ℝ ι (ψ_shift h q') (fderiv ℝ (ψ_shift h) q' w')) := by
      intro h
      have hpt : ψ_shift (t + h) q = ψ_shift h q' := by
        rw [add_comm t h, hψ_add h t q hq_U]
      have hev_comp : ψ_shift (t + h) =ᶠ[𝓝 q] (ψ_shift h ∘ ψ_shift t) := by
        filter_upwards [hOpen_U.mem_nhds hq_U] with z hz
        dsimp only [Function.comp_apply]
        rw [add_comm t h, hψ_add h t z hz]
      have hd_t : DifferentiableAt ℝ (ψ_shift t) q :=
        ((hψt_sm t).contDiffAt (hOpen_U.mem_nhds hq_U)).differentiableAt (by simp)
      have hd_h : DifferentiableAt ℝ (ψ_shift h) q' :=
        ((hψt_sm h).contDiffAt (hOpen_U.mem_nhds hq'_U)).differentiableAt (by simp)
      have hdf_comp : ∀ u : Vec3,
          fderiv ℝ (ψ_shift (t + h)) q u = fderiv ℝ (ψ_shift h) q' (fderiv ℝ (ψ_shift t) q u) := by
        intro u
        rw [hev_comp.fderiv_eq, fderiv_comp q hd_h hd_t]
        rfl
      dsimp only [M, v', w']
      rw [hpt, hdf_comp v, hdf_comp w]
    let sub_t : ℝ → ℝ := fun s => s - t
    have hsub_d : HasDerivAt sub_t 1 t := by
      simpa [sub_t] using (hasDerivAt_id t).sub_const t
    have h0_sub : HasDerivAt
        (fun h : ℝ => bilinForm4 (g (ι (ψ_shift h q')))
          (fderiv ℝ ι (ψ_shift h q') (fderiv ℝ (ψ_shift h) q' v'))
          (fderiv ℝ ι (ψ_shift h q') (fderiv ℝ (ψ_shift h) q' w')))
        0 (sub_t t) := by
      have hst : sub_t t = 0 := sub_self t
      rwa [hst]
    have hcomp := HasDerivAt.comp (h := sub_t) t h0_sub hsub_d
    have hfn : (fun s : ℝ =>
        bilinForm4 (g (ι (ψ_shift (s - t) q')))
          (fderiv ℝ ι (ψ_shift (s - t) q') (fderiv ℝ (ψ_shift (s - t)) q' v'))
          (fderiv ℝ ι (ψ_shift (s - t) q') (fderiv ℝ (ψ_shift (s - t)) q' w'))) = M := by
      ext s
      rw [← hshift_eq (s - t), add_sub_cancel]
    dsimp only [Function.comp_def] at hcomp
    rw [zero_mul] at hcomp
    rwa [hfn] at hcomp
  have hM_const : M τ = M 0 := by
    have hdiff : Differentiable ℝ M := fun t => (hM_deriv t).differentiableAt
    have hf0 : ∀ t : ℝ, deriv M t = 0 := fun t => (hM_deriv t).deriv
    exact is_const_of_deriv_eq_zero hdiff hf0 τ 0
  have hM0 : M 0 = bilinForm4 (g (ι q)) (fderiv ℝ ι q v) (fderiv ℝ ι q w) := by
    have hq_U : q ∈ U_sh := hS2_U hq
    have h0q : ψ_shift 0 q = q := hψ_zero q hq_U
    have hev : ψ_shift 0 =ᶠ[𝓝 q] id := by
      filter_upwards [hOpen_U.mem_nhds hq_U] with z hz using hψ_zero z hz
    have hdf0 : fderiv ℝ (ψ_shift 0) q = ContinuousLinearMap.id ℝ Vec3 := by
      rw [hev.fderiv_eq, fderiv_id]
    dsimp only [M]
    rw [h0q, hdf0]; simp
  rwa [hM0] at hM_const


/-!
## Part 3: 2D Koszul ODE Clopen Isometry Rigidity on `unitSphere2`
-/

/-- Partial derivative `∂_a h(x)` on `Fin 2 → ℝ`. -/
def pderiv2 (a : Fin 2) (h : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) : ℝ :=
  fderiv ℝ h x (Pi.single a 1)

/-- 2D Levi-Civita Christoffel symbols `Γ^k_{ab}(x)` of a `2 × 2` metric matrix `G(x)`. -/
def christoffel2 (G : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
    (x : Fin 2 → ℝ) (k a b : Fin 2) : ℝ :=
  (1 / 2 : ℝ) * ∑ r : Fin 2, (G x)⁻¹ k r *
    (pderiv2 a (fun z => G z b r) x +
     pderiv2 b (fun z => G z a r) x -
     pderiv2 r (fun z => G z a b) x)

/-- Open unit disk `B₂(0, 1) = {x : Fin 2 → ℝ | x₀² + x₁² < 1}`. -/
def unitDisk2 : Set (Fin 2 → ℝ) :=
  {x : Fin 2 → ℝ | (x 0) ^ 2 + (x 1) ^ 2 < 1}

lemma isOpen_unitDisk2 : IsOpen unitDisk2 := by
  have hc : Continuous (fun x : Fin 2 → ℝ => (x 0) ^ 2 + (x 1) ^ 2) :=
    ((continuous_apply 0).pow 2).add ((continuous_apply 1).pow 2)
  exact isOpen_lt hc continuous_const

/-- Euclidean-orthonormal frame `(q₀, u₁, u₂)` on `Vec3` for any `q₀ ∈ unitSphere2` (`0 sorry`). -/
lemma exists_euclidean_orthonormal_frame_at_sphere
    {q₀ : Vec3} (hq₀ : q₀ ∈ unitSphere2) :
    ∃ u₁ u₂ : Vec3,
      @inner ℝ Vec3 _ q₀ u₁ = 0 ∧
      @inner ℝ Vec3 _ q₀ u₂ = 0 ∧
      @inner ℝ Vec3 _ u₁ u₁ = 1 ∧
      @inner ℝ Vec3 _ u₂ u₂ = 1 ∧
      @inner ℝ Vec3 _ u₁ u₂ = 0 ∧
      ∀ z : Vec3,
        z = (@inner ℝ Vec3 _ u₁ z) • u₁ + (@inner ℝ Vec3 _ u₂ z) • u₂ +
            (@inner ℝ Vec3 _ q₀ z) • q₀ := by
  have hq_sq : @inner ℝ Vec3 _ q₀ q₀ = 1 := by
    have hn : ‖q₀‖ = 1 := hq₀
    rw [real_inner_self_eq_norm_sq, hn]; norm_num
  have hq_norm : (q₀ 0) ^ 2 + (q₀ 1) ^ 2 + (q₀ 2) ^ 2 = 1 := by
    have h1 := hq_sq; rw [vec3_inner_eq_sum] at h1; simp only [Fin.sum_univ_three] at h1; linarith
  have hbasis : ∃ u₁ u₂ : Vec3,
      @inner ℝ Vec3 _ q₀ u₁ = 0 ∧ @inner ℝ Vec3 _ q₀ u₂ = 0 ∧
      @inner ℝ Vec3 _ u₁ u₁ = 1 ∧ @inner ℝ Vec3 _ u₂ u₂ = 1 ∧
      @inner ℝ Vec3 _ u₁ u₂ = 0 := by
    by_cases h01 : (q₀ 0) ^ 2 + (q₀ 1) ^ 2 = 0
    · have hq0 : q₀ 0 = 0 := by nlinarith [sq_nonneg (q₀ 0), sq_nonneg (q₀ 1)]
      have hq1 : q₀ 1 = 0 := by nlinarith [sq_nonneg (q₀ 0), sq_nonneg (q₀ 1)]
      refine ⟨mkVec3 1 0 0, mkVec3 0 1 0, ?_, ?_, ?_, ?_, ?_⟩ <;>
        (rw [vec3_inner_eq_sum]; simp [Fin.sum_univ_three, hq0, hq1])
    · have h01_pos : 0 < (q₀ 0) ^ 2 + (q₀ 1) ^ 2 :=
        lt_of_le_of_ne (by positivity) (Ne.symm h01)
      let r := Real.sqrt ((q₀ 0) ^ 2 + (q₀ 1) ^ 2)
      have hr_pos : 0 < r := Real.sqrt_pos.mpr h01_pos
      have hr_sq : r ^ 2 = (q₀ 0) ^ 2 + (q₀ 1) ^ 2 := Real.sq_sqrt h01_pos.le
      refine ⟨mkVec3 (-q₀ 2 * q₀ 0 / r) (-q₀ 2 * q₀ 1 / r) r,
              mkVec3 (-q₀ 1 / r) (q₀ 0 / r) 0, ?_, ?_, ?_, ?_, ?_⟩
      · rw [vec3_inner_eq_sum]; simp only [Fin.sum_univ_three, mkVec3_zero, mkVec3_one, mkVec3_two]
        field_simp [hr_pos.ne']; linear_combination q₀ 2 * hr_sq
      · rw [vec3_inner_eq_sum]; simp only [Fin.sum_univ_three, mkVec3_zero, mkVec3_one, mkVec3_two]
        field_simp [hr_pos.ne']; ring
      · rw [vec3_inner_eq_sum]; simp only [Fin.sum_univ_three, mkVec3_zero, mkVec3_one, mkVec3_two]
        field_simp [hr_pos.ne']
        linear_combination (r ^ 2 - (q₀ 2) ^ 2) * hr_sq + r ^ 2 * hq_norm
      · rw [vec3_inner_eq_sum]; simp only [Fin.sum_univ_three, mkVec3_zero, mkVec3_one, mkVec3_two]
        field_simp [hr_pos.ne']; linarith [hr_sq]
      · rw [vec3_inner_eq_sum]; simp only [Fin.sum_univ_three, mkVec3_zero, mkVec3_one, mkVec3_two]
        field_simp [hr_pos.ne']; ring
  rcases hbasis with ⟨u₁, u₂, hqu₁, hqu₂, hu₁, hu₂, hu₁₂⟩
  refine ⟨u₁, u₂, hqu₁, hqu₂, hu₁, hu₂, hu₁₂, ?_⟩
  intro z
  let cols3 : Fin 3 → Vec3 := ![u₁, u₂, q₀]
  let M₃ : Matrix (Fin 3) (Fin 3) ℝ := fun i j => cols3 j i
  have hGram3 : M₃.transpose * M₃ = 1 := by
    ext i j
    have hent : (M₃.transpose * M₃) i j = @inner ℝ Vec3 _ (cols3 i) (cols3 j) := by
      rw [vec3_inner_eq_sum]; rfl
    rw [hent]
    fin_cases i <;> fin_cases j <;> dsimp only [cols3]
    · exact hu₁
    · exact hu₁₂
    · rw [real_inner_comm]; exact hqu₁
    · rw [real_inner_comm]; exact hu₁₂
    · exact hu₂
    · rw [real_inner_comm]; exact hqu₂
    · exact hqu₁
    · exact hqu₂
    · exact hq_sq
  have hMt_det_ne : M₃.transpose.det ≠ 0 := by
    intro h0
    have hd := congr_arg Matrix.det hGram3
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at hd
    exact zero_ne_one hd
  have hM_right : M₃ * M₃.transpose = 1 := by
    calc M₃ * M₃.transpose
        = ((M₃.transpose)⁻¹ * M₃.transpose) * (M₃ * M₃.transpose) := by
          rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hMt_det_ne), Matrix.one_mul]
      _ = (M₃.transpose)⁻¹ * ((M₃.transpose * M₃) * M₃.transpose) := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [hGram3, Matrix.one_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hMt_det_ne)]
  have hMM : ∀ i k : Fin 3,
      (M₃ * M₃.transpose) i k = u₁ i * u₁ k + u₂ i * u₂ k + q₀ i * q₀ k := by
    intro i k
    change ∑ j : Fin 3, cols3 j i * cols3 j k = _
    simp only [Fin.sum_univ_three, cols3]; rfl
  ext i
  have hz_id : z i = ∑ k : Fin 3, (M₃ * M₃.transpose) i k * z k := by
    rw [hM_right]; simp [Matrix.one_apply]
  conv_lhs => rw [hz_id]
  simp_rw [hMM]
  rw [vec3_inner_eq_sum u₁ z, vec3_inner_eq_sum u₂ z, vec3_inner_eq_sum q₀ z]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_three]
  ring

/-- **2D Koszul Pullback Second-Order PDE (`0 sorry`)**:
If `G : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ` is `C^∞`, symmetric, and invertible on open `U₂`,
and `F : (Fin 2 → ℝ) → (Fin 2 → ℝ)` is `C^∞` on open `D₂` with `MapsTo F D₂ U₂` and
`G x a b = ∑_{c,d} G (F x) c d * DF x c a * DF x d b` on `D₂` (where `det (G x) ≠ 0`), then
`pderiv2 a (fun z => pderiv2 b (fun w => F w k) z) x =
  (∑ r, pderiv2 r (fun w => F w k) x * christoffel2 G x r a b) -
  (∑ c, ∑ d, christoffel2 G (F x) k c d * pderiv2 a (fun w => F w c) x * pderiv2 b (fun w => F w d) x)`. -/
lemma koszul_2d_pullback_pde
    {D₂ U₂ : Set (Fin 2 → ℝ)} (hOpenD : IsOpen D₂) (hOpenU : IsOpen U₂)
    {G : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ}
    (hG_sm : ∀ a b : Fin 2, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => G y a b) U₂)
    (hG_symm : ∀ y ∈ U₂, (G y).IsSymm)
    (hG_det : ∀ y ∈ U₂, (G y).det ≠ 0)
    {F : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (hF_sm : ContDiffOn ℝ (⊤ : ℕ∞) F D₂)
    (hMaps : MapsTo F D₂ U₂)
    (hD_det : ∀ x ∈ D₂, (G x).det ≠ 0)
    (hIso : ∀ x ∈ D₂, ∀ a b : Fin 2,
      G x a b = ∑ c : Fin 2, ∑ d : Fin 2,
        G (F x) c d * pderiv2 a (fun w => F w c) x * pderiv2 b (fun w => F w d) x)
    {x : Fin 2 → ℝ} (hx : x ∈ D₂) (k a b : Fin 2) :
    pderiv2 a (fun z => pderiv2 b (fun w => F w k) z) x =
      (∑ r : Fin 2, pderiv2 r (fun w => F w k) x * christoffel2 G x r a b) -
      (∑ c : Fin 2, ∑ d : Fin 2,
        christoffel2 G (F x) k c d *
          pderiv2 a (fun w => F w c) x * pderiv2 b (fun w => F w d) x) := by
  have hy : F x ∈ U₂ := hMaps hx
  let J : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ :=
    fun z c m => pderiv2 m (fun w => F w c) z
  -- Symmetry of second partials ∂_a ∂_b F^c = ∂_b ∂_a F^c
  have hFc_sm : ∀ c : Fin 2, ContDiffOn ℝ (⊤ : ℕ∞) (fun w => F w c) D₂ :=
    contDiffOn_pi.mp hF_sm
  have hJ_sm : ∀ c m : Fin 2, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => J z c m) D₂ := by
    intro c m
    have hdf : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ (fun w => F w c)) D₂ :=
      (hFc_sm c).fderiv_of_isOpen hOpenD (by simp)
    exact hdf.clm_apply contDiffOn_const
  have hJ_comm : ∀ c m n : Fin 2, pderiv2 m (fun z => J z c n) x = pderiv2 n (fun z => J z c m) x := by
    intro c m n
    have hc2 : ContDiffAt ℝ 2 (fun w => F w c) x :=
      ((hFc_sm c).contDiffAt (hOpenD.mem_nhds hx)).of_le (by simp)
    have hp : ∀ p q : Fin 2, pderiv2 p (fun z => J z c q) x =
        fderiv ℝ (fderiv ℝ (fun w => F w c)) x (Pi.single p 1) (Pi.single q 1) := by
      intro p q
      unfold pderiv2
      dsimp only [J, pderiv2]
      have hd : DifferentiableAt ℝ (fderiv ℝ (fun w => F w c)) x :=
        (hc2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
      have hc := (ContinuousLinearMap.apply ℝ ℝ (Pi.single q (1 : ℝ))).hasFDerivAt.comp x hd.hasFDerivAt
      change fderiv ℝ ((ContinuousLinearMap.apply ℝ ℝ (Pi.single q (1 : ℝ))) ∘
        fderiv ℝ (fun w => F w c)) x (Pi.single p 1) = _
      rw [hc.fderiv]; rfl
    rw [hp m n, hp n m]
    exact hc2.isSymmSndFDerivAt (by norm_num) (Pi.single m 1) (Pi.single n 1)
  -- Differentiate G z p q = ∑_{c,d} G (F z) c d * J z c p * J z d q at z = x
  have hF_d : DifferentiableAt ℝ F x :=
    (hF_sm.contDiffAt (hOpenD.mem_nhds hx)).differentiableAt (by simp)
  have hvec2_sum : ∀ v : Fin 2 → ℝ, v = ∑ e : Fin 2, (v e) • Pi.single e (1 : ℝ) := by
    intro v; ext i; fin_cases i <;> simp [Fin.sum_univ_two]
  have hdfF_apply : ∀ m : Fin 2, fderiv ℝ F x (Pi.single m 1) = fun e => J x e m := by
    intro m; ext e
    have hc := (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ => ℝ) e).hasFDerivAt.comp
      x hF_d.hasFDerivAt
    exact (congr_arg (fun L => L (Pi.single m 1)) hc.fderiv).symm
  have hpG_comp : ∀ m c d : Fin 2,
      pderiv2 m (fun z => G (F z) c d) x =
        ∑ e : Fin 2, J x e m * pderiv2 e (fun y => G y c d) (F x) := by
    intro m c d
    have hG_d : DifferentiableAt ℝ (fun y => G y c d) (F x) :=
      ((hG_sm c d).contDiffAt (hOpenU.mem_nhds hy)).differentiableAt (by simp)
    unfold pderiv2
    have hc := hG_d.hasFDerivAt.comp x hF_d.hasFDerivAt
    change fderiv ℝ ((fun y => G y c d) ∘ F) x (Pi.single m 1) = _
    rw [hc.fderiv, ContinuousLinearMap.comp_apply, hdfF_apply m]
    conv_lhs => rw [hvec2_sum (fun e => J x e m)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [map_smul, smul_eq_mul]
  have hp2_add : ∀ {f₁ f₂ : (Fin 2 → ℝ) → ℝ},
      DifferentiableAt ℝ f₁ x → DifferentiableAt ℝ f₂ x → ∀ m : Fin 2,
      pderiv2 m (fun z => f₁ z + f₂ z) x = pderiv2 m f₁ x + pderiv2 m f₂ x := by
    intro f₁ f₂ hd₁ hd₂ m
    unfold pderiv2
    rw [(hd₁.hasFDerivAt.fun_add hd₂.hasFDerivAt).fderiv]; simp
  have hp2_mul : ∀ {f₁ f₂ : (Fin 2 → ℝ) → ℝ},
      DifferentiableAt ℝ f₁ x → DifferentiableAt ℝ f₂ x → ∀ m : Fin 2,
      pderiv2 m (fun z => f₁ z * f₂ z) x = pderiv2 m f₁ x * f₂ x + f₁ x * pderiv2 m f₂ x := by
    intro f₁ f₂ hd₁ hd₂ m
    unfold pderiv2
    rw [(hd₁.hasFDerivAt.fun_mul hd₂.hasFDerivAt).fderiv]; simp; ring
  have hJd : ∀ c m : Fin 2, DifferentiableAt ℝ (fun z => J z c m) x := fun c m =>
    ((hJ_sm c m).contDiffAt (hOpenD.mem_nhds hx)).differentiableAt (by simp)
  have hGFd : ∀ c d : Fin 2, DifferentiableAt ℝ (fun z => G (F z) c d) x := fun c d =>
    (((hG_sm c d).comp hF_sm hMaps).contDiffAt (hOpenD.mem_nhds hx)).differentiableAt (by simp)
  have hterm_d : ∀ m p q c d : Fin 2,
      DifferentiableAt ℝ (fun z => G (F z) c d * J z c p * J z d q) x ∧
      pderiv2 m (fun z => G (F z) c d * J z c p * J z d q) x =
        (∑ e : Fin 2, J x e m * pderiv2 e (fun y => G y c d) (F x)) * J x c p * J x d q +
        G (F x) c d * pderiv2 m (fun z => J z c p) x * J x d q +
        G (F x) c d * J x c p * pderiv2 m (fun z => J z d q) x := by
    intro m p q c d
    refine ⟨((hGFd c d).fun_mul (hJd c p)).fun_mul (hJd d q), ?_⟩
    rw [hp2_mul ((hGFd c d).fun_mul (hJd c p)) (hJd d q) m,
        hp2_mul (hGFd c d) (hJd c p) m, hpG_comp m c d]
    ring
  have hpG_D : ∀ m p q : Fin 2,
      pderiv2 m (fun z => G z p q) x =
        ∑ c : Fin 2, ∑ d : Fin 2,
          ((∑ e : Fin 2, J x e m * pderiv2 e (fun y => G y c d) (F x)) * J x c p * J x d q +
           G (F x) c d * pderiv2 m (fun z => J z c p) x * J x d q +
           G (F x) c d * J x c p * pderiv2 m (fun z => J z d q) x) := by
    intro m p q
    have hev : (fun z => G z p q) =ᶠ[𝓝 x]
        fun z => ((G (F z) 0 0 * J z 0 p * J z 0 q + G (F z) 0 1 * J z 0 p * J z 1 q) +
                  (G (F z) 1 0 * J z 1 p * J z 0 q + G (F z) 1 1 * J z 1 p * J z 1 q)) := by
      filter_upwards [hOpenD.mem_nhds hx] with z hz
      rw [hIso z hz p q]
      simp only [Fin.sum_univ_two]; rfl
    have hcongr : pderiv2 m (fun z => G z p q) x =
        pderiv2 m (fun z => ((G (F z) 0 0 * J z 0 p * J z 0 q + G (F z) 0 1 * J z 0 p * J z 1 q) +
          (G (F z) 1 0 * J z 1 p * J z 0 q + G (F z) 1 1 * J z 1 p * J z 1 q))) x := by
      unfold pderiv2; rw [hev.fderiv_eq]
    rw [hcongr,
        hp2_add ((hterm_d m p q 0 0).1.fun_add (hterm_d m p q 0 1).1)
          ((hterm_d m p q 1 0).1.fun_add (hterm_d m p q 1 1).1) m,
        hp2_add (hterm_d m p q 0 0).1 (hterm_d m p q 0 1).1 m,
        hp2_add (hterm_d m p q 1 0).1 (hterm_d m p q 1 1).1 m,
        (hterm_d m p q 0 0).2, (hterm_d m p q 0 1).2,
        (hterm_d m p q 1 0).2, (hterm_d m p q 1 1).2]
    simp only [Fin.sum_univ_two]
  -- Koszul identity: ∑_r G x m r * Γ₂ x r a b = (1/2)(∂_a G_{bm} + ∂_b G_{am} - ∂_m G_{ab})
  have hG_low_D : ∀ m : Fin 2,
      ∑ r : Fin 2, G x m r * christoffel2 G x r a b =
        (1 / 2 : ℝ) * (pderiv2 a (fun z => G z b m) x +
          pderiv2 b (fun z => G z a m) x - pderiv2 m (fun z => G z a b) x) := by
    intro m
    unfold christoffel2
    have hinv : G x * (G x)⁻¹ = 1 :=
      Matrix.mul_nonsing_inv (G x) (isUnit_iff_ne_zero.mpr (hD_det x hx))
    calc ∑ r : Fin 2, G x m r * ((1 / 2 : ℝ) * ∑ s : Fin 2, (G x)⁻¹ r s *
            (pderiv2 a (fun z => G z b s) x + pderiv2 b (fun z => G z a s) x -
              pderiv2 s (fun z => G z a b) x))
        = (1 / 2 : ℝ) * ∑ s : Fin 2, (G x * (G x)⁻¹) m s *
            (pderiv2 a (fun z => G z b s) x + pderiv2 b (fun z => G z a s) x -
              pderiv2 s (fun z => G z a b) x) := by
          simp only [Matrix.mul_apply, Fin.sum_univ_two]; ring
      _ = (1 / 2 : ℝ) * (pderiv2 a (fun z => G z b m) x +
            pderiv2 b (fun z => G z a m) x - pderiv2 m (fun z => G z a b) x) := by
          rw [hinv]; simp [Matrix.one_apply]
  have hG_low_U : ∀ e c d : Fin 2,
      ∑ l : Fin 2, G (F x) e l * christoffel2 G (F x) l c d =
        (1 / 2 : ℝ) * (pderiv2 c (fun y => G y d e) (F x) +
          pderiv2 d (fun y => G y c e) (F x) - pderiv2 e (fun y => G y c d) (F x)) := by
    intro e c d
    unfold christoffel2
    have hinv : G (F x) * (G (F x))⁻¹ = 1 :=
      Matrix.mul_nonsing_inv (G (F x)) (isUnit_iff_ne_zero.mpr (hG_det (F x) hy))
    calc ∑ l : Fin 2, G (F x) e l * ((1 / 2 : ℝ) * ∑ s : Fin 2, (G (F x))⁻¹ l s *
            (pderiv2 c (fun y => G y d s) (F x) + pderiv2 d (fun y => G y c s) (F x) -
              pderiv2 s (fun y => G y c d) (F x)))
        = (1 / 2 : ℝ) * ∑ s : Fin 2, (G (F x) * (G (F x))⁻¹) e s *
            (pderiv2 c (fun y => G y d s) (F x) + pderiv2 d (fun y => G y c s) (F x) -
              pderiv2 s (fun y => G y c d) (F x)) := by
          simp only [Matrix.mul_apply, Fin.sum_univ_two]; ring
      _ = (1 / 2 : ℝ) * (pderiv2 c (fun y => G y d e) (F x) +
            pderiv2 d (fun y => G y c e) (F x) - pderiv2 e (fun y => G y c d) (F x)) := by
          rw [hinv]; simp [Matrix.one_apply]
  have hGs_U : G (F x) 1 0 = G (F x) 0 1 := by
    simpa [Matrix.transpose_apply] using congr_fun (congr_fun (hG_symm (F x) hy) 0) 1
  have hpGs_U : ∀ e : Fin 2, pderiv2 e (fun y => G y 1 0) (F x) = pderiv2 e (fun y => G y 0 1) (F x) := by
    intro e
    have hev : (fun y => G y 1 0) =ᶠ[𝓝 (F x)] fun y => G y 0 1 := by
      filter_upwards [hOpenU.mem_nhds hy] with y hy'
      simpa [Matrix.transpose_apply] using congr_fun (congr_fun (hG_symm y hy') 0) 1
    unfold pderiv2; rw [hev.fderiv_eq]
  -- Contract the Koszul difference with (J x)ᵀ * G (F x)
  have hmat_eq : G x = (J x).transpose * G (F x) * J x := by
    ext p q
    rw [hIso x hx p q]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]; ring
  have hJtG_det : ((J x).transpose * G (F x)).det ≠ 0 := by
    intro h0
    have hd := congr_arg Matrix.det hmat_eq
    rw [Matrix.det_mul, h0, zero_mul] at hd
    exact hD_det x hx hd
  let Δ_vec : Fin 2 → ℝ := fun l =>
    pderiv2 a (fun z => J z l b) x -
      ((∑ r : Fin 2, J x l r * christoffel2 G x r a b) -
       (∑ c : Fin 2, ∑ d : Fin 2, christoffel2 G (F x) l c d * J x c a * J x d b))
  have hmul_zero : ((J x).transpose * G (F x)).mulVec Δ_vec = 0 := by
    ext m
    change ∑ l : Fin 2, ((J x).transpose * G (F x)) m l * Δ_vec l = 0
    have hkos : ∑ l : Fin 2, (∑ e : Fin 2, J x e m * G (F x) e l) * Δ_vec l = 0 := by
      dsimp only [Δ_vec]
      have h1 :
          (∑ l : Fin 2, (∑ e : Fin 2, J x e m * G (F x) e l) *
            (∑ r : Fin 2, J x l r * christoffel2 G x r a b)) =
          ∑ r : Fin 2, G x m r * christoffel2 G x r a b := by
        calc ∑ l : Fin 2, (∑ e : Fin 2, J x e m * G (F x) e l) *
                (∑ r : Fin 2, J x l r * christoffel2 G x r a b)
            = ∑ r : Fin 2, (∑ e : Fin 2, ∑ l : Fin 2, G (F x) e l * J x e m * J x l r) *
                christoffel2 G x r a b := by
              simp only [Fin.sum_univ_two]; ring
          _ = ∑ r : Fin 2, G x m r * christoffel2 G x r a b := by
              refine Finset.sum_congr rfl fun r _ => ?_
              rw [hIso x hx m r]
      have h2 :
          (∑ l : Fin 2, (∑ e : Fin 2, J x e m * G (F x) e l) *
            (∑ c : Fin 2, ∑ d : Fin 2, christoffel2 G (F x) l c d * J x c a * J x d b)) =
          ∑ e : Fin 2, ∑ c : Fin 2, ∑ d : Fin 2,
            J x e m * J x c a * J x d b *
              (∑ l : Fin 2, G (F x) e l * christoffel2 G (F x) l c d) := by
        simp only [Fin.sum_univ_two]; ring
      have hmain :
          (∑ l : Fin 2, (∑ e : Fin 2, J x e m * G (F x) e l) * pderiv2 a (fun z => J z l b) x) -
          (∑ r : Fin 2, G x m r * christoffel2 G x r a b) +
          (∑ e : Fin 2, ∑ c : Fin 2, ∑ d : Fin 2,
            J x e m * J x c a * J x d b *
              (∑ l : Fin 2, G (F x) e l * christoffel2 G (F x) l c d)) = 0 := by
        rw [hG_low_D m]
        simp_rw [hG_low_U]
        rw [hpG_D a b m, hpG_D b a m, hpG_D m a b]
        simp only [Fin.sum_univ_two, hGs_U, hpGs_U 0, hpGs_U 1]
        rw [hJ_comm 0 a b, hJ_comm 1 a b, hJ_comm 0 m a, hJ_comm 1 m a,
            hJ_comm 0 m b, hJ_comm 1 m b]
        ring
      have hcomb :
          (∑ l : Fin 2, (∑ e : Fin 2, J x e m * G (F x) e l) *
            (pderiv2 a (fun z => J z l b) x -
              ((∑ r : Fin 2, J x l r * christoffel2 G x r a b) -
               (∑ c : Fin 2, ∑ d : Fin 2, christoffel2 G (F x) l c d * J x c a * J x d b)))) =
          (∑ l : Fin 2, (∑ e : Fin 2, J x e m * G (F x) e l) * pderiv2 a (fun z => J z l b) x) -
          (∑ l : Fin 2, (∑ e : Fin 2, J x e m * G (F x) e l) *
            (∑ r : Fin 2, J x l r * christoffel2 G x r a b)) +
          (∑ l : Fin 2, (∑ e : Fin 2, J x e m * G (F x) e l) *
            (∑ c : Fin 2, ∑ d : Fin 2, christoffel2 G (F x) l c d * J x c a * J x d b)) := by
        simp only [Fin.sum_univ_two]; ring
      rw [hcomb, h1, h2, hmain]
    simpa [Matrix.mul_apply, Matrix.transpose_apply] using hkos
  have hinv := congr_arg (fun v => (((J x).transpose * G (F x))⁻¹).mulVec v) hmul_zero
  rw [Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hJtG_det),
      Matrix.one_mulVec, Matrix.mulVec_zero] at hinv
  have hΔk : Δ_vec k = 0 := congr_fun hinv k
  exact sub_eq_zero.mp hΔk


private lemma contDiffOn_christoffel2
    {U₂ : Set (Fin 2 → ℝ)} (hOpenU : IsOpen U₂)
    {G : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ}
    (hG_sm : ∀ a b : Fin 2, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => G y a b) U₂)
    (hG_det : ∀ y ∈ U₂, (G y).det ≠ 0) (k a b : Fin 2) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun y => christoffel2 G y k a b) U₂ := by
  have hdet_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => (G y).det) U₂ := by
    refine (((hG_sm 0 0).mul (hG_sm 1 1)).sub ((hG_sm 0 1).mul (hG_sm 1 0))).congr fun y _ => ?_
    rw [Matrix.det_fin_two]
  have hinv_sm : ∀ p q : Fin 2, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => (G y)⁻¹ p q) U₂ := by
    intro p q
    have hadj : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => (G y).adjugate p q) U₂ := by
      fin_cases p <;> fin_cases q
      · refine (hG_sm 1 1).congr fun y _ => by rw [Matrix.adjugate_fin_two]; rfl
      · refine (hG_sm 0 1).neg.congr fun y _ => by rw [Matrix.adjugate_fin_two]; rfl
      · refine (hG_sm 1 0).neg.congr fun y _ => by rw [Matrix.adjugate_fin_two]; rfl
      · refine (hG_sm 0 0).congr fun y _ => by rw [Matrix.adjugate_fin_two]; rfl
    refine (hadj.div hdet_sm hG_det).congr fun y _ => ?_
    change (G y)⁻¹ p q = (G y).adjugate p q / (G y).det
    rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul, div_eq_inv_mul]
  have hp_sm : ∀ m p q : Fin 2, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => pderiv2 m (fun z => G z p q) y) U₂ := by
    intro m p q
    exact ((hG_sm p q).fderiv_of_isOpen hOpenU (by simp)).clm_apply contDiffOn_const
  unfold christoffel2
  exact contDiffOn_const.mul (ContDiffOn.sum fun r _ =>
    (hinv_sm k r).mul (((hp_sm a b r).add (hp_sm b a r)).sub (hp_sm r a b)))

private lemma hasDerivAt_fin2 {f : ℝ → Fin 2 → ℝ} {f' : Fin 2 → ℝ} {t : ℝ}
    (h : ∀ i : Fin 2, HasDerivAt (fun s => f s i) (f' i) t) :
    HasDerivAt f f' t := by
  let e0 : Fin 2 → ℝ := Pi.single 0 1
  let e1 : Fin 2 → ℝ := Pi.single 1 1
  have hs : HasDerivAt (fun s => f s 0 • e0 + f s 1 • e1) (f' 0 • e0 + f' 1 • e1) t :=
    ((h 0).smul_const e0).add ((h 1).smul_const e1)
  have hf : (fun s => f s 0 • e0 + f s 1 • e1) = f := by
    ext s j; fin_cases j <;> simp [e0, e1]
  have hf' : f' 0 • e0 + f' 1 • e1 = f' := by
    ext j; fin_cases j <;> simp [e0, e1]
  rwa [hf, hf'] at hs

private lemma hasDerivAt_fin2_mat {f : ℝ → Fin 2 → Fin 2 → ℝ} {f' : Fin 2 → Fin 2 → ℝ} {t : ℝ}
    (h : ∀ i j : Fin 2, HasDerivAt (fun s => f s i j) (f' i j) t) :
    HasDerivAt f f' t := by
  let E_ij : Fin 2 → Fin 2 → (Fin 2 → Fin 2 → ℝ) :=
    fun i j k l => if k = i ∧ l = j then 1 else 0
  have hs : HasDerivAt
      (fun s => (f s 0 0 • E_ij 0 0 + f s 0 1 • E_ij 0 1) +
                (f s 1 0 • E_ij 1 0 + f s 1 1 • E_ij 1 1))
      ((f' 0 0 • E_ij 0 0 + f' 0 1 • E_ij 0 1) +
       (f' 1 0 • E_ij 1 0 + f' 1 1 • E_ij 1 1)) t :=
    (((h 0 0).smul_const (E_ij 0 0)).add ((h 0 1).smul_const (E_ij 0 1))).add
      (((h 1 0).smul_const (E_ij 1 0)).add ((h 1 1).smul_const (E_ij 1 1)))
  have hf :
      (fun s => (f s 0 0 • E_ij 0 0 + f s 0 1 • E_ij 0 1) +
                (f s 1 0 • E_ij 1 0 + f s 1 1 • E_ij 1 1)) = f := by
    ext s k l; fin_cases k <;> fin_cases l <;> simp [E_ij]
  have hf' :
      (f' 0 0 • E_ij 0 0 + f' 0 1 • E_ij 0 1) +
      (f' 1 0 • E_ij 1 0 + f' 1 1 • E_ij 1 1) = f' := by
    ext k l; fin_cases k <;> fin_cases l <;> simp [E_ij]
  rwa [hf, hf'] at hs

/-- Local 2D Koszul ODE uniqueness: a `C^∞` map `F : D₂ → U₂` preserving `G` with `F 0 = 0` and
`DF 0 = I₂` equals the identity on an open ball `ball 0 δ ⊆ D₂` (`0 sorry`). -/
lemma koszul_2d_local_identity_of_fix_and_deriv_id
    {D₂ U₂ : Set (Fin 2 → ℝ)} (hOpenD : IsOpen D₂) (hOpenU : IsOpen U₂)
    (h0_D : (0 : Fin 2 → ℝ) ∈ D₂) (hD_sub_U : D₂ ⊆ U₂)
    {G : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ}
    (hG_sm : ∀ a b : Fin 2, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => G y a b) U₂)
    (hG_symm : ∀ y ∈ U₂, (G y).IsSymm)
    (hG_det : ∀ y ∈ U₂, (G y).det ≠ 0)
    {F : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (hF_sm : ContDiffOn ℝ (⊤ : ℕ∞) F D₂)
    (hMaps : MapsTo F D₂ U₂)
    (hIso : ∀ x ∈ D₂, ∀ a b : Fin 2,
      G x a b = ∑ c : Fin 2, ∑ d : Fin 2,
        G (F x) c d * pderiv2 a (fun w => F w c) x * pderiv2 b (fun w => F w d) x)
    (hF0 : F 0 = 0)
    (hDF0 : ∀ c a : Fin 2, pderiv2 a (fun w => F w c) 0 = if c = a then 1 else 0) :
    ∃ δ > (0 : ℝ), ball (0 : Fin 2 → ℝ) δ ⊆ D₂ ∧
      ∀ v ∈ ball (0 : Fin 2 → ℝ) δ, F v = v := by
  rcases Metric.isOpen_iff.mp hOpenD 0 h0_D with ⟨ε, hε_pos, hball_D⟩
  let δ : ℝ := ε / 2
  have hδ_pos : 0 < δ := half_pos hε_pos
  refine ⟨δ, hδ_pos, ball_subset_ball (by dsimp [δ]; linarith) |>.trans hball_D, ?_⟩
  intro v hv
  have hv_norm : ‖v‖ < δ := by simpa [mem_ball_zero_iff] using hv
  have hray_D : ∀ t ∈ Ioo (-1 / 2 : ℝ) (3 / 2 : ℝ), t • v ∈ D₂ := by
    intro t ht
    apply hball_D
    rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs]
    have ht_abs : |t| < 3 / 2 := abs_lt.mpr ⟨by linarith [ht.1], ht.2⟩
    have h1 : |t| * ‖v‖ ≤ (3 / 2 : ℝ) * δ := by
      nlinarith [abs_nonneg t, norm_nonneg v, ht_abs, hv_norm]
    dsimp [δ] at h1
    nlinarith [hε_pos, h1]
  -- Autonomous 7D ODE on E = ℝ × (Fin 2 → ℝ) × (Fin 2 → Fin 2 → ℝ)
  let Ω_E : Set (ℝ × (Fin 2 → ℝ) × (Fin 2 → Fin 2 → ℝ)) :=
    {p | p.1 • v ∈ U₂ ∧ p.2.1 ∈ U₂}
  have hOpen_E : IsOpen Ω_E := by
    have hc1 : Continuous (fun p : ℝ × (Fin 2 → ℝ) × (Fin 2 → Fin 2 → ℝ) => p.1 • v) :=
      continuous_fst.smul continuous_const
    have hc2 : Continuous (fun p : ℝ × (Fin 2 → ℝ) × (Fin 2 → Fin 2 → ℝ) => p.2.1) :=
      continuous_fst.comp continuous_snd
    exact (hOpenU.preimage hc1).inter (hOpenU.preimage hc2)
  let V_ode : (ℝ × (Fin 2 → ℝ) × (Fin 2 → Fin 2 → ℝ)) →
      (ℝ × (Fin 2 → ℝ) × (Fin 2 → Fin 2 → ℝ)) :=
    fun p =>
      (1,
       fun c => ∑ a : Fin 2, p.2.2 c a * v a,
       fun k b => ∑ a : Fin 2, v a *
         ((∑ r : Fin 2, p.2.2 k r * christoffel2 G (p.1 • v) r a b) -
          (∑ c : Fin 2, ∑ d : Fin 2,
            christoffel2 G p.2.1 k c d * p.2.2 c a * p.2.2 d b)))
  have hΓ_sm : ∀ k a b : Fin 2, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => christoffel2 G y k a b) U₂ :=
    fun k a b => contDiffOn_christoffel2 hOpenU hG_sm hG_det k a b
  have hV_sm : ContDiffOn ℝ 1 V_ode Ω_E := by
    have hM_proj : ∀ i j : Fin 2, ContDiff ℝ (⊤ : ℕ∞)
        (fun p : ℝ × (Fin 2 → ℝ) × (Fin 2 → Fin 2 → ℝ) => p.2.2 i j) := fun i j =>
      (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ => ℝ) j).contDiff.comp
        ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ => Fin 2 → ℝ) i).contDiff.comp
          (contDiff_snd.comp contDiff_snd))
    have hV_top : ContDiffOn ℝ (⊤ : ℕ∞) V_ode Ω_E := by
      refine contDiffOn_const.prodMk (ContDiffOn.prodMk ?_ ?_)
      · rw [contDiffOn_pi]; intro c
        refine ContDiffOn.sum fun a _ => (hM_proj c a).contDiffOn.mul contDiffOn_const
      · rw [contDiffOn_pi]; intro k
        rw [contDiffOn_pi]; intro b
        refine ContDiffOn.sum fun a _ => contDiffOn_const.mul (ContDiffOn.sub ?_ ?_)
        · refine ContDiffOn.sum fun r _ => ?_
          have hray_sm : ContDiff ℝ (⊤ : ℕ∞)
              (fun p : ℝ × (Fin 2 → ℝ) × (Fin 2 → Fin 2 → ℝ) => p.1 • v) :=
            contDiff_fst.smul contDiff_const
          exact (hM_proj k r).contDiffOn.mul
            ((hΓ_sm r a b).comp hray_sm.contDiffOn (fun _ hp => hp.1))
        · refine ContDiffOn.sum fun c _ => ContDiffOn.sum fun d _ => ?_
          have hp21 : ContDiff ℝ (⊤ : ℕ∞)
              (fun p : ℝ × (Fin 2 → ℝ) × (Fin 2 → Fin 2 → ℝ) => p.2.1) :=
            contDiff_fst.comp contDiff_snd
          exact (((hΓ_sm k c d).comp hp21.contDiffOn (fun _ hp => hp.2)).mul
            (hM_proj c a).contDiffOn).mul (hM_proj d b).contDiffOn
    exact hV_top.of_le (by simp)
  -- Two solutions γ₁(t) = (t, F(t • v), DF(t • v)) and γ₂(t) = (t, t • v, I₂)
  let I₂_fn : Fin 2 → Fin 2 → ℝ := fun c a => if c = a then 1 else 0
  let DF_fn : (Fin 2 → ℝ) → Fin 2 → Fin 2 → ℝ :=
    fun z c a => pderiv2 a (fun w => F w c) z
  let γ₁ : ℝ → ℝ × (Fin 2 → ℝ) × (Fin 2 → Fin 2 → ℝ) :=
    fun t => (t, F (t • v), DF_fn (t • v))
  let γ₂ : ℝ → ℝ × (Fin 2 → ℝ) × (Fin 2 → Fin 2 → ℝ) :=
    fun t => (t, t • v, I₂_fn)
  have hvec2_sum : ∀ u : Fin 2 → ℝ, u = ∑ a : Fin 2, (u a) • Pi.single a (1 : ℝ) := by
    intro u; ext i; fin_cases i <;> simp [Fin.sum_univ_two]
  have hFc_sm : ∀ c : Fin 2, ContDiffOn ℝ (⊤ : ℕ∞) (fun w => F w c) D₂ :=
    contDiffOn_pi.mp hF_sm
  have hDF_sm : ∀ k b : Fin 2, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => DF_fn z k b) D₂ := by
    intro k b
    exact ((hFc_sm k).fderiv_of_isOpen hOpenD (by simp)).clm_apply contDiffOn_const
  have hγ₁_sol : ∀ t ∈ Ioo (-1 / 2 : ℝ) (3 / 2 : ℝ),
      γ₁ t ∈ Ω_E ∧ HasDerivAt γ₁ (V_ode (γ₁ t)) t := by
    intro t ht
    have htv_D : t • v ∈ D₂ := hray_D t ht
    refine ⟨⟨hD_sub_U htv_D, hMaps htv_D⟩, ?_⟩
    have hray_d : HasDerivAt (fun s : ℝ => s • v) v t := by
      simpa using (hasDerivAt_id t).smul_const v
    have hd_y : HasDerivAt (fun s : ℝ => F (s • v))
        (fun c => ∑ a : Fin 2, DF_fn (t • v) c a * v a) t := by
      refine hasDerivAt_fin2 fun c => ?_
      have hFc_d : DifferentiableAt ℝ (fun w => F w c) (t • v) :=
        ((hFc_sm c).contDiffAt (hOpenD.mem_nhds htv_D)).differentiableAt (by simp)
      have hc := HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => s • v) t hFc_d.hasFDerivAt hray_d
      have hval : fderiv ℝ (fun w => F w c) (t • v) v = ∑ a : Fin 2, DF_fn (t • v) c a * v a := by
        nth_rw 2 [hvec2_sum v]
        rw [map_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [map_smul, smul_eq_mul, mul_comm]; rfl
      rwa [hval] at hc
    have hd_M : HasDerivAt (fun s : ℝ => DF_fn (s • v))
        (fun k b => ∑ a : Fin 2, v a *
          ((∑ r : Fin 2, DF_fn (t • v) k r * christoffel2 G (t • v) r a b) -
           (∑ c : Fin 2, ∑ d : Fin 2,
             christoffel2 G (F (t • v)) k c d * DF_fn (t • v) c a * DF_fn (t • v) d b))) t := by
      refine hasDerivAt_fin2_mat fun k b => ?_
      have hDF_d : DifferentiableAt ℝ (fun z => DF_fn z k b) (t • v) :=
        ((hDF_sm k b).contDiffAt (hOpenD.mem_nhds htv_D)).differentiableAt (by simp)
      have hc := HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => s • v) t hDF_d.hasFDerivAt hray_d
      have hval : fderiv ℝ (fun z => DF_fn z k b) (t • v) v =
          ∑ a : Fin 2, v a *
            ((∑ r : Fin 2, DF_fn (t • v) k r * christoffel2 G (t • v) r a b) -
             (∑ c : Fin 2, ∑ d : Fin 2,
               christoffel2 G (F (t • v)) k c d * DF_fn (t • v) c a * DF_fn (t • v) d b)) := by
        nth_rw 2 [hvec2_sum v]
        rw [map_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [map_smul, smul_eq_mul]
        congr 1
        exact koszul_2d_pullback_pde hOpenD hOpenU hG_sm hG_symm hG_det hF_sm hMaps
          (fun x hx => hG_det x (hD_sub_U hx)) hIso htv_D k a b
      rwa [hval] at hc
    exact (hasDerivAt_id t).prodMk (hd_y.prodMk hd_M)
  have hγ₂_sol : ∀ t ∈ Ioo (-1 / 2 : ℝ) (3 / 2 : ℝ),
      γ₂ t ∈ Ω_E ∧ HasDerivAt γ₂ (V_ode (γ₂ t)) t := by
    intro t ht
    have htv_U : t • v ∈ U₂ := hD_sub_U (hray_D t ht)
    refine ⟨⟨htv_U, htv_U⟩, ?_⟩
    have hd_y : HasDerivAt (fun s : ℝ => s • v)
        (fun c => ∑ a : Fin 2, I₂_fn c a * v a) t := by
      refine hasDerivAt_fin2 fun c => ?_
      have hd : HasDerivAt (fun s : ℝ => s * v c) (v c) t := by
        simpa using (hasDerivAt_id t).mul_const (v c)
      have hsum_eq : (∑ a : Fin 2, I₂_fn c a * v a) = v c := by
        fin_cases c <;> simp [I₂_fn]
      rwa [hsum_eq]
    have hd_M : HasDerivAt (fun _ : ℝ => I₂_fn)
        (fun k b => ∑ a : Fin 2, v a *
          ((∑ r : Fin 2, I₂_fn k r * christoffel2 G (t • v) r a b) -
           (∑ c : Fin 2, ∑ d : Fin 2,
             christoffel2 G (t • v) k c d * I₂_fn c a * I₂_fn d b))) t := by
      refine hasDerivAt_fin2_mat fun k b => ?_
      have h0_eq :
          (∑ a : Fin 2, v a *
            ((∑ r : Fin 2, I₂_fn k r * christoffel2 G (t • v) r a b) -
             (∑ c : Fin 2, ∑ d : Fin 2,
               christoffel2 G (t • v) k c d * I₂_fn c a * I₂_fn d b))) = 0 := by
        fin_cases k <;> fin_cases b <;> simp [I₂_fn]
      rw [h0_eq]
      exact hasDerivAt_const t _
    exact (hasDerivAt_id t).prodMk (hd_y.prodMk hd_M)
  have hγ_init : γ₁ 0 = γ₂ 0 := by
    ext
    · rfl
    · simp [γ₁, γ₂, hF0]
    · simp [γ₁, γ₂, DF_fn, I₂_fn, hDF0]
  have heq := ode_solution_unique_on_Ioo hOpen_E hV_sm
    (t₀ := (0 : ℝ)) (by constructor <;> norm_num) hγ₁_sol hγ₂_sol hγ_init
    (x := (1 : ℝ)) (by constructor <;> norm_num)
  have hFv : (γ₁ 1).2.1 = (γ₂ 1).2.1 := congr_arg (fun p => p.2.1) heq
  simpa [γ₁, γ₂] using hFv


private lemma tangent_eq_iff_sphereTangentProj3_basis
    {q : Vec3} (hq : q ∈ unitSphere2) (L : Vec3 →L[ℝ] Vec3) :
    (∀ v : Vec3, @inner ℝ Vec3 _ q v = 0 → L v = v) ↔
      (∀ i : Fin 3,
        L (sphereTangentProj3 q (basisVec3 i)) = sphereTangentProj3 q (basisVec3 i)) := by
  have hqq : @inner ℝ Vec3 _ q q = 1 := by
    have hn : ‖q‖ = 1 := hq
    rw [real_inner_self_eq_norm_sq, hn]; norm_num
  constructor
  · intro h i
    apply h
    dsimp [sphereTangentProj3]
    rw [inner_sub_right, real_inner_smul_right, hqq, mul_one, sub_self]
  · intro h v hqv
    have hv_basis : v = ∑ i : Fin 3, v i • basisVec3 i := by
      ext j; fin_cases j <;> simp [Fin.sum_univ_three, basisVec3]
    have hv_proj : v = ∑ i : Fin 3, v i • sphereTangentProj3 q (basisVec3 i) := by
      have h1 : sphereTangentProj3 q v = v := by
        dsimp [sphereTangentProj3]; rw [hqv, zero_smul, sub_zero]
      conv_lhs => rw [← h1, hv_basis]
      dsimp [sphereTangentProj3]
      rw [inner_sum]
      simp only [real_inner_smul_right, Finset.sum_smul, smul_sub, smul_smul,
        Finset.sum_sub_distrib]
    conv_lhs => rw [hv_proj]
    rw [map_sum]
    conv_rhs => rw [hv_proj]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, h i]

private lemma fderiv_eq_id_on_tangent_of_eq_on_sphere_inter_open
    {U_f W₃ : Set Vec3} {f : Vec3 → Vec3}
    (hOpen_U : IsOpen U_f) (hS2_U : unitSphere2 ⊆ U_f)
    (hf_sm : ContDiffOn ℝ (⊤ : ℕ∞) f U_f)
    (hOpen_W : IsOpen W₃)
    (hfix_W : ∀ z ∈ unitSphere2, z ∈ W₃ → f z = z)
    {q w : Vec3} (hq : q ∈ unitSphere2) (hq_W : q ∈ W₃)
    (hqw : @inner ℝ Vec3 _ q w = 0) :
    fderiv ℝ f q w = w := by
  have hqq : @inner ℝ Vec3 _ q q = 1 := by
    have hn : ‖q‖ = 1 := hq
    rw [real_inner_self_eq_norm_sq, hn]; norm_num
  let α : ℝ → Vec3 := fun s => q + s • w
  have hα_0 : α 0 = q := by simp [α]
  have hα_d : HasDerivAt α w 0 := by
    have h0 := (hasDerivAt_const (0 : ℝ) q).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const w)
    dsimp only [id_eq] at h0; rwa [zero_add, one_smul] at h0
  let N : ℝ → ℝ := fun s => @inner ℝ Vec3 _ (α s) (α s)
  have hN_0 : N 0 = 1 := by dsimp [N]; rwa [hα_0]
  have hN_d : HasDerivAt N 0 0 := by
    have hd := hα_d.inner ℝ hα_d
    rw [hα_0, hqw, real_inner_comm q w, hqw, add_zero] at hd
    exact hd
  have hsqrt_d : HasDerivAt (fun s : ℝ => (Real.sqrt (N s))⁻¹) 0 0 := by
    have hs1 : HasDerivAt (fun s : ℝ => Real.sqrt (N s)) ((1 / (2 * Real.sqrt (N 0))) * 0) 0 :=
      HasDerivAt.comp (h := N) 0 (Real.hasDerivAt_sqrt (by rw [hN_0]; norm_num)) hN_d
    rw [mul_zero] at hs1
    have hs2 := hs1.inv (by rw [hN_0, Real.sqrt_one]; norm_num)
    have h0 : -(0 : ℝ) / Real.sqrt (N 0) ^ 2 = 0 := by norm_num
    rwa [h0] at hs2
  let γ : ℝ → Vec3 := fun s => (Real.sqrt (N s))⁻¹ • α s
  have hγ_0 : γ 0 = q := by
    dsimp [γ]; rw [hN_0, hα_0, Real.sqrt_one, inv_one, one_smul]
  have hγ_d : HasDerivAt γ w 0 := by
    have hd := hsqrt_d.smul hα_d
    rw [hN_0, hα_0, Real.sqrt_one, inv_one, zero_smul, one_smul, add_zero] at hd
    exact hd
  have hf_hf : HasFDerivAt f (fderiv ℝ f q) (γ 0) := by
    rw [hγ_0]
    exact ((hf_sm.contDiffAt (hOpen_U.mem_nhds (hS2_U hq))).differentiableAt (by simp)).hasFDerivAt
  have hfγ_d : HasDerivAt (fun s : ℝ => f (γ s)) (fderiv ℝ f q w) 0 :=
    HasFDerivAt.comp_hasDerivAt (f := γ) 0 hf_hf hγ_d
  have hev : (fun s : ℝ => f (γ s)) =ᶠ[𝓝 (0 : ℝ)] γ := by
    have hN_pos : {s : ℝ | 0 < N s} ∈ 𝓝 (0 : ℝ) :=
      hN_d.continuousAt.preimage_mem_nhds (isOpen_lt continuous_const continuous_id |>.mem_nhds
        (by change (0 : ℝ) < N 0; rw [hN_0]; norm_num))
    have hγ_W : γ ⁻¹' W₃ ∈ 𝓝 (0 : ℝ) :=
      hγ_d.continuousAt.preimage_mem_nhds (hOpen_W.mem_nhds (by simpa [hγ_0] using hq_W))
    filter_upwards [hN_pos, hγ_W] with s hs_pos hs_W
    have hNs_eq : Real.sqrt (N s) = ‖α s‖ := by
      dsimp [N]; rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
    have hnorm_pos : 0 < ‖α s‖ := by
      rw [← hNs_eq]; exact Real.sqrt_pos.mpr hs_pos
    have hγ_S2 : γ s ∈ unitSphere2 := by
      change ‖(Real.sqrt (N s))⁻¹ • α s‖ = 1
      rw [hNs_eq, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hnorm_pos.ne']
    exact hfix_W (γ s) hγ_S2 hs_W
  exact hfγ_d.unique (hγ_d.congr_of_eventuallyEq hev)

/-- **Global Clopen Section Isometry Rigidity on `unitSphere2` (`0 sorry`)**:
Any `C^∞` map `f : Vec3 → Vec3` on an open neighborhood `U_f ⊇ unitSphere2` preserving
`unitSphere2` and the induced Riemannian section metric `γ_ι = ι^* g`, and fixing a point
`q_* ∈ unitSphere2` with identity differential on `T_{q_*} S²`, equals the identity on all of
`unitSphere2` (with identity differential on `T_q S²` at every `q ∈ unitSphere2`). -/
theorem section_isometry_eq_id_of_fix_and_deriv_id
    {g : Sym2Field4} {T : VecField4} {ΦT : ℝ → Vec4 → Vec4}
    {Ω H : Set Vec4} {f_H : Vec4 → ℝ} {ι : Vec3 → Vec4}
    (hData : RotatingMeanDegenerateHorizonData4 g T ΦT Ω H f_H ι)
    {U_f : Set Vec3} {f : Vec3 → Vec3}
    (hOpen_U : IsOpen U_f)
    (hS2_U : unitSphere2 ⊆ U_f)
    (hf_sm : ContDiffOn ℝ (⊤ : ℕ∞) f U_f)
    (hf_S2 : MapsTo f unitSphere2 unitSphere2)
    (hf_iso : ∀ q ∈ unitSphere2, ∀ v w : Vec3,
      @inner ℝ Vec3 _ q v = 0 → @inner ℝ Vec3 _ q w = 0 →
      bilinForm4 (g (ι (f q)))
        (fderiv ℝ ι (f q) (fderiv ℝ f q v))
        (fderiv ℝ ι (f q) (fderiv ℝ f q w)) =
        bilinForm4 (g (ι q)) (fderiv ℝ ι q v) (fderiv ℝ ι q w))
    {q_star : Vec3} (hq_star : q_star ∈ unitSphere2)
    (hfix_star : f q_star = q_star)
    (hderiv_star : ∀ v : Vec3, @inner ℝ Vec3 _ q_star v = 0 → fderiv ℝ f q_star v = v) :
    ∀ q ∈ unitSphere2,
      f q = q ∧ ∀ v : Vec3, @inner ℝ Vec3 _ q v = 0 → fderiv ℝ f q v = v := by
  let S_sub : Set unitSphere2 :=
    {q : unitSphere2 |
      f q.1 = q.1 ∧
      ∀ i : Fin 3,
        fderiv ℝ f q.1 (sphereTangentProj3 q.1 (basisVec3 i)) =
          sphereTangentProj3 q.1 (basisVec3 i)}
  have hS_nonempty : S_sub.Nonempty :=
    ⟨⟨q_star, hq_star⟩, hfix_star,
      (tangent_eq_iff_sphereTangentProj3_basis hq_star (fderiv ℝ f q_star)).mp hderiv_star⟩
  -- 1. S_sub is closed in unitSphere2
  have hdf_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ f) U_f :=
    hf_sm.fderiv_of_isOpen hOpen_U (by simp)
  have hS_closed : IsClosed S_sub := by
    have hc_f : Continuous (fun q : unitSphere2 => f q.1) :=
      hf_sm.continuousOn.comp_continuous continuous_subtype_val (fun q => hS2_U q.2)
    have hc1 : IsClosed {q : unitSphere2 | f q.1 = q.1} :=
      isClosed_eq hc_f continuous_subtype_val
    have hc2 : IsClosed {q : unitSphere2 | ∀ i : Fin 3,
        fderiv ℝ f q.1 (sphereTangentProj3 q.1 (basisVec3 i)) =
          sphereTangentProj3 q.1 (basisVec3 i)} := by
      have hset :
          {q : unitSphere2 | ∀ i : Fin 3,
            fderiv ℝ f q.1 (sphereTangentProj3 q.1 (basisVec3 i)) =
              sphereTangentProj3 q.1 (basisVec3 i)} =
          ⋂ i : Fin 3, {q : unitSphere2 |
            fderiv ℝ f q.1 (sphereTangentProj3 q.1 (basisVec3 i)) =
              sphereTangentProj3 q.1 (basisVec3 i)} := by
        ext q; simp
      rw [hset]
      refine isClosed_iInter fun i => ?_
      have hproj_c : Continuous (fun q : unitSphere2 => sphereTangentProj3 q.1 (basisVec3 i)) :=
        (contDiff_sphereTangentProj3_const (basisVec3 i)).continuous.comp continuous_subtype_val
      have hdf_i : ContinuousOn
          (fun z : Vec3 => fderiv ℝ f z (sphereTangentProj3 z (basisVec3 i))) U_f :=
        (hdf_sm.clm_apply (contDiff_sphereTangentProj3_const (basisVec3 i)).contDiffOn).continuousOn
      exact isClosed_eq
        (hdf_i.comp_continuous continuous_subtype_val (fun q => hS2_U q.2)) hproj_c
    exact hc1.inter hc2
  -- 2. S_sub is open in unitSphere2 via hemispherical chart + 2D Koszul ODE uniqueness
  have hS_open : IsOpen S_sub := by
    rw [isOpen_iff_mem_nhds]
    rintro ⟨q₀, hq₀⟩ ⟨hf_q₀, hdf_basis₀⟩
    have hdf_q₀ : ∀ v : Vec3, @inner ℝ Vec3 _ q₀ v = 0 → fderiv ℝ f q₀ v = v :=
      (tangent_eq_iff_sphereTangentProj3_basis hq₀ (fderiv ℝ f q₀)).mpr hdf_basis₀
    have hq₀_sq : @inner ℝ Vec3 _ q₀ q₀ = 1 := by
      have hn : ‖q₀‖ = 1 := hq₀
      rw [real_inner_self_eq_norm_sq, hn]; norm_num
    rcases exists_euclidean_orthonormal_frame_at_sphere hq₀ with
      ⟨u₁, u₂, hqu₁, hqu₂, hu₁, hu₂, hu₁₂, hexpand⟩
    let u_vec : Fin 2 → Vec3 := ![u₁, u₂]
    let rad_fn : (Fin 2 → ℝ) → ℝ := fun x => 1 - (x 0) ^ 2 - (x 1) ^ 2
    let z_fn : (Fin 2 → ℝ) → ℝ := fun x => Real.sqrt (rad_fn x)
    let φ_chart : (Fin 2 → ℝ) → Vec3 :=
      fun x => x 0 • u₁ + x 1 • u₂ + z_fn x • q₀
    let π_chart : Vec3 → (Fin 2 → ℝ) :=
      fun z a => @inner ℝ Vec3 _ (u_vec a) z
    have hrad_pos : ∀ x ∈ unitDisk2, 0 < rad_fn x := by
      intro x hx; have hx' : (x 0) ^ 2 + (x 1) ^ 2 < 1 := hx; dsimp [rad_fn]; linarith
    have hz_pos : ∀ x ∈ unitDisk2, 0 < z_fn x :=
      fun x hx => Real.sqrt_pos.mpr (hrad_pos x hx)
    have hrad_sm : ContDiff ℝ (⊤ : ℕ∞) rad_fn := by
      have hx0 : ContDiff ℝ (⊤ : ℕ∞) (fun x : Fin 2 → ℝ => x 0) :=
        (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ => ℝ) 0).contDiff
      have hx1 : ContDiff ℝ (⊤ : ℕ∞) (fun x : Fin 2 → ℝ => x 1) :=
        (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ => ℝ) 1).contDiff
      exact (contDiff_const.sub (hx0.pow 2)).sub (hx1.pow 2)
    have hz_sm : ContDiffOn ℝ (⊤ : ℕ∞) z_fn unitDisk2 :=
      hrad_sm.contDiffOn.sqrt fun x hx => (hrad_pos x hx).ne'
    have hφ_sm : ContDiffOn ℝ (⊤ : ℕ∞) φ_chart unitDisk2 := by
      have hx0 : ContDiff ℝ (⊤ : ℕ∞) (fun x : Fin 2 → ℝ => x 0) :=
        (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ => ℝ) 0).contDiff
      have hx1 : ContDiff ℝ (⊤ : ℕ∞) (fun x : Fin 2 → ℝ => x 1) :=
        (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ => ℝ) 1).contDiff
      exact ((hx0.contDiffOn.smul contDiffOn_const).add
        (hx1.contDiffOn.smul contDiffOn_const)).add (hz_sm.smul contDiffOn_const)
    have hπ_sm : ContDiff ℝ (⊤ : ℕ∞) π_chart :=
      contDiff_pi.mpr fun a => contDiff_const.inner ℝ contDiff_id
    have hu₂₁ : @inner ℝ Vec3 _ u₂ u₁ = 0 := by rw [real_inner_comm]; exact hu₁₂
    have hu₁q : @inner ℝ Vec3 _ u₁ q₀ = 0 := by rw [real_inner_comm]; exact hqu₁
    have hu₂q : @inner ℝ Vec3 _ u₂ q₀ = 0 := by rw [real_inner_comm]; exact hqu₂
    have hu_orth_q : ∀ a : Fin 2, @inner ℝ Vec3 _ q₀ (u_vec a) = 0 := by
      intro a
      fin_cases a
      · exact hqu₁
      · exact hqu₂
    have hu_orth_q' : ∀ a : Fin 2, @inner ℝ Vec3 _ (u_vec a) q₀ = 0 := by
      intro a; rw [real_inner_comm]; exact hu_orth_q a
    have hu_gram : ∀ a b : Fin 2,
        @inner ℝ Vec3 _ (u_vec a) (u_vec b) = if a = b then 1 else 0 := by
      intro a b
      fin_cases a <;> fin_cases b <;> dsimp [u_vec]
      · simpa using hu₁
      · simpa using hu₁₂
      · simpa using hu₂₁
      · simpa using hu₂
    have hφ_zero : φ_chart 0 = q₀ := by
      dsimp [φ_chart, z_fn, rad_fn]; simp
    have hπ_q₀ : π_chart q₀ = 0 := by
      ext a; exact hu_orth_q' a
    have hφ_S2 : ∀ x ∈ unitDisk2, φ_chart x ∈ unitSphere2 := by
      intro x hx
      have hsq : @inner ℝ Vec3 _ (φ_chart x) (φ_chart x) = 1 := by
        have hzq : (z_fn x) ^ 2 = 1 - (x 0) ^ 2 - (x 1) ^ 2 :=
          Real.sq_sqrt (hrad_pos x hx).le
        dsimp [φ_chart]
        simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
          hu₁, hu₂, hu₁₂, hu₂₁, hqu₁, hqu₂, hu₁q, hu₂q, hq₀_sq]
        linarith [hzq]
      rw [real_inner_self_eq_norm_sq] at hsq
      have hn0 : 0 ≤ ‖φ_chart x‖ := norm_nonneg _
      change ‖φ_chart x‖ = 1
      nlinarith
    have hπ_φ : ∀ x ∈ unitDisk2, π_chart (φ_chart x) = x := by
      intro x _
      ext a
      fin_cases a
      · dsimp [π_chart, φ_chart, u_vec]
        rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
          real_inner_smul_right, hu₁, hu₁₂, hu₁q]; ring
      · dsimp [π_chart, φ_chart, u_vec]
        rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
          real_inner_smul_right, hu₂₁, hu₂, hu₂q]; ring
    have hφ_π : ∀ {z : Vec3}, z ∈ unitSphere2 → 0 < @inner ℝ Vec3 _ q₀ z →
        π_chart z ∈ unitDisk2 ∧ φ_chart (π_chart z) = z := by
      intro z hz_S2 hqz_pos
      have hz_exp := hexpand z
      have hz_sq : @inner ℝ Vec3 _ z z = 1 := by
        have hn : ‖z‖ = 1 := hz_S2
        rw [real_inner_self_eq_norm_sq, hn]; norm_num
      have hpyth : (@inner ℝ Vec3 _ u₁ z) ^ 2 + (@inner ℝ Vec3 _ u₂ z) ^ 2 +
          (@inner ℝ Vec3 _ q₀ z) ^ 2 = 1 := by
        have h1 : @inner ℝ Vec3 _ z z =
            (@inner ℝ Vec3 _ u₁ z) ^ 2 + (@inner ℝ Vec3 _ u₂ z) ^ 2 +
            (@inner ℝ Vec3 _ q₀ z) ^ 2 := by
          conv_lhs => rw [hz_exp]
          simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
            hu₁, hu₂, hu₁₂, hu₂₁, hqu₁, hqu₂, hu₁q, hu₂q, hq₀_sq]
          ring
        linarith [hz_sq, h1]
      have hmem : π_chart z ∈ unitDisk2 := by
        change (π_chart z 0) ^ 2 + (π_chart z 1) ^ 2 < 1
        dsimp [π_chart, u_vec]
        nlinarith [hpyth, hqz_pos]
      refine ⟨hmem, ?_⟩
      have hz_fn_eq : z_fn (π_chart z) = @inner ℝ Vec3 _ q₀ z := by
        dsimp [z_fn, rad_fn, π_chart, u_vec]
        have hrad_eq : 1 - (@inner ℝ Vec3 _ u₁ z) ^ 2 - (@inner ℝ Vec3 _ u₂ z) ^ 2 =
            (@inner ℝ Vec3 _ q₀ z) ^ 2 := by linarith [hpyth]
        rw [hrad_eq, Real.sqrt_sq hqz_pos.le]
      dsimp [φ_chart]
      rw [hz_fn_eq]
      dsimp [π_chart, u_vec]
      exact hz_exp.symm
    -- Explicit partial derivatives ∂_a φ_chart x on unitDisk2
    have hdφ : ∀ x ∈ unitDisk2, ∀ a : Fin 2,
        fderiv ℝ φ_chart x (Pi.single a 1) = u_vec a - (x a / z_fn x) • q₀ := by
      intro x hx a
      let line_a : ℝ → (Fin 2 → ℝ) := fun s => x + s • Pi.single a (1 : ℝ)
      have hline_0 : line_a 0 = x := by simp [line_a]
      have hline_d : HasDerivAt line_a (Pi.single a (1 : ℝ)) 0 := by
        have h0 := (hasDerivAt_const (0 : ℝ) x).fun_add
          ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single a (1 : ℝ)))
        dsimp only [id_eq] at h0; rwa [zero_add, one_smul] at h0
      have hφ_hf : HasFDerivAt φ_chart (fderiv ℝ φ_chart x) (line_a 0) := by
        rw [hline_0]
        exact ((hφ_sm.contDiffAt (isOpen_unitDisk2.mem_nhds hx)).differentiableAt
          (by simp)).hasFDerivAt
      have h1 : HasDerivAt (fun s : ℝ => φ_chart (line_a s))
          (fderiv ℝ φ_chart x (Pi.single a 1)) 0 :=
        HasFDerivAt.comp_hasDerivAt (f := line_a) 0 hφ_hf hline_d
      have hx0_d : HasDerivAt (fun s : ℝ => line_a s 0)
          ((Pi.single a (1 : ℝ) : Fin 2 → ℝ) 0) 0 :=
        HasFDerivAt.comp_hasDerivAt (f := line_a) 0
          (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ => ℝ) 0).hasFDerivAt hline_d
      have hx1_d : HasDerivAt (fun s : ℝ => line_a s 1)
          ((Pi.single a (1 : ℝ) : Fin 2 → ℝ) 1) 0 :=
        HasFDerivAt.comp_hasDerivAt (f := line_a) 0
          (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ => ℝ) 1).hasFDerivAt hline_d
      have hrad_d : HasDerivAt (fun s : ℝ => rad_fn (line_a s)) (-2 * x a) 0 := by
        have hp0 : HasDerivAt (fun s : ℝ => (line_a s 0) ^ 2)
            (↑(2 : ℕ) * (line_a 0 0) ^ (2 - 1) * ((Pi.single a (1 : ℝ) : Fin 2 → ℝ) 0)) 0 :=
          hx0_d.pow 2
        have hp1 : HasDerivAt (fun s : ℝ => (line_a s 1) ^ 2)
            (↑(2 : ℕ) * (line_a 0 1) ^ (2 - 1) * ((Pi.single a (1 : ℝ) : Fin 2 → ℝ) 1)) 0 :=
          hx1_d.pow 2
        have hs := ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub hp0).fun_sub hp1
        have hval :
            (0 : ℝ) - ↑(2 : ℕ) * (line_a 0 0) ^ (2 - 1) * ((Pi.single a (1 : ℝ) : Fin 2 → ℝ) 0) -
              ↑(2 : ℕ) * (line_a 0 1) ^ (2 - 1) * ((Pi.single a (1 : ℝ) : Fin 2 → ℝ) 1) =
            -2 * x a := by
          fin_cases a <;> simp [line_a]
        rwa [hval] at hs
      have hz_d : HasDerivAt (fun s : ℝ => z_fn (line_a s)) (-(x a / z_fn x)) 0 := by
        have hs := HasDerivAt.comp (h := fun s => rad_fn (line_a s)) 0
          (Real.hasDerivAt_sqrt (by rw [hline_0]; exact (hrad_pos x hx).ne')) hrad_d
        have hzx_ne : z_fn x ≠ 0 := (hz_pos x hx).ne'
        have hval : 1 / (2 * Real.sqrt (rad_fn (line_a 0))) * (-2 * x a) = -(x a / z_fn x) := by
          rw [hline_0]; change 1 / (2 * z_fn x) * (-2 * x a) = -(x a / z_fn x)
          field_simp [hzx_ne]
        rwa [hval] at hs
      have h2 : HasDerivAt (fun s : ℝ => φ_chart (line_a s))
          (u_vec a - (x a / z_fn x) • q₀) 0 := by
        have htot := ((hx0_d.smul_const u₁).fun_add (hx1_d.smul_const u₂)).fun_add
          (hz_d.smul_const q₀)
        have hval :
            ((Pi.single a (1 : ℝ) : Fin 2 → ℝ) 0) • u₁ +
            ((Pi.single a (1 : ℝ) : Fin 2 → ℝ) 1) • u₂ +
            (-(x a / z_fn x)) • q₀ = u_vec a - (x a / z_fn x) • q₀ := by
          fin_cases a <;>
            simp [u_vec, neg_smul, sub_eq_add_neg]
        rwa [hval] at htot
      exact h1.unique h2
    have hdφ_tan : ∀ x ∈ unitDisk2, ∀ a : Fin 2,
        @inner ℝ Vec3 _ (φ_chart x) (fderiv ℝ φ_chart x (Pi.single a 1)) = 0 := by
      intro x hx a
      have hzx_ne : z_fn x ≠ 0 := (hz_pos x hx).ne'
      rw [hdφ x hx a]
      fin_cases a <;>
        (dsimp [φ_chart, u_vec]
         simp only [inner_sub_right, inner_add_left, real_inner_smul_left, real_inner_smul_right,
           hu₁, hu₂, hu₁₂, hu₂₁, hqu₁, hqu₂, hu₁q, hu₂q, hq₀_sq]
         field_simp [hzx_ne]; ring)
    have hdφ_proj : ∀ x ∈ unitDisk2, ∀ b a : Fin 2,
        @inner ℝ Vec3 _ (u_vec b) (fderiv ℝ φ_chart x (Pi.single a 1)) =
          if b = a then 1 else 0 := by
      intro x hx b a
      rw [hdφ x hx a, inner_sub_right, real_inner_smul_right,
        hu_orth_q' b, mul_zero, sub_zero, hu_gram b a]
    -- 2D chart Riemannian metric G on unitDisk2
    let E_chart : (Fin 2 → ℝ) → Fin 2 → Vec4 :=
      fun x a => fderiv ℝ ι (φ_chart x) (fderiv ℝ φ_chart x (Pi.single a 1))
    let G : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ :=
      fun x a b => bilinForm4 (g (ι (φ_chart x))) (E_chart x a) (E_chart x b)
    have hG_sm : ∀ a b : Fin 2, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => G y a b) unitDisk2 := by
      intro a b
      have hdfφ_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ φ_chart) unitDisk2 :=
        hφ_sm.fderiv_of_isOpen isOpen_unitDisk2 (by simp)
      have hdfι : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ ι) :=
        hData.smooth_section.fderiv_right (m := (⊤ : ℕ∞)) (by simp)
      have hEa : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => E_chart y a) unitDisk2 :=
        (hdfι.comp_contDiffOn hφ_sm).clm_apply (hdfφ_sm.clm_apply contDiffOn_const)
      have hEb : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => E_chart y b) unitDisk2 :=
        (hdfι.comp_contDiffOn hφ_sm).clm_apply (hdfφ_sm.clm_apply contDiffOn_const)
      have hιφ_maps : MapsTo (fun y => ι (φ_chart y)) unitDisk2 Ω :=
        fun y hy => hData.section_mapsTo_domain (hφ_S2 y hy)
      have hιφ_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => ι (φ_chart y)) unitDisk2 :=
        hData.smooth_section.comp_contDiffOn hφ_sm
      unfold G bilinForm4
      exact ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ =>
        (((hData.vacuum.smooth μ ν).comp hιφ_sm hιφ_maps).mul
          ((EuclideanSpace.proj (𝕜 := ℝ) μ).contDiff.comp_contDiffOn hEa)).mul
          ((EuclideanSpace.proj (𝕜 := ℝ) ν).contDiff.comp_contDiffOn hEb)
    have hG_symm : ∀ y ∈ unitDisk2, (G y).IsSymm := by
      intro y hy
      ext a b
      have hLor := hData.vacuum.lorentzian (ι (φ_chart y))
        (hData.section_mapsTo_domain (hφ_S2 y hy))
      change G y b a = G y a b
      dsimp only [G]
      exact bilinForm4_symm hLor.isSymm _ _
    have hG_det : ∀ y ∈ unitDisk2, (G y).det ≠ 0 := by
      intro y hy
      have hφy_S2 : φ_chart y ∈ unitSphere2 := hφ_S2 y hy
      let v₀ : Vec3 := fderiv ℝ φ_chart y (Pi.single 0 1)
      let v₁ : Vec3 := fderiv ℝ φ_chart y (Pi.single 1 1)
      have hv₀_orth : @inner ℝ Vec3 _ (φ_chart y) v₀ = 0 := hdφ_tan y hy 0
      have hv₁_orth : @inner ℝ Vec3 _ (φ_chart y) v₁ = 0 := hdφ_tan y hy 1
      have hv₀_ne : v₀ ≠ 0 := by
        intro h0
        have hp := hdφ_proj y hy 0 0
        change @inner ℝ Vec3 _ (u_vec 0) v₀ = _ at hp
        rw [h0, inner_zero_right] at hp; norm_num at hp
      have hG00_pos : 0 < G y 0 0 :=
        hData.section_spacelike (φ_chart y) hφy_S2 v₀ hv₀_orth hv₀_ne
      let w : Vec3 := G y 0 0 • v₁ - G y 0 1 • v₀
      have hw_orth : @inner ℝ Vec3 _ (φ_chart y) w = 0 := by
        dsimp [w]
        rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right,
          hv₁_orth, hv₀_orth, mul_zero, mul_zero, sub_self]
      have hw_ne : w ≠ 0 := by
        intro h0
        have hp : @inner ℝ Vec3 _ (u_vec 1) w = G y 0 0 := by
          dsimp [w, v₀, v₁]
          rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right,
            hdφ_proj y hy 1 1, hdφ_proj y hy 1 0]
          norm_num
        rw [h0, inner_zero_right] at hp
        linarith [hG00_pos]
      have hw_pos : 0 < quadForm4 (g (ι (φ_chart y))) (fderiv ℝ ι (φ_chart y) w) :=
        hData.section_spacelike (φ_chart y) hφy_S2 w hw_orth hw_ne
      have hG10 : G y 1 0 = G y 0 1 := by
        have hs := congr_fun (congr_fun (hG_symm y hy) 0) 1
        simpa [Matrix.transpose_apply] using hs
      have hw_eq :
          quadForm4 (g (ι (φ_chart y))) (fderiv ℝ ι (φ_chart y) w) =
            G y 0 0 * (G y).det := by
        have hw_def : w = G y 0 0 • v₁ + (-G y 0 1) • v₀ := by
          dsimp [w]; rw [neg_smul, ← sub_eq_add_neg]
        change bilinForm4 (g (ι (φ_chart y)))
          (fderiv ℝ ι (φ_chart y) w) (fderiv ℝ ι (φ_chart y) w) = _
        rw [hw_def, map_add, map_smul, map_smul,
          bilinForm4_add_left, bilinForm4_add_right, bilinForm4_add_right,
          bilinForm4_smul_left, bilinForm4_smul_left, bilinForm4_smul_left, bilinForm4_smul_left,
          bilinForm4_smul_right, bilinForm4_smul_right, bilinForm4_smul_right,
          bilinForm4_smul_right]
        change G y 0 0 * (G y 0 0 * G y 1 1) + G y 0 0 * (-G y 0 1 * G y 1 0) +
          (-G y 0 1 * (G y 0 0 * G y 0 1) + -G y 0 1 * (-G y 0 1 * G y 0 0)) =
          G y 0 0 * (G y).det
        rw [Matrix.det_fin_two, hG10]
        ring
      rw [hw_eq] at hw_pos
      intro hdet0
      rw [hdet0, mul_zero] at hw_pos
      exact lt_irrefl 0 hw_pos
    -- Local representation F = π_chart ∘ f ∘ φ_chart on D₂
    let D₂ : Set (Fin 2 → ℝ) :=
      {x ∈ unitDisk2 | 0 < @inner ℝ Vec3 _ q₀ (f (φ_chart x))}
    have hfφ_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => f (φ_chart x)) unitDisk2 :=
      hf_sm.comp hφ_sm (fun x hx => hS2_U (hφ_S2 x hx))
    have hOpenD : IsOpen D₂ := by
      have hcont : ContinuousOn (fun x => @inner ℝ Vec3 _ q₀ (f (φ_chart x))) unitDisk2 :=
        (contDiffOn_const.inner ℝ hfφ_sm).continuousOn
      exact hcont.isOpen_inter_preimage isOpen_unitDisk2 (isOpen_lt continuous_const continuous_id)
    have h0_D : (0 : Fin 2 → ℝ) ∈ D₂ := by
      refine ⟨by change (0 : ℝ) ^ 2 + 0 ^ 2 < 1; norm_num, ?_⟩
      rw [hφ_zero, hf_q₀, hq₀_sq]; norm_num
    have hD_sub_U : D₂ ⊆ unitDisk2 := fun _ hx => hx.1
    let F : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x => π_chart (f (φ_chart x))
    have hF_sm : ContDiffOn ℝ (⊤ : ℕ∞) F D₂ :=
      (hπ_sm.comp_contDiffOn hfφ_sm).mono hD_sub_U
    have hF_rel : ∀ x ∈ D₂, F x ∈ unitDisk2 ∧ φ_chart (F x) = f (φ_chart x) :=
      fun x hx => hφ_π (hf_S2 (hφ_S2 x hx.1)) hx.2
    have hMaps : MapsTo F D₂ unitDisk2 := fun x hx => (hF_rel x hx).1
    have hF0 : F 0 = 0 := by
      dsimp [F]; rw [hφ_zero, hf_q₀, hπ_q₀]
    -- Jacobian relation df_{φ(x)}(∂_a φ(x)) = ∑_c DF_{ca}(x) • ∂_c φ(F x) on D₂
    have hdf_chart : ∀ x ∈ D₂, ∀ a : Fin 2,
        fderiv ℝ f (φ_chart x) (fderiv ℝ φ_chart x (Pi.single a 1)) =
          ∑ c : Fin 2,
            pderiv2 a (fun w => F w c) x • fderiv ℝ φ_chart (F x) (Pi.single c 1) := by
      intro x hx a
      have hev : (φ_chart ∘ F) =ᶠ[𝓝 x] (f ∘ φ_chart) := by
        filter_upwards [hOpenD.mem_nhds hx] with z hz using (hF_rel z hz).2
      have hd_F : DifferentiableAt ℝ F x :=
        (hF_sm.contDiffAt (hOpenD.mem_nhds hx)).differentiableAt (by simp)
      have hd_φFx : DifferentiableAt ℝ φ_chart (F x) :=
        (hφ_sm.contDiffAt (isOpen_unitDisk2.mem_nhds (hMaps hx))).differentiableAt (by simp)
      have hd_φx : DifferentiableAt ℝ φ_chart x :=
        (hφ_sm.contDiffAt (isOpen_unitDisk2.mem_nhds hx.1)).differentiableAt (by simp)
      have hd_fφx : DifferentiableAt ℝ f (φ_chart x) :=
        (hf_sm.contDiffAt (hOpen_U.mem_nhds (hS2_U (hφ_S2 x hx.1)))).differentiableAt (by simp)
      have hcomp_eq :
          fderiv ℝ φ_chart (F x) (fderiv ℝ F x (Pi.single a 1)) =
            fderiv ℝ f (φ_chart x) (fderiv ℝ φ_chart x (Pi.single a 1)) := by
        have h1 := congr_arg (fun L : (Fin 2 → ℝ) →L[ℝ] Vec3 => L (Pi.single a (1 : ℝ)))
          (hev.fderiv_eq (𝕜 := ℝ))
        rw [fderiv_comp x hd_φFx hd_F, fderiv_comp x hd_fφx hd_φx] at h1
        simpa using h1
      rw [← hcomp_eq]
      have hFa_sum :
          fderiv ℝ F x (Pi.single a 1) =
            ∑ c : Fin 2, pderiv2 a (fun w => F w c) x • Pi.single c (1 : ℝ) := by
        have hFc_sm : ∀ c : Fin 2, ContDiffOn ℝ (⊤ : ℕ∞) (fun w => F w c) D₂ :=
          contDiffOn_pi.mp hF_sm
        have hcoord : ∀ c : Fin 2,
            (fderiv ℝ F x (Pi.single a 1)) c = pderiv2 a (fun w => F w c) x := by
          intro c
          let line_a : ℝ → (Fin 2 → ℝ) := fun s => x + s • Pi.single a (1 : ℝ)
          have hline_0 : line_a 0 = x := by simp [line_a]
          have hline_d : HasDerivAt line_a (Pi.single a (1 : ℝ)) 0 := by
            have h0 := (hasDerivAt_const (0 : ℝ) x).fun_add
              ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single a (1 : ℝ)))
            dsimp only [id_eq] at h0; rwa [zero_add, one_smul] at h0
          have hF_hf : HasFDerivAt F (fderiv ℝ F x) (line_a 0) := by
            rw [hline_0]; exact hd_F.hasFDerivAt
          have hc1 : HasDerivAt (fun s : ℝ => F (line_a s)) (fderiv ℝ F x (Pi.single a 1)) 0 :=
            HasFDerivAt.comp_hasDerivAt (f := line_a) 0 hF_hf hline_d
          have hproj_c : HasFDerivAt (fun v : Fin 2 → ℝ => v c)
              (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ => ℝ) c)
              (F (line_a 0)) :=
            (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ => ℝ) c).hasFDerivAt
          have hd1 : HasDerivAt (fun s : ℝ => F (line_a s) c)
              ((fderiv ℝ F x (Pi.single a 1)) c) 0 :=
            HasFDerivAt.comp_hasDerivAt (f := fun s => F (line_a s)) 0 hproj_c hc1
          have hFc_hf : HasFDerivAt (fun w => F w c) (fderiv ℝ (fun w => F w c) x) (line_a 0) := by
            rw [hline_0]
            exact (((hFc_sm c).contDiffAt (hOpenD.mem_nhds hx)).differentiableAt
              (by simp)).hasFDerivAt
          have hd2 : HasDerivAt (fun s : ℝ => F (line_a s) c)
              (pderiv2 a (fun w => F w c) x) 0 :=
            HasFDerivAt.comp_hasDerivAt (f := line_a) 0 hFc_hf hline_d
          exact hd1.unique hd2
        ext c
        fin_cases c <;> simp [Fin.sum_univ_two, hcoord]
      rw [hFa_sum, map_sum]
      refine Finset.sum_congr rfl fun c _ => map_smul _ _ _
    have hIso : ∀ x ∈ D₂, ∀ a b : Fin 2,
        G x a b = ∑ c : Fin 2, ∑ d : Fin 2,
          G (F x) c d * pderiv2 a (fun w => F w c) x * pderiv2 b (fun w => F w d) x := by
      intro x hx a b
      have hiso_x := hf_iso (φ_chart x) (hφ_S2 x hx.1)
        (fderiv ℝ φ_chart x (Pi.single a 1))
        (fderiv ℝ φ_chart x (Pi.single b 1))
        (hdφ_tan x hx.1 a) (hdφ_tan x hx.1 b)
      change G x a b = _
      dsimp only [G, E_chart]
      rw [← hiso_x, ← (hF_rel x hx).2, hdf_chart x hx a, hdf_chart x hx b,
        map_sum, map_sum, bilinForm4_sum_left]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [bilinForm4_sum_right]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [map_smul, map_smul, bilinForm4_smul_left, bilinForm4_smul_right]
      ring
    have hDF0 : ∀ c a : Fin 2, pderiv2 a (fun w => F w c) 0 = if c = a then 1 else 0 := by
      intro c a
      have h0_disk : (0 : Fin 2 → ℝ) ∈ unitDisk2 := h0_D.1
      have hdf0 := hdf_chart 0 h0_D a
      have hdφ0_a : fderiv ℝ φ_chart 0 (Pi.single a 1) = u_vec a := by
        rw [hdφ 0 h0_disk a]; simp [z_fn, rad_fn]
      rw [hφ_zero, hF0, hdφ0_a, hdf_q₀ (u_vec a) (hu_orth_q a)] at hdf0
      have hin := congr_arg (@inner ℝ Vec3 _ (u_vec c)) hdf0
      rw [hu_gram c a, inner_sum] at hin
      have hrhs :
          (∑ c' : Fin 2,
            @inner ℝ Vec3 _ (u_vec c)
              (pderiv2 a (fun w => F w c') 0 • fderiv ℝ φ_chart 0 (Pi.single c' 1))) =
          pderiv2 a (fun w => F w c) 0 := by
        calc (∑ c' : Fin 2,
              @inner ℝ Vec3 _ (u_vec c)
                (pderiv2 a (fun w => F w c') 0 • fderiv ℝ φ_chart 0 (Pi.single c' 1)))
            = ∑ c' : Fin 2,
                pderiv2 a (fun w => F w c') 0 * (if c = c' then (1 : ℝ) else 0) := by
              refine Finset.sum_congr rfl fun c' _ => ?_
              rw [real_inner_smul_right, hdφ_proj 0 h0_disk c c']
          _ = pderiv2 a (fun w => F w c) 0 := by
              fin_cases c <;> simp
      linarith [hin, hrhs]
    rcases koszul_2d_local_identity_of_fix_and_deriv_id
        hOpenD isOpen_unitDisk2 h0_D hD_sub_U hG_sm hG_symm hG_det
        hF_sm hMaps hIso hF0 hDF0 with ⟨δ, hδ_pos, hball_D, hF_id⟩
    let W₃ : Set Vec3 :=
      {z : Vec3 | 0 < @inner ℝ Vec3 _ q₀ z} ∩ (π_chart ⁻¹' ball (0 : Fin 2 → ℝ) δ)
    have hOpen_W₃ : IsOpen W₃ :=
      (isOpen_lt continuous_const (continuous_const.inner continuous_id)).inter
        (isOpen_ball.preimage hπ_sm.continuous)
    have hq₀_W₃ : q₀ ∈ W₃ :=
      ⟨by change (0 : ℝ) < @inner ℝ Vec3 _ q₀ q₀; rw [hq₀_sq]; norm_num,
       by change π_chart q₀ ∈ ball 0 δ; rw [hπ_q₀]; exact mem_ball_self hδ_pos⟩
    have hfix_W₃ : ∀ z ∈ unitSphere2, z ∈ W₃ → f z = z := by
      intro z hz_S2 hz_W
      have hv_ball : π_chart z ∈ ball (0 : Fin 2 → ℝ) δ := hz_W.2
      have hv_D : π_chart z ∈ D₂ := hball_D hv_ball
      have hφ_z : φ_chart (π_chart z) = z := (hφ_π hz_S2 hz_W.1).2
      have hrel := (hF_rel (π_chart z) hv_D).2
      rw [hF_id (π_chart z) hv_ball, hφ_z] at hrel
      exact hrel.symm
    have hW_nhds : (Subtype.val ⁻¹' W₃ : Set unitSphere2) ∈ 𝓝 ⟨q₀, hq₀⟩ :=
      (hOpen_W₃.preimage continuous_subtype_val).mem_nhds hq₀_W₃
    filter_upwards [hW_nhds] with ⟨q', hq'⟩ hq'_W
    refine ⟨hfix_W₃ q' hq' hq'_W, ?_⟩
    exact (tangent_eq_iff_sphereTangentProj3_basis hq' (fderiv ℝ f q')).mp fun v hq'v =>
      fderiv_eq_id_on_tangent_of_eq_on_sphere_inter_open
        hOpen_U hS2_U hf_sm hOpen_W₃ hfix_W₃ hq' hq'_W hq'v
  -- 3. Connectedness of unitSphere2 forces S_sub = univ
  have : ConnectedSpace unitSphere2 :=
    isConnected_iff_connectedSpace.mp isConnected_unitSphere2
  have hS_univ : S_sub = Set.univ :=
    IsClopen.eq_univ ⟨hS_closed, hS_open⟩ hS_nonempty
  intro q hq
  have hmem : (⟨q, hq⟩ : unitSphere2) ∈ S_sub := by rw [hS_univ]; trivial
  exact ⟨hmem.1, (tangent_eq_iff_sphereTangentProj3_basis hq (fderiv ℝ f q)).mpr hmem.2⟩


/-!
## Part 4: Pole Linearization, Nonzero Angular Velocity `Ω_rot ≠ 0`, and Minimal-Period `2π` Circle Action
-/

/-- **Intrinsic `2π`-Periodic Horizon Section Isometry Flow (`0 sorry`)**:
On any smooth `C^∞` rotating mean-degenerate 4D pure-vacuum horizon section `Σ₀ = ι(S²)`, there
exist a shell radius `δ_sh ∈ (0, 1/2)`, an open shell `U_sh ⊇ unitSphere2`, a nonzero constant
angular velocity `Ω_rot ≠ 0`, a pole `p_pole ∈ unitSphere2`, a `γ_ι`-orthonormal tangent frame
`(e₁, e₂)` of `T_{p_pole} S²`, and a global `C^∞` norm-preserving flow `Φ_S2 : ℝ → Vec3 → Vec3` on
`U_sh` such that:
1. `Φ_S2` generates `(1 / Ω_rot) • sectionShiftTan3 g T ι`, acts by exact `γ_ι`-isometries on
   `unitSphere2`, and satisfies the flow group law on `U_sh`;
2. `Φ_S2` fixes `p_pole` and rotates `(e₁, e₂)` by standard `SO(2)` angle `θ`;
3. `Φ_S2` has exact period `2π` (`Φ_S2 (2π) q = q` for all `q ∈ unitSphere2`) and minimal period
   `2π` (`∀ θ ∈ (0, 2π), ∃ q ∈ unitSphere2, Φ_S2 θ q ≠ q`). -/
theorem exists_periodic_section_killing_flow
    {g : Sym2Field4} {T : VecField4} {ΦT : ℝ → Vec4 → Vec4}
    {Ω H : Set Vec4} {f_H : Vec4 → ℝ} {ι : Vec3 → Vec4}
    (hData : RotatingMeanDegenerateHorizonData4 g T ΦT Ω H f_H ι) :
    ∃ (δ_sh : ℝ) (U_sh : Set Vec3) (Φ_S2 : ℝ → Vec3 → Vec3)
      (Ω_rot : ℝ) (p_pole e₁ e₂ : Vec3),
      0 < δ_sh ∧ δ_sh < 1 / 2 ∧
      U_sh = {q : Vec3 | 1 - δ_sh < ‖q‖ ∧ ‖q‖ < 1 + δ_sh} ∧
      IsOpen U_sh ∧
      unitSphere2 ⊆ U_sh ∧
      U_sh ⊆ ι ⁻¹' Ω ∧
      Ω_rot ≠ 0 ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry Φ_S2) ((Set.univ : Set ℝ) ×ˢ U_sh) ∧
      (∀ θ : ℝ, ∀ q ∈ U_sh, Φ_S2 θ q ∈ U_sh) ∧
      (∀ θ : ℝ, ∀ q ∈ U_sh, ‖Φ_S2 θ q‖ = ‖q‖) ∧
      (∀ θ : ℝ, MapsTo (Φ_S2 θ) unitSphere2 unitSphere2) ∧
      (∀ q ∈ U_sh, Φ_S2 0 q = q) ∧
      (∀ θ₁ θ₂ : ℝ, ∀ q ∈ U_sh, Φ_S2 (θ₁ + θ₂) q = Φ_S2 θ₁ (Φ_S2 θ₂ q)) ∧
      (∀ θ : ℝ, ∀ q ∈ U_sh,
        HasDerivAt (fun s => Φ_S2 s q) (Ω_rot⁻¹ • sectionShiftTan3 g T ι (Φ_S2 θ q)) θ) ∧
      (∀ θ : ℝ, ∀ {q v w : Vec3}, q ∈ unitSphere2 →
        @inner ℝ Vec3 _ q v = 0 → @inner ℝ Vec3 _ q w = 0 →
        @inner ℝ Vec3 _ (Φ_S2 θ q) (fderiv ℝ (Φ_S2 θ) q v) = 0 ∧
        bilinForm4 (g (ι (Φ_S2 θ q)))
          (fderiv ℝ ι (Φ_S2 θ q) (fderiv ℝ (Φ_S2 θ) q v))
          (fderiv ℝ ι (Φ_S2 θ q) (fderiv ℝ (Φ_S2 θ) q w)) =
          bilinForm4 (g (ι q)) (fderiv ℝ ι q v) (fderiv ℝ ι q w)) ∧
      p_pole ∈ unitSphere2 ∧
      sectionShiftTan3 g T ι p_pole = 0 ∧
      sectionShiftParam3 g T ι p_pole = 0 ∧
      (∀ θ : ℝ, Φ_S2 θ p_pole = p_pole) ∧
      @inner ℝ Vec3 _ p_pole e₁ = 0 ∧
      @inner ℝ Vec3 _ p_pole e₂ = 0 ∧
      quadForm4 (g (ι p_pole)) (fderiv ℝ ι p_pole e₁) = 1 ∧
      quadForm4 (g (ι p_pole)) (fderiv ℝ ι p_pole e₂) = 1 ∧
      bilinForm4 (g (ι p_pole)) (fderiv ℝ ι p_pole e₁) (fderiv ℝ ι p_pole e₂) = 0 ∧
      (∀ θ : ℝ, fderiv ℝ (Φ_S2 θ) p_pole e₁ = Real.cos θ • e₁ + Real.sin θ • e₂) ∧
      (∀ θ : ℝ, fderiv ℝ (Φ_S2 θ) p_pole e₂ = (-Real.sin θ) • e₁ + Real.cos θ • e₂) ∧
      (∀ q ∈ unitSphere2, Φ_S2 (2 * Real.pi) q = q) ∧
      (∀ θ : ℝ, ∀ q ∈ unitSphere2, Φ_S2 (θ + 2 * Real.pi) q = Φ_S2 θ q) ∧
      (∀ θ ∈ Ioo (0 : ℝ) (2 * Real.pi), ∃ q ∈ unitSphere2, Φ_S2 θ q ≠ q) := by
  rcases exists_section_shift_flow hData with
    ⟨δ_sh, U_sh, ψ_shift, hδ_pos, hδ_lt, hU_def, hOpen_U, hS2_U, hU_sub,
     hutan_sm, hψ_sm, hψ_maps_U, hψ_norm, hψ_S2, hψ_zero, hψ_deriv, hψ_add⟩
  have hψt_sm : ∀ τ : ℝ, ContDiffOn ℝ (⊤ : ℕ∞) (ψ_shift τ) U_sh := fun τ =>
    hψ_sm.comp (contDiff_const.contDiffOn.prodMk contDiffOn_id) (fun _ hz => ⟨trivial, hz⟩)
  -- 1. Pole p_pole ∈ unitSphere2 where sectionShiftTan3 vanishes (Hairy Ball theorem)
  have hutan_orth_S2 : ∀ q ∈ unitSphere2,
      @inner ℝ Vec3 _ q (sectionShiftTan3 g T ι q) = 0 := by
    intro q hq
    have hq_ne : q ≠ 0 := by
      intro h0; have hn : ‖q‖ = 1 := hq; rw [h0, norm_zero] at hn; norm_num at hn
    exact sectionShiftTan3_orthog hq_ne
  rcases exists_zero_of_smooth_tangent_field_on_unitSphere2 hOpen_U hS2_U
      (hutan_sm.of_le (by simp)) hutan_orth_S2 with ⟨p_pole, hp_pole, hpole_tan0⟩
  have hpole_param0 : sectionShiftParam3 g T ι p_pole = 0 := by
    rw [← sectionShiftTan3_eq_on_unitSphere2 hData hp_pole, hpole_tan0]
  have hpole_U : p_pole ∈ U_sh := hS2_U hp_pole
  have hψ_fix_pole : ∀ τ : ℝ, ψ_shift τ p_pole = p_pole := by
    intro τ
    let R : ℝ := |τ| + 1
    have h0_Ioo : (0 : ℝ) ∈ Ioo (-R) R := by
      dsimp [R]; constructor <;> linarith [abs_nonneg τ]
    have hτ_Ioo : τ ∈ Ioo (-R) R := by
      dsimp [R]; constructor <;> linarith [neg_abs_le τ, le_abs_self τ]
    have hsol1 : ∀ t ∈ Ioo (-R) R,
        ψ_shift t p_pole ∈ U_sh ∧
        HasDerivAt (fun s => ψ_shift s p_pole)
          (sectionShiftTan3 g T ι (ψ_shift t p_pole)) t :=
      fun t _ => ⟨hψ_maps_U t p_pole hpole_U, hψ_deriv t p_pole hpole_U⟩
    have hsol2 : ∀ t ∈ Ioo (-R) R,
        p_pole ∈ U_sh ∧
        HasDerivAt (fun _ : ℝ => p_pole) (sectionShiftTan3 g T ι p_pole) t := by
      intro t _
      refine ⟨hpole_U, ?_⟩
      rw [hpole_tan0]
      exact hasDerivAt_const t p_pole
    exact ode_solution_unique_on_Ioo hOpen_U (hutan_sm.of_le (by simp))
      h0_Ioo hsol1 hsol2 (hψ_zero p_pole hpole_U) (x := τ) hτ_Ioo
  -- 2. γ_ι-orthonormal tangent frame (e₁, e₂) of T_{p_pole} S²
  rcases exists_section_orthonormal_frame hData hp_pole with
    ⟨e₁, e₂, hpe₁, hpe₂, he₁_sq, he₂_sq, he₁₂⟩
  have hLor_p := hData.vacuum.lorentzian (ι p_pole) (hData.section_mapsTo_domain hp_pole)
  have he₂₁ : bilinForm4 (g (ι p_pole)) (fderiv ℝ ι p_pole e₂) (fderiv ℝ ι p_pole e₁) = 0 := by
    rw [bilinForm4_symm hLor_p.isSymm]; exact he₁₂
  let e_vec : Fin 2 → Vec3 := ![e₁, e₂]
  have he_orth_p : ∀ i : Fin 2, @inner ℝ Vec3 _ p_pole (e_vec i) = 0 := by
    intro i; fin_cases i
    · exact hpe₁
    · exact hpe₂
  have he_gram : ∀ i j : Fin 2,
      bilinForm4 (g (ι p_pole)) (fderiv ℝ ι p_pole (e_vec i)) (fderiv ℝ ι p_pole (e_vec j)) =
        if i = j then 1 else 0 := by
    intro i j
    fin_cases i <;> fin_cases j <;> dsimp [e_vec]
    · simpa [quadForm4] using he₁_sq
    · simpa using he₁₂
    · simpa using he₂₁
    · simpa [quadForm4] using he₂_sq
  have he_indep : ∀ a₁ a₂ : ℝ, a₁ • e₁ + a₂ • e₂ = 0 → a₁ = 0 ∧ a₂ = 0 := by
    intro a₁ a₂ h0
    have hdf0 : fderiv ℝ ι p_pole (a₁ • e₁ + a₂ • e₂) = 0 := by rw [h0, map_zero]
    rw [map_add, map_smul, map_smul] at hdf0
    have hb1 : bilinForm4 (g (ι p_pole)) (fderiv ℝ ι p_pole e₁)
        (a₁ • fderiv ℝ ι p_pole e₁ + a₂ • fderiv ℝ ι p_pole e₂) = 0 := by
      rw [hdf0]; unfold bilinForm4; simp
    have hb2 : bilinForm4 (g (ι p_pole)) (fderiv ℝ ι p_pole e₂)
        (a₁ • fderiv ℝ ι p_pole e₁ + a₂ • fderiv ℝ ι p_pole e₂) = 0 := by
      rw [hdf0]; unfold bilinForm4; simp
    rw [bilinForm4_add_right, bilinForm4_smul_right, bilinForm4_smul_right] at hb1 hb2
    change a₁ * quadForm4 (g (ι p_pole)) (fderiv ℝ ι p_pole e₁) +
      a₂ * bilinForm4 (g (ι p_pole)) (fderiv ℝ ι p_pole e₁) (fderiv ℝ ι p_pole e₂) = 0 at hb1
    change a₁ * bilinForm4 (g (ι p_pole)) (fderiv ℝ ι p_pole e₂) (fderiv ℝ ι p_pole e₁) +
      a₂ * quadForm4 (g (ι p_pole)) (fderiv ℝ ι p_pole e₂) = 0 at hb2
    rw [he₁_sq, he₁₂] at hb1
    rw [he₂₁, he₂_sq] at hb2
    exact ⟨by linarith, by linarith⟩
  have he_span : ∀ u : Vec3, @inner ℝ Vec3 _ p_pole u = 0 →
      u = ∑ i : Fin 2,
        bilinForm4 (g (ι p_pole)) (fderiv ℝ ι p_pole (e_vec i)) (fderiv ℝ ι p_pole u) • e_vec i := by
    intro u hpu
    rcases tangent_vec3_mem_span_of_lin_indep hp_pole hpe₁ hpe₂ hpu he_indep with ⟨c₁, c₂, hu_eq⟩
    have hc1 : bilinForm4 (g (ι p_pole)) (fderiv ℝ ι p_pole e₁) (fderiv ℝ ι p_pole u) = c₁ := by
      rw [hu_eq, map_add, map_smul, map_smul, bilinForm4_add_right,
        bilinForm4_smul_right, bilinForm4_smul_right]
      change c₁ * quadForm4 (g (ι p_pole)) (fderiv ℝ ι p_pole e₁) +
        c₂ * bilinForm4 (g (ι p_pole)) (fderiv ℝ ι p_pole e₁) (fderiv ℝ ι p_pole e₂) = c₁
      rw [he₁_sq, he₁₂]; ring
    have hc2 : bilinForm4 (g (ι p_pole)) (fderiv ℝ ι p_pole e₂) (fderiv ℝ ι p_pole u) = c₂ := by
      rw [hu_eq, map_add, map_smul, map_smul, bilinForm4_add_right,
        bilinForm4_smul_right, bilinForm4_smul_right]
      change c₁ * bilinForm4 (g (ι p_pole)) (fderiv ℝ ι p_pole e₂) (fderiv ℝ ι p_pole e₁) +
        c₂ * quadForm4 (g (ι p_pole)) (fderiv ℝ ι p_pole e₂) = c₂
      rw [he₂₁, he₂_sq]; ring
    simp only [Fin.sum_univ_two, e_vec, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, hc1, hc2]
    exact hu_eq
  -- 3. 2×2 orthogonal differential group D_mat(τ) on T_{p_pole} S²
  let D_mat : ℝ → Fin 2 → Fin 2 → ℝ := fun τ i j =>
    bilinForm4 (g (ι p_pole))
      (fderiv ℝ ι p_pole (e_vec i))
      (fderiv ℝ ι p_pole (fderiv ℝ (ψ_shift τ) p_pole (e_vec j)))
  have hdf_pole_tan : ∀ τ : ℝ, ∀ u : Vec3, @inner ℝ Vec3 _ p_pole u = 0 →
      @inner ℝ Vec3 _ p_pole (fderiv ℝ (ψ_shift τ) p_pole u) = 0 := by
    intro τ u hpu
    have h1 := (shift_flow_preserves_section_metric hData hOpen_U hS2_U hutan_sm hψ_sm
      hψ_norm hψ_S2 hψ_zero hψ_deriv hψ_add τ hp_pole hpu hpu).1
    rwa [hψ_fix_pole τ] at h1
  have hdf_pole_expand : ∀ τ : ℝ, ∀ j : Fin 2,
      fderiv ℝ (ψ_shift τ) p_pole (e_vec j) = ∑ i : Fin 2, D_mat τ i j • e_vec i :=
    fun τ j => he_span _ (hdf_pole_tan τ (e_vec j) (he_orth_p j))
  have hD_orth : ∀ τ : ℝ, ∀ j k : Fin 2,
      ∑ i : Fin 2, D_mat τ i j * D_mat τ i k = if j = k then 1 else 0 := by
    intro τ j k
    have hiso := (shift_flow_preserves_section_metric hData hOpen_U hS2_U hutan_sm hψ_sm
      hψ_norm hψ_S2 hψ_zero hψ_deriv hψ_add τ hp_pole (he_orth_p j) (he_orth_p k)).2
    rw [hψ_fix_pole τ, he_gram j k] at hiso
    rw [← hiso, hdf_pole_expand τ j, hdf_pole_expand τ k,
      map_sum, map_sum, bilinForm4_sum_left]
    refine eq_of_sub_eq_zero ?_
    have hsum :
        (∑ i : Fin 2,
          bilinForm4 (g (ι p_pole))
            (fderiv ℝ ι p_pole (D_mat τ i j • e_vec i))
            (∑ x : Fin 2, fderiv ℝ ι p_pole (D_mat τ x k • e_vec x))) =
        ∑ i : Fin 2, D_mat τ i j * D_mat τ i k := by
      simp only [Fin.sum_univ_two, map_smul, bilinForm4_add_right,
        bilinForm4_smul_left, bilinForm4_smul_right, he_gram, ↓reduceIte,
        Fin.isValue, zero_ne_one, one_ne_zero]
      ring
    linarith [hsum]
  have hD_zero : ∀ i j : Fin 2, D_mat 0 i j = if i = j then 1 else 0 := by
    intro i j
    have hev : ψ_shift 0 =ᶠ[𝓝 p_pole] id := by
      filter_upwards [hOpen_U.mem_nhds hpole_U] with z hz using hψ_zero z hz
    have hdf0 : fderiv ℝ (ψ_shift 0) p_pole = ContinuousLinearMap.id ℝ Vec3 := by
      rw [hev.fderiv_eq, fderiv_id]
    dsimp [D_mat]
    rw [hdf0, ContinuousLinearMap.id_apply, he_gram i j]
  have hD_mul : ∀ τ s : ℝ, ∀ i k : Fin 2,
      D_mat (τ + s) i k = ∑ j : Fin 2, D_mat τ i j * D_mat s j k := by
    intro τ s i k
    have hev : ψ_shift (τ + s) =ᶠ[𝓝 p_pole] (ψ_shift τ ∘ ψ_shift s) := by
      filter_upwards [hOpen_U.mem_nhds hpole_U] with z hz using hψ_add τ s z hz
    have hd_s : DifferentiableAt ℝ (ψ_shift s) p_pole :=
      ((hψt_sm s).contDiffAt (hOpen_U.mem_nhds hpole_U)).differentiableAt (by simp)
    have hd_τ : DifferentiableAt ℝ (ψ_shift τ) (ψ_shift s p_pole) := by
      rw [hψ_fix_pole s]
      exact ((hψt_sm τ).contDiffAt (hOpen_U.mem_nhds hpole_U)).differentiableAt (by simp)
    have hcomp :
        fderiv ℝ (ψ_shift (τ + s)) p_pole (e_vec k) =
          fderiv ℝ (ψ_shift τ) p_pole (fderiv ℝ (ψ_shift s) p_pole (e_vec k)) := by
      have h1 := congr_arg (fun L : Vec3 →L[ℝ] Vec3 => L (e_vec k)) (hev.fderiv_eq (𝕜 := ℝ))
      rw [fderiv_comp p_pole hd_τ hd_s, hψ_fix_pole s] at h1
      simpa using h1
    change bilinForm4 (g (ι p_pole))
      (fderiv ℝ ι p_pole (e_vec i))
      (fderiv ℝ ι p_pole (fderiv ℝ (ψ_shift (τ + s)) p_pole (e_vec k))) = _
    rw [hcomp, hdf_pole_expand s k, map_sum, map_sum, bilinForm4_sum_right]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, map_smul, bilinForm4_smul_right]
    change D_mat s j k * D_mat τ i j = D_mat τ i j * D_mat s j k
    ring
  -- 4. Infinitesimal generator A₀ at τ = 0 and exact cos/sin solution
  let S_ext : Vec3 → Vec4 := fun z => fderiv ℝ ι z (sectionShiftTan3 g T ι z)
  let A₀ : Fin 2 → Fin 2 → ℝ := fun i j =>
    bilinForm4 (g (ι p_pole)) (fderiv ℝ ι p_pole (e_vec i)) (fderiv ℝ S_ext p_pole (e_vec j))
  have hD_deriv_zero : ∀ i j : Fin 2, HasDerivAt (fun h : ℝ => D_mat h i j) (A₀ i j) 0 := by
    intro i j
    have hd_vec := hasDerivAt_fderiv_section_shift_at_zero hData hOpen_U hS2_U hutan_sm
      hψ_sm hψ_zero hψ_deriv hp_pole (e_vec j)
    have heq_fn :
        (fun h : ℝ => D_mat h i j) =
          fun h : ℝ =>
            ∑ μ : Fin 4, ∑ ν : Fin 4,
              (g (ι p_pole) μ ν * (fderiv ℝ ι p_pole (e_vec i)) μ) *
                (fderiv ℝ ι (ψ_shift h p_pole) (fderiv ℝ (ψ_shift h) p_pole (e_vec j))) ν := by
      ext h
      rw [hψ_fix_pole h]
      dsimp [D_mat, bilinForm4]
    rw [heq_fn]
    have hs := HasDerivAt.sum (u := (univ : Finset (Fin 4)))
      (A := fun (μ : Fin 4) (h : ℝ) =>
        ∑ ν : Fin 4,
          (g (ι p_pole) μ ν * (fderiv ℝ ι p_pole (e_vec i)) μ) *
            (fderiv ℝ ι (ψ_shift h p_pole) (fderiv ℝ (ψ_shift h) p_pole (e_vec j))) ν)
      fun μ _ => by
        have hs2 := HasDerivAt.sum (u := (univ : Finset (Fin 4)))
          (A := fun (ν : Fin 4) (h : ℝ) =>
            (g (ι p_pole) μ ν * (fderiv ℝ ι p_pole (e_vec i)) μ) *
              (fderiv ℝ ι (ψ_shift h p_pole) (fderiv ℝ (ψ_shift h) p_pole (e_vec j))) ν)
          fun ν _ => (hasDerivAt_vec4_coord hd_vec ν).const_mul
            (g (ι p_pole) μ ν * (fderiv ℝ ι p_pole (e_vec i)) μ)
        simpa [Finset.sum_fn] using hs2
    have hsum_fn :
        (∑ μ : Fin 4, fun h : ℝ =>
          ∑ ν : Fin 4,
            (g (ι p_pole) μ ν * (fderiv ℝ ι p_pole (e_vec i)) μ) *
              (fderiv ℝ ι (ψ_shift h p_pole) (fderiv ℝ (ψ_shift h) p_pole (e_vec j))) ν) =
        (fun h : ℝ =>
          ∑ μ : Fin 4, ∑ ν : Fin 4,
            (g (ι p_pole) μ ν * (fderiv ℝ ι p_pole (e_vec i)) μ) *
              (fderiv ℝ ι (ψ_shift h p_pole) (fderiv ℝ (ψ_shift h) p_pole (e_vec j))) ν) := by
      ext h; simp [Finset.sum_apply]
    rw [hsum_fn] at hs
    exact hs
  have hA_skew : ∀ j k : Fin 2, A₀ k j + A₀ j k = 0 := by
    intro j k
    have hd1 := ((hD_deriv_zero 0 j).mul (hD_deriv_zero 0 k)).fun_add
      ((hD_deriv_zero 1 j).mul (hD_deriv_zero 1 k))
    dsimp only [Pi.mul_apply] at hd1
    have hfn :
        (fun h : ℝ => D_mat h 0 j * D_mat h 0 k + D_mat h 1 j * D_mat h 1 k) =
          fun _ : ℝ => (if j = k then (1 : ℝ) else 0) := by
      ext h
      have ho := hD_orth h j k
      simpa [Fin.sum_univ_two] using ho
    rw [hfn] at hd1
    have hd0 : HasDerivAt (fun _ : ℝ => (if j = k then (1 : ℝ) else 0)) 0 0 :=
      hasDerivAt_const 0 _
    have hun := hd1.unique hd0
    fin_cases j <;> fin_cases k <;>
      (simp only [hD_zero, ↓reduceIte, Fin.zero_eta, Fin.mk_one,
         Fin.isValue, zero_ne_one, one_ne_zero] at hun ⊢
       linarith)
  let Ω_rot : ℝ := A₀ 1 0
  have hA00 : A₀ 0 0 = 0 := by have h := hA_skew 0 0; linarith
  have hA11 : A₀ 1 1 = 0 := by have h := hA_skew 1 1; linarith
  have hA01 : A₀ 0 1 = -Ω_rot := by have h := hA_skew 1 0; dsimp [Ω_rot]; linarith
  have hD_deriv : ∀ τ : ℝ, ∀ k : Fin 2,
      HasDerivAt (fun s : ℝ => D_mat s 0 k) (-Ω_rot * D_mat τ 1 k) τ ∧
      HasDerivAt (fun s : ℝ => D_mat s 1 k) (Ω_rot * D_mat τ 0 k) τ := by
    intro τ k
    let sub_τ : ℝ → ℝ := fun s => s - τ
    have hsub_d : HasDerivAt sub_τ 1 τ := by
      have hd := (hasDerivAt_id τ).fun_sub (hasDerivAt_const τ τ)
      dsimp only [id_eq] at hd; rwa [sub_zero] at hd
    have hsub_0 : sub_τ τ = 0 := sub_self τ
    have hd_ij : ∀ i j : Fin 2,
        HasDerivAt (fun s : ℝ => D_mat (sub_τ s) i j) (A₀ i j) τ := by
      intro i j
      have h0 : HasDerivAt (fun h : ℝ => D_mat h i j) (A₀ i j) (sub_τ τ) := by
        rw [hsub_0]; exact hD_deriv_zero i j
      have hc := HasDerivAt.comp (h := sub_τ) τ h0 hsub_d
      rw [mul_one] at hc
      exact hc
    have hfn_i : ∀ i : Fin 2,
        (fun s : ℝ => D_mat s i k) =
          fun s : ℝ => D_mat (sub_τ s) i 0 * D_mat τ 0 k + D_mat (sub_τ s) i 1 * D_mat τ 1 k := by
      intro i
      ext s
      have hm := hD_mul (s - τ) τ i k
      rw [sub_add_cancel] at hm
      simpa [sub_τ, Fin.sum_univ_two] using hm
    constructor
    · rw [hfn_i 0]
      have hd := ((hd_ij 0 0).mul_const (D_mat τ 0 k)).fun_add
        ((hd_ij 0 1).mul_const (D_mat τ 1 k))
      have hval : A₀ 0 0 * D_mat τ 0 k + A₀ 0 1 * D_mat τ 1 k = -Ω_rot * D_mat τ 1 k := by
        rw [hA00, hA01]; ring
      rwa [hval] at hd
    · rw [hfn_i 1]
      have hd := ((hd_ij 1 0).mul_const (D_mat τ 0 k)).fun_add
        ((hd_ij 1 1).mul_const (D_mat τ 1 k))
      have hval : A₀ 1 0 * D_mat τ 0 k + A₀ 1 1 * D_mat τ 1 k = Ω_rot * D_mat τ 0 k := by
        change Ω_rot * D_mat τ 0 k + A₀ 1 1 * D_mat τ 1 k = _
        rw [hA11]; ring
      rwa [hval] at hd
  have hD_explicit : ∀ τ : ℝ,
      D_mat τ 0 0 = Real.cos (Ω_rot * τ) ∧
      D_mat τ 1 0 = Real.sin (Ω_rot * τ) ∧
      D_mat τ 0 1 = -Real.sin (Ω_rot * τ) ∧
      D_mat τ 1 1 = Real.cos (Ω_rot * τ) := by
    have hcol : ∀ k : Fin 2, ∀ τ : ℝ,
        D_mat τ 0 k = D_mat 0 0 k * Real.cos (Ω_rot * τ) - D_mat 0 1 k * Real.sin (Ω_rot * τ) ∧
        D_mat τ 1 k = D_mat 0 0 k * Real.sin (Ω_rot * τ) + D_mat 0 1 k * Real.cos (Ω_rot * τ) := by
      intro k τ
      let U_k : ℝ → ℝ := fun s =>
        D_mat s 0 k * Real.cos (Ω_rot * s) + D_mat s 1 k * Real.sin (Ω_rot * s)
      let V_k : ℝ → ℝ := fun s =>
        -D_mat s 0 k * Real.sin (Ω_rot * s) + D_mat s 1 k * Real.cos (Ω_rot * s)
      have hlin_d : ∀ s : ℝ, HasDerivAt (fun t : ℝ => Ω_rot * t) Ω_rot s := by
        intro s
        have hd := (hasDerivAt_id s).const_mul Ω_rot
        dsimp only [id_eq] at hd; rwa [mul_one] at hd
      have hcos_d : ∀ s : ℝ,
          HasDerivAt (fun t : ℝ => Real.cos (Ω_rot * t)) (-Real.sin (Ω_rot * s) * Ω_rot) s :=
        fun s => HasDerivAt.comp (h := fun t => Ω_rot * t) s (Real.hasDerivAt_cos (Ω_rot * s))
          (hlin_d s)
      have hsin_d : ∀ s : ℝ,
          HasDerivAt (fun t : ℝ => Real.sin (Ω_rot * t)) (Real.cos (Ω_rot * s) * Ω_rot) s :=
        fun s => HasDerivAt.comp (h := fun t => Ω_rot * t) s (Real.hasDerivAt_sin (Ω_rot * s))
          (hlin_d s)
      have hUk_d : ∀ s : ℝ, HasDerivAt U_k 0 s := by
        intro s
        have hd := ((hD_deriv s k).1.mul (hcos_d s)).fun_add ((hD_deriv s k).2.mul (hsin_d s))
        have hval :
            (-Ω_rot * D_mat s 1 k) * Real.cos (Ω_rot * s) +
              D_mat s 0 k * (-Real.sin (Ω_rot * s) * Ω_rot) +
            ((Ω_rot * D_mat s 0 k) * Real.sin (Ω_rot * s) +
              D_mat s 1 k * (Real.cos (Ω_rot * s) * Ω_rot)) = 0 := by ring
        rwa [hval] at hd
      have hVk_d : ∀ s : ℝ, HasDerivAt V_k 0 s := by
        intro s
        have hd := ((hD_deriv s k).1.fun_neg.mul (hsin_d s)).fun_add
          ((hD_deriv s k).2.mul (hcos_d s))
        dsimp only [Pi.mul_apply] at hd
        have hval :
            -(-Ω_rot * D_mat s 1 k) * Real.sin (Ω_rot * s) +
              (-D_mat s 0 k) * (Real.cos (Ω_rot * s) * Ω_rot) +
            ((Ω_rot * D_mat s 0 k) * Real.cos (Ω_rot * s) +
              D_mat s 1 k * (-Real.sin (Ω_rot * s) * Ω_rot)) = 0 := by ring
        rwa [hval] at hd
      have hUk_eq : U_k τ = D_mat 0 0 k := by
        have hc := is_const_of_deriv_eq_zero (fun s => (hUk_d s).differentiableAt)
          (fun s => (hUk_d s).deriv) τ 0
        have h0 : U_k 0 = D_mat 0 0 k := by dsimp [U_k]; simp
        rwa [h0] at hc
      have hVk_eq : V_k τ = D_mat 0 1 k := by
        have hc := is_const_of_deriv_eq_zero (fun s => (hVk_d s).differentiableAt)
          (fun s => (hVk_d s).deriv) τ 0
        have h0 : V_k 0 = D_mat 0 1 k := by dsimp [V_k]; simp
        rwa [h0] at hc
      have htrig := Real.cos_sq_add_sin_sq (Ω_rot * τ)
      dsimp only [U_k, V_k] at hUk_eq hVk_eq
      constructor
      · linear_combination
          -D_mat τ 0 k * htrig + Real.cos (Ω_rot * τ) * hUk_eq - Real.sin (Ω_rot * τ) * hVk_eq
      · linear_combination
          -D_mat τ 1 k * htrig + Real.sin (Ω_rot * τ) * hUk_eq + Real.cos (Ω_rot * τ) * hVk_eq
    intro τ
    have hc0 := hcol 0 τ
    have hc1 := hcol 1 τ
    have h00 : D_mat 0 0 0 = 1 := by simp [hD_zero]
    have h10 : D_mat 0 1 0 = 0 := by simp [hD_zero]
    have h01 : D_mat 0 0 1 = 0 := by simp [hD_zero]
    have h11 : D_mat 0 1 1 = 1 := by simp [hD_zero]
    rw [h00, h10] at hc0
    rw [h01, h11] at hc1
    exact ⟨by linarith [hc0.1], by linarith [hc0.2], by linarith [hc1.1], by linarith [hc1.2]⟩
  have hdf_ψ_e₁ : ∀ τ : ℝ,
      fderiv ℝ (ψ_shift τ) p_pole e₁ = Real.cos (Ω_rot * τ) • e₁ + Real.sin (Ω_rot * τ) • e₂ := by
    intro τ
    have hex := hdf_pole_expand τ 0
    simp only [Fin.sum_univ_two, e_vec, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at hex
    rw [(hD_explicit τ).1, (hD_explicit τ).2.1] at hex
    exact hex
  have hdf_ψ_e₂ : ∀ τ : ℝ,
      fderiv ℝ (ψ_shift τ) p_pole e₂ = (-Real.sin (Ω_rot * τ)) • e₁ + Real.cos (Ω_rot * τ) • e₂ := by
    intro τ
    have hex := hdf_pole_expand τ 1
    simp only [Fin.sum_univ_two, e_vec, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at hex
    rw [(hD_explicit τ).2.2.1, (hD_explicit τ).2.2.2] at hex
    exact hex
  -- 5. Rotating horizon hypothesis forces Ω_rot ≠ 0
  have hΩ_ne : Ω_rot ≠ 0 := by
    intro hΩ0
    rcases exists_nonzero_sectionShiftVec4_of_rotating hData with ⟨q_nz, hq_nz, _, hparam_nz⟩
    have hψ_id_all : ∀ τ : ℝ, ψ_shift τ q_nz = q_nz := by
      intro τ
      have hderiv_id : ∀ v : Vec3, @inner ℝ Vec3 _ p_pole v = 0 →
          fderiv ℝ (ψ_shift τ) p_pole v = v := by
        intro v hpv
        have hv_sp := he_span v hpv
        conv_lhs => rw [hv_sp]
        conv_rhs => rw [hv_sp]
        simp only [Fin.sum_univ_two, e_vec, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, map_add, map_smul, hdf_ψ_e₁ τ, hdf_ψ_e₂ τ,
          hΩ0, zero_mul, Real.cos_zero, Real.sin_zero, neg_zero, one_smul, zero_smul,
          add_zero, zero_add]
      have hiso_τ : ∀ q ∈ unitSphere2, ∀ v w : Vec3,
          @inner ℝ Vec3 _ q v = 0 → @inner ℝ Vec3 _ q w = 0 →
          bilinForm4 (g (ι (ψ_shift τ q)))
            (fderiv ℝ ι (ψ_shift τ q) (fderiv ℝ (ψ_shift τ) q v))
            (fderiv ℝ ι (ψ_shift τ q) (fderiv ℝ (ψ_shift τ) q w)) =
            bilinForm4 (g (ι q)) (fderiv ℝ ι q v) (fderiv ℝ ι q w) :=
        fun _ hq _ _ hqv hqw =>
          (shift_flow_preserves_section_metric hData hOpen_U hS2_U hutan_sm hψ_sm
            hψ_norm hψ_S2 hψ_zero hψ_deriv hψ_add τ hq hqv hqw).2
      exact (section_isometry_eq_id_of_fix_and_deriv_id hData hOpen_U hS2_U
        (hψt_sm τ) (hψ_S2 τ) hiso_τ hp_pole (hψ_fix_pole τ) hderiv_id q_nz hq_nz).1
    have hd1 : HasDerivAt (fun τ : ℝ => ψ_shift τ q_nz)
        (sectionShiftTan3 g T ι q_nz) 0 := by
      have hd := hψ_deriv 0 q_nz (hS2_U hq_nz)
      rwa [hψ_zero q_nz (hS2_U hq_nz)] at hd
    have hd2 : HasDerivAt (fun τ : ℝ => ψ_shift τ q_nz) 0 0 := by
      have hfn : (fun τ : ℝ => ψ_shift τ q_nz) = fun _ : ℝ => q_nz := funext hψ_id_all
      rw [hfn]; exact hasDerivAt_const 0 q_nz
    have htan0 : sectionShiftTan3 g T ι q_nz = 0 := hd1.unique hd2
    rw [sectionShiftTan3_eq_on_unitSphere2 hData hq_nz] at htan0
    exact hparam_nz htan0
  -- 6. Rescaled 2π-periodic circle action Φ_S2 θ q = ψ_shift (θ / Ω_rot) q
  let Φ_S2 : ℝ → Vec3 → Vec3 := fun θ q => ψ_shift (θ / Ω_rot) q
  have hΦ_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry Φ_S2) ((Set.univ : Set ℝ) ×ˢ U_sh) := by
    have harg : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 => (p.1 / Ω_rot, p.2)) :=
      (contDiff_fst.div_const Ω_rot).prodMk contDiff_snd
    exact hψ_sm.comp harg.contDiffOn (fun _ hp => ⟨trivial, hp.2⟩)
  have hΦt_sm : ∀ θ : ℝ, ContDiffOn ℝ (⊤ : ℕ∞) (Φ_S2 θ) U_sh := fun θ =>
    hψt_sm (θ / Ω_rot)
  have hΦ_zero : ∀ q ∈ U_sh, Φ_S2 0 q = q := by
    intro q hq; dsimp [Φ_S2]; rw [zero_div]; exact hψ_zero q hq
  have hΦ_add : ∀ θ₁ θ₂ : ℝ, ∀ q ∈ U_sh, Φ_S2 (θ₁ + θ₂) q = Φ_S2 θ₁ (Φ_S2 θ₂ q) := by
    intro θ₁ θ₂ q hq; dsimp [Φ_S2]; rw [add_div]; exact hψ_add _ _ q hq
  have hΦ_deriv : ∀ θ : ℝ, ∀ q ∈ U_sh,
      HasDerivAt (fun s => Φ_S2 s q) (Ω_rot⁻¹ • sectionShiftTan3 g T ι (Φ_S2 θ q)) θ := by
    intro θ q hq
    have hdiv_d : HasDerivAt (fun s : ℝ => s / Ω_rot) Ω_rot⁻¹ θ := by
      have hd := (hasDerivAt_id θ).div_const Ω_rot
      dsimp only [id_eq] at hd; rwa [one_div] at hd
    exact HasDerivAt.scomp (h := fun s : ℝ => s / Ω_rot) θ (hψ_deriv (θ / Ω_rot) q hq) hdiv_d
  have hΦ_iso : ∀ θ : ℝ, ∀ {q v w : Vec3}, q ∈ unitSphere2 →
      @inner ℝ Vec3 _ q v = 0 → @inner ℝ Vec3 _ q w = 0 →
      @inner ℝ Vec3 _ (Φ_S2 θ q) (fderiv ℝ (Φ_S2 θ) q v) = 0 ∧
      bilinForm4 (g (ι (Φ_S2 θ q)))
        (fderiv ℝ ι (Φ_S2 θ q) (fderiv ℝ (Φ_S2 θ) q v))
        (fderiv ℝ ι (Φ_S2 θ q) (fderiv ℝ (Φ_S2 θ) q w)) =
        bilinForm4 (g (ι q)) (fderiv ℝ ι q v) (fderiv ℝ ι q w) :=
    fun θ {_ _ _} hq hqv hqw =>
      shift_flow_preserves_section_metric hData hOpen_U hS2_U hutan_sm hψ_sm
        hψ_norm hψ_S2 hψ_zero hψ_deriv hψ_add (θ / Ω_rot) hq hqv hqw
  have hΦ_pole : ∀ θ : ℝ, Φ_S2 θ p_pole = p_pole := fun θ => hψ_fix_pole (θ / Ω_rot)
  have hdf_Φ_e₁ : ∀ θ : ℝ,
      fderiv ℝ (Φ_S2 θ) p_pole e₁ = Real.cos θ • e₁ + Real.sin θ • e₂ := by
    intro θ; dsimp [Φ_S2]; rw [hdf_ψ_e₁ (θ / Ω_rot), mul_div_cancel₀ θ hΩ_ne]
  have hdf_Φ_e₂ : ∀ θ : ℝ,
      fderiv ℝ (Φ_S2 θ) p_pole e₂ = (-Real.sin θ) • e₁ + Real.cos θ • e₂ := by
    intro θ; dsimp [Φ_S2]; rw [hdf_ψ_e₂ (θ / Ω_rot), mul_div_cancel₀ θ hΩ_ne]
  have hΦ_period : ∀ q ∈ unitSphere2, Φ_S2 (2 * Real.pi) q = q := by
    intro q hq
    have hderiv_2pi : ∀ v : Vec3, @inner ℝ Vec3 _ p_pole v = 0 →
        fderiv ℝ (Φ_S2 (2 * Real.pi)) p_pole v = v := by
      intro v hpv
      have hv_sp := he_span v hpv
      conv_lhs => rw [hv_sp]
      conv_rhs => rw [hv_sp]
      simp only [Fin.sum_univ_two, e_vec, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, map_add, map_smul, hdf_Φ_e₁ (2 * Real.pi),
        hdf_Φ_e₂ (2 * Real.pi), Real.cos_two_pi, Real.sin_two_pi, neg_zero,
        one_smul, zero_smul, add_zero, zero_add]
    exact (section_isometry_eq_id_of_fix_and_deriv_id hData hOpen_U hS2_U
      (hΦt_sm (2 * Real.pi)) (hψ_S2 (2 * Real.pi / Ω_rot))
      (fun _ hq' _ _ hqv hqw => (hΦ_iso (2 * Real.pi) hq' hqv hqw).2)
      hp_pole (hΦ_pole (2 * Real.pi)) hderiv_2pi q hq).1
  have hΦ_add_2pi : ∀ θ : ℝ, ∀ q ∈ unitSphere2, Φ_S2 (θ + 2 * Real.pi) q = Φ_S2 θ q := by
    intro θ q hq
    rw [hΦ_add θ (2 * Real.pi) q (hS2_U hq), hΦ_period q hq]
  have hΦ_minimal : ∀ θ ∈ Ioo (0 : ℝ) (2 * Real.pi), ∃ q ∈ unitSphere2, Φ_S2 θ q ≠ q := by
    intro θ hθ
    by_contra h_all
    have h_all' : ∀ z ∈ unitSphere2, Φ_S2 θ z = z :=
      fun z hz => not_ne_iff.mp fun hne => h_all ⟨z, hz, hne⟩
    have hdf_e1 : fderiv ℝ (Φ_S2 θ) p_pole e₁ = e₁ :=
      fderiv_eq_id_on_tangent_of_eq_on_sphere_inter_open hOpen_U hS2_U (hΦt_sm θ)
        isOpen_univ (fun z hz _ => h_all' z hz) hp_pole trivial hpe₁
    rw [hdf_Φ_e₁ θ] at hdf_e1
    have hdiff : (Real.cos θ - 1) • e₁ + Real.sin θ • e₂ = 0 := by
      rw [sub_smul, one_smul, sub_add_eq_add_sub, hdf_e1, sub_self]
    have hcos_eq : Real.cos θ = 1 := by linarith [(he_indep _ _ hdiff).1]
    have hhalf_pos : 0 < θ / 2 := by linarith [hθ.1]
    have hhalf_lt : θ / 2 < Real.pi := by linarith [hθ.2]
    have hsin_pos : 0 < Real.sin (θ / 2) :=
      Real.sin_pos_of_pos_of_lt_pi hhalf_pos hhalf_lt
    have hcos_double : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      have hθ_eq : θ = 2 * (θ / 2) := by ring
      have hsq := Real.cos_sq_add_sin_sq (θ / 2)
      conv_lhs => rw [hθ_eq]
      rw [Real.cos_two_mul]
      linarith
    nlinarith [hcos_eq, hcos_double, hsin_pos]
  exact ⟨δ_sh, U_sh, Φ_S2, Ω_rot, p_pole, e₁, e₂,
    hδ_pos, hδ_lt, hU_def, hOpen_U, hS2_U, hU_sub, hΩ_ne, hΦ_sm,
    (fun θ q hq => hψ_maps_U (θ / Ω_rot) q hq),
    (fun θ q hq => hψ_norm (θ / Ω_rot) q hq),
    (fun θ => hψ_S2 (θ / Ω_rot)),
    hΦ_zero, hΦ_add, hΦ_deriv, hΦ_iso,
    hp_pole, hpole_tan0, hpole_param0, hΦ_pole,
    hpe₁, hpe₂, he₁_sq, he₂_sq, he₁₂, hdf_Φ_e₁, hdf_Φ_e₂,
    hΦ_period, hΦ_add_2pi, hΦ_minimal⟩

end TruthMines.RotatingDegenerateHawkingRigidity
