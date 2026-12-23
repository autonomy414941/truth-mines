module

public import TruthMines.RotatingDegenerateHawkingRigidity.HorizonSphereDiffeo
public import TruthMines.RotatingDegenerateHawkingRigidity.BoostedCollarClosure

/-!
# Step 1C-2 (Part 1): 4D Model Shell Collar Geometry, Non-Pole Factorization, and Pullback Einstein Vacuum Metric

Constructs the global pole-free 4D model spherical shell collar
`modelShellCollar4 r₀ = {z ∈ ℝ⁴ | |‖spatialVec3 z‖ - 2| < r₀}` (`ℝ × S² × (-r₀, r₀) ⊂ ℝ⁴`),
the canonical stationary and axial vector fields/flows `(modelShellT4, modelShellFlowT4)` and
`(modelShellZ4, modelShellFlowZ4)`, the boosted transverse geodesic field `modelShellL04`, and the
ambient collar immersion `modelShellMap4 ΦT Ψ₀ : modelShellCollar4 r₀ → Ω`.

Establishes:
1. Global `C^∞` smoothness, flow group laws, Lie-bracket commutativity, radial/boost calibration
   identities, and density of the non-pole locus `{|(radProjS2 (spatialVec3 z)) 2| < 1}` in both
   `modelShellCollar4 r₀` and `modelShellHorizon4 r₀`.
2. Exact non-pole chart factorization
   `modelShellMap4 ΦT Ψ₀ (modelNonpoleChart4 w) = Ξ_aff (modelToAffineChart4 a₀ Ω_rot w)`
   connecting the pole-free shell collar directly to the calibrated corotating affine GNC box.
3. Existence of a nonsingular shell radius `0 < r₁ ≤ min (1 / 2) r_fn0` and constants
   `0 < c_f ≤ C_f` such that `(jacobianMat4 Ξ_shell z).det ≠ 0` on `modelShellCollar4 r₁`,
   `c_f * |r| ≤ |f_H (Ψ₀ r q)| ≤ C_f * |r|` on `[-r₁, r₁] × unitSphere2`,
   `Ξ_shell ⁻¹' H ∩ modelShellCollar4 r₁ = modelShellHorizon4 r₁`,
   `BijOn Ξ_shell (modelShellHorizon4 r₁) H`, and the pullback metric
   `g_W := pullbackSym2_4 Ξ_shell g` satisfies `SatisfiesEinsteinVacuum4 g_W (modelShellCollar4 r₁)`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Filter Finset Function Matrix MeasureTheory Metric Set
open scoped ContDiff Real Topology

namespace TruthMines.RotatingDegenerateHawkingRigidity

/-! ### 1. 4D Model Spherical Shell Coordinates, Vector Fields, and Flows -/

/-- Spatial projection `(z₀, z₁, z₂, z₃) ↦ (z₁, z₂, z₃) ∈ ℝ³`. -/
def spatialVec3 (z : Vec4) : Vec3 :=
  mkVec3 (z 1) (z 2) (z 3)

/-- Time-plus-space constructor `(v, x) ↦ (v, x₀, x₁, x₂) ∈ ℝ⁴`. -/
def mkShell4 (v : ℝ) (x : Vec3) : Vec4 :=
  mkVec4 v (x 0) (x 1) (x 2)

@[simp] lemma mkShell4_zero (v : ℝ) (x : Vec3) : mkShell4 v x 0 = v := rfl
@[simp] lemma mkShell4_one (v : ℝ) (x : Vec3) : mkShell4 v x 1 = x 0 := rfl
@[simp] lemma mkShell4_two (v : ℝ) (x : Vec3) : mkShell4 v x 2 = x 1 := rfl
@[simp] lemma mkShell4_three (v : ℝ) (x : Vec3) : mkShell4 v x 3 = x 2 := rfl

@[simp] lemma spatialVec3_mkShell4 (v : ℝ) (x : Vec3) :
    spatialVec3 (mkShell4 v x) = x := by
  ext i; fin_cases i <;> rfl

@[simp] lemma mkShell4_spatialVec3 (z : Vec4) :
    mkShell4 (z 0) (spatialVec3 z) = z := by
  ext μ; fin_cases μ <;> rfl

lemma mkShell4_add (v₁ v₂ : ℝ) (x₁ x₂ : Vec3) :
    mkShell4 (v₁ + v₂) (x₁ + x₂) = mkShell4 v₁ x₁ + mkShell4 v₂ x₂ := by
  ext μ; fin_cases μ <;> simp [mkShell4, mkVec4]

lemma mkShell4_smul (c v : ℝ) (x : Vec3) :
    mkShell4 (c * v) (c • x) = c • mkShell4 v x := by
  ext μ; fin_cases μ <;> simp [mkShell4, mkVec4]

lemma spatialVec3_add (z₁ z₂ : Vec4) :
    spatialVec3 (z₁ + z₂) = spatialVec3 z₁ + spatialVec3 z₂ := by
  ext i; fin_cases i <;> simp [spatialVec3, mkVec3]

lemma spatialVec3_smul (c : ℝ) (z : Vec4) :
    spatialVec3 (c • z) = c • spatialVec3 z := by
  ext i; fin_cases i <;> simp [spatialVec3, mkVec3]

lemma contDiff_spatialVec3 : ContDiff ℝ (⊤ : ℕ∞) spatialVec3 := by
  have heq : spatialVec3 = fun z : Vec4 =>
      (z 1) • basisVec3 0 + (z 2) • basisVec3 1 + (z 3) • basisVec3 2 := by
    ext z i; fin_cases i <;> simp [spatialVec3, mkVec3, basisVec3]
  rw [heq]
  exact (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff.smul contDiff_const).add
    ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff.smul contDiff_const)).add
    ((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff.smul contDiff_const)

lemma contDiff_mkShell4 : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry mkShell4) := by
  have heq : Function.uncurry mkShell4 = fun p : ℝ × Vec3 =>
      p.1 • basisVec4 0 + (p.2 0) • basisVec4 1 +
      (p.2 1) • basisVec4 2 + (p.2 2) • basisVec4 3 := by
    ext p μ; fin_cases μ <;> simp [Function.uncurry, mkShell4, mkVec4, basisVec4]
  rw [heq]
  exact (((contDiff_fst.smul contDiff_const).add
    (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.comp contDiff_snd).smul
      contDiff_const)).add
    (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.comp contDiff_snd).smul
      contDiff_const)).add
    (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp contDiff_snd).smul
      contDiff_const)

/-- Spatial Euclidean radius `‖(z₁, z₂, z₃)‖` on `ℝ⁴`. -/
def shellRadius4 (z : Vec4) : ℝ :=
  ‖spatialVec3 z‖

/-- Open 4D spherical shell collar `W₄(r₀) = {z ∈ ℝ⁴ | |‖spatialVec3 z‖ - 2| < r₀}` centered at
spatial radius `2`. -/
def modelShellCollar4 (r₀ : ℝ) : Set Vec4 :=
  {z : Vec4 | |shellRadius4 z - 2| < r₀}

/-- Boosted transverse horizon-defining coordinate `r_fn(z) = ‖spatialVec3 z‖ - 2` on `W₄(r₀)`. -/
def modelShellRfn4 (z : Vec4) : ℝ :=
  shellRadius4 z - 2

/-- Model horizon cylinder `H_W(r₀) = {z ∈ modelShellCollar4 r₀ | modelShellRfn4 z = 0}`. -/
def modelShellHorizon4 (r₀ : ℝ) : Set Vec4 :=
  {z ∈ modelShellCollar4 r₀ | modelShellRfn4 z = 0}

/-- Model Dunajski–Lucietti boost factor `Γ_DL(z) = a₀² (1 + ((radProjS2 (spatialVec3 z)) 2)²)`. -/
def modelShellGamma4 (a₀ : ℝ) (z : Vec4) : ℝ :=
  a₀ ^ 2 * (1 + (radProjS2 (spatialVec3 z) 2) ^ 2)

/-- Model affine transverse radius `r_aff(z) = modelShellRfn4 z * modelShellGamma4 a₀ z`. -/
def modelShellRaff4 (a₀ : ℝ) (z : Vec4) : ℝ :=
  modelShellRfn4 z * modelShellGamma4 a₀ z

/-- Model stationary generator `T_W = e₀`. -/
def modelShellT4 : VecField4 :=
  fun _ => basisVec4 0

/-- Model stationary translation flow `ΦT_W s z = z + s • e₀`. -/
def modelShellFlowT4 (s : ℝ) (z : Vec4) : Vec4 :=
  z + s • basisVec4 0

/-- Model axial rotation generator `Z_W(z) = (0, -z₂, z₁, 0)`. -/
def modelShellZ4 : VecField4 :=
  fun z => mkVec4 0 (-z 2) (z 1) 0

/-- Model `2π`-periodic axial rotation flow `ΦZ_W θ (v, x) = (v, rotZ3 θ x)`. -/
def modelShellFlowZ4 (θ : ℝ) (z : Vec4) : Vec4 :=
  mkShell4 (z 0) (rotZ3 θ (spatialVec3 z))

/-- Model transverse geodesic vector field `L₀_W(z) = Γ_DL(z)⁻¹ • (0, radProjS2 (spatialVec3 z))`. -/
def modelShellL04 (a₀ : ℝ) : VecField4 :=
  fun z => (modelShellGamma4 a₀ z)⁻¹ • mkShell4 0 (radProjS2 (spatialVec3 z))

/-- Model stationary Gaussian null geodesic parameterization
`Ψ₀_W r x = (0, (2 + r) • radProjS2 x)`. -/
def modelShellPsi04 (r : ℝ) (x : Vec3) : Vec4 :=
  mkShell4 0 ((2 + r) • radProjS2 x)

/-- Model global `C^∞` linear `S²` horizon cross-section embedding `ι_W q = (0, 2 • q)`. -/
def modelShellSection4 (q : Vec3) : Vec4 :=
  mkShell4 0 (2 • q)

lemma isOpen_modelShellCollar4 (r₀ : ℝ) : IsOpen (modelShellCollar4 r₀) := by
  have hc : Continuous (fun z : Vec4 => |shellRadius4 z - 2|) :=
    ((continuous_norm.comp contDiff_spatialVec3.continuous).sub continuous_const).abs
  exact isOpen_lt hc continuous_const

lemma modelShellHorizon4_eq (r₀ : ℝ) (hr₀ : 0 < r₀) :
    modelShellHorizon4 r₀ = {z : Vec4 | shellRadius4 z = 2} := by
  ext z
  change (|shellRadius4 z - 2| < r₀ ∧ shellRadius4 z - 2 = 0) ↔ shellRadius4 z = 2
  constructor
  · rintro ⟨_, h0⟩; linarith
  · intro h2; exact ⟨by rw [h2, sub_self, abs_zero]; exact hr₀, by linarith⟩

lemma modelShellCollar4_mono {r₁ r₂ : ℝ} (hle : r₁ ≤ r₂) :
    modelShellCollar4 r₁ ⊆ modelShellCollar4 r₂ :=
  fun _ hz => lt_of_lt_of_le hz hle

lemma boostedSubcollar4_modelShellCollar4 {r₀ r₁ : ℝ} (hle : r₁ ≤ r₀) :
    boostedSubcollar4 (modelShellCollar4 r₀) modelShellRfn4 r₁ = modelShellCollar4 r₁ := by
  ext z
  change (|shellRadius4 z - 2| < r₀ ∧ |shellRadius4 z - 2| < r₁) ↔ |shellRadius4 z - 2| < r₁
  exact ⟨fun h => h.2, fun h => ⟨lt_of_lt_of_le h hle, h⟩⟩

lemma modelShellCollar4_radius_bounds {r₀ : ℝ} (hr₀ : r₀ ≤ 1 / 2)
    {z : Vec4} (hz : z ∈ modelShellCollar4 r₀) :
    3 / 2 < shellRadius4 z ∧ shellRadius4 z < 5 / 2 ∧
    spatialVec3 z ≠ 0 ∧ (1 / 2 : ℝ) • spatialVec3 z ∈ shellO_S2 := by
  have hz' : |shellRadius4 z - 2| < r₀ := hz
  have habs := abs_lt.mp hz'
  have hlo : 3 / 2 < shellRadius4 z := by linarith [habs.1, hr₀]
  have hhi : shellRadius4 z < 5 / 2 := by linarith [habs.2, hr₀]
  have hnz : spatialVec3 z ≠ 0 := by
    intro h0
    have : shellRadius4 z = 0 := by unfold shellRadius4; rw [h0, norm_zero]
    linarith
  have hhalf_norm : ‖(1 / 2 : ℝ) • spatialVec3 z‖ = (1 / 2) * shellRadius4 z := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]; rfl
  refine ⟨hlo, hhi, hnz, ?_, ?_⟩
  · change (1 / 2 : ℝ) < ‖(1 / 2 : ℝ) • spatialVec3 z‖; rw [hhalf_norm]; linarith
  · change ‖(1 / 2 : ℝ) • spatialVec3 z‖ < 3 / 2; rw [hhalf_norm]; linarith

lemma contDiffOn_shellRadius4 {U : Set Vec4} (hU : ∀ z ∈ U, spatialVec3 z ≠ 0) :
    ContDiffOn ℝ (⊤ : ℕ∞) shellRadius4 U :=
  (contDiffOn_norm_vec3 (U := {x : Vec3 | x ≠ 0}) fun _ hx => hx).comp
    contDiff_spatialVec3.contDiffOn hU

lemma contDiffOn_radProjS2_spatialVec3 {U : Set Vec4} (hU : ∀ z ∈ U, spatialVec3 z ≠ 0) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Vec4 => radProjS2 (spatialVec3 z)) U :=
  (contDiffOn_radProjS2 (U := {x : Vec3 | x ≠ 0}) fun _ hx => hx).comp
    contDiff_spatialVec3.contDiffOn hU

lemma modelShellGamma4_bounds {a₀ : ℝ} (ha₀ : 0 < a₀) {z : Vec4}
    (hz : spatialVec3 z ≠ 0) :
    a₀ ^ 2 ≤ modelShellGamma4 a₀ z ∧ modelShellGamma4 a₀ z ≤ 2 * a₀ ^ 2 := by
  have ha2 : 0 < a₀ ^ 2 := sq_pos_of_pos ha₀
  have hq : radProjS2 (spatialVec3 z) ∈ unitSphere2 := radProjS2_mem_unitSphere2 hz
  have hsq : (radProjS2 (spatialVec3 z) 2) ^ 2 ≤ 1 := by
    have hnorm : ‖radProjS2 (spatialVec3 z)‖ ^ 2 = 1 := by
      have h1 : ‖radProjS2 (spatialVec3 z)‖ = 1 := hq
      rw [h1]; norm_num
    rw [PiLp.norm_sq_eq_of_L2] at hnorm
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] at hnorm
    nlinarith only [hnorm, sq_nonneg (radProjS2 (spatialVec3 z) 0),
      sq_nonneg (radProjS2 (spatialVec3 z) 1)]
  unfold modelShellGamma4
  refine ⟨?_, ?_⟩
  · nlinarith only [ha2, sq_nonneg (radProjS2 (spatialVec3 z) 2)]
  · nlinarith only [ha2, hsq]

lemma contDiff_modelShellT4 : ContDiff ℝ (⊤ : ℕ∞) modelShellT4 :=
  contDiff_const

lemma contDiff_modelShellFlowT4 :
    ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry modelShellFlowT4) :=
  contDiff_snd.add (contDiff_fst.smul contDiff_const)

lemma contDiff_modelShellZ4 : ContDiff ℝ (⊤ : ℕ∞) modelShellZ4 := by
  have heq : modelShellZ4 = fun z : Vec4 =>
      (-z 2) • basisVec4 1 + (z 1) • basisVec4 2 := by
    ext z μ; fin_cases μ <;> simp [modelShellZ4, mkVec4, basisVec4]
  rw [heq]
  exact (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff.neg).smul contDiff_const).add
    (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff).smul contDiff_const)

lemma contDiff_modelShellFlowZ4 :
    ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry modelShellFlowZ4) := by
  have heq : Function.uncurry modelShellFlowZ4 = fun p : ℝ × Vec4 =>
      (p.2 0) • basisVec4 0 +
      (Real.cos p.1 * p.2 1 - Real.sin p.1 * p.2 2) • basisVec4 1 +
      (Real.sin p.1 * p.2 1 + Real.cos p.1 * p.2 2) • basisVec4 2 +
      (p.2 3) • basisVec4 3 := by
    ext p μ; fin_cases μ <;>
      simp [Function.uncurry, modelShellFlowZ4, mkShell4, mkVec4, spatialVec3, mkVec3,
        rotZ3, basisVec4]
  rw [heq]
  have hp0 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec4 => p.2 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff.comp contDiff_snd
  have hp1 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec4 => p.2 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff.comp contDiff_snd
  have hp2 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec4 => p.2 2) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff.comp contDiff_snd
  have hp3 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec4 => p.2 3) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff.comp contDiff_snd
  have hc : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec4 => Real.cos p.1) :=
    Real.contDiff_cos.comp contDiff_fst
  have hs : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec4 => Real.sin p.1) :=
    Real.contDiff_sin.comp contDiff_fst
  exact ((((hp0.smul contDiff_const).add
    (((hc.mul hp1).sub (hs.mul hp2)).smul contDiff_const)).add
    (((hs.mul hp1).add (hc.mul hp2)).smul contDiff_const)).add
    (hp3.smul contDiff_const))

lemma contDiff_modelShellSection4 : ContDiff ℝ (⊤ : ℕ∞) modelShellSection4 := by
  have heq : modelShellSection4 = fun q : Vec3 =>
      (2 * q 0) • basisVec4 1 + (2 * q 1) • basisVec4 2 + (2 * q 2) • basisVec4 3 := by
    ext q μ; fin_cases μ <;> simp [modelShellSection4, mkShell4, mkVec4, basisVec4]
  rw [heq]
  have h0 : ContDiff ℝ (⊤ : ℕ∞) (fun q : Vec3 => 2 * q 0) :=
    contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun q : Vec3 => 2 * q 1) :=
    contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff
  have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun q : Vec3 => 2 * q 2) :=
    contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff
  exact ((h0.smul contDiff_const).add (h1.smul contDiff_const)).add (h2.smul contDiff_const)

lemma contDiffOn_modelShell_fields {r₀ a₀ : ℝ} (hr₀ : r₀ ≤ 1 / 2) (ha₀ : 0 < a₀) :
    let U := modelShellCollar4 r₀
    ContDiffOn ℝ (⊤ : ℕ∞) modelShellRfn4 U ∧
    ContDiffOn ℝ (⊤ : ℕ∞) (modelShellGamma4 a₀) U ∧
    ContDiffOn ℝ (⊤ : ℕ∞) (modelShellRaff4 a₀) U ∧
    ContDiffOn ℝ (⊤ : ℕ∞) (modelShellL04 a₀) U := by
  intro U
  have hnz : ∀ z ∈ U, spatialVec3 z ≠ 0 :=
    fun z hz => (modelShellCollar4_radius_bounds hr₀ hz).2.2.1
  have hrad := contDiffOn_shellRadius4 hnz
  have hproj := contDiffOn_radProjS2_spatialVec3 hnz
  have hrf : ContDiffOn ℝ (⊤ : ℕ∞) modelShellRfn4 U :=
    hrad.sub contDiffOn_const
  have hΓ : ContDiffOn ℝ (⊤ : ℕ∞) (modelShellGamma4 a₀) U :=
    contDiffOn_const.mul (contDiffOn_const.add
      (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp_contDiffOn hproj).pow 2))
  have hra : ContDiffOn ℝ (⊤ : ℕ∞) (modelShellRaff4 a₀) U := hrf.mul hΓ
  have hΓ_ne : ∀ z ∈ U, modelShellGamma4 a₀ z ≠ 0 := fun z hz => by
    have hb := (modelShellGamma4_bounds ha₀ (hnz z hz)).1
    have hp : 0 < a₀ ^ 2 := sq_pos_of_pos ha₀
    linarith
  have hvec : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : Vec4 => mkShell4 0 (radProjS2 (spatialVec3 z))) U :=
    contDiff_mkShell4.comp_contDiffOn (contDiffOn_const.prodMk hproj)
  exact ⟨hrf, hΓ, hra, (hΓ.inv hΓ_ne).smul hvec⟩

lemma contDiffOn_modelShellPsi04 (r₀ : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry modelShellPsi04)
      (Ioo (-r₀) r₀ ×ˢ shellO_S2) := by
  have hnz : ∀ p ∈ Ioo (-r₀) r₀ ×ˢ shellO_S2, (p.2 : Vec3) ≠ 0 := by
    intro p hp h0
    have h1 : (1 / 2 : ℝ) < ‖p.2‖ := hp.2.1
    rw [h0, norm_zero] at h1; norm_num at h1
  have hproj : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 => radProjS2 p.2)
      (Ioo (-r₀) r₀ ×ˢ shellO_S2) :=
    (contDiffOn_radProjS2 (U := shellO_S2) fun x hx => by
      intro h0; have h1 : (1 / 2 : ℝ) < ‖x‖ := hx.1; rw [h0, norm_zero] at h1; norm_num at h1).comp
      contDiff_snd.contDiffOn fun _ hp => hp.2
  have hsmul : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × Vec3 => ((2 : ℝ) + p.1) • radProjS2 p.2)
      (Ioo (-r₀) r₀ ×ˢ shellO_S2) :=
    (contDiffOn_const.add contDiff_fst.contDiffOn).smul hproj
  exact contDiff_mkShell4.comp_contDiffOn (contDiffOn_const.prodMk hsmul)

lemma modelShell_flow_and_invariance_properties (r₀ a₀ : ℝ) :
    (∀ s : ℝ, ∀ z : Vec4, spatialVec3 (modelShellFlowT4 s z) = spatialVec3 z) ∧
    (∀ s : ℝ, ∀ z : Vec4, shellRadius4 (modelShellFlowT4 s z) = shellRadius4 z) ∧
    (∀ θ : ℝ, ∀ z : Vec4, shellRadius4 (modelShellFlowZ4 θ z) = shellRadius4 z) ∧
    (∀ s : ℝ, MapsTo (modelShellFlowT4 s) (modelShellCollar4 r₀) (modelShellCollar4 r₀)) ∧
    (∀ θ : ℝ, MapsTo (modelShellFlowZ4 θ) (modelShellCollar4 r₀) (modelShellCollar4 r₀)) ∧
    (∀ θ : ℝ, MapsTo (modelShellFlowZ4 θ) (modelShellHorizon4 r₀) (modelShellHorizon4 r₀)) ∧
    (∀ z : Vec4, modelShellFlowT4 0 z = z) ∧
    (∀ s₁ s₂ : ℝ, ∀ z : Vec4,
      modelShellFlowT4 (s₁ + s₂) z = modelShellFlowT4 s₁ (modelShellFlowT4 s₂ z)) ∧
    (∀ z : Vec4, modelShellFlowZ4 0 z = z) ∧
    (∀ θ₁ θ₂ : ℝ, ∀ z : Vec4,
      modelShellFlowZ4 (θ₁ + θ₂) z = modelShellFlowZ4 θ₁ (modelShellFlowZ4 θ₂ z)) ∧
    (∀ z : Vec4, modelShellFlowZ4 (2 * Real.pi) z = z) ∧
    (∀ s θ : ℝ, ∀ z : Vec4,
      modelShellFlowT4 s (modelShellFlowZ4 θ z) = modelShellFlowZ4 θ (modelShellFlowT4 s z)) ∧
    (∀ s : ℝ, ∀ z : Vec4, modelShellRfn4 (modelShellFlowT4 s z) = modelShellRfn4 z) ∧
    (∀ θ : ℝ, ∀ z : Vec4, modelShellRfn4 (modelShellFlowZ4 θ z) = modelShellRfn4 z) ∧
    (∀ s : ℝ, ∀ z : Vec4, modelShellGamma4 a₀ (modelShellFlowT4 s z) = modelShellGamma4 a₀ z) ∧
    (∀ θ : ℝ, ∀ z : Vec4, modelShellGamma4 a₀ (modelShellFlowZ4 θ z) = modelShellGamma4 a₀ z) ∧
    (∀ s : ℝ, ∀ z : Vec4, modelShellRaff4 a₀ (modelShellFlowT4 s z) = modelShellRaff4 a₀ z) ∧
    (∀ θ : ℝ, ∀ z : Vec4, modelShellRaff4 a₀ (modelShellFlowZ4 θ z) = modelShellRaff4 a₀ z) := by
  have hspT : ∀ s : ℝ, ∀ z : Vec4, spatialVec3 (modelShellFlowT4 s z) = spatialVec3 z := by
    intro s z; ext i; fin_cases i <;> simp [spatialVec3, modelShellFlowT4, mkVec3, basisVec4]
  have hradT : ∀ s : ℝ, ∀ z : Vec4, shellRadius4 (modelShellFlowT4 s z) = shellRadius4 z := by
    intro s z; unfold shellRadius4; rw [hspT]
  have hradZ : ∀ θ : ℝ, ∀ z : Vec4, shellRadius4 (modelShellFlowZ4 θ z) = shellRadius4 z := by
    intro θ z; unfold shellRadius4 modelShellFlowZ4; rw [spatialVec3_mkShell4, norm_rotZ3]
  have hΓT : ∀ s : ℝ, ∀ z : Vec4,
      modelShellGamma4 a₀ (modelShellFlowT4 s z) = modelShellGamma4 a₀ z := by
    intro s z; unfold modelShellGamma4; rw [hspT]
  have hΓZ : ∀ θ : ℝ, ∀ z : Vec4,
      modelShellGamma4 a₀ (modelShellFlowZ4 θ z) = modelShellGamma4 a₀ z := by
    intro θ z
    unfold modelShellGamma4 modelShellFlowZ4
    rw [spatialVec3_mkShell4, radProjS2_rotZ3]
    simp [rotZ3]
  have hrfT : ∀ s : ℝ, ∀ z : Vec4, modelShellRfn4 (modelShellFlowT4 s z) = modelShellRfn4 z := by
    intro s z; unfold modelShellRfn4; rw [hradT]
  have hrfZ : ∀ θ : ℝ, ∀ z : Vec4, modelShellRfn4 (modelShellFlowZ4 θ z) = modelShellRfn4 z := by
    intro θ z; unfold modelShellRfn4; rw [hradZ]
  refine ⟨hspT, hradT, hradZ,
    fun s z hz => by change |shellRadius4 _ - 2| < r₀; rwa [hradT],
    fun θ z hz => by change |shellRadius4 _ - 2| < r₀; rwa [hradZ],
    fun θ z hz => ⟨by change |shellRadius4 _ - 2| < r₀; rw [hradZ]; exact hz.1,
      by rw [hrfZ]; exact hz.2⟩,
    fun z => by simp [modelShellFlowT4],
    fun s₁ s₂ z => by
      ext μ; fin_cases μ <;> simp [modelShellFlowT4, basisVec4]
      ring,
    fun z => by unfold modelShellFlowZ4; rw [rotZ3_zero, mkShell4_spatialVec3],
    fun θ₁ θ₂ z => by
      unfold modelShellFlowZ4; rw [mkShell4_zero, spatialVec3_mkShell4, rotZ3_add],
    fun z => by unfold modelShellFlowZ4; rw [rotZ3_two_pi, mkShell4_spatialVec3],
    fun s θ z => by
      ext μ; fin_cases μ <;>
        simp [modelShellFlowT4, modelShellFlowZ4, mkShell4, mkVec4, spatialVec3, mkVec3,
          rotZ3, basisVec4],
    hrfT, hrfZ, hΓT, hΓZ,
    fun s z => by unfold modelShellRaff4; rw [hrfT, hΓT],
    fun θ z => by unfold modelShellRaff4; rw [hrfZ, hΓZ]⟩

lemma modelShell_flow_generators_and_effectiveness {r₀ : ℝ} (hr₀ : 0 < r₀) :
    (∀ z : Vec4, ∀ σ : Fin 4,
      HasDerivAt (fun s => modelShellFlowT4 s z σ) (modelShellT4 z σ) 0) ∧
    (∀ z : Vec4, ∀ σ : Fin 4,
      HasDerivAt (fun θ => modelShellFlowZ4 θ z σ) (modelShellZ4 z σ) 0) ∧
    (∀ θ ∈ Ioo (0 : ℝ) (2 * Real.pi),
      ∃ x ∈ modelShellHorizon4 r₀, modelShellFlowZ4 θ x ≠ x) := by
  refine ⟨?_, ?_, ?_⟩
  · intro z σ
    have hfn : (fun s : ℝ => modelShellFlowT4 s z σ) =
        fun s : ℝ => z σ + s * (basisVec4 0 σ) := by
      ext s; simp [modelShellFlowT4]
    rw [hfn]
    have h1 := (hasDerivAt_const (0 : ℝ) (z σ)).fun_add
      ((hasDerivAt_id (0 : ℝ)).mul_const (basisVec4 0 σ))
    simpa [modelShellT4] using h1
  · intro z σ
    fin_cases σ
    · dsimp [modelShellFlowZ4, modelShellZ4]
      exact hasDerivAt_const 0 (z 0)
    · dsimp [modelShellFlowZ4, spatialVec3, rotZ3, modelShellZ4]
      have h1 := ((Real.hasDerivAt_cos 0).mul_const (z 1)).fun_sub
        ((Real.hasDerivAt_sin 0).mul_const (z 2))
      have hv : -Real.sin 0 * z 1 - Real.cos 0 * z 2 = -z 2 := by simp
      rwa [hv] at h1
    · dsimp [modelShellFlowZ4, spatialVec3, rotZ3, modelShellZ4]
      have h1 := ((Real.hasDerivAt_sin 0).mul_const (z 1)).fun_add
        ((Real.hasDerivAt_cos 0).mul_const (z 2))
      have hv : Real.cos 0 * z 1 + -Real.sin 0 * z 2 = z 1 := by simp
      rwa [hv] at h1
    · dsimp [modelShellFlowZ4, spatialVec3, rotZ3, modelShellZ4]
      exact hasDerivAt_const 0 (z 3)
  · intro θ hθ
    let x : Vec4 := mkVec4 0 2 0 0
    have hx_rad : shellRadius4 x = 2 := by
      unfold shellRadius4
      have hsq : ‖spatialVec3 x‖ ^ 2 = 2 ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
        simp [spatialVec3, x, Fin.sum_univ_three]
      nlinarith only [norm_nonneg (spatialVec3 x), hsq]
    have hx_H : x ∈ modelShellHorizon4 r₀ := by
      rw [modelShellHorizon4_eq r₀ hr₀]; exact hx_rad
    refine ⟨x, hx_H, fun hEq => ?_⟩
    have h1 := congr_arg (fun w : Vec4 => w 1) hEq
    have h2 := congr_arg (fun w : Vec4 => w 2) hEq
    simp only [modelShellFlowZ4, mkShell4_one, mkShell4_two, spatialVec3, rotZ3,
      mkVec3_zero, mkVec3_one, x, mkVec4_one, mkVec4_two, mul_zero, sub_zero, add_zero] at h1 h2
    have hcos1 : Real.cos θ = 1 := by linarith
    have hsin0 : Real.sin θ = 0 := by linarith
    have hhalf_pos : 0 < θ / 2 := by linarith [hθ.1]
    have hhalf_lt : θ / 2 < Real.pi := by linarith [hθ.2]
    have hs_pos := Real.sin_pos_of_pos_of_lt_pi hhalf_pos hhalf_lt
    have hcos_dbl : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      have hrw : θ = 2 * (θ / 2) := by ring
      conv_lhs => rw [hrw]
      rw [Real.cos_two_mul]
      have hcs := Real.cos_sq_add_sin_sq (θ / 2)
      linarith
    nlinarith only [hcos1, hcos_dbl, hs_pos]

private lemma directional_sum_pderiv4_eq_deriv {f : Vec4 → ℝ} {z v : Vec4}
    (hd : DifferentiableAt ℝ f z) :
    (∑ μ : Fin 4, v μ * pderiv4 μ f z) = fderiv ℝ f z v ∧
    HasDerivAt (fun t : ℝ => f (z + t • v)) (∑ μ : Fin 4, v μ * pderiv4 μ f z) 0 := by
  have hv : v = ∑ μ : Fin 4, (v μ) • basisVec4 μ := by
    ext ν; fin_cases ν <;> simp [Fin.sum_univ_four, basisVec4]
  have hfd : fderiv ℝ f z v = ∑ μ : Fin 4, v μ * pderiv4 μ f z := by
    conv_lhs => rw [hv]
    rw [map_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [map_smul, smul_eq_mul]; rfl
  have hlin : HasDerivAt (fun t : ℝ => z + t • v) v 0 := by
    have h1 := (hasDerivAt_const (0 : ℝ) z).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const v)
    simpa only [id_eq, zero_add, one_smul] using h1
  have hd_at : DifferentiableAt ℝ f (z + (0 : ℝ) • v) := by simpa using hd
  have hc := hd_at.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hlin
  simp only [zero_smul, add_zero] at hc
  rw [hfd] at hc
  exact ⟨hfd.symm, hc⟩

lemma modelShell_radial_and_bracket_identities {r₀ a₀ : ℝ}
    (hr₀ : r₀ ≤ 1 / 2) (ha₀ : 0 < a₀) :
    let U := modelShellCollar4 r₀
    let L₀ := modelShellL04 a₀
    let Γ_DL := modelShellGamma4 a₀
    let r_aff := modelShellRaff4 a₀
    (∀ z ∈ U, ∃ μ : Fin 4, pderiv4 μ modelShellRfn4 z ≠ 0) ∧
    (∀ z ∈ U, ∑ μ : Fin 4, modelShellT4 z μ * pderiv4 μ Γ_DL z = 0) ∧
    (∀ z ∈ U, ∑ μ : Fin 4, modelShellZ4 z μ * pderiv4 μ Γ_DL z = 0) ∧
    (∀ z ∈ U, ∑ μ : Fin 4, L₀ z μ * pderiv4 μ Γ_DL z = 0) ∧
    (∀ z ∈ U, ∑ μ : Fin 4, L₀ z μ * pderiv4 μ r_aff z = 1) ∧
    (∀ z ∈ U, lieBracket4 modelShellT4 modelShellZ4 z = 0) ∧
    (∀ z ∈ U, lieBracket4 L₀ modelShellZ4 z = 0) ∧
    (∀ z ∈ U, lieBracket4 L₀ modelShellT4 z = 0) := by
  intro U L₀ Γ_DL r_aff
  have hOpenU : IsOpen U := isOpen_modelShellCollar4 r₀
  rcases contDiffOn_modelShell_fields hr₀ ha₀ with ⟨hrf_sm, hΓ_sm, hra_sm, hL₀_sm⟩
  rcases modelShell_flow_and_invariance_properties r₀ a₀ with
    ⟨hspT, _, _, _, _, _, _, _, _, _, _, _, _, _, hΓT, hΓZ, _, _⟩
  have hgen := modelShell_flow_generators_and_effectiveness (by norm_num : (0 : ℝ) < 1)
  have hrad_ray : ∀ z ∈ U,
      let R := shellRadius4 z
      let Γ := Γ_DL z
      ∀ᶠ t : ℝ in 𝓝 (0 : ℝ),
        0 < 1 + t * (Γ * R)⁻¹ ∧
        spatialVec3 (z + t • L₀ z) = (1 + t * (Γ * R)⁻¹) • spatialVec3 z ∧
        shellRadius4 (z + t • L₀ z) = R + t * Γ⁻¹ ∧
        Γ_DL (z + t • L₀ z) = Γ ∧
        r_aff (z + t • L₀ z) = r_aff z + t := by
    intro z hz
    dsimp only
    rcases modelShellCollar4_radius_bounds hr₀ hz with ⟨hR_lo, _, hnz, _⟩
    have hR_pos : 0 < shellRadius4 z := by linarith
    have hΓ_pos : 0 < Γ_DL z := by
      have hb := (modelShellGamma4_bounds ha₀ hnz).1
      have hp : 0 < a₀ ^ 2 := sq_pos_of_pos ha₀
      linarith
    have hpos_ev : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), 0 < 1 + t * (Γ_DL z * shellRadius4 z)⁻¹ := by
      have hc : Continuous (fun t : ℝ => 1 + t * (Γ_DL z * shellRadius4 z)⁻¹) :=
        continuous_const.add (continuous_id.mul continuous_const)
      have h0 : (0 : ℝ) < 1 + (0 : ℝ) * (Γ_DL z * shellRadius4 z)⁻¹ := by norm_num
      exact hc.continuousAt.eventually (lt_mem_nhds h0)
    filter_upwards [hpos_ev] with t ht_pos
    have hsp_eq : spatialVec3 (z + t • L₀ z) =
        (1 + t * (Γ_DL z * shellRadius4 z)⁻¹) • spatialVec3 z := by
      rw [spatialVec3_add, spatialVec3_smul]
      dsimp only [L₀, modelShellL04, radProjS2, Γ_DL, shellRadius4]
      rw [spatialVec3_smul, spatialVec3_mkShell4, smul_smul, smul_smul]
      ext i
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, _root_.mul_inv_rev]
      ring
    have hrad_eq : shellRadius4 (z + t • L₀ z) = shellRadius4 z + t * (Γ_DL z)⁻¹ := by
      unfold shellRadius4
      rw [hsp_eq, norm_smul, Real.norm_of_nonneg ht_pos.le]
      change (1 + t * (Γ_DL z * shellRadius4 z)⁻¹) * shellRadius4 z =
        shellRadius4 z + t * (Γ_DL z)⁻¹
      field_simp [hR_pos.ne', hΓ_pos.ne']
    have hΓ_eq : Γ_DL (z + t • L₀ z) = Γ_DL z := by
      dsimp only [Γ_DL]
      unfold modelShellGamma4
      rw [hsp_eq, radProjS2_smul_pos ht_pos]
    have hra_eq : r_aff (z + t • L₀ z) = r_aff z + t := by
      have hΓ_eq' : modelShellGamma4 a₀ (z + t • L₀ z) = Γ_DL z := hΓ_eq
      dsimp only [r_aff, modelShellRaff4, modelShellRfn4]
      rw [hrad_eq, hΓ_eq']
      change (shellRadius4 z + t * (Γ_DL z)⁻¹ - 2) * Γ_DL z =
        (shellRadius4 z - 2) * Γ_DL z + t
      field_simp [hΓ_pos.ne']
      ring
    exact ⟨ht_pos, hsp_eq, hrad_eq, hΓ_eq, hra_eq⟩
  have hL₀_rf_one : ∀ z ∈ U, ∑ μ : Fin 4, L₀ z μ * pderiv4 μ r_aff z = 1 := by
    intro z hz
    have hd : DifferentiableAt ℝ r_aff z :=
      (hra_sm.contDiffAt (hOpenU.mem_nhds hz)).differentiableAt (by simp)
    have h1 := (directional_sum_pderiv4_eq_deriv (v := L₀ z) hd).2
    have hev : (fun t : ℝ => r_aff (z + t • L₀ z)) =ᶠ[𝓝 (0 : ℝ)] fun t => r_aff z + t := by
      filter_upwards [hrad_ray z hz] with t ht using ht.2.2.2.2
    have h2 : HasDerivAt (fun t : ℝ => r_aff z + t) 1 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) (r_aff z)).fun_add (hasDerivAt_id (0 : ℝ))
    exact (h1.congr_of_eventuallyEq hev.symm).unique h2
  have hL₀_Γ_zero : ∀ z ∈ U, ∑ μ : Fin 4, L₀ z μ * pderiv4 μ Γ_DL z = 0 := by
    intro z hz
    have hd : DifferentiableAt ℝ Γ_DL z :=
      (hΓ_sm.contDiffAt (hOpenU.mem_nhds hz)).differentiableAt (by simp)
    have h1 := (directional_sum_pderiv4_eq_deriv (v := L₀ z) hd).2
    have hev : (fun t : ℝ => Γ_DL (z + t • L₀ z)) =ᶠ[𝓝 (0 : ℝ)] fun _ => Γ_DL z := by
      filter_upwards [hrad_ray z hz] with t ht using ht.2.2.2.1
    exact (h1.congr_of_eventuallyEq hev.symm).unique (hasDerivAt_const (0 : ℝ) (Γ_DL z))
  have hT_Γ_zero : ∀ z ∈ U, ∑ μ : Fin 4, modelShellT4 z μ * pderiv4 μ Γ_DL z = 0 := by
    intro z hz
    have hd : DifferentiableAt ℝ Γ_DL z :=
      (hΓ_sm.contDiffAt (hOpenU.mem_nhds hz)).differentiableAt (by simp)
    have h1 := (directional_sum_pderiv4_eq_deriv (v := modelShellT4 z) hd).2
    have hfn : (fun t : ℝ => Γ_DL (z + t • modelShellT4 z)) = fun _ => Γ_DL z := by
      ext t; exact hΓT t z
    rw [hfn] at h1
    exact h1.unique (hasDerivAt_const (0 : ℝ) (Γ_DL z))
  have hZ_Γ_zero : ∀ z ∈ U, ∑ μ : Fin 4, modelShellZ4 z μ * pderiv4 μ Γ_DL z = 0 := by
    intro z hz
    have hd : DifferentiableAt ℝ Γ_DL z :=
      (hΓ_sm.contDiffAt (hOpenU.mem_nhds hz)).differentiableAt (by simp)
    have hd_curve : HasDerivAt (fun θ : ℝ => modelShellFlowZ4 θ z) (modelShellZ4 z) 0 := by
      have heq : (fun θ : ℝ => modelShellFlowZ4 θ z) = fun θ : ℝ =>
          (modelShellFlowZ4 θ z 0) • basisVec4 0 + (modelShellFlowZ4 θ z 1) • basisVec4 1 +
          (modelShellFlowZ4 θ z 2) • basisVec4 2 + (modelShellFlowZ4 θ z 3) • basisVec4 3 := by
        ext θ μ; fin_cases μ <;> simp [basisVec4]
      have hz_eq : modelShellZ4 z =
          (modelShellZ4 z 0) • basisVec4 0 + (modelShellZ4 z 1) • basisVec4 1 +
          (modelShellZ4 z 2) • basisVec4 2 + (modelShellZ4 z 3) • basisVec4 3 := by
        ext μ; fin_cases μ <;> simp [basisVec4]
      rw [heq, hz_eq]
      exact ((((hgen.2.1 z 0).smul_const _).add ((hgen.2.1 z 1).smul_const _)).add
        ((hgen.2.1 z 2).smul_const _)).add ((hgen.2.1 z 3).smul_const _)
    have h0_eq : modelShellFlowZ4 0 z = z := by
      unfold modelShellFlowZ4; rw [rotZ3_zero, mkShell4_spatialVec3]
    have hd' : DifferentiableAt ℝ Γ_DL (modelShellFlowZ4 0 z) := by rwa [h0_eq]
    have hc := hd'.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd_curve
    rw [h0_eq, ← (directional_sum_pderiv4_eq_deriv (v := modelShellZ4 z) hd).1] at hc
    have hfn : (fun θ : ℝ => Γ_DL (modelShellFlowZ4 θ z)) = fun _ => Γ_DL z := by
      ext θ; exact hΓZ θ z
    change HasDerivAt (fun θ : ℝ => Γ_DL (modelShellFlowZ4 θ z)) _ 0 at hc
    rw [hfn] at hc
    exact hc.unique (hasDerivAt_const (0 : ℝ) (Γ_DL z))
  have hrf_reg : ∀ z ∈ U, ∃ μ : Fin 4, pderiv4 μ modelShellRfn4 z ≠ 0 := by
    intro z hz
    by_contra hall
    push Not at hall
    have h1 : ∑ μ : Fin 4, L₀ z μ * pderiv4 μ r_aff z =
        Γ_DL z * (∑ μ : Fin 4, L₀ z μ * pderiv4 μ modelShellRfn4 z) +
        modelShellRfn4 z * (∑ μ : Fin 4, L₀ z μ * pderiv4 μ Γ_DL z) := by
      have hdrf : DifferentiableAt ℝ modelShellRfn4 z :=
        (hrf_sm.contDiffAt (hOpenU.mem_nhds hz)).differentiableAt (by simp)
      have hdΓ : DifferentiableAt ℝ Γ_DL z :=
        (hΓ_sm.contDiffAt (hOpenU.mem_nhds hz)).differentiableAt (by simp)
      have hpmul : ∀ μ : Fin 4,
          pderiv4 μ r_aff z = pderiv4 μ modelShellRfn4 z * Γ_DL z +
            modelShellRfn4 z * pderiv4 μ Γ_DL z :=
        fun μ => pderiv4_mul hdrf hdΓ μ
      simp_rw [hpmul]
      simp only [Fin.sum_univ_four]; ring
    have h1_val := hL₀_rf_one z hz
    rw [h1, hL₀_Γ_zero z hz] at h1_val
    simp only [hall, mul_zero, Finset.sum_const_zero, add_zero] at h1_val
    norm_num at h1_val
  have hpderiv_T_zero : ∀ z : Vec4, ∀ μ σ : Fin 4,
      pderiv4 μ (fun w => modelShellT4 w σ) z = 0 := by
    intro z μ σ
    unfold pderiv4 modelShellT4
    simp
  have hpderiv0_Z : ∀ z : Vec4, ∀ σ : Fin 4,
      pderiv4 0 (fun w => modelShellZ4 w σ) z = 0 := by
    intro z σ
    have hd : DifferentiableAt ℝ (fun w => modelShellZ4 w σ) z :=
      (((EuclideanSpace.proj (𝕜 := ℝ) σ).contDiff.comp contDiff_modelShellZ4).differentiable
        (by simp)).differentiableAt
    have h1 := (directional_sum_pderiv4_eq_deriv (v := basisVec4 0) hd).2
    have hsum : (∑ μ : Fin 4, basisVec4 0 μ * pderiv4 μ (fun w => modelShellZ4 w σ) z) =
        pderiv4 0 (fun w => modelShellZ4 w σ) z := by
      simp [basisVec4, EuclideanSpace.single]
    rw [hsum] at h1
    have hfn : (fun t : ℝ => modelShellZ4 (z + t • basisVec4 0) σ) =
        fun _ => modelShellZ4 z σ := by
      ext t; fin_cases σ <;> simp [modelShellZ4, mkVec4, basisVec4]
    rw [hfn] at h1
    exact h1.unique (hasDerivAt_const (0 : ℝ) (modelShellZ4 z σ))
  have hpderiv0_L0 : ∀ z ∈ U, ∀ σ : Fin 4,
      pderiv4 0 (fun w => L₀ w σ) z = 0 := by
    intro z hz σ
    have hLσ_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun w => L₀ w σ) U :=
      (EuclideanSpace.proj (𝕜 := ℝ) σ).contDiff.comp_contDiffOn hL₀_sm
    have hd : DifferentiableAt ℝ (fun w => L₀ w σ) z :=
      (hLσ_sm.contDiffAt (hOpenU.mem_nhds hz)).differentiableAt (by simp)
    have h1 := (directional_sum_pderiv4_eq_deriv (v := basisVec4 0) hd).2
    have hsum : (∑ μ : Fin 4, basisVec4 0 μ * pderiv4 μ (fun w => L₀ w σ) z) =
        pderiv4 0 (fun w => L₀ w σ) z := by
      simp [basisVec4, EuclideanSpace.single]
    rw [hsum] at h1
    have hfn : (fun t : ℝ => L₀ (z + t • basisVec4 0) σ) = fun _ => L₀ z σ := by
      ext t
      change L₀ (modelShellFlowT4 t z) σ = L₀ z σ
      dsimp only [L₀, modelShellL04]
      rw [hspT t z, hΓT t z]
    rw [hfn] at h1
    exact h1.unique (hasDerivAt_const (0 : ℝ) (L₀ z σ))
  have hbr_TZ : ∀ z ∈ U, lieBracket4 modelShellT4 modelShellZ4 z = 0 := by
    intro z _
    ext σ
    unfold lieBracket4
    simp only [WithLp.equiv_symm_apply, hpderiv_T_zero, mul_zero, sub_zero]
    simp [modelShellT4, basisVec4, EuclideanSpace.single, hpderiv0_Z]
  have hbr_L0T : ∀ z ∈ U, lieBracket4 L₀ modelShellT4 z = 0 := by
    intro z hz
    ext σ
    unfold lieBracket4
    simp only [WithLp.equiv_symm_apply, hpderiv_T_zero, mul_zero, zero_sub]
    simp [modelShellT4, basisVec4, EuclideanSpace.single, hpderiv0_L0 z hz]
  have hbr_L0Z : ∀ z ∈ U, lieBracket4 L₀ modelShellZ4 z = 0 := by
    intro z hz
    have hL0_equiv : ∀ θ : ℝ, L₀ (modelShellFlowZ4 θ z) = modelShellFlowZ4 θ (L₀ z) := by
      intro θ
      dsimp only [L₀, modelShellL04]
      rw [hΓZ θ z]
      unfold modelShellFlowZ4
      rw [spatialVec3_mkShell4, radProjS2_rotZ3, spatialVec3_smul, spatialVec3_mkShell4]
      ext σ; fin_cases σ <;> simp [mkShell4, mkVec4, rotZ3] <;> ring
    have hd_curve : HasDerivAt (fun θ : ℝ => modelShellFlowZ4 θ z) (modelShellZ4 z) 0 := by
      have heq : (fun θ : ℝ => modelShellFlowZ4 θ z) = fun θ : ℝ =>
          (modelShellFlowZ4 θ z 0) • basisVec4 0 + (modelShellFlowZ4 θ z 1) • basisVec4 1 +
          (modelShellFlowZ4 θ z 2) • basisVec4 2 + (modelShellFlowZ4 θ z 3) • basisVec4 3 := by
        ext θ μ; fin_cases μ <;> simp [basisVec4]
      have hz_eq : modelShellZ4 z =
          (modelShellZ4 z 0) • basisVec4 0 + (modelShellZ4 z 1) • basisVec4 1 +
          (modelShellZ4 z 2) • basisVec4 2 + (modelShellZ4 z 3) • basisVec4 3 := by
        ext μ; fin_cases μ <;> simp [basisVec4]
      rw [heq, hz_eq]
      exact ((((hgen.2.1 z 0).smul_const _).add ((hgen.2.1 z 1).smul_const _)).add
        ((hgen.2.1 z 2).smul_const _)).add ((hgen.2.1 z 3).smul_const _)
    have h0_eq : modelShellFlowZ4 0 z = z := by
      unfold modelShellFlowZ4; rw [rotZ3_zero, mkShell4_spatialVec3]
    ext σ
    have hLσ_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun w => L₀ w σ) U :=
      (EuclideanSpace.proj (𝕜 := ℝ) σ).contDiff.comp_contDiffOn hL₀_sm
    have hd_Lσ : DifferentiableAt ℝ (fun w => L₀ w σ) z :=
      (hLσ_sm.contDiffAt (hOpenU.mem_nhds hz)).differentiableAt (by simp)
    have hd_Lσ' : DifferentiableAt ℝ (fun w => L₀ w σ) (modelShellFlowZ4 0 z) := by rwa [h0_eq]
    have hc := hd_Lσ'.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd_curve
    rw [h0_eq, ← (directional_sum_pderiv4_eq_deriv (v := modelShellZ4 z) hd_Lσ).1] at hc
    change HasDerivAt (fun θ : ℝ => L₀ (modelShellFlowZ4 θ z) σ) _ 0 at hc
    have hfn : (fun θ : ℝ => L₀ (modelShellFlowZ4 θ z) σ) =
        fun θ : ℝ => modelShellFlowZ4 θ (L₀ z) σ := by
      ext θ; rw [hL0_equiv]
    rw [hfn] at hc
    have hZ_L0 : (∑ μ : Fin 4, modelShellZ4 z μ * pderiv4 μ (fun w => L₀ w σ) z) =
        modelShellZ4 (L₀ z) σ := hc.unique (hgen.2.1 (L₀ z) σ)
    have hL0_Z : (∑ μ : Fin 4, L₀ z μ * pderiv4 μ (fun w => modelShellZ4 w σ) z) =
        modelShellZ4 (L₀ z) σ := by
      have hd_Zσ : DifferentiableAt ℝ (fun w => modelShellZ4 w σ) z :=
        (((EuclideanSpace.proj (𝕜 := ℝ) σ).contDiff.comp contDiff_modelShellZ4).differentiable
          (by simp)).differentiableAt
      have h2 := (directional_sum_pderiv4_eq_deriv (v := L₀ z) hd_Zσ).2
      have hlin : (fun t : ℝ => modelShellZ4 (z + t • L₀ z) σ) =
          fun t : ℝ => modelShellZ4 z σ + t * modelShellZ4 (L₀ z) σ := by
        ext t; fin_cases σ <;> simp [modelShellZ4, mkVec4] ; try ring
      rw [hlin] at h2
      have h3 := (hasDerivAt_const (0 : ℝ) (modelShellZ4 z σ)).fun_add
        ((hasDerivAt_id (0 : ℝ)).mul_const (modelShellZ4 (L₀ z) σ))
      simpa using h2.unique h3
    unfold lieBracket4
    simp only [WithLp.equiv_symm_apply]
    have hsplit : (∑ μ : Fin 4,
        (L₀ z μ * pderiv4 μ (fun w => modelShellZ4 w σ) z -
         modelShellZ4 z μ * pderiv4 μ (fun w => L₀ w σ) z)) =
        (∑ μ : Fin 4, L₀ z μ * pderiv4 μ (fun w => modelShellZ4 w σ) z) -
        (∑ μ : Fin 4, modelShellZ4 z μ * pderiv4 μ (fun w => L₀ w σ) z) :=
      Finset.sum_sub_distrib _ _
    rw [hsplit, hL0_Z, hZ_L0, sub_self]
    rfl
  exact ⟨hrf_reg, hT_Γ_zero, hZ_Γ_zero, hL₀_Γ_zero, hL₀_rf_one, hbr_TZ, hbr_L0Z, hbr_L0T⟩

lemma modelShellPsi04_properties {r₀ a₀ : ℝ} (hr₀_pos : 0 < r₀) (hr₀_le : r₀ ≤ 1 / 2)
    (_ha₀ : 0 < a₀) :
    let U := modelShellCollar4 r₀
    let H_W := modelShellHorizon4 r₀
    let L₀ := modelShellL04 a₀
    let Γ_DL := modelShellGamma4 a₀
    (∀ r ∈ Ioo (-r₀) r₀, ∀ x ∈ shellO_S2, modelShellPsi04 r x ∈ U) ∧
    (∀ x ∈ shellO_S2, modelShellPsi04 0 x ∈ H_W) ∧
    (∀ r ∈ Ioo (-r₀) r₀, ∀ x ∈ shellO_S2, modelShellRfn4 (modelShellPsi04 r x) = r) ∧
    (∀ r ∈ Ioo (-r₀) r₀, ∀ x ∈ shellO_S2,
      HasDerivAt (fun s => modelShellPsi04 s x)
        (Γ_DL (modelShellPsi04 0 x) • L₀ (modelShellPsi04 r x)) r) ∧
    (∀ θ : ℝ, ∀ r ∈ Ioo (-r₀) r₀, ∀ x ∈ shellO_S2,
      modelShellFlowZ4 θ (modelShellPsi04 r x) = modelShellPsi04 r (rotZ3 θ x)) ∧
    (∀ z ∈ U, ∃ v : ℝ, ∃ q ∈ unitSphere2,
      modelShellFlowT4 v (modelShellPsi04 (modelShellRfn4 z) q) = z) ∧
    (∀ q ∈ unitSphere2, Γ_DL (modelShellPsi04 0 q) = a₀ ^ 2 * (1 + (q 2) ^ 2)) := by
  intro U H_W L₀ Γ_DL
  have hnz_sh : ∀ x ∈ shellO_S2, x ≠ 0 := by
    intro x hx h0; have h1 : (1 / 2 : ℝ) < ‖x‖ := hx.1; rw [h0, norm_zero] at h1; norm_num at h1
  have hrad_psi : ∀ r ∈ Ioo (-r₀) r₀, ∀ x ∈ shellO_S2,
      shellRadius4 (modelShellPsi04 r x) = 2 + r := by
    intro r hr x hx
    have h2r_pos : 0 < 2 + r := by linarith [hr.1, hr₀_le]
    have hq_S2 : radProjS2 x ∈ unitSphere2 := radProjS2_mem_unitSphere2 (hnz_sh x hx)
    unfold shellRadius4 modelShellPsi04
    rw [spatialVec3_mkShell4, norm_smul, Real.norm_of_nonneg h2r_pos.le,
        show ‖radProjS2 x‖ = 1 from hq_S2, mul_one]
  have hrf_psi : ∀ r ∈ Ioo (-r₀) r₀, ∀ x ∈ shellO_S2,
      modelShellRfn4 (modelShellPsi04 r x) = r := by
    intro r hr x hx; unfold modelShellRfn4; rw [hrad_psi r hr x hx]; ring
  have hmemU : ∀ r ∈ Ioo (-r₀) r₀, ∀ x ∈ shellO_S2, modelShellPsi04 r x ∈ U := by
    intro r hr x hx
    change |shellRadius4 (modelShellPsi04 r x) - 2| < r₀
    rw [hrad_psi r hr x hx, add_sub_cancel_left]
    exact abs_lt.mpr hr
  have h0_Ioo : (0 : ℝ) ∈ Ioo (-r₀) r₀ := ⟨by linarith, hr₀_pos⟩
  have hmemH : ∀ x ∈ shellO_S2, modelShellPsi04 0 x ∈ H_W :=
    fun x hx => ⟨hmemU 0 h0_Ioo x hx, hrf_psi 0 h0_Ioo x hx⟩
  refine ⟨hmemU, hmemH, hrf_psi, ?_, ?_, ?_, ?_⟩
  · intro r hr x hx
    have h2r_pos : 0 < 2 + r := by linarith [hr.1, hr₀_le]
    have hq_S2 : radProjS2 x ∈ unitSphere2 := radProjS2_mem_unitSphere2 (hnz_sh x hx)
    have hrad_r : radProjS2 (spatialVec3 (modelShellPsi04 r x)) = radProjS2 x := by
      unfold modelShellPsi04
      rw [spatialVec3_mkShell4, radProjS2_smul_pos h2r_pos, radProjS2_eq_self hq_S2]
    have hrad_0 : radProjS2 (spatialVec3 (modelShellPsi04 0 x)) = radProjS2 x := by
      unfold modelShellPsi04
      rw [spatialVec3_mkShell4, add_zero, radProjS2_smul_pos (by norm_num : (0 : ℝ) < 2),
          radProjS2_eq_self hq_S2]
    have hΓ_eq : Γ_DL (modelShellPsi04 0 x) = Γ_DL (modelShellPsi04 r x) := by
      dsimp only [Γ_DL]; unfold modelShellGamma4; rw [hrad_0, hrad_r]
    have hΓ_ne : Γ_DL (modelShellPsi04 r x) ≠ 0 := by
      have hnz_r : spatialVec3 (modelShellPsi04 r x) ≠ 0 :=
        (modelShellCollar4_radius_bounds hr₀_le (hmemU r hr x hx)).2.2.1
      have hb := (modelShellGamma4_bounds _ha₀ hnz_r).1
      have hp : 0 < a₀ ^ 2 := sq_pos_of_pos _ha₀
      dsimp only [Γ_DL]; linarith
    have hvec_eq : Γ_DL (modelShellPsi04 0 x) • L₀ (modelShellPsi04 r x) =
        mkShell4 0 (radProjS2 x) := by
      rw [hΓ_eq]
      dsimp only [L₀, modelShellL04]
      rw [hrad_r, smul_smul, mul_inv_cancel₀ hΓ_ne, one_smul]
    rw [hvec_eq]
    have hfn : (fun s : ℝ => modelShellPsi04 s x) =
        fun s : ℝ => mkShell4 0 ((2 : ℝ) • radProjS2 x) + s • mkShell4 0 (radProjS2 x) := by
      ext s μ; fin_cases μ <;> simp [modelShellPsi04, mkShell4, mkVec4] <;> ring
    rw [hfn]
    have h1 := (hasDerivAt_const r (mkShell4 0 ((2 : ℝ) • radProjS2 x))).fun_add
      ((hasDerivAt_id r).smul_const (mkShell4 0 (radProjS2 x)))
    simpa only [id_eq, zero_add, one_smul] using h1
  · intro θ r _ x _
    unfold modelShellFlowZ4 modelShellPsi04
    rw [mkShell4_zero, spatialVec3_mkShell4, radProjS2_rotZ3]
    ext μ; fin_cases μ <;> simp [mkShell4, mkVec4, rotZ3] <;> ring
  · intro z hz
    rcases modelShellCollar4_radius_bounds hr₀_le hz with ⟨hR_pos_32, _, hnz, _⟩
    have hR_pos : 0 < shellRadius4 z := by linarith
    let q : Vec3 := radProjS2 (spatialVec3 z)
    have hq_S2 : q ∈ unitSphere2 := radProjS2_mem_unitSphere2 hnz
    refine ⟨z 0, q, hq_S2, ?_⟩
    unfold modelShellFlowT4 modelShellPsi04 modelShellRfn4
    rw [radProjS2_eq_self hq_S2]
    have h2r : (2 + (shellRadius4 z - 2)) • q = spatialVec3 z := by
      have h1 : 2 + (shellRadius4 z - 2) = shellRadius4 z := by ring
      rw [h1]
      dsimp only [q, radProjS2]
      unfold shellRadius4
      have hRn : ‖spatialVec3 z‖ ≠ 0 := norm_ne_zero_iff.mpr hnz
      rw [smul_smul, mul_inv_cancel₀ hRn, one_smul]
    rw [h2r]
    ext μ; fin_cases μ <;> simp [mkShell4, mkVec4, spatialVec3, mkVec3, basisVec4]
  · intro q hq
    dsimp only [Γ_DL]
    unfold modelShellGamma4 modelShellPsi04
    rw [spatialVec3_mkShell4, add_zero, radProjS2_smul_pos (by norm_num : (0 : ℝ) < 2),
        radProjS2_eq_self hq, radProjS2_eq_self hq]

/-- Continuity-and-density extension from the non-pole locus
`{|(radProjS2 (spatialVec3 z)) 2| < 1}` to all of `modelShellCollar4 r₀` (and to
`modelShellHorizon4 r₀`). -/
lemma modelShell_eq_zero_of_nonpole {r₀ : ℝ} (hr₀_le : r₀ ≤ 1 / 2)
    {F : Vec4 → ℝ} (hF_cont : ContinuousOn F (modelShellCollar4 r₀))
    (hnonpole : ∀ z ∈ modelShellCollar4 r₀,
      (radProjS2 (spatialVec3 z)) 2 ∈ Ioo (-1 : ℝ) 1 → F z = 0) :
    ∀ z ∈ modelShellCollar4 r₀, F z = 0 := by
  intro z hz
  rcases modelShellCollar4_radius_bounds hr₀_le hz with ⟨hR_lo, _, hnz, _⟩
  let R := shellRadius4 z
  have hR_pos : 0 < R := by dsimp only [R]; linarith
  let q := radProjS2 (spatialVec3 z)
  have hq_S2 : q ∈ unitSphere2 := radProjS2_mem_unitSphere2 hnz
  have hq_sum : (q 0) ^ 2 + (q 1) ^ 2 + (q 2) ^ 2 = 1 := by
    have h1 : ‖q‖ ^ 2 = 1 := by have hq1 : ‖q‖ = 1 := hq_S2; rw [hq1]; norm_num
    rw [PiLp.norm_sq_eq_of_L2] at h1
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] at h1
    exact h1
  by_cases hy : q 2 ∈ Ioo (-1 : ℝ) 1
  · exact hnonpole z hz hy
  · have hq2_sq : (q 2) ^ 2 = 1 := by
      have hle : (q 2) ^ 2 ≤ 1 := by nlinarith only [hq_sum, sq_nonneg (q 0), sq_nonneg (q 1)]
      by_contra hne
      have hlt : (q 2) ^ 2 < 1 := lt_of_le_of_ne hle hne
      exact hy ⟨by nlinarith only [hlt], by nlinarith only [hlt]⟩
    have hq0 : q 0 = 0 := by nlinarith only [hq_sum, hq2_sq, sq_nonneg (q 0), sq_nonneg (q 1)]
    have hq1 : q 1 = 0 := by nlinarith only [hq_sum, hq2_sq, sq_nonneg (q 0), sq_nonneg (q 1)]
    let σ_z : ℝ := if 0 ≤ q 2 then 1 else -1
    have hσ_sq : σ_z ^ 2 = 1 := by dsimp only [σ_z]; split_ifs <;> norm_num
    have hq2_eq : q 2 = σ_z := by
      dsimp only [σ_z]; split_ifs with h0
      · nlinarith only [hq2_sq, h0]
      · push Not at h0; nlinarith only [hq2_sq, h0]
    have hsp_eq : spatialVec3 z = R • q := by
      dsimp only [q, radProjS2, R, shellRadius4]
      have hRn : ‖spatialVec3 z‖ ≠ 0 := norm_ne_zero_iff.mpr hnz
      rw [smul_smul, mul_inv_cancel₀ hRn, one_smul]
    let ε_seq : ℕ → ℝ := fun n => ((n : ℝ) + 2)⁻¹
    let q_seq : ℕ → Vec3 := fun n =>
      mkVec3 (Real.sin (ε_seq n)) 0 (σ_z * Real.cos (ε_seq n))
    let z_seq : ℕ → Vec4 := fun n => mkShell4 (z 0) (R • q_seq n)
    have hε_tend : Tendsto ε_seq atTop (𝓝 (0 : ℝ)) := by
      have h1 : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      exact tendsto_inv_atTop_zero.comp h1
    have hz_tend : Tendsto z_seq atTop (𝓝 z) := by
      let v₀ : ℝ := z 0
      have heq : z_seq = fun n =>
          v₀ • basisVec4 0 + (R * Real.sin (ε_seq n)) • basisVec4 1 +
          (R * (σ_z * Real.cos (ε_seq n))) • basisVec4 3 := by
        ext n μ; fin_cases μ <;> simp [z_seq, q_seq, v₀, mkShell4, mkVec4, mkVec3, basisVec4]
      have hz_sum : z = v₀ • basisVec4 0 + (R * 0) • basisVec4 1 +
          (R * (σ_z * 1)) • basisVec4 3 := by
        conv_lhs => rw [← mkShell4_spatialVec3 z]
        change mkShell4 v₀ (spatialVec3 z) = _
        rw [hsp_eq]
        ext μ; fin_cases μ <;> simp [mkShell4, mkVec4, basisVec4, hq0, hq1, hq2_eq]
      rw [heq, hz_sum]
      have ht0 : Tendsto (fun _ : ℕ => v₀ • basisVec4 0) atTop (𝓝 (v₀ • basisVec4 0)) :=
        tendsto_const_nhds
      have ht1 : Tendsto (fun n => R * Real.sin (ε_seq n)) atTop (𝓝 (R * 0)) := by
        have hc : Continuous (fun t : ℝ => R * Real.sin t) :=
          continuous_const.mul Real.continuous_sin
        simpa [Function.comp_def] using (hc.tendsto 0).comp hε_tend
      have ht3 : Tendsto (fun n => R * (σ_z * Real.cos (ε_seq n))) atTop (𝓝 (R * (σ_z * 1))) := by
        have hc : Continuous (fun t : ℝ => R * (σ_z * Real.cos t)) :=
          continuous_const.mul (continuous_const.mul Real.continuous_cos)
        simpa [Function.comp_def] using (hc.tendsto 0).comp hε_tend
      exact (ht0.add (ht1.smul_const _)).add (ht3.smul_const _)
    have hseq_zero : ∀ n : ℕ, F (z_seq n) = 0 := by
      intro n
      have hε_pos : 0 < ε_seq n := by dsimp only [ε_seq]; positivity
      have hε_lt : ε_seq n < Real.pi := by
        have h1 : ε_seq n ≤ 1 / 2 := by
          dsimp only [ε_seq]
          rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith [Nat.cast_nonneg (α := ℝ) n]
        linarith [Real.two_le_pi]
      have hsin_pos : 0 < Real.sin (ε_seq n) := Real.sin_pos_of_pos_of_lt_pi hε_pos hε_lt
      have hqn_S2 : q_seq n ∈ unitSphere2 := by
        change ‖q_seq n‖ = 1
        have hsq : ‖q_seq n‖ ^ 2 = 1 := by
          rw [PiLp.norm_sq_eq_of_L2]
          simp only [q_seq, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs,
            mkVec3_zero, mkVec3_one, mkVec3_two]
          have hcs := Real.cos_sq_add_sin_sq (ε_seq n)
          calc Real.sin (ε_seq n) ^ 2 + 0 ^ 2 + (σ_z * Real.cos (ε_seq n)) ^ 2
              = Real.sin (ε_seq n) ^ 2 + σ_z ^ 2 * Real.cos (ε_seq n) ^ 2 := by ring
            _ = 1 := by rw [hσ_sq]; linarith
        nlinarith only [norm_nonneg (q_seq n), hsq]
      have hzn_rad : shellRadius4 (z_seq n) = R := by
        unfold shellRadius4
        dsimp only [z_seq]
        rw [spatialVec3_mkShell4, norm_smul, Real.norm_of_nonneg hR_pos.le,
            show ‖q_seq n‖ = 1 from hqn_S2, mul_one]
      have hzn_U : z_seq n ∈ modelShellCollar4 r₀ := by
        change |shellRadius4 (z_seq n) - 2| < r₀
        rw [hzn_rad]; exact hz
      have hzn_proj : radProjS2 (spatialVec3 (z_seq n)) = q_seq n := by
        dsimp only [z_seq]
        rw [spatialVec3_mkShell4, radProjS2_smul_pos hR_pos, radProjS2_eq_self hqn_S2]
      have hzn_Ioo : (radProjS2 (spatialVec3 (z_seq n))) 2 ∈ Ioo (-1 : ℝ) 1 := by
        rw [hzn_proj]
        have hcs := Real.cos_sq_add_sin_sq (ε_seq n)
        have hlt : ((q_seq n) 2) ^ 2 < 1 := by
          dsimp only [q_seq]; rw [mkVec3_two]
          calc (σ_z * Real.cos (ε_seq n)) ^ 2 = Real.cos (ε_seq n) ^ 2 := by
                rw [mul_pow, hσ_sq, one_mul]
            _ = 1 - Real.sin (ε_seq n) ^ 2 := by linarith
            _ < 1 := by nlinarith only [sq_pos_of_pos hsin_pos]
        exact ⟨by nlinarith only [hlt], by nlinarith only [hlt]⟩
      exact hnonpole (z_seq n) hzn_U hzn_Ioo
    have hFc : ContinuousAt F z :=
      hF_cont.continuousAt ((isOpen_modelShellCollar4 r₀).mem_nhds hz)
    have htend := hFc.tendsto.comp hz_tend
    have hfn0 : (F ∘ z_seq) = fun _ => (0 : ℝ) := funext hseq_zero
    rw [hfn0] at htend
    exact tendsto_nhds_unique htend tendsto_const_nhds

lemma modelShellHorizon_eq_zero_of_nonpole {r₀ : ℝ} (hr₀_pos : 0 < r₀)
    {F : Vec4 → ℝ} (hF_cont : ContinuousOn F (modelShellHorizon4 r₀))
    (hnonpole : ∀ z ∈ modelShellHorizon4 r₀,
      (radProjS2 (spatialVec3 z)) 2 ∈ Ioo (-1 : ℝ) 1 → F z = 0) :
    ∀ z ∈ modelShellHorizon4 r₀, F z = 0 := by
  intro z hz
  have hR_eq2 : shellRadius4 z = 2 := by
    rw [modelShellHorizon4_eq r₀ hr₀_pos] at hz
    exact hz
  have hnz : spatialVec3 z ≠ 0 := by
    intro h0
    have : shellRadius4 z = 0 := by unfold shellRadius4; rw [h0, norm_zero]
    linarith
  let q := radProjS2 (spatialVec3 z)
  have hq_S2 : q ∈ unitSphere2 := radProjS2_mem_unitSphere2 hnz
  have hq_sum : (q 0) ^ 2 + (q 1) ^ 2 + (q 2) ^ 2 = 1 := by
    have h1 : ‖q‖ ^ 2 = 1 := by have hq1 : ‖q‖ = 1 := hq_S2; rw [hq1]; norm_num
    rw [PiLp.norm_sq_eq_of_L2] at h1
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] at h1
    exact h1
  by_cases hy : q 2 ∈ Ioo (-1 : ℝ) 1
  · exact hnonpole z hz hy
  · have hq2_sq : (q 2) ^ 2 = 1 := by
      have hle : (q 2) ^ 2 ≤ 1 := by nlinarith only [hq_sum, sq_nonneg (q 0), sq_nonneg (q 1)]
      by_contra hne
      have hlt : (q 2) ^ 2 < 1 := lt_of_le_of_ne hle hne
      exact hy ⟨by nlinarith only [hlt], by nlinarith only [hlt]⟩
    have hq0 : q 0 = 0 := by nlinarith only [hq_sum, hq2_sq, sq_nonneg (q 0), sq_nonneg (q 1)]
    have hq1 : q 1 = 0 := by nlinarith only [hq_sum, hq2_sq, sq_nonneg (q 0), sq_nonneg (q 1)]
    let σ_z : ℝ := if 0 ≤ q 2 then 1 else -1
    have hσ_sq : σ_z ^ 2 = 1 := by dsimp only [σ_z]; split_ifs <;> norm_num
    have hq2_eq : q 2 = σ_z := by
      dsimp only [σ_z]; split_ifs with h0
      · nlinarith only [hq2_sq, h0]
      · push Not at h0; nlinarith only [hq2_sq, h0]
    have hsp_eq : spatialVec3 z = (2 : ℝ) • q := by
      dsimp only [q, radProjS2]
      have h1 : ‖spatialVec3 z‖ = 2 := hR_eq2
      rw [h1, smul_smul]; norm_num
    let v₀ : ℝ := z 0
    let ε_seq : ℕ → ℝ := fun n => ((n : ℝ) + 2)⁻¹
    let q_seq : ℕ → Vec3 := fun n =>
      mkVec3 (Real.sin (ε_seq n)) 0 (σ_z * Real.cos (ε_seq n))
    let z_seq : ℕ → Vec4 := fun n => mkShell4 v₀ ((2 : ℝ) • q_seq n)
    have hε_tend : Tendsto ε_seq atTop (𝓝 (0 : ℝ)) := by
      have h1 : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      exact tendsto_inv_atTop_zero.comp h1
    have hz_tend : Tendsto z_seq atTop (𝓝 z) := by
      have heq : z_seq = fun n =>
          v₀ • basisVec4 0 + (2 * Real.sin (ε_seq n)) • basisVec4 1 +
          (2 * (σ_z * Real.cos (ε_seq n))) • basisVec4 3 := by
        ext n μ; fin_cases μ <;> simp [z_seq, q_seq, mkShell4, mkVec4, mkVec3, basisVec4]
      have hz_sum : z = v₀ • basisVec4 0 + ((2 : ℝ) * 0) • basisVec4 1 +
          (2 * (σ_z * 1)) • basisVec4 3 := by
        conv_lhs => rw [← mkShell4_spatialVec3 z, hsp_eq]
        ext μ; fin_cases μ <;> simp [v₀, mkShell4, mkVec4, basisVec4, hq0, hq1, hq2_eq]
      rw [heq, hz_sum]
      have ht1 : Tendsto (fun n => 2 * Real.sin (ε_seq n)) atTop (𝓝 (2 * 0)) := by
        have hc : Continuous (fun t : ℝ => 2 * Real.sin t) :=
          continuous_const.mul Real.continuous_sin
        have hc0 : ContinuousAt (fun t : ℝ => 2 * Real.sin t) 0 := hc.continuousAt
        have hcomp := hc0.tendsto.comp hε_tend
        rwa [Real.sin_zero] at hcomp
      have ht3 : Tendsto (fun n => 2 * (σ_z * Real.cos (ε_seq n))) atTop (𝓝 (2 * (σ_z * 1))) := by
        have hc : Continuous (fun t : ℝ => 2 * (σ_z * Real.cos t)) :=
          continuous_const.mul (continuous_const.mul Real.continuous_cos)
        have hc0 : ContinuousAt (fun t : ℝ => 2 * (σ_z * Real.cos t)) 0 := hc.continuousAt
        have hcomp := hc0.tendsto.comp hε_tend
        rwa [Real.cos_zero] at hcomp
      have ht0 : Tendsto (fun _ : ℕ => v₀ • basisVec4 0) atTop (𝓝 (v₀ • basisVec4 0)) :=
        tendsto_const_nhds
      exact ((ht0.add (ht1.smul_const (basisVec4 1))).add (ht3.smul_const (basisVec4 3)))
    have hzn_H : ∀ n : ℕ, z_seq n ∈ modelShellHorizon4 r₀ ∧
        (radProjS2 (spatialVec3 (z_seq n))) 2 ∈ Ioo (-1 : ℝ) 1 := by
      intro n
      have hε_pos : 0 < ε_seq n := by dsimp only [ε_seq]; positivity
      have hε_lt : ε_seq n < Real.pi := by
        have h1 : ε_seq n ≤ 1 / 2 := by
          dsimp only [ε_seq]
          rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith [Nat.cast_nonneg (α := ℝ) n]
        linarith [Real.two_le_pi]
      have hsin_pos : 0 < Real.sin (ε_seq n) := Real.sin_pos_of_pos_of_lt_pi hε_pos hε_lt
      have hqn_S2 : q_seq n ∈ unitSphere2 := by
        change ‖q_seq n‖ = 1
        have hsq : ‖q_seq n‖ ^ 2 = 1 := by
          rw [PiLp.norm_sq_eq_of_L2]
          simp only [q_seq, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs,
            mkVec3_zero, mkVec3_one, mkVec3_two]
          have hcs := Real.cos_sq_add_sin_sq (ε_seq n)
          calc Real.sin (ε_seq n) ^ 2 + 0 ^ 2 + (σ_z * Real.cos (ε_seq n)) ^ 2
              = Real.sin (ε_seq n) ^ 2 + σ_z ^ 2 * Real.cos (ε_seq n) ^ 2 := by ring
            _ = 1 := by rw [hσ_sq]; linarith
        nlinarith only [norm_nonneg (q_seq n), hsq]
      have hzn_rad : shellRadius4 (z_seq n) = 2 := by
        unfold shellRadius4; dsimp only [z_seq]
        rw [spatialVec3_mkShell4, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
            show ‖q_seq n‖ = 1 from hqn_S2, mul_one]
      have hH_mem : z_seq n ∈ modelShellHorizon4 r₀ := by
        rw [modelShellHorizon4_eq r₀ hr₀_pos]; exact hzn_rad
      have hzn_proj : radProjS2 (spatialVec3 (z_seq n)) = q_seq n := by
        dsimp only [z_seq]
        rw [spatialVec3_mkShell4, radProjS2_smul_pos (by norm_num : (0 : ℝ) < 2),
            radProjS2_eq_self hqn_S2]
      have hIoo : (radProjS2 (spatialVec3 (z_seq n))) 2 ∈ Ioo (-1 : ℝ) 1 := by
        rw [hzn_proj]
        have hcs := Real.cos_sq_add_sin_sq (ε_seq n)
        have hlt : ((q_seq n) 2) ^ 2 < 1 := by
          dsimp only [q_seq]; rw [mkVec3_two]
          calc (σ_z * Real.cos (ε_seq n)) ^ 2 = Real.cos (ε_seq n) ^ 2 := by
                rw [mul_pow, hσ_sq, one_mul]
            _ = 1 - Real.sin (ε_seq n) ^ 2 := by linarith
            _ < 1 := by nlinarith only [sq_pos_of_pos hsin_pos]
        exact ⟨by nlinarith only [hlt], by nlinarith only [hlt]⟩
      exact ⟨hH_mem, hIoo⟩
    have hz_tend_nhdsWithin : Tendsto z_seq atTop (𝓝[modelShellHorizon4 r₀] z) := by
      rw [nhdsWithin]
      exact Filter.tendsto_inf.mpr ⟨hz_tend,
        Filter.tendsto_principal.mpr (Eventually.of_forall fun n => (hzn_H n).1)⟩
    have htend := (hF_cont z hz).tendsto.comp hz_tend_nhdsWithin
    have hfn0 : (F ∘ z_seq) = fun _ => (0 : ℝ) :=
      funext fun n => hnonpole (z_seq n) (hzn_H n).1 (hzn_H n).2
    rw [hfn0] at htend
    exact tendsto_nhds_unique htend tendsto_const_nhds

/-! ### 2. Ambient Shell Immersion `modelShellMap4` and Non-Pole Chart Factorization -/

/-- Ambient stationary collar immersion `Ξ_shell(z) = ΦT (z 0) (Ψ₀ (modelShellRfn4 z) ((1/2) • spatialVec3 z))`
from `modelShellCollar4 r₀` into `Ω`. -/
def modelShellMap4 (ΦT : ℝ → Vec4 → Vec4) (Ψ₀ : ℝ → Vec3 → Vec4) (z : Vec4) : Vec4 :=
  ΦT (z 0) (Ψ₀ (modelShellRfn4 z) ((1 / 2 : ℝ) • spatialVec3 z))

/-- Open non-pole coordinate box `{w ∈ ℝ⁴ | w₁ ∈ (-r₀, r₀) ∧ w₂ ∈ (-1, 1)}` for `(v, r, y, φ)`. -/
def modelNonpoleBox4 (r₀ : ℝ) : Set Vec4 :=
  {w : Vec4 | w 1 ∈ Ioo (-r₀) r₀ ∧ w 2 ∈ Ioo (-1 : ℝ) 1}

lemma isOpen_modelNonpoleBox4 (r₀ : ℝ) : IsOpen (modelNonpoleBox4 r₀) :=
  (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous).inter
    (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous)

/-- Non-pole cylindrical spherical chart `(v, r, y, φ) ↦ (v, (2 + r) • sphereChart2 y φ)` into
`modelShellCollar4 r₀`. -/
def modelNonpoleChart4 (w : Vec4) : Vec4 :=
  mkShell4 (w 0) ((2 + w 1) • sphereChart2 (w 2) (w 3))

/-- Transition map `(v, r, y, φ) ↦ (v, a₀² (1 + y²) r, y, φ + Ω_rot v)` from `modelNonpoleBox4 r₀`
into `affineGncBox4 r_aff0`. -/
def modelToAffineChart4 (a₀ Ω_rot : ℝ) (w : Vec4) : Vec4 :=
  mkVec4 (w 0) (a₀ ^ 2 * (1 + (w 2) ^ 2) * w 1) (w 2) (w 3 + Ω_rot * w 0)

private lemma forall_fin4 {P : Fin 4 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) : ∀ i : Fin 4, P i
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2
  | ⟨3, _⟩ => h3

private lemma basisVec4_coord (b c : Fin 4) :
    (basisVec4 b) c = if c = b then 1 else 0 := by
  fin_cases b <;> fin_cases c <;> simp [basisVec4, EuclideanSpace.single]

private lemma add_smul_basisVec4_coord (w : Vec4) (b c : Fin 4) (t : ℝ) :
    (w + t • basisVec4 b) c = w c + (if c = b then t else 0) := by
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, basisVec4_coord,
    mul_ite, mul_one, mul_zero]

lemma modelNonpoleChart4_properties {r₀ : ℝ} (_hr₀_pos : 0 < r₀) (hr₀_le : r₀ ≤ 1 / 2) :
    ContDiffOn ℝ (⊤ : ℕ∞) modelNonpoleChart4 (modelNonpoleBox4 r₀) ∧
    MapsTo modelNonpoleChart4 (modelNonpoleBox4 r₀) (modelShellCollar4 r₀) ∧
    (∀ w ∈ modelNonpoleBox4 r₀,
      modelShellRfn4 (modelNonpoleChart4 w) = w 1 ∧
      radProjS2 (spatialVec3 (modelNonpoleChart4 w)) = sphereChart2 (w 2) (w 3) ∧
      (jacobianMat4 modelNonpoleChart4 w).det ≠ 0) := by
  let B := modelNonpoleBox4 r₀
  have hOpenB : IsOpen B := isOpen_modelNonpoleBox4 r₀
  have h1y2_pos : ∀ w ∈ B, 0 < 1 - (w 2) ^ 2 := by
    intro w hw; nlinarith only [hw.2.1, hw.2.2]
  have hsqrt_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun w : Vec4 => Real.sqrt (1 - (w 2) ^ 2)) B := by
    intro w hw
    have hp : ContDiffAt ℝ (⊤ : ℕ∞) (fun u : Vec4 => 1 - (u 2) ^ 2) w :=
      contDiffAt_const.sub (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff.pow 2).contDiffAt)
    exact (hp.sqrt (h1y2_pos w hw).ne').contDiffWithinAt
  have hsph_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun w : Vec4 => sphereChart2 (w 2) (w 3)) B := by
    have heq : (fun w : Vec4 => sphereChart2 (w 2) (w 3)) = fun w : Vec4 =>
        (Real.sqrt (1 - (w 2) ^ 2) * Real.cos (w 3)) • basisVec3 0 +
        (Real.sqrt (1 - (w 2) ^ 2) * Real.sin (w 3)) • basisVec3 1 +
        (w 2) • basisVec3 2 := by
      ext w i; fin_cases i <;> simp [sphereChart2, mkVec3, basisVec3]
    rw [heq]
    have hc3 : ContDiffOn ℝ (⊤ : ℕ∞) (fun w : Vec4 => Real.cos (w 3)) B :=
      (Real.contDiff_cos.comp (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff).contDiffOn
    have hs3 : ContDiffOn ℝ (⊤ : ℕ∞) (fun w : Vec4 => Real.sin (w 3)) B :=
      (Real.contDiff_sin.comp (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff).contDiffOn
    have hw2 : ContDiffOn ℝ (⊤ : ℕ∞) (fun w : Vec4 => w 2) B :=
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff.contDiffOn
    exact (((hsqrt_sm.mul hc3).smul contDiffOn_const).add
      ((hsqrt_sm.mul hs3).smul contDiffOn_const)).add (hw2.smul contDiffOn_const)
  have hchart_sm : ContDiffOn ℝ (⊤ : ℕ∞) modelNonpoleChart4 B := by
    have hw0 : ContDiffOn ℝ (⊤ : ℕ∞) (fun w : Vec4 => w 0) B :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff.contDiffOn
    have hw1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun w : Vec4 => (2 : ℝ) + w 1) B :=
      contDiffOn_const.add (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff.contDiffOn
    exact contDiff_mkShell4.comp_contDiffOn (hw0.prodMk (hw1.smul hsph_sm))
  have hpt : ∀ w ∈ B,
      shellRadius4 (modelNonpoleChart4 w) = 2 + w 1 ∧
      radProjS2 (spatialVec3 (modelNonpoleChart4 w)) = sphereChart2 (w 2) (w 3) := by
    intro w hw
    have h2r_pos : 0 < 2 + w 1 := by linarith [hw.1.1, hr₀_le]
    have hq_S2 : sphereChart2 (w 2) (w 3) ∈ unitSphere2 :=
      sphereChart2_mem_unitSphere2 (Ioo_subset_Icc_self hw.2) (w 3)
    refine ⟨?_, ?_⟩
    · unfold shellRadius4 modelNonpoleChart4
      rw [spatialVec3_mkShell4, norm_smul, Real.norm_of_nonneg h2r_pos.le,
          show ‖sphereChart2 (w 2) (w 3)‖ = 1 from hq_S2, mul_one]
    · unfold modelNonpoleChart4
      rw [spatialVec3_mkShell4, radProjS2_smul_pos h2r_pos, radProjS2_eq_self hq_S2]
  have hmaps : MapsTo modelNonpoleChart4 B (modelShellCollar4 r₀) := by
    intro w hw
    change |shellRadius4 (modelNonpoleChart4 w) - 2| < r₀
    rw [(hpt w hw).1, add_sub_cancel_left]
    exact abs_lt.mpr hw.1
  refine ⟨hchart_sm, hmaps, fun w hw => ⟨by unfold modelShellRfn4; rw [(hpt w hw).1]; ring,
    (hpt w hw).2, ?_⟩⟩
  -- Explicit Jacobian determinant det(jacobianMat4 modelNonpoleChart4 w) = (2 + w 1)² ≠ 0
  have h2r_pos : 0 < 2 + w 1 := by linarith [hw.1.1, hr₀_le]
  have h1y_pos : 0 < 1 - (w 2) ^ 2 := h1y2_pos w hw
  let s_y : ℝ := Real.sqrt (1 - (w 2) ^ 2)
  have hsy_pos : 0 < s_y := Real.sqrt_pos.mpr h1y_pos
  have hsy_sq : s_y ^ 2 = 1 - (w 2) ^ 2 := Real.sq_sqrt h1y_pos.le
  have hd_sy : HasDerivAt (fun y : ℝ => Real.sqrt (1 - y ^ 2)) (-w 2 / s_y) (w 2) := by
    have hpoly : HasDerivAt (fun y : ℝ => 1 - y ^ 2) (-2 * w 2) (w 2) := by
      have h1 := (hasDerivAt_const (w 2) (1 : ℝ)).fun_sub ((hasDerivAt_id (w 2)).fun_pow 2)
      have hv : (0 : ℝ) - (2 : ℕ) * id (w 2) ^ (2 - 1) * 1 = -2 * w 2 := by dsimp; ring
      rwa [hv] at h1
    have h1 := hpoly.sqrt h1y_pos.ne'
    have hv : (-2 * w 2) / (2 * Real.sqrt (1 - (w 2) ^ 2)) = -w 2 / s_y := by
      dsimp only [s_y]; ring
    rwa [hv] at h1
  have hd_sy0 : HasDerivAt (fun y : ℝ => Real.sqrt (1 - y ^ 2)) (-w 2 / s_y) (w 2 + 0) := by
    simpa only [add_zero] using hd_sy
  let J := jacobianMat4 modelNonpoleChart4 w
  have hp_line : ∀ {f : Vec4 → ℝ} (b : Fin 4) {d : ℝ},
      DifferentiableAt ℝ f w →
      HasDerivAt (fun t : ℝ => f (w + t • basisVec4 b)) d 0 →
      pderiv4 b f w = d := fun {_} b {_} hd hl => pderiv4_eq_of_hasDerivAt_line b hd hl
  have hcoord_d : ∀ μ : Fin 4, DifferentiableAt ℝ (fun u => modelNonpoleChart4 u μ) w := fun μ =>
    (((EuclideanSpace.proj (𝕜 := ℝ) μ).contDiff.comp_contDiffOn hchart_sm).contDiffAt
      (hOpenB.mem_nhds hw)).differentiableAt (by simp)
  have hJ0 : J 0 0 = 1 ∧ J 0 1 = 0 ∧ J 0 2 = 0 ∧ J 0 3 = 0 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact hp_line 0 (hcoord_d 0) (by
        have hfn : (fun t : ℝ => modelNonpoleChart4 (w + t • basisVec4 0) 0) =
            fun t => w 0 + t := by ext t; simp [modelNonpoleChart4, basisVec4]
        rw [hfn]; simpa using (hasDerivAt_const (0 : ℝ) (w 0)).fun_add (hasDerivAt_id 0))
    · exact hp_line 1 (hcoord_d 0) (by
        have hfn : (fun t : ℝ => modelNonpoleChart4 (w + t • basisVec4 1) 0) =
            fun _ => w 0 := by ext t; simp [modelNonpoleChart4, basisVec4]
        rw [hfn]; exact hasDerivAt_const 0 (w 0))
    · exact hp_line 2 (hcoord_d 0) (by
        have hfn : (fun t : ℝ => modelNonpoleChart4 (w + t • basisVec4 2) 0) =
            fun _ => w 0 := by ext t; simp [modelNonpoleChart4, basisVec4]
        rw [hfn]; exact hasDerivAt_const 0 (w 0))
    · exact hp_line 3 (hcoord_d 0) (by
        have hfn : (fun t : ℝ => modelNonpoleChart4 (w + t • basisVec4 3) 0) =
            fun _ => w 0 := by ext t; simp [modelNonpoleChart4, basisVec4]
        rw [hfn]; exact hasDerivAt_const 0 (w 0))
  have hJ3 : J 3 0 = 0 ∧ J 3 1 = w 2 ∧ J 3 2 = 2 + w 1 ∧ J 3 3 = 0 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact hp_line 0 (hcoord_d 3) (by
        have hfn : (fun t : ℝ => modelNonpoleChart4 (w + t • basisVec4 0) 3) =
            fun _ => (2 + w 1) * w 2 := by
          ext t; simp [modelNonpoleChart4, sphereChart2, basisVec4]
        rw [hfn]; exact hasDerivAt_const 0 _)
    · exact hp_line 1 (hcoord_d 3) (by
        have hfn : (fun t : ℝ => modelNonpoleChart4 (w + t • basisVec4 1) 3) =
            fun t => (2 + (w 1 + t)) * w 2 := by
          ext t; simp [modelNonpoleChart4, sphereChart2, basisVec4]
        rw [hfn]
        have h1 := ((hasDerivAt_const (0 : ℝ) (2 + w 1)).fun_add (hasDerivAt_id 0)).mul_const (w 2)
        have hv : (0 + 1) * w 2 = w 2 := by ring
        have hfn2 : (fun t : ℝ => (2 + w 1 + t) * w 2) = fun t => (2 + (w 1 + t)) * w 2 := by
          ext t; ring
        rw [← hfn2]; rwa [hv] at h1)
    · exact hp_line 2 (hcoord_d 3) (by
        have hfn : (fun t : ℝ => modelNonpoleChart4 (w + t • basisVec4 2) 3) =
            fun t => (2 + w 1) * (w 2 + t) := by
          ext t; simp [modelNonpoleChart4, sphereChart2, basisVec4]
        rw [hfn]
        have h1 := ((hasDerivAt_const (0 : ℝ) (w 2)).fun_add (hasDerivAt_id 0)).const_mul (2 + w 1)
        simpa using h1)
    · exact hp_line 3 (hcoord_d 3) (by
        have hfn : (fun t : ℝ => modelNonpoleChart4 (w + t • basisVec4 3) 3) =
            fun _ => (2 + w 1) * w 2 := by
          ext t; simp [modelNonpoleChart4, sphereChart2, basisVec4]
        rw [hfn]; exact hasDerivAt_const 0 _)
  have hbv := add_smul_basisVec4_coord w
  have hJ1 : J 1 0 = 0 ∧ J 1 1 = s_y * Real.cos (w 3) ∧
      J 1 2 = (2 + w 1) * (-w 2 / s_y) * Real.cos (w 3) ∧
      J 1 3 = -(2 + w 1) * s_y * Real.sin (w 3) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact hp_line 0 (hcoord_d 1) (by
        have hfn : (fun t : ℝ => modelNonpoleChart4 (w + t • basisVec4 0) 1) =
            fun _ => (2 + w 1) * (s_y * Real.cos (w 3)) := by
          ext t; simp [modelNonpoleChart4, sphereChart2, basisVec4, s_y]
        rw [hfn]; exact hasDerivAt_const 0 _)
    · exact hp_line 1 (hcoord_d 1) (by
        have hfn : (fun t : ℝ => modelNonpoleChart4 (w + t • basisVec4 1) 1) =
            fun t => (2 + w 1 + t) * (s_y * Real.cos (w 3)) := by
          ext t
          simp only [modelNonpoleChart4, mkShell4_one, sphereChart2, mkVec3_zero,
            PiLp.smul_apply, smul_eq_mul, hbv]
          norm_num; dsimp only [s_y]; ring
        rw [hfn]
        have h1 := ((hasDerivAt_const (0 : ℝ) (2 + w 1)).fun_add (hasDerivAt_id 0)).mul_const
          (s_y * Real.cos (w 3))
        simpa using h1)
    · exact hp_line 2 (hcoord_d 1) (by
        have hfn : (fun t : ℝ => modelNonpoleChart4 (w + t • basisVec4 2) 1) =
            fun t => ((2 + w 1) * Real.cos (w 3)) * Real.sqrt (1 - (w 2 + t) ^ 2) := by
          ext t
          simp only [modelNonpoleChart4, mkShell4_one, sphereChart2, mkVec3_zero,
            PiLp.smul_apply, smul_eq_mul, hbv]
          norm_num; ring
        rw [hfn]
        have hcomp := hd_sy0.comp (0 : ℝ)
          ((hasDerivAt_const (0 : ℝ) (w 2)).fun_add (hasDerivAt_id 0))
        have h1 := hcomp.const_mul ((2 + w 1) * Real.cos (w 3))
        have hv : ((2 + w 1) * Real.cos (w 3)) * ((-w 2 / s_y) * (0 + 1)) =
            (2 + w 1) * (-w 2 / s_y) * Real.cos (w 3) := by ring
        rwa [hv] at h1)
    · exact hp_line 3 (hcoord_d 1) (by
        have hfn : (fun t : ℝ => modelNonpoleChart4 (w + t • basisVec4 3) 1) =
            fun t => ((2 + w 1) * s_y) * Real.cos (w 3 + t) := by
          ext t
          simp only [modelNonpoleChart4, mkShell4_one, sphereChart2, mkVec3_zero,
            PiLp.smul_apply, smul_eq_mul, hbv]
          norm_num; dsimp only [s_y]; ring
        rw [hfn]
        have hcomp := (Real.hasDerivAt_cos (w 3 + 0)).comp (0 : ℝ)
          ((hasDerivAt_const (0 : ℝ) (w 3)).fun_add (hasDerivAt_id 0))
        have h1 := hcomp.const_mul ((2 + w 1) * s_y)
        have hv : ((2 + w 1) * s_y) * (-Real.sin (w 3 + 0) * (0 + 1)) =
            -(2 + w 1) * s_y * Real.sin (w 3) := by rw [add_zero]; ring
        rwa [hv] at h1)
  have hJ2 : J 2 0 = 0 ∧ J 2 1 = s_y * Real.sin (w 3) ∧
      J 2 2 = (2 + w 1) * (-w 2 / s_y) * Real.sin (w 3) ∧
      J 2 3 = (2 + w 1) * s_y * Real.cos (w 3) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact hp_line 0 (hcoord_d 2) (by
        have hfn : (fun t : ℝ => modelNonpoleChart4 (w + t • basisVec4 0) 2) =
            fun _ => (2 + w 1) * (s_y * Real.sin (w 3)) := by
          ext t; simp [modelNonpoleChart4, sphereChart2, basisVec4, s_y]
        rw [hfn]; exact hasDerivAt_const 0 _)
    · exact hp_line 1 (hcoord_d 2) (by
        have hfn : (fun t : ℝ => modelNonpoleChart4 (w + t • basisVec4 1) 2) =
            fun t => (2 + w 1 + t) * (s_y * Real.sin (w 3)) := by
          ext t
          simp only [modelNonpoleChart4, mkShell4_two, sphereChart2, mkVec3_one,
            PiLp.smul_apply, smul_eq_mul, hbv]
          norm_num; dsimp only [s_y]; ring
        rw [hfn]
        have h1 := ((hasDerivAt_const (0 : ℝ) (2 + w 1)).fun_add (hasDerivAt_id 0)).mul_const
          (s_y * Real.sin (w 3))
        simpa using h1)
    · exact hp_line 2 (hcoord_d 2) (by
        have hfn : (fun t : ℝ => modelNonpoleChart4 (w + t • basisVec4 2) 2) =
            fun t => ((2 + w 1) * Real.sin (w 3)) * Real.sqrt (1 - (w 2 + t) ^ 2) := by
          ext t
          simp only [modelNonpoleChart4, mkShell4_two, sphereChart2, mkVec3_one,
            PiLp.smul_apply, smul_eq_mul, hbv]
          norm_num; ring
        rw [hfn]
        have hcomp := hd_sy0.comp (0 : ℝ)
          ((hasDerivAt_const (0 : ℝ) (w 2)).fun_add (hasDerivAt_id 0))
        have h1 := hcomp.const_mul ((2 + w 1) * Real.sin (w 3))
        have hv : ((2 + w 1) * Real.sin (w 3)) * ((-w 2 / s_y) * (0 + 1)) =
            (2 + w 1) * (-w 2 / s_y) * Real.sin (w 3) := by ring
        rwa [hv] at h1)
    · exact hp_line 3 (hcoord_d 2) (by
        have hfn : (fun t : ℝ => modelNonpoleChart4 (w + t • basisVec4 3) 2) =
            fun t => ((2 + w 1) * s_y) * Real.sin (w 3 + t) := by
          ext t
          simp only [modelNonpoleChart4, mkShell4_two, sphereChart2, mkVec3_one,
            PiLp.smul_apply, smul_eq_mul, hbv]
          norm_num; dsimp only [s_y]; ring
        rw [hfn]
        have hcomp := (Real.hasDerivAt_sin (w 3 + 0)).comp (0 : ℝ)
          ((hasDerivAt_const (0 : ℝ) (w 3)).fun_add (hasDerivAt_id 0))
        have h1 := hcomp.const_mul ((2 + w 1) * s_y)
        have hv : ((2 + w 1) * s_y) * (Real.cos (w 3 + 0) * (0 + 1)) =
            (2 + w 1) * s_y * Real.cos (w 3) := by rw [add_zero]; ring
        rwa [hv] at h1)
  have hdet_eq : J.det = -((2 + w 1) ^ 2) := by
    have hcs := Real.cos_sq_add_sin_sq (w 3)
    rw [Matrix.det_succ_row_zero]
    simp only [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply]
    dsimp only [Fin.succAbove]
    norm_num
    simp only [hJ0.1, hJ0.2.1, hJ0.2.2.1, hJ0.2.2.2,
      hJ1.1, hJ1.2.1, hJ1.2.2.1, hJ1.2.2.2,
      hJ2.1, hJ2.2.1, hJ2.2.2.1, hJ2.2.2.2,
      hJ3.1, hJ3.2.1, hJ3.2.2.1, hJ3.2.2.2]
    field_simp [hsy_pos.ne']
    linear_combination
      -(s_y * (2 + w 1) ^ 2 * ((w 2) ^ 2 + s_y ^ 2)) * hcs -
      (s_y * (2 + w 1) ^ 2) * hsy_sq
  rw [hdet_eq]
  exact neg_ne_zero.mpr (pow_ne_zero 2 h2r_pos.ne')

lemma modelNonpoleChart4_surj_and_columns {r₀ a₀ : ℝ}
    (_hr₀_pos : 0 < r₀) (hr₀_le : r₀ ≤ 1 / 2) (_ha₀ : 0 < a₀) :
    (∀ z ∈ modelShellCollar4 r₀,
      (radProjS2 (spatialVec3 z)) 2 ∈ Ioo (-1 : ℝ) 1 →
      ∃ w ∈ modelNonpoleBox4 r₀, modelNonpoleChart4 w = z) ∧
    (∀ w ∈ modelNonpoleBox4 r₀,
      let z := modelNonpoleChart4 w
      let J := jacobianMat4 modelNonpoleChart4 w
      (∀ μ : Fin 4, J μ 0 = modelShellT4 z μ) ∧
      (∀ μ : Fin 4, J μ 1 = modelShellGamma4 a₀ z * modelShellL04 a₀ z μ) ∧
      (∀ μ : Fin 4, J μ 3 = modelShellZ4 z μ)) := by
  have hchart := modelNonpoleChart4_properties _hr₀_pos hr₀_le
  have hOpenB := isOpen_modelNonpoleBox4 r₀
  refine ⟨?_, ?_⟩
  · intro z hz hy
    rcases modelShellCollar4_radius_bounds hr₀_le hz with ⟨hR_lo, _, hnz, _⟩
    have hR_pos : 0 < shellRadius4 z := by linarith
    let q := radProjS2 (spatialVec3 z)
    have hq_S2 : q ∈ unitSphere2 := radProjS2_mem_unitSphere2 hnz
    have hq_sum : (q 0) ^ 2 + (q 1) ^ 2 + (q 2) ^ 2 = 1 := by
      have h1 : ‖q‖ ^ 2 = 1 := by have hq1 : ‖q‖ = 1 := hq_S2; rw [hq1]; norm_num
      rw [PiLp.norm_sq_eq_of_L2] at h1
      simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] at h1
      exact h1
    let ρ := Real.sqrt (1 - (q 2) ^ 2)
    have h1y_pos : 0 < 1 - (q 2) ^ 2 := by nlinarith only [hy.1, hy.2]
    have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr h1y_pos
    have hρ_sq : ρ ^ 2 = (q 0) ^ 2 + (q 1) ^ 2 := by
      dsimp only [ρ]; rw [Real.sq_sqrt h1y_pos.le]; linarith
    -- Construct angle φ ∈ ℝ with (q 0, q 1) = (ρ cos φ, ρ sin φ)
    have hex_φ : ∃ φ : ℝ, q 0 = ρ * Real.cos φ ∧ q 1 = ρ * Real.sin φ := by
      by_cases hq0_pos : 0 < q 0
      · let φ := Real.arctan (q 1 / q 0)
        have hden : Real.sqrt (1 + (q 1 / q 0) ^ 2) = ρ / q 0 := by
          have hrw : 1 + (q 1 / q 0) ^ 2 = ρ ^ 2 / (q 0) ^ 2 := by
            rw [hρ_sq]; field_simp [hq0_pos.ne']
          rw [hrw, Real.sqrt_div (sq_nonneg ρ), Real.sqrt_sq hρ_pos.le, Real.sqrt_sq hq0_pos.le]
        refine ⟨φ, ?_, ?_⟩
        · dsimp only [φ]; rw [Real.cos_arctan, hden]; field_simp [hq0_pos.ne', hρ_pos.ne']
        · dsimp only [φ]; rw [Real.sin_arctan, hden]; field_simp [hq0_pos.ne', hρ_pos.ne']
      · by_cases hq0_neg : q 0 < 0
        · let φ := Real.arctan (q 1 / q 0) + Real.pi
          have hmq0 : 0 < -q 0 := neg_pos.mpr hq0_neg
          have hden : Real.sqrt (1 + (q 1 / q 0) ^ 2) = ρ / (-q 0) := by
            have hrw : 1 + (q 1 / q 0) ^ 2 = ρ ^ 2 / (-q 0) ^ 2 := by
              rw [hρ_sq]; field_simp [hq0_neg.ne]
            rw [hrw, Real.sqrt_div (sq_nonneg ρ), Real.sqrt_sq hρ_pos.le, Real.sqrt_sq hmq0.le]
          refine ⟨φ, ?_, ?_⟩
          · dsimp only [φ]; rw [Real.cos_add_pi, Real.cos_arctan, hden]
            field_simp [hq0_neg.ne, hmq0.ne', hρ_pos.ne']
          · dsimp only [φ]; rw [Real.sin_add_pi, Real.sin_arctan, hden]
            field_simp [hq0_neg.ne, hmq0.ne', hρ_pos.ne']
        · have hq0_zero : q 0 = 0 := le_antisymm (not_lt.mp hq0_pos) (not_lt.mp hq0_neg)
          have hq1_sq : (q 1) ^ 2 = ρ ^ 2 := by rw [hρ_sq, hq0_zero]; ring
          by_cases hq1_nn : 0 ≤ q 1
          · have hq1_eq : q 1 = ρ := by nlinarith only [hq1_sq, hq1_nn, hρ_pos]
            refine ⟨Real.pi / 2, ?_, ?_⟩
            · rw [hq0_zero, Real.cos_pi_div_two, mul_zero]
            · rw [hq1_eq, Real.sin_pi_div_two, mul_one]
          · push Not at hq1_nn
            have hq1_eq : q 1 = -ρ := by nlinarith only [hq1_sq, hq1_nn, hρ_pos]
            refine ⟨-(Real.pi / 2), ?_, ?_⟩
            · rw [hq0_zero, Real.cos_neg, Real.cos_pi_div_two, mul_zero]
            · rw [hq1_eq, Real.sin_neg, Real.sin_pi_div_two]; ring
    rcases hex_φ with ⟨φ, hq0_eq, hq1_eq⟩
    have hq_sph : sphereChart2 (q 2) φ = q := by
      ext i; fin_cases i
      · simp [sphereChart2, ρ, hq0_eq]
      · simp [sphereChart2, ρ, hq1_eq]
      · simp [sphereChart2]
    let w : Vec4 := mkVec4 (z 0) (modelShellRfn4 z) (q 2) φ
    have hw_B : w ∈ modelNonpoleBox4 r₀ := ⟨abs_lt.mp hz, hy⟩
    refine ⟨w, hw_B, ?_⟩
    unfold modelNonpoleChart4
    dsimp only [w]
    simp only [mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three]
    rw [hq_sph]
    have h2r : (2 + modelShellRfn4 z) • q = spatialVec3 z := by
      unfold modelShellRfn4
      have h1 : 2 + (shellRadius4 z - 2) = shellRadius4 z := by ring
      rw [h1]
      dsimp only [q, radProjS2, shellRadius4]
      have hRn : ‖spatialVec3 z‖ ≠ 0 := norm_ne_zero_iff.mpr hnz
      rw [smul_smul, mul_inv_cancel₀ hRn, one_smul]
    rw [h2r, mkShell4_spatialVec3]
  · intro w hw
    dsimp only
    have hcoord_d : ∀ μ : Fin 4, DifferentiableAt ℝ (fun u => modelNonpoleChart4 u μ) w := fun μ =>
      (((EuclideanSpace.proj (𝕜 := ℝ) μ).contDiff.comp_contDiffOn hchart.1).contDiffAt
        (hOpenB.mem_nhds hw)).differentiableAt (by simp)
    have hproj_eq : radProjS2 (spatialVec3 (modelNonpoleChart4 w)) = sphereChart2 (w 2) (w 3) :=
      (hchart.2.2 w hw).2.1
    have hΓ_ne : modelShellGamma4 a₀ (modelNonpoleChart4 w) ≠ 0 := by
      have hnz := (modelShellCollar4_radius_bounds hr₀_le (hchart.2.1 hw)).2.2.1
      have hb := (modelShellGamma4_bounds _ha₀ hnz).1
      have hp : 0 < a₀ ^ 2 := sq_pos_of_pos _ha₀
      linarith
    have hbv := add_smul_basisVec4_coord w
    refine ⟨?_, ?_, ?_⟩
    · refine forall_fin4 ?_ ?_ ?_ ?_ <;> apply pderiv4_eq_of_hasDerivAt_line 0 (hcoord_d _)
      · have hfn : (fun t : ℝ => modelNonpoleChart4 (w + t • basisVec4 0) 0) =
            fun t => w 0 + t := by ext t; simp [modelNonpoleChart4, basisVec4]
        rw [hfn]; simpa [modelShellT4, basisVec4] using
          (hasDerivAt_const (0 : ℝ) (w 0)).fun_add (hasDerivAt_id 0)
      · have hfn : (fun t : ℝ => modelNonpoleChart4 (w + t • basisVec4 0) 1) =
            fun _ => modelNonpoleChart4 w 1 := by ext t; simp [modelNonpoleChart4, basisVec4]
        rw [hfn]; simpa [modelShellT4, basisVec4, EuclideanSpace.single] using
          hasDerivAt_const (0 : ℝ) (modelNonpoleChart4 w 1)
      · have hfn : (fun t : ℝ => modelNonpoleChart4 (w + t • basisVec4 0) 2) =
            fun _ => modelNonpoleChart4 w 2 := by ext t; simp [modelNonpoleChart4, basisVec4]
        rw [hfn]; simpa [modelShellT4, basisVec4, EuclideanSpace.single] using
          hasDerivAt_const (0 : ℝ) (modelNonpoleChart4 w 2)
      · have hfn : (fun t : ℝ => modelNonpoleChart4 (w + t • basisVec4 0) 3) =
            fun _ => modelNonpoleChart4 w 3 := by ext t; simp [modelNonpoleChart4, basisVec4]
        rw [hfn]; simpa [modelShellT4, basisVec4, EuclideanSpace.single] using
          hasDerivAt_const (0 : ℝ) (modelNonpoleChart4 w 3)
    · have hrhs : ∀ μ : Fin 4, modelShellGamma4 a₀ (modelNonpoleChart4 w) *
          modelShellL04 a₀ (modelNonpoleChart4 w) μ =
          mkShell4 0 (sphereChart2 (w 2) (w 3)) μ := by
        intro μ; unfold modelShellL04
        rw [hproj_eq, PiLp.smul_apply, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hΓ_ne, one_mul]
      simp_rw [hrhs]
      refine forall_fin4 ?_ ?_ ?_ ?_ <;> apply pderiv4_eq_of_hasDerivAt_line 1 (hcoord_d _)
      · have hfn : (fun t : ℝ => modelNonpoleChart4 (w + t • basisVec4 1) 0) =
            fun _ => w 0 := by ext t; simp [modelNonpoleChart4, basisVec4]
        rw [hfn]; simpa [mkShell4] using hasDerivAt_const (0 : ℝ) (w 0)
      · have hfn : (fun t : ℝ => modelNonpoleChart4 (w + t • basisVec4 1) 1) =
            fun t => (2 + w 1 + t) * sphereChart2 (w 2) (w 3) 0 := by
          ext t
          have h11 : (w + t • basisVec4 1) 1 = w 1 + t := by rw [hbv]; simp
          have h21 : (w + t • basisVec4 1) 2 = w 2 := by rw [hbv]; simp
          have h31 : (w + t • basisVec4 1) 3 = w 3 := by rw [hbv]; simp
          simp only [modelNonpoleChart4, mkShell4_one, PiLp.smul_apply, smul_eq_mul, h11, h21, h31]
          ring
        rw [hfn]
        have h1 := ((hasDerivAt_const (0 : ℝ) (2 + w 1)).fun_add (hasDerivAt_id 0)).mul_const
          (sphereChart2 (w 2) (w 3) 0)
        simpa [mkShell4] using h1
      · have hfn : (fun t : ℝ => modelNonpoleChart4 (w + t • basisVec4 1) 2) =
            fun t => (2 + w 1 + t) * sphereChart2 (w 2) (w 3) 1 := by
          ext t
          have h11 : (w + t • basisVec4 1) 1 = w 1 + t := by rw [hbv]; simp
          have h21 : (w + t • basisVec4 1) 2 = w 2 := by rw [hbv]; simp
          have h31 : (w + t • basisVec4 1) 3 = w 3 := by rw [hbv]; simp
          simp only [modelNonpoleChart4, mkShell4_two, PiLp.smul_apply, smul_eq_mul, h11, h21, h31]
          ring
        rw [hfn]
        have h1 := ((hasDerivAt_const (0 : ℝ) (2 + w 1)).fun_add (hasDerivAt_id 0)).mul_const
          (sphereChart2 (w 2) (w 3) 1)
        simpa [mkShell4] using h1
      · have hfn : (fun t : ℝ => modelNonpoleChart4 (w + t • basisVec4 1) 3) =
            fun t => (2 + w 1 + t) * sphereChart2 (w 2) (w 3) 2 := by
          ext t
          have h11 : (w + t • basisVec4 1) 1 = w 1 + t := by rw [hbv]; simp
          have h21 : (w + t • basisVec4 1) 2 = w 2 := by rw [hbv]; simp
          have h31 : (w + t • basisVec4 1) 3 = w 3 := by rw [hbv]; simp
          simp only [modelNonpoleChart4, mkShell4_three, PiLp.smul_apply, smul_eq_mul, h11, h21, h31]
          ring
        rw [hfn]
        have h1 := ((hasDerivAt_const (0 : ℝ) (2 + w 1)).fun_add (hasDerivAt_id 0)).mul_const
          (sphereChart2 (w 2) (w 3) 2)
        simpa [mkShell4] using h1
    · refine forall_fin4 ?_ ?_ ?_ ?_ <;> apply pderiv4_eq_of_hasDerivAt_line 3 (hcoord_d _)
      · have hfn : (fun t : ℝ => modelNonpoleChart4 (w + t • basisVec4 3) 0) =
            fun _ => w 0 := by ext t; simp [modelNonpoleChart4, basisVec4]
        rw [hfn]; simpa [modelShellZ4] using hasDerivAt_const (0 : ℝ) (w 0)
      · have hfn : (fun t : ℝ => modelNonpoleChart4 (w + t • basisVec4 3) 1) =
            fun t => ((2 + w 1) * Real.sqrt (1 - (w 2) ^ 2)) * Real.cos (w 3 + t) := by
          ext t
          simp only [modelNonpoleChart4, mkShell4_one, sphereChart2, mkVec3_zero,
            PiLp.smul_apply, smul_eq_mul, hbv]
          norm_num; ring
        rw [hfn]
        have hc := (Real.hasDerivAt_cos (w 3 + 0)).comp (0 : ℝ)
          ((hasDerivAt_const (0 : ℝ) (w 3)).fun_add (hasDerivAt_id 0))
        have h1 := hc.const_mul ((2 + w 1) * Real.sqrt (1 - (w 2) ^ 2))
        have hv : ((2 + w 1) * Real.sqrt (1 - (w 2) ^ 2)) * (-Real.sin (w 3 + 0) * (0 + 1)) =
            modelShellZ4 (modelNonpoleChart4 w) 1 := by
          rw [add_zero]
          simp only [modelShellZ4, mkVec4_one, modelNonpoleChart4, mkShell4_two,
            sphereChart2, mkVec3_one, PiLp.smul_apply, smul_eq_mul]
          ring
        rwa [hv] at h1
      · have hfn : (fun t : ℝ => modelNonpoleChart4 (w + t • basisVec4 3) 2) =
            fun t => ((2 + w 1) * Real.sqrt (1 - (w 2) ^ 2)) * Real.sin (w 3 + t) := by
          ext t
          simp only [modelNonpoleChart4, mkShell4_two, sphereChart2, mkVec3_one,
            PiLp.smul_apply, smul_eq_mul, hbv]
          norm_num; ring
        rw [hfn]
        have hc := (Real.hasDerivAt_sin (w 3 + 0)).comp (0 : ℝ)
          ((hasDerivAt_const (0 : ℝ) (w 3)).fun_add (hasDerivAt_id 0))
        have h1 := hc.const_mul ((2 + w 1) * Real.sqrt (1 - (w 2) ^ 2))
        have hv : ((2 + w 1) * Real.sqrt (1 - (w 2) ^ 2)) * (Real.cos (w 3 + 0) * (0 + 1)) =
            modelShellZ4 (modelNonpoleChart4 w) 2 := by
          rw [add_zero]
          simp only [modelShellZ4, mkVec4_two, modelNonpoleChart4, mkShell4_one,
            sphereChart2, mkVec3_zero, PiLp.smul_apply, smul_eq_mul]
          ring
        rwa [hv] at h1
      · have hfn : (fun t : ℝ => modelNonpoleChart4 (w + t • basisVec4 3) 3) =
            fun _ => (2 + w 1) * w 2 := by
          ext t; simp [modelNonpoleChart4, sphereChart2, basisVec4]
        rw [hfn]; simpa [modelShellZ4] using hasDerivAt_const (0 : ℝ) ((2 + w 1) * w 2)

/-- Explicit `4 × 4` Jacobian matrix of `modelToAffineChart4 a₀ Ω_rot` at `w`. -/
def modelToAffineJacMat4 (a₀ Ω_rot : ℝ) (w : Vec4) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0, 0, 0;
     0, a₀ ^ 2 * (1 + (w 2) ^ 2), 2 * a₀ ^ 2 * w 2 * w 1, 0;
     0, 0, 1, 0;
     Ω_rot, 0, 0, 1]

/-- Explicit `4 × 4` inverse Jacobian matrix of `modelToAffineChart4 a₀ Ω_rot` at `w`. -/
def modelToAffineInvJacMat4 (a₀ Ω_rot : ℝ) (w : Vec4) : Matrix (Fin 4) (Fin 4) ℝ :=
  let Γ := a₀ ^ 2 * (1 + (w 2) ^ 2)
  !![1, 0, 0, 0;
     0, Γ⁻¹, -(2 * a₀ ^ 2 * w 2 * w 1) / Γ, 0;
     0, 0, 1, 0;
     -Ω_rot, 0, 0, 1]

private lemma modelToAffineJacMat4_det (a₀ Ω_rot : ℝ) (w : Vec4) :
    (modelToAffineJacMat4 a₀ Ω_rot w).det = a₀ ^ 2 * (1 + (w 2) ^ 2) := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply]
  simp [modelToAffineJacMat4, Fin.succAbove]

private lemma modelToAffineJacMat4_mul_inv {a₀ Ω_rot : ℝ} {w : Vec4}
    (ha₀ : a₀ ≠ 0) (h1y : 1 + (w 2) ^ 2 ≠ 0) :
    modelToAffineJacMat4 a₀ Ω_rot w * modelToAffineInvJacMat4 a₀ Ω_rot w = 1 := by
  have ha₀2 : a₀ ^ 2 ≠ 0 := pow_ne_zero 2 ha₀
  ext i j
  revert i j
  refine forall_fin4 (forall_fin4 ?_ ?_ ?_ ?_) (forall_fin4 ?_ ?_ ?_ ?_)
    (forall_fin4 ?_ ?_ ?_ ?_) (forall_fin4 ?_ ?_ ?_ ?_) <;>
    (rw [Matrix.mul_apply, Fin.sum_univ_four];
     simp only [modelToAffineJacMat4, modelToAffineInvJacMat4,
       Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
       Matrix.cons_val_fin_one, Matrix.empty_val', Matrix.one_apply];
     norm_num;
     try field_simp [ha₀, ha₀2, h1y]
     try ring)

lemma modelToAffineChart4_properties {r₀ r_aff0 a₀ Ω_rot : ℝ}
    (ha₀ : 0 < a₀) (hr₀_aff : 2 * a₀ ^ 2 * r₀ ≤ r_aff0) :
    ContDiff ℝ (⊤ : ℕ∞) (modelToAffineChart4 a₀ Ω_rot) ∧
    MapsTo (modelToAffineChart4 a₀ Ω_rot) (modelNonpoleBox4 r₀) (affineGncBox4 r_aff0) ∧
    (∀ w : Vec4,
      jacobianMat4 (modelToAffineChart4 a₀ Ω_rot) w = modelToAffineJacMat4 a₀ Ω_rot w ∧
      (jacobianMat4 (modelToAffineChart4 a₀ Ω_rot) w).det = a₀ ^ 2 * (1 + (w 2) ^ 2) ∧
      (jacobianMat4 (modelToAffineChart4 a₀ Ω_rot) w).det ≠ 0 ∧
      (jacobianMat4 (modelToAffineChart4 a₀ Ω_rot) w)⁻¹ =
        modelToAffineInvJacMat4 a₀ Ω_rot w) := by
  have hsm : ContDiff ℝ (⊤ : ℕ∞) (modelToAffineChart4 a₀ Ω_rot) := by
    have heq : modelToAffineChart4 a₀ Ω_rot = fun w : Vec4 =>
        (w 0) • basisVec4 0 +
        (a₀ ^ 2 * (1 + (w 2) ^ 2) * w 1) • basisVec4 1 +
        (w 2) • basisVec4 2 +
        (w 3 + Ω_rot * w 0) • basisVec4 3 := by
      ext w μ; fin_cases μ <;> simp [modelToAffineChart4, mkVec4, basisVec4]
    rw [heq]
    have p0 : ContDiff ℝ (⊤ : ℕ∞) (fun w : Vec4 => w 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff
    have p1 : ContDiff ℝ (⊤ : ℕ∞) (fun w : Vec4 => w 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff
    have p2 : ContDiff ℝ (⊤ : ℕ∞) (fun w : Vec4 => w 2) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff
    have p3 : ContDiff ℝ (⊤ : ℕ∞) (fun w : Vec4 => w 3) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff
    exact ((((p0.smul contDiff_const).add
      (((contDiff_const.mul (contDiff_const.add (p2.pow 2))).mul p1).smul
        contDiff_const)).add (p2.smul contDiff_const)).add
      ((p3.add (contDiff_const.mul p0)).smul contDiff_const))
  have hmaps : MapsTo (modelToAffineChart4 a₀ Ω_rot)
      (modelNonpoleBox4 r₀) (affineGncBox4 r_aff0) := by
    intro w hw
    have hy2_lt : (w 2) ^ 2 < 1 := by nlinarith only [hw.2.1, hw.2.2]
    have hΓ_pos : 0 < a₀ ^ 2 * (1 + (w 2) ^ 2) := by positivity
    have hΓ_le : a₀ ^ 2 * (1 + (w 2) ^ 2) ≤ 2 * a₀ ^ 2 := by
      nlinarith only [sq_pos_of_pos ha₀, hy2_lt]
    have hr_abs : |w 1| < r₀ := abs_lt.mpr hw.1
    have h1_abs : |a₀ ^ 2 * (1 + (w 2) ^ 2) * w 1| < r_aff0 := by
      rw [abs_mul, abs_of_pos hΓ_pos]
      calc a₀ ^ 2 * (1 + (w 2) ^ 2) * |w 1|
          < (2 * a₀ ^ 2) * r₀ := by
            nlinarith only [hΓ_pos, hΓ_le, abs_nonneg (w 1), hr_abs, sq_pos_of_pos ha₀]
        _ ≤ r_aff0 := hr₀_aff
    exact ⟨abs_lt.mp h1_abs, hw.2⟩
  refine ⟨hsm, hmaps, fun w => ?_⟩
  have hcoord_d : ∀ μ : Fin 4, DifferentiableAt ℝ (fun u => modelToAffineChart4 a₀ Ω_rot u μ) w :=
    fun μ => (((EuclideanSpace.proj (𝕜 := ℝ) μ).contDiff.comp hsm).differentiable
      (by simp)).differentiableAt
  have hbv := add_smul_basisVec4_coord w
  have hJ : jacobianMat4 (modelToAffineChart4 a₀ Ω_rot) w = modelToAffineJacMat4 a₀ Ω_rot w := by
    ext μ ν
    revert μ ν
    refine forall_fin4 (forall_fin4 ?_ ?_ ?_ ?_) (forall_fin4 ?_ ?_ ?_ ?_)
      (forall_fin4 ?_ ?_ ?_ ?_) (forall_fin4 ?_ ?_ ?_ ?_) <;>
      (apply pderiv4_eq_of_hasDerivAt_line _ (hcoord_d _);
       simp only [modelToAffineChart4, modelToAffineJacMat4, mkVec4_zero, mkVec4_one,
         mkVec4_two, mkVec4_three, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
         Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.empty_val'])
    · have hfn : (fun t : ℝ => (w + t • basisVec4 0) 0) = fun t => w 0 + t := by
        ext t; simp [basisVec4]
      rw [hfn]; simpa using (hasDerivAt_const (0 : ℝ) (w 0)).fun_add (hasDerivAt_id 0)
    · have hfn : (fun t : ℝ => (w + t • basisVec4 1) 0) = fun _ => w 0 := by
        ext t; simp [basisVec4, EuclideanSpace.single]
      rw [hfn]; exact hasDerivAt_const 0 _
    · have hfn : (fun t : ℝ => (w + t • basisVec4 2) 0) = fun _ => w 0 := by
        ext t; simp [basisVec4, EuclideanSpace.single]
      rw [hfn]; exact hasDerivAt_const 0 _
    · have hfn : (fun t : ℝ => (w + t • basisVec4 3) 0) = fun _ => w 0 := by
        ext t; simp [basisVec4, EuclideanSpace.single]
      rw [hfn]; exact hasDerivAt_const 0 _
    · have hfn : (fun t : ℝ => a₀ ^ 2 * (1 + ((w + t • basisVec4 0) 2) ^ 2) *
          (w + t • basisVec4 0) 1) = fun _ => a₀ ^ 2 * (1 + (w 2) ^ 2) * w 1 := by
        ext t; simp [basisVec4, EuclideanSpace.single]
      rw [hfn]; exact hasDerivAt_const 0 _
    · have hfn : (fun t : ℝ => a₀ ^ 2 * (1 + ((w + t • basisVec4 1) 2) ^ 2) *
          (w + t • basisVec4 1) 1) = fun t => (a₀ ^ 2 * (1 + (w 2) ^ 2)) * (w 1 + t) := by
        ext t; simp [basisVec4, EuclideanSpace.single]
      rw [hfn]
      simpa using ((hasDerivAt_const (0 : ℝ) (w 1)).fun_add (hasDerivAt_id 0)).const_mul
        (a₀ ^ 2 * (1 + (w 2) ^ 2))
    · have hfn : (fun t : ℝ => a₀ ^ 2 * (1 + ((w + t • basisVec4 2) 2) ^ 2) *
          (w + t • basisVec4 2) 1) =
          fun t => (a₀ ^ 2 * w 1) * (1 + (w 2 + t) ^ 2) := by
        ext t
        simp only [hbv]
        norm_num; ring
      rw [hfn]
      have h1 := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add
        (((hasDerivAt_const (0 : ℝ) (w 2)).fun_add (hasDerivAt_id 0)).fun_pow 2)
      have h2 := h1.const_mul (a₀ ^ 2 * w 1)
      have hv : (a₀ ^ 2 * w 1) * (0 + (2 : ℕ) * (w 2 + id (0 : ℝ)) ^ (2 - 1) * (0 + 1)) =
          2 * a₀ ^ 2 * w 2 * w 1 := by dsimp; ring
      rwa [hv] at h2
    · have hfn : (fun t : ℝ => a₀ ^ 2 * (1 + ((w + t • basisVec4 3) 2) ^ 2) *
          (w + t • basisVec4 3) 1) = fun _ => a₀ ^ 2 * (1 + (w 2) ^ 2) * w 1 := by
        ext t; simp [basisVec4, EuclideanSpace.single]
      rw [hfn]; exact hasDerivAt_const 0 _
    · have hfn : (fun t : ℝ => (w + t • basisVec4 0) 2) = fun _ => w 2 := by
        ext t; simp [basisVec4, EuclideanSpace.single]
      rw [hfn]; exact hasDerivAt_const 0 _
    · have hfn : (fun t : ℝ => (w + t • basisVec4 1) 2) = fun _ => w 2 := by
        ext t; simp [basisVec4, EuclideanSpace.single]
      rw [hfn]; exact hasDerivAt_const 0 _
    · have hfn : (fun t : ℝ => (w + t • basisVec4 2) 2) = fun t => w 2 + t := by
        ext t; simp [basisVec4]
      rw [hfn]; simpa using (hasDerivAt_const (0 : ℝ) (w 2)).fun_add (hasDerivAt_id 0)
    · have hfn : (fun t : ℝ => (w + t • basisVec4 3) 2) = fun _ => w 2 := by
        ext t; simp [basisVec4, EuclideanSpace.single]
      rw [hfn]; exact hasDerivAt_const 0 _
    · have hfn : (fun t : ℝ => (w + t • basisVec4 0) 3 + Ω_rot * (w + t • basisVec4 0) 0) =
          fun t => (w 3 + Ω_rot * w 0) + t * Ω_rot := by
        ext t
        simp only [hbv]
        norm_num; ring
      rw [hfn]
      simpa using (hasDerivAt_const (0 : ℝ) (w 3 + Ω_rot * w 0)).fun_add
        ((hasDerivAt_id 0).mul_const Ω_rot)
    · have hfn : (fun t : ℝ => (w + t • basisVec4 1) 3 + Ω_rot * (w + t • basisVec4 1) 0) =
          fun _ => w 3 + Ω_rot * w 0 := by
        ext t; simp [basisVec4, EuclideanSpace.single]
      rw [hfn]; exact hasDerivAt_const 0 _
    · have hfn : (fun t : ℝ => (w + t • basisVec4 2) 3 + Ω_rot * (w + t • basisVec4 2) 0) =
          fun _ => w 3 + Ω_rot * w 0 := by
        ext t; simp [basisVec4, EuclideanSpace.single]
      rw [hfn]; exact hasDerivAt_const 0 _
    · have hfn : (fun t : ℝ => (w + t • basisVec4 3) 3 + Ω_rot * (w + t • basisVec4 3) 0) =
          fun t => (w 3 + Ω_rot * w 0) + t := by
        ext t
        simp only [hbv]
        norm_num; ring
      rw [hfn]; simpa using (hasDerivAt_const (0 : ℝ) (w 3 + Ω_rot * w 0)).fun_add
        (hasDerivAt_id 0)
  have hΓ_pos : 0 < a₀ ^ 2 * (1 + (w 2) ^ 2) := by positivity
  have hdet : (modelToAffineJacMat4 a₀ Ω_rot w).det = a₀ ^ 2 * (1 + (w 2) ^ 2) :=
    modelToAffineJacMat4_det a₀ Ω_rot w
  have hdet_ne : (modelToAffineJacMat4 a₀ Ω_rot w).det ≠ 0 := by
    rw [hdet]; exact hΓ_pos.ne'
  have h1y_pos : 0 < 1 + (w 2) ^ 2 := by positivity
  have hmul := modelToAffineJacMat4_mul_inv (Ω_rot := Ω_rot) ha₀.ne' h1y_pos.ne'
  let M := modelToAffineJacMat4 a₀ Ω_rot w
  let N := modelToAffineInvJacMat4 a₀ Ω_rot w
  have hinv : M⁻¹ = N := by
    calc M⁻¹ = M⁻¹ * (M * N) := by rw [hmul, Matrix.mul_one]
      _ = (M⁻¹ * M) * N := (Matrix.mul_assoc _ _ _).symm
      _ = 1 * N := by rw [M.nonsing_inv_mul (isUnit_iff_ne_zero.mpr hdet_ne)]
      _ = N := Matrix.one_mul N
  rw [hJ]
  exact ⟨rfl, hdet, hdet_ne, hinv⟩

lemma modelShellMap4_properties
    {ΦT : ℝ → Vec4 → Vec4} {Ω : Set Vec4}
    {Φ_tilde : ℝ → Vec3 → Vec3} {m : ℝ → Vec3}
    {Ψ_aff : ℝ → Vec3 → Vec4} {s_of_y : ℝ → ℝ}
    {p_minus p_plus : Vec3} {r_aff0 a₀ Ω_rot L_mer r₀ : ℝ}
    (ha₀ : 0 < a₀) (hr0_pos : 0 < r_aff0)
    (hr₀_pos : 0 < r₀) (hr₀_le_half : r₀ ≤ 1 / 2)
    (hr₀_le_fn : r₀ ≤ r_aff0 / (3 * a₀ ^ 2))
    (hΦT_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry ΦT) ((Set.univ : Set ℝ) ×ˢ Ω))
    (hΦT_maps : ∀ s : ℝ, MapsTo (ΦT s) Ω Ω)
    (hΦT_zero : ∀ x ∈ Ω, ΦT 0 x = x)
    (hΦT_add : ∀ s₁ s₂ : ℝ, ∀ x ∈ Ω, ΦT (s₁ + s₂) x = ΦT s₁ (ΦT s₂ x))
    (hΨ_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry Ψ_aff) (Ioo (-r_aff0) r_aff0 ×ˢ shellO_S2))
    (hΨ_Ω : ∀ r ∈ Ioo (-r_aff0) r_aff0, ∀ x ∈ shellO_S2, Ψ_aff r x ∈ Ω)
    (hΦ_add_2pi : ∀ θ : ℝ, ∀ q ∈ shellO_S2, Φ_tilde (θ + 2 * Real.pi) q = Φ_tilde θ q)
    (hΦ_poles : ∀ θ : ℝ, Φ_tilde θ p_minus = p_minus ∧ Φ_tilde θ p_plus = p_plus)
    (hm_S2 : ∀ s : ℝ, m s ∈ unitSphere2)
    (hm_0 : m 0 = p_minus) (hm_L : m L_mer = p_plus)
    (hs_neg1 : s_of_y (-1) = 0) (hs_pos1 : s_of_y 1 = L_mer)
    (hσ_sm : ContDiffOn ℝ (⊤ : ℕ∞) (nhekSphereMap3 Φ_tilde m s_of_y p_minus p_plus) shellO_S2)
    (hσ_S2 : ∀ x ∈ shellO_S2, nhekSphereMap3 Φ_tilde m s_of_y p_minus p_plus x ∈ unitSphere2) :
    let σ_S2 := nhekSphereMap3 Φ_tilde m s_of_y p_minus p_plus
    let Ψ₀ := nhekBoostedGeodesicMap4 Ψ_aff σ_S2 a₀
    let Ξ_shell := modelShellMap4 ΦT Ψ₀
    let Ξ_aff := corotAffineMap4 ΦT Ψ_aff Φ_tilde m s_of_y Ω_rot
    ContDiffOn ℝ (⊤ : ℕ∞) Ξ_shell (modelShellCollar4 r₀) ∧
    MapsTo Ξ_shell (modelShellCollar4 r₀) Ω ∧
    (∀ s : ℝ, ∀ z ∈ modelShellCollar4 r₀,
      Ξ_shell (modelShellFlowT4 s z) = ΦT s (Ξ_shell z)) ∧
    (∀ r ∈ Ioo (-r₀) r₀, ∀ x ∈ shellO_S2,
      Ξ_shell (modelShellPsi04 r x) = Ψ₀ r x) ∧
    (∀ w ∈ modelNonpoleBox4 r₀,
      Ξ_shell (modelNonpoleChart4 w) = Ξ_aff (modelToAffineChart4 a₀ Ω_rot w)) := by
  intro σ_S2 Ψ₀ Ξ_shell Ξ_aff
  let r_fn0 := r_aff0 / (3 * a₀ ^ 2)
  have hchart := nhekSphereMap3_sphereChart2 hΦ_add_2pi hΦ_poles hm_S2 hm_0 hm_L hs_neg1 hs_pos1
  have hscale_mem : ∀ r ∈ Ioo (-r_fn0) r_fn0, ∀ x ∈ shellO_S2,
      nhekBoostScale3 a₀ x * r ∈ Ioo (-r_aff0) r_aff0 ∧ Ψ₀ r x ∈ Ω := by
    intro r hr x hx
    have hnz : x ≠ 0 := by
      intro h0; have h1 : (1 / 2 : ℝ) < ‖x‖ := hx.1; rw [h0, norm_zero] at h1; norm_num at h1
    have hq_S2 : radProjS2 x ∈ unitSphere2 := radProjS2_mem_unitSphere2 hnz
    have hsq : (radProjS2 x 2) ^ 2 ≤ 1 := by
      have h1 : ‖radProjS2 x‖ ^ 2 = 1 := by have hq1 : ‖radProjS2 x‖ = 1 := hq_S2; rw [hq1]; norm_num
      rw [PiLp.norm_sq_eq_of_L2] at h1
      simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] at h1
      nlinarith only [h1, sq_nonneg (radProjS2 x 0), sq_nonneg (radProjS2 x 1)]
    have hΓ_pos : 0 < nhekBoostScale3 a₀ x := by unfold nhekBoostScale3; positivity
    have hΓ_le : nhekBoostScale3 a₀ x ≤ 2 * a₀ ^ 2 := by
      unfold nhekBoostScale3; nlinarith only [sq_pos_of_pos ha₀, hsq]
    have hr_abs : |r| < r_fn0 := abs_lt.mpr hr
    have hmul_abs : |nhekBoostScale3 a₀ x * r| < r_aff0 := by
      rw [abs_mul, abs_of_pos hΓ_pos]
      calc nhekBoostScale3 a₀ x * |r|
          ≤ (2 * a₀ ^ 2) * |r| := mul_le_mul_of_nonneg_right hΓ_le (abs_nonneg r)
        _ < (2 * a₀ ^ 2) * (r_aff0 / (3 * a₀ ^ 2)) :=
            mul_lt_mul_of_pos_left hr_abs (by positivity)
        _ = (2 / 3 : ℝ) * r_aff0 := by field_simp [ha₀.ne']
        _ < r_aff0 := by linarith
    have hmem_aff : nhekBoostScale3 a₀ x * r ∈ Ioo (-r_aff0) r_aff0 := abs_lt.mp hmul_abs
    exact ⟨hmem_aff, hΨ_Ω _ hmem_aff _ (unitSphere2_subset_shellO_S2 (hσ_S2 x hx))⟩
  have hΨ₀_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry Ψ₀) (Ioo (-r_fn0) r_fn0 ×ˢ shellO_S2) := by
    have hnz_sh : ∀ x ∈ shellO_S2, x ≠ 0 := by
      intro x hx h0; have h1 : (1 / 2 : ℝ) < ‖x‖ := hx.1; rw [h0, norm_zero] at h1; norm_num at h1
    have hproj_sm : ContDiffOn ℝ (⊤ : ℕ∞) radProjS2 shellO_S2 := contDiffOn_radProjS2 hnz_sh
    have hΓ_sm : ContDiffOn ℝ (⊤ : ℕ∞) (nhekBoostScale3 a₀) shellO_S2 :=
      contDiffOn_const.mul (contDiffOn_const.add
        (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp_contDiffOn hproj_sm).pow 2))
    let dom := Ioo (-r_fn0) r_fn0 ×ˢ shellO_S2
    have harg1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 => nhekBoostScale3 a₀ p.2 * p.1) dom :=
      (hΓ_sm.comp contDiff_snd.contDiffOn fun _ hp => hp.2).mul contDiff_fst.contDiffOn
    have harg2 : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 => σ_S2 p.2) dom :=
      hσ_sm.comp contDiff_snd.contDiffOn fun _ hp => hp.2
    have hmaps_Ψ : MapsTo (fun p : ℝ × Vec3 => (nhekBoostScale3 a₀ p.2 * p.1, σ_S2 p.2)) dom
        (Ioo (-r_aff0) r_aff0 ×ˢ shellO_S2) := fun p hp =>
      ⟨(hscale_mem p.1 hp.1 p.2 hp.2).1, unitSphere2_subset_shellO_S2 (hσ_S2 p.2 hp.2)⟩
    have hraw := hΨ_sm.comp (harg1.prodMk harg2) hmaps_Ψ
    exact hraw.congr fun ⟨_, _⟩ _ => rfl
  let U := modelShellCollar4 r₀
  rcases contDiffOn_modelShell_fields hr₀_le_half ha₀ with ⟨hrf_sm, _, _, _⟩
  have hhalf_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Vec4 => (1 / 2 : ℝ) • spatialVec3 z) U :=
    (contDiffOn_const (c := (1 / 2 : ℝ))).smul contDiff_spatialVec3.contDiffOn
  have harg_Ψ₀ : MapsTo (fun z : Vec4 => (modelShellRfn4 z, (1 / 2 : ℝ) • spatialVec3 z)) U
      (Ioo (-r_fn0) r_fn0 ×ˢ shellO_S2) := by
    intro z hz
    have hrf_lt : |modelShellRfn4 z| < r_fn0 := lt_of_lt_of_le hz hr₀_le_fn
    exact ⟨abs_lt.mp hrf_lt, (modelShellCollar4_radius_bounds hr₀_le_half hz).2.2.2⟩
  have hbase_sm_raw := hΨ₀_sm.comp (hrf_sm.prodMk hhalf_sm) harg_Ψ₀
  have hbase_sm : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : Vec4 => Ψ₀ (modelShellRfn4 z) ((1 / 2 : ℝ) • spatialVec3 z)) U :=
    hbase_sm_raw.congr fun _ _ => rfl
  have hbase_Ω : ∀ z ∈ U, Ψ₀ (modelShellRfn4 z) ((1 / 2 : ℝ) • spatialVec3 z) ∈ Ω :=
    fun z hz => (hscale_mem _ (harg_Ψ₀ hz).1 _ (harg_Ψ₀ hz).2).2
  have hproj0_U : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Vec4 => z 0) U :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff.contDiffOn
  have harg_ΦT : MapsTo (fun z : Vec4 => (z 0, Ψ₀ (modelShellRfn4 z) ((1 / 2 : ℝ) • spatialVec3 z)))
      U ((Set.univ : Set ℝ) ×ˢ Ω) :=
    fun z hz => ⟨trivial, hbase_Ω z hz⟩
  have hΞ_sm_raw := hΦT_sm.comp (hproj0_U.prodMk hbase_sm) harg_ΦT
  have hΞ_sm : ContDiffOn ℝ (⊤ : ℕ∞) Ξ_shell U :=
    hΞ_sm_raw.congr fun _ _ => rfl
  have hΞ_maps : MapsTo Ξ_shell U Ω :=
    fun z hz => hΦT_maps (z 0) (hbase_Ω z hz)
  have hΨ₀_rad : ∀ r : ℝ, ∀ {x y : Vec3}, x ∈ shellO_S2 → y ∈ shellO_S2 →
      radProjS2 x = radProjS2 y → Ψ₀ r x = Ψ₀ r y := by
    intro r x y _ _ hpr
    dsimp only [Ψ₀, nhekBoostedGeodesicMap4, nhekBoostScale3, σ_S2, nhekSphereMap3]
    rw [hpr]
  refine ⟨hΞ_sm, hΞ_maps, ?_, ?_, ?_⟩
  · intro s z hz
    rcases modelShell_flow_and_invariance_properties r₀ a₀ with
      ⟨hspT, _, _, _, _, _, _, _, _, _, _, _, hrfT, _, _, _, _, _⟩
    dsimp only [Ξ_shell, modelShellMap4]
    have hz0 : modelShellFlowT4 s z 0 = s + z 0 := by
      have hb0 : (basisVec4 0 : Vec4) 0 = 1 := by simp [basisVec4, EuclideanSpace.single]
      simp only [modelShellFlowT4, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hb0, mul_one]
      ring
    rw [hz0, hrfT s z, hspT s z]
    exact hΦT_add s (z 0) _ (hbase_Ω z hz)
  · intro r hr x hx
    have hnz_x : x ≠ 0 := by
      intro h0; have h1 : (1 / 2 : ℝ) < ‖x‖ := hx.1; rw [h0, norm_zero] at h1; norm_num at h1
    have hq_S2 : radProjS2 x ∈ unitSphere2 := radProjS2_mem_unitSphere2 hnz_x
    have hpsi_props := modelShellPsi04_properties hr₀_pos hr₀_le_half ha₀
    have hmem_U : modelShellPsi04 r x ∈ U := hpsi_props.1 r hr x hx
    have hrf_eq : modelShellRfn4 (modelShellPsi04 r x) = r := hpsi_props.2.2.1 r hr x hx
    have h2r_pos : 0 < (2 + r) / 2 := by linarith [hr.1, hr₀_le_half]
    have hy_sh : (1 / 2 : ℝ) • spatialVec3 (modelShellPsi04 r x) ∈ shellO_S2 :=
      (modelShellCollar4_radius_bounds hr₀_le_half hmem_U).2.2.2
    have hpr_eq : radProjS2 ((1 / 2 : ℝ) • spatialVec3 (modelShellPsi04 r x)) = radProjS2 x := by
      unfold modelShellPsi04
      rw [spatialVec3_mkShell4, smul_smul]
      have hc : (1 / 2 : ℝ) * (2 + r) = (2 + r) / 2 := by ring
      rw [hc, radProjS2_smul_pos h2r_pos, radProjS2_eq_self hq_S2]
    dsimp only [Ξ_shell, modelShellMap4]
    rw [show modelShellPsi04 r x 0 = 0 from rfl, hrf_eq, hΨ₀_rad r hy_sh hx hpr_eq]
    have hr_fn0 : r ∈ Ioo (-r_fn0) r_fn0 :=
      ⟨by linarith [hr.1, hr₀_le_fn], by linarith [hr.2, hr₀_le_fn]⟩
    exact hΦT_zero _ (hscale_mem r hr_fn0 x hx).2
  · intro w hw
    have hnp := modelNonpoleChart4_properties hr₀_pos hr₀_le_half
    have hz_U : modelNonpoleChart4 w ∈ U := hnp.2.1 hw
    have hrf_w : modelShellRfn4 (modelNonpoleChart4 w) = w 1 := (hnp.2.2 w hw).1
    have hpr_w : radProjS2 ((1 / 2 : ℝ) • spatialVec3 (modelNonpoleChart4 w)) =
        sphereChart2 (w 2) (w 3) := by
      rw [radProjS2_smul_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      exact (hnp.2.2 w hw).2.1
    have hy_sh : (1 / 2 : ℝ) • spatialVec3 (modelNonpoleChart4 w) ∈ shellO_S2 :=
      (modelShellCollar4_radius_bounds hr₀_le_half hz_U).2.2.2
    have hsph_S2 : sphereChart2 (w 2) (w 3) ∈ unitSphere2 :=
      sphereChart2_mem_unitSphere2 (Ioo_subset_Icc_self hw.2) (w 3)
    have hsph_sh : sphereChart2 (w 2) (w 3) ∈ shellO_S2 :=
      unitSphere2_subset_shellO_S2 hsph_S2
    have hpr_sph : radProjS2 (sphereChart2 (w 2) (w 3)) = sphereChart2 (w 2) (w 3) :=
      radProjS2_eq_self hsph_S2
    dsimp only [Ξ_shell, modelShellMap4]
    rw [show modelNonpoleChart4 w 0 = w 0 from rfl, hrf_w,
        hΨ₀_rad (w 1) hy_sh hsph_sh (hpr_w.trans hpr_sph.symm)]
    dsimp only [Ψ₀, nhekBoostedGeodesicMap4, Ξ_aff, corotAffineMap4, modelToAffineChart4]
    simp only [mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three]
    have hΓ_sph : nhekBoostScale3 a₀ (sphereChart2 (w 2) (w 3)) =
        a₀ ^ 2 * (1 + (w 2) ^ 2) := by
      unfold nhekBoostScale3
      rw [hpr_sph]; simp [sphereChart2]
    have hsub : w 3 + Ω_rot * w 0 - Ω_rot * w 0 = w 3 := by ring
    dsimp only [σ_S2]
    rw [hΓ_sph, hsub, hchart (w 2) (Ioo_subset_Icc_self hw.2) (w 3)]

/-! ### 3. Local Pullback Invariance of `SatisfiesEinsteinVacuum4` and Nonsingular Model Shell Collar -/

/-- Pullback of a 4D Lorentzian matrix `M` of signature `(-, +, +, +)` by any invertible `4 × 4`
matrix `J` (`J.det ≠ 0`) preserves `IsLorentzianMatrix4`. -/
lemma isLorentzianMatrix4_pullback {M J : Matrix (Fin 4) (Fin 4) ℝ}
    (hLor : IsLorentzianMatrix4 M) (hdetJ : J.det ≠ 0) :
    IsLorentzianMatrix4 (J.transpose * M * J) := by
  have hunit : IsUnit J.det := isUnit_iff_ne_zero.mpr hdetJ
  have hJJi : J * J⁻¹ = 1 := Matrix.mul_nonsing_inv J hunit
  let linJinv : Vec4 → Vec4 := fun v =>
    (WithLp.equiv 2 (Fin 4 → ℝ)).symm fun a => ∑ μ : Fin 4, J⁻¹ a μ * v μ
  have hmulJ : ∀ v : Vec4, ∀ μ : Fin 4,
      (∑ a : Fin 4, J μ a * (linJinv v) a) = v μ := by
    intro v μ
    dsimp only [linJinv]
    simp only [WithLp.equiv_symm_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    calc (∑ ν : Fin 4, ∑ a : Fin 4, J μ a * (J⁻¹ a ν * v ν))
        = ∑ ν : Fin 4, (∑ a : Fin 4, J μ a * J⁻¹ a ν) * v ν := by
            refine Finset.sum_congr rfl fun ν _ => ?_
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun a _ => by ring
      _ = ∑ ν : Fin 4, (J * J⁻¹) μ ν * v ν := rfl
      _ = v μ := by rw [hJJi]; simp [Matrix.one_apply]
  have hquad_pb : ∀ v : Vec4, quadForm4 (J.transpose * M * J) (linJinv v) = quadForm4 M v := by
    intro v
    unfold quadForm4 bilinForm4
    have hentry : ∀ a b : Fin 4,
        (J.transpose * M * J) a b = ∑ μ : Fin 4, ∑ ν : Fin 4, J μ a * M μ ν * J ν b := by
      intro a b
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
    simp_rw [hentry]
    calc (∑ a : Fin 4, ∑ b : Fin 4,
            (∑ μ : Fin 4, ∑ ν : Fin 4, J μ a * M μ ν * J ν b) * (linJinv v) a * (linJinv v) b)
        = ∑ μ : Fin 4, ∑ ν : Fin 4,
            M μ ν * (∑ a : Fin 4, J μ a * (linJinv v) a) *
              (∑ b : Fin 4, J ν b * (linJinv v) b) := by
            simp only [Fin.sum_univ_four]; ring
      _ = ∑ μ : Fin 4, ∑ ν : Fin 4, M μ ν * v μ * v ν := by
            simp_rw [hmulJ v]
  have hlin_comb : ∀ (c₁ c₂ c₃ : ℝ) (e₁ e₂ e₃ : Vec4),
      c₁ • linJinv e₁ + c₂ • linJinv e₂ + c₃ • linJinv e₃ =
        linJinv (c₁ • e₁ + c₂ • e₂ + c₃ • e₃) := by
    intro c₁ c₂ c₃ e₁ e₂ e₃
    ext a
    dsimp only [linJinv]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, WithLp.equiv_symm_apply,
      Fin.sum_univ_four]
    ring
  refine {
    isSymm := by
      change (J.transpose * M * J).transpose = J.transpose * M * J
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      rw [hLor.isSymm.eq]
    det_neg := by
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
      have hJ2_pos : 0 < J.det ^ 2 := sq_pos_of_ne_zero hdetJ
      nlinarith only [hJ2_pos, hLor.det_neg]
    timelike_exists := by
      rcases hLor.timelike_exists with ⟨t, ht⟩
      exact ⟨linJinv t, by rw [hquad_pb t]; exact ht⟩
    spacelike3_exists := by
      rcases hLor.spacelike3_exists with ⟨e₁, e₂, e₃, hsp⟩
      refine ⟨linJinv e₁, linJinv e₂, linJinv e₃, fun c₁ c₂ c₃ hc => ?_⟩
      rw [hlin_comb, hquad_pb]
      exact hsp c₁ c₂ c₃ hc
  }

/-- Local `C^∞` immersion invariance of the 4D pure-vacuum Einstein equations `SatisfiesEinsteinVacuum4`. -/
theorem satisfiesEinsteinVacuum4_pullbackSym2_4
    {V Ω : Set Vec4} (hOpenV : IsOpen V)
    {Ξ : Vec4 → Vec4} (hΞ : ContDiffOn ℝ (⊤ : ℕ∞) Ξ V) (hMaps : MapsTo Ξ V Ω)
    (hdetJ : ∀ z ∈ V, (jacobianMat4 Ξ z).det ≠ 0)
    {g : Sym2Field4} (hVac : SatisfiesEinsteinVacuum4 g Ω) :
    SatisfiesEinsteinVacuum4 (pullbackSym2_4 Ξ g) V := by
  have hOpenΩ := hVac.isOpen_domain
  have hJ_sm := contDiffOn_jacobianMat4 hOpenV hΞ
  have hg_pb_sm : ∀ a b : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z => pullbackSym2_4 Ξ g z a b) V := by
    intro a b
    have hfn : (fun z => pullbackSym2_4 Ξ g z a b) =
        fun z => ∑ μ : Fin 4, ∑ ν : Fin 4,
          jacobianMat4 Ξ z μ a * g (Ξ z) μ ν * jacobianMat4 Ξ z ν b := by
      ext z; unfold pullbackSym2_4
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
    rw [hfn]
    exact ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ =>
      ((hJ_sm μ a).mul ((hVac.smooth μ ν).comp hΞ hMaps)).mul (hJ_sm ν b)
  refine {
    isOpen_domain := hOpenV
    smooth := hg_pb_sm
    lorentzian := fun z hz =>
      isLorentzianMatrix4_pullback (hVac.lorentzian (Ξ z) (hMaps hz)) (hdetJ z hz)
    ricci_zero := fun z hz a b => by
      rw [ricci4_pullbackSym2_4_eq hOpenV hOpenΩ hΞ hMaps hVac.smooth
        (fun x hx => (hVac.lorentzian x hx).isSymm)
        (fun x hx => (hVac.lorentzian x hx).det_neg.ne) hz (hdetJ z hz) a b]
      simp [hVac.ricci_zero (Ξ z) (hMaps hz)]
  }

private lemma jacobianMat4_flowT_det_ne_zero
    {ΦT : ℝ → Vec4 → Vec4} {Ω : Set Vec4}
    (hOpenΩ : IsOpen Ω)
    (hΦT_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry ΦT) ((Set.univ : Set ℝ) ×ˢ Ω))
    (hΦT_maps : ∀ s : ℝ, MapsTo (ΦT s) Ω Ω)
    (hΦT_zero : ∀ x ∈ Ω, ΦT 0 x = x)
    (hΦT_add : ∀ s₁ s₂ : ℝ, ∀ x ∈ Ω, ΦT (s₁ + s₂) x = ΦT s₁ (ΦT s₂ x))
    (s : ℝ) {y : Vec4} (hy : y ∈ Ω) :
    DifferentiableAt ℝ (ΦT s) y ∧ (jacobianMat4 (ΦT s) y).det ≠ 0 := by
  have hOpenP : IsOpen ((Set.univ : Set ℝ) ×ˢ Ω) := isOpen_univ.prod hOpenΩ
  have hdiff : ∀ (t : ℝ) {x : Vec4}, x ∈ Ω → DifferentiableAt ℝ (ΦT t) x := by
    intro t x hx
    have hd : DifferentiableAt ℝ (Function.uncurry ΦT) (t, x) :=
      (hΦT_sm.contDiffAt (hOpenP.mem_nhds ⟨trivial, hx⟩)).differentiableAt (by simp)
    exact hd.comp x (hasFDerivAt_prodMk_right t x).differentiableAt
  have hd_s : DifferentiableAt ℝ (ΦT s) y := hdiff s hy
  have hd_ms : DifferentiableAt ℝ (ΦT (-s)) (ΦT s y) := hdiff (-s) (hΦT_maps s hy)
  have hcomp_id : ((ΦT (-s)) ∘ (ΦT s)) =ᶠ[𝓝 y] id := by
    filter_upwards [hOpenΩ.mem_nhds hy] with x hx
    change ΦT (-s) (ΦT s x) = x
    rw [← hΦT_add (-s) s x hx, neg_add_cancel, hΦT_zero x hx]
  have hfd_comp : (fderiv ℝ (ΦT (-s)) (ΦT s y)).comp (fderiv ℝ (ΦT s) y) =
      ContinuousLinearMap.id ℝ Vec4 := by
    have hc := (hd_ms.hasFDerivAt.comp y hd_s.hasFDerivAt).fderiv
    rw [← hc, hcomp_id.fderiv_eq, fderiv_id]
  have hmul : jacobianMat4 (ΦT (-s)) (ΦT s y) * jacobianMat4 (ΦT s) y = 1 := by
    ext μ ν
    rw [Matrix.mul_apply]
    have h1 : ∀ (F : Vec4 → Vec4) (x : Vec4), DifferentiableAt ℝ F x →
        ∀ a b : Fin 4, jacobianMat4 F x a b = (fderiv ℝ F x (basisVec4 b)) a := by
      intro F x hdF a b
      have hc := (EuclideanSpace.proj (𝕜 := ℝ) a).hasFDerivAt.comp x hdF.hasFDerivAt
      change fderiv ℝ (fun w => F w a) x (basisVec4 b) = _
      have hc' : HasFDerivAt (fun w => F w a)
          ((EuclideanSpace.proj (𝕜 := ℝ) a).comp (fderiv ℝ F x)) x := hc
      rw [hc'.fderiv]; rfl
    simp_rw [h1 (ΦT (-s)) (ΦT s y) hd_ms, h1 (ΦT s) y hd_s]
    have hv : fderiv ℝ (ΦT s) y (basisVec4 ν) =
        ∑ k : Fin 4, ((fderiv ℝ (ΦT s) y (basisVec4 ν)) k) • basisVec4 k := by
      ext k; fin_cases k <;> simp [Fin.sum_univ_four, basisVec4]
    have h2 : ((fderiv ℝ (ΦT (-s)) (ΦT s y)).comp (fderiv ℝ (ΦT s) y) (basisVec4 ν)) μ =
        (1 : Matrix (Fin 4) (Fin 4) ℝ) μ ν := by
      rw [hfd_comp]
      fin_cases μ <;> fin_cases ν <;> simp [basisVec4, EuclideanSpace.single]
    rw [← h2, ContinuousLinearMap.comp_apply]
    conv_rhs => rw [hv]
    rw [map_sum]
    simp only [Fin.sum_univ_four, PiLp.add_apply, map_smul, PiLp.smul_apply, smul_eq_mul]
    ring
  have hdet1 : (jacobianMat4 (ΦT (-s)) (ΦT s y)).det * (jacobianMat4 (ΦT s) y).det = 1 := by
    rw [← Matrix.det_mul, hmul, Matrix.det_one]
  exact ⟨hd_s, right_ne_zero_of_mul_eq_one hdet1⟩

private lemma det_jacobianMat4_ne_zero_of_fderiv_injective {F : Vec4 → Vec4} {z : Vec4}
    (hd : DifferentiableAt ℝ F z) (hinj : Function.Injective (fderiv ℝ F z)) :
    (jacobianMat4 F z).det ≠ 0 := by
  have hcoord : ∀ μ ν : Fin 4, jacobianMat4 F z μ ν = (fderiv ℝ F z (basisVec4 ν)) μ := by
    intro μ ν
    have hc := (EuclideanSpace.proj (𝕜 := ℝ) μ).hasFDerivAt.comp z hd.hasFDerivAt
    change fderiv ℝ (fun w => F w μ) z (basisVec4 ν) = _
    have hc' : HasFDerivAt (fun w => F w μ)
        ((EuclideanSpace.proj (𝕜 := ℝ) μ).comp (fderiv ℝ F z)) z := hc
    rw [hc'.fderiv]; rfl
  by_contra hdet0
  rcases Matrix.exists_mulVec_eq_zero_iff.mpr hdet0 with ⟨v, hv_ne, hJv0⟩
  let u : Vec4 := mkVec4 (v 0) (v 1) (v 2) (v 3)
  have hu_sum : u =
      v 0 • basisVec4 0 + v 1 • basisVec4 1 + v 2 • basisVec4 2 + v 3 • basisVec4 3 := by
    ext μ; revert μ
    refine forall_fin4 ?_ ?_ ?_ ?_ <;>
      simp [u, mkVec4, PiLp.add_apply, PiLp.smul_apply, basisVec4_coord]
  have hu_eq : fderiv ℝ F z u = 0 := by
    rw [hu_sum]
    ext μ
    simp only [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply]
    have h0 := congr_fun hJv0 μ
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Pi.zero_apply,
        hcoord μ 0, hcoord μ 1, hcoord μ 2, hcoord μ 3] at h0
    linarith
  have hu0 : u = 0 := hinj (hu_eq.trans (map_zero _).symm)
  apply hv_ne
  ext ν; revert ν
  refine forall_fin4 ?_ ?_ ?_ ?_
  · simpa only [u, mkVec4_zero, PiLp.zero_apply, Pi.zero_apply] using
      congr_arg (fun w : Vec4 => w 0) hu0
  · simpa only [u, mkVec4_one, PiLp.zero_apply, Pi.zero_apply] using
      congr_arg (fun w : Vec4 => w 1) hu0
  · simpa only [u, mkVec4_two, PiLp.zero_apply, Pi.zero_apply] using
      congr_arg (fun w : Vec4 => w 2) hu0
  · simpa only [u, mkVec4_three, PiLp.zero_apply, Pi.zero_apply] using
      congr_arg (fun w : Vec4 => w 3) hu0

/-- Constructs a nonsingular model shell collar `modelShellCollar4 r₁` (`0 < r₁ ≤ min (1/2) r_fn0`)
together with uniform horizon-defining radial bounds `c_f |r| ≤ |f_H (Ψ₀ r q)| ≤ C_f |r|`, exact
horizon preimage bijection `BijOn Ξ_shell (modelShellHorizon4 r₁) H`, and pullback vacuum Einstein
satisfaction `SatisfiesEinsteinVacuum4 (pullbackSym2_4 Ξ_shell g) (modelShellCollar4 r₁)`. -/
theorem exists_nonsingular_modelShellCollar
    {g : Sym2Field4} {T : VecField4} {ΦT : ℝ → Vec4 → Vec4}
    {Ω H : Set Vec4} {f_H : Vec4 → ℝ} {ι_HI : Vec3 → Vec4}
    {Φ_tilde : ℝ → Vec3 → Vec3} {m : ℝ → Vec3}
    {Ψ_aff V_aff : ℝ → Vec3 → Vec4} {s_of_y : ℝ → ℝ}
    {p_minus p_plus : Vec3} {r_aff0 a₀ Ω_rot L_mer : ℝ}
    (hData_HI : RotatingMeanDegenerateHorizonData4 g T ΦT Ω H f_H ι_HI)
    (ha₀ : 0 < a₀) (hr0_pos : 0 < r_aff0)
    (hΨ_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry Ψ_aff) (Ioo (-r_aff0) r_aff0 ×ˢ shellO_S2))
    (hΨ_Ω : ∀ r ∈ Ioo (-r_aff0) r_aff0, ∀ x ∈ shellO_S2, Ψ_aff r x ∈ Ω)
    (h0_val : ∀ p ∈ unitSphere2,
      Ψ_aff 0 p = ι_HI p ∧ V_aff 0 p = sectionTransverseNull4 g T f_H ι_HI p)
    (hode_Ψ : ∀ r ∈ Ioo (-r_aff0) r_aff0, ∀ x ∈ shellO_S2,
      HasDerivAt (fun s => Ψ_aff s x) (V_aff r x) r)
    (hΦ_add_2pi : ∀ θ : ℝ, ∀ q ∈ shellO_S2, Φ_tilde (θ + 2 * Real.pi) q = Φ_tilde θ q)
    (hΦ_poles : ∀ θ : ℝ, Φ_tilde θ p_minus = p_minus ∧ Φ_tilde θ p_plus = p_plus)
    (hm_S2 : ∀ s : ℝ, m s ∈ unitSphere2)
    (hm_0 : m 0 = p_minus) (hm_L : m L_mer = p_plus)
    (hs_neg1 : s_of_y (-1) = 0) (hs_pos1 : s_of_y 1 = L_mer)
    (hσ_sm : ContDiffOn ℝ (⊤ : ℕ∞) (nhekSphereMap3 Φ_tilde m s_of_y p_minus p_plus) shellO_S2)
    (hσ_S2 : ∀ x ∈ shellO_S2, nhekSphereMap3 Φ_tilde m s_of_y p_minus p_plus x ∈ unitSphere2)
    (hσ_bij : BijOn (nhekSphereMap3 Φ_tilde m s_of_y p_minus p_plus) unitSphere2 unitSphere2)
    (hsec_metric : ∀ q ∈ unitSphere2, ∀ u w : Vec3,
      inner ℝ q u = 0 → inner ℝ q w = 0 →
      bilinForm4 (g (nhekBoostedGeodesicMap4 Ψ_aff
          (nhekSphereMap3 Φ_tilde m s_of_y p_minus p_plus) a₀ 0 q))
        (fderiv ℝ (nhekBoostedGeodesicMap4 Ψ_aff
          (nhekSphereMap3 Φ_tilde m s_of_y p_minus p_plus) a₀ 0) q u)
        (fderiv ℝ (nhekBoostedGeodesicMap4 Ψ_aff
          (nhekSphereMap3 Φ_tilde m s_of_y p_minus p_plus) a₀ 0) q w) =
        a₀ ^ 2 * (1 + (q 2) ^ 2) * inner ℝ u w +
        a₀ ^ 2 * ((3 + (q 2) ^ 2) / (1 + (q 2) ^ 2)) *
          (q 0 * u 1 - q 1 * u 0) * (q 0 * w 1 - q 1 * w 0)) :
    let σ_S2 := nhekSphereMap3 Φ_tilde m s_of_y p_minus p_plus
    let Ψ₀ := nhekBoostedGeodesicMap4 Ψ_aff σ_S2 a₀
    let Ξ_shell := modelShellMap4 ΦT Ψ₀
    ∃ (r₁ c_f C_f : ℝ),
      0 < r₁ ∧
      r₁ ≤ 1 / 2 ∧
      r₁ ≤ r_aff0 / (3 * a₀ ^ 2) ∧
      0 < c_f ∧ c_f ≤ C_f ∧
      ContDiffOn ℝ (⊤ : ℕ∞) Ξ_shell (modelShellCollar4 r₁) ∧
      MapsTo Ξ_shell (modelShellCollar4 r₁) Ω ∧
      (∀ z ∈ modelShellCollar4 r₁, (jacobianMat4 Ξ_shell z).det ≠ 0) ∧
      (∀ r ∈ Icc (-r₁) r₁, ∀ q ∈ unitSphere2,
        c_f * |r| ≤ |f_H (Ψ₀ r q)| ∧ |f_H (Ψ₀ r q)| ≤ C_f * |r|) ∧
      (∀ z ∈ modelShellCollar4 r₁,
        c_f * |modelShellRfn4 z| ≤ |f_H (Ξ_shell z)| ∧
        |f_H (Ξ_shell z)| ≤ C_f * |modelShellRfn4 z|) ∧
      {z ∈ modelShellCollar4 r₁ | Ξ_shell z ∈ H} = modelShellHorizon4 r₁ ∧
      BijOn Ξ_shell (modelShellHorizon4 r₁) H ∧
      SatisfiesEinsteinVacuum4 (pullbackSym2_4 Ξ_shell g) (modelShellCollar4 r₁) := by
  intro σ_S2 Ψ₀ Ξ_shell
  have hOpenΩ := hData_HI.vacuum.isOpen_domain
  have hOpen_sh := isOpen_shellO_S2
  let r_fn0 : ℝ := r_aff0 / (3 * a₀ ^ 2)
  have hrfn0_pos : 0 < r_fn0 := by dsimp only [r_fn0]; positivity
  let r_init : ℝ := min (1 / 2) r_fn0
  have hr_init_pos : 0 < r_init := lt_min (by norm_num) hrfn0_pos
  have hr_init_half : r_init ≤ 1 / 2 := min_le_left _ _
  have hr_init_fn : r_init ≤ r_fn0 := min_le_right _ _
  have hmap0 := modelShellMap4_properties (Ω_rot := Ω_rot) ha₀ hr0_pos hr_init_pos hr_init_half
    hr_init_fn hData_HI.smooth_flow_T hData_HI.flow_mapsTo hData_HI.flow_zero hData_HI.flow_add
    hΨ_sm hΨ_Ω hΦ_add_2pi hΦ_poles hm_S2 hm_0 hm_L hs_neg1 hs_pos1 hσ_sm hσ_S2
  rcases hmap0 with ⟨hΞ0_sm, hΞ0_maps, hΞ0_flowT, hΞ0_psi, _⟩
  have hL0_props := sectionTransverseNull4_properties hData_HI
  have h0_Ioo : (0 : ℝ) ∈ Ioo (-r_init) r_init := ⟨by linarith, hr_init_pos⟩
  have h0_aff : (0 : ℝ) ∈ Ioo (-r_aff0) r_aff0 := ⟨by linarith, hr0_pos⟩
  -- Smoothness of Ψ₀ and φ_f(r, x) = f_H (Ψ₀ r x) on P_init = (-r_init, r_init) × shellO_S2
  let P_init : Set (ℝ × Vec3) := Ioo (-r_init) r_init ×ˢ shellO_S2
  have hOpenP : IsOpen P_init := isOpen_Ioo.prod hOpen_sh
  have hΨ₀_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry Ψ₀) P_init := by
    have h1 : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : ℝ × Vec3 => modelShellPsi04 p.1 p.2) P_init :=
      contDiffOn_modelShellPsi04 r_init
    have hmaps1 : MapsTo (fun p : ℝ × Vec3 => modelShellPsi04 p.1 p.2) P_init
        (modelShellCollar4 r_init) :=
      fun p hp => (modelShellPsi04_properties hr_init_pos hr_init_half ha₀).1 p.1 hp.1 p.2 hp.2
    have hraw := hΞ0_sm.comp h1 hmaps1
    exact hraw.congr fun p hp => (hΞ0_psi p.1 hp.1 p.2 hp.2).symm
  have hΨ₀_Ω : ∀ p ∈ P_init, Ψ₀ p.1 p.2 ∈ Ω := by
    intro p hp
    dsimp only [Ψ₀, σ_S2]
    rw [← hΞ0_psi p.1 hp.1 p.2 hp.2]
    exact hΞ0_maps ((modelShellPsi04_properties hr_init_pos hr_init_half ha₀).1 p.1 hp.1 p.2 hp.2)
  let φ_f : ℝ × Vec3 → ℝ := fun p => f_H (Ψ₀ p.1 p.2)
  have hφf_raw := hData_HI.smooth_fH.comp hΨ₀_sm hΨ₀_Ω
  have hφf_sm : ContDiffOn ℝ (⊤ : ℕ∞) φ_f P_init :=
    hφf_raw.congr fun ⟨_, _⟩ _ => rfl
  let dφ_f : ℝ × Vec3 → ℝ := fun p => fderiv ℝ φ_f p ((1 : ℝ), (0 : Vec3))
  have hdφf_sm : ContDiffOn ℝ (⊤ : ℕ∞) dφ_f P_init :=
    (hφf_sm.fderiv_of_isOpen hOpenP (by simp)).clm_apply contDiffOn_const
  have hdφf_cont : ContinuousOn dφ_f P_init := hdφf_sm.continuousOn
  have hdφf_hasDeriv : ∀ r ∈ Ioo (-r_init) r_init, ∀ x ∈ shellO_S2,
      HasDerivAt (fun s => f_H (Ψ₀ s x)) (dφ_f (r, x)) r := by
    intro r hr x hx
    have hmemP : (r, x) ∈ P_init := ⟨hr, hx⟩
    have hd : DifferentiableAt ℝ φ_f (r, x) :=
      (hφf_sm.contDiffAt (hOpenP.mem_nhds hmemP)).differentiableAt (by simp)
    have hmk : HasDerivAt (fun s : ℝ => (s, x)) ((1 : ℝ), (0 : Vec3)) r :=
      (hasDerivAt_id r).prodMk (hasDerivAt_const r x)
    exact hd.hasFDerivAt.comp_hasDerivAt r hmk
  -- At r = 0, Ψ₀ 0 q = ι_HI (σ_S2 q), ∂_r (Ψ₀ r q)|_{r=0} = Γ_0(q) • L_p, and dφ_f (0, q) ≠ 0
  have hΨ₀_zero_eq : ∀ q ∈ unitSphere2, Ψ₀ 0 q = ι_HI (σ_S2 q) := by
    intro q hq
    have hq_sh := unitSphere2_subset_shellO_S2 hq
    dsimp only [Ψ₀, nhekBoostedGeodesicMap4]
    rw [mul_zero, (h0_val (σ_S2 q) (hσ_S2 q hq_sh)).1]
  have hΨ₀_deriv0 : ∀ q ∈ unitSphere2,
      HasDerivAt (fun s => Ψ₀ s q)
        (nhekBoostScale3 a₀ q • sectionTransverseNull4 g T f_H ι_HI (σ_S2 q)) 0 := by
    intro q hq
    have hq_sh := unitSphere2_subset_shellO_S2 hq
    have hp_S2 : σ_S2 q ∈ unitSphere2 := hσ_S2 q hq_sh
    have hp_sh := unitSphere2_subset_shellO_S2 hp_S2
    have hlin : HasDerivAt (fun s : ℝ => nhekBoostScale3 a₀ q * s) (nhekBoostScale3 a₀ q) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (nhekBoostScale3 a₀ q)
    have h0_prod : nhekBoostScale3 a₀ q * 0 = 0 := mul_zero _
    have hd1 : HasDerivAt (fun u => Ψ_aff u (σ_S2 q))
        (V_aff (nhekBoostScale3 a₀ q * 0) (σ_S2 q)) (nhekBoostScale3 a₀ q * 0) := by
      rw [h0_prod]; exact hode_Ψ 0 h0_aff (σ_S2 q) hp_sh
    have hc := hd1.scomp (0 : ℝ) hlin
    rw [h0_prod, (h0_val (σ_S2 q) hp_S2).2] at hc
    exact hc
  have hdφf_zero_ne : ∀ q ∈ unitSphere2, dφ_f (0, q) ≠ 0 := by
    intro q hq
    have hq_sh := unitSphere2_subset_shellO_S2 hq
    let p := σ_S2 q
    have hp_S2 : p ∈ unitSphere2 := hσ_S2 q hq_sh
    have hp_H : ι_HI p ∈ H := hData_HI.section_mapsTo hp_S2
    have hp_Ω : ι_HI p ∈ Ω := by rw [hData_HI.horizon_def] at hp_H; exact hp_H.1
    let L_p := sectionTransverseNull4 g T f_H ι_HI p
    let n_p := sectionGeneratorVec4 g T ι_HI p
    have hdf_at : DifferentiableAt ℝ f_H (Ψ₀ 0 q) := by
      rw [hΨ₀_zero_eq q hq]
      exact (hData_HI.smooth_fH.contDiffAt (hOpenΩ.mem_nhds hp_Ω)).differentiableAt (by simp)
    have hc := hdf_at.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hΨ₀_deriv0 q hq)
    have hd_val : dφ_f (0, q) =
        nhekBoostScale3 a₀ q * fderiv ℝ f_H (ι_HI p) L_p := by
      have h1 := (hdφf_hasDeriv 0 h0_Ioo q hq_sh).unique hc
      rw [hΨ₀_zero_eq q hq, map_smul, smul_eq_mul] at h1
      exact h1
    rw [hd_val]
    have hΓ_pos : 0 < nhekBoostScale3 a₀ q := by unfold nhekBoostScale3; positivity
    rcases (sectionGeneratorVec4_collinear_with_lorentzGrad4_and_null hData_HI hp_S2).1 with
      ⟨c_p, hcp_ne, hnp_eq⟩
    have hLor_p := hData_HI.vacuum.lorentzian (ι_HI p) hp_Ω
    have hbilin1 : bilinForm4 (g (ι_HI p)) n_p L_p = 1 := (hL0_props.2.2 p hp_S2).2.1
    have hgrad_pair : bilinForm4 (g (ι_HI p)) (lorentzGrad4 g f_H (ι_HI p)) L_p =
        fderiv ℝ f_H (ι_HI p) L_p := by
      have hfd_sum := (directional_sum_pderiv4_eq_deriv (v := L_p)
        ((hData_HI.smooth_fH.contDiffAt (hOpenΩ.mem_nhds hp_Ω)).differentiableAt (by simp))).1
      rw [← hfd_sum]
      have hgg : g (ι_HI p) * (g (ι_HI p))⁻¹ = 1 :=
        Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hLor_p.det_neg.ne)
      unfold bilinForm4 lorentzGrad4
      simp only [WithLp.equiv_symm_apply]
      calc (∑ μ : Fin 4, ∑ ν : Fin 4,
              g (ι_HI p) μ ν * (∑ ρ : Fin 4, (g (ι_HI p))⁻¹ μ ρ * pderiv4 ρ f_H (ι_HI p)) *
                L_p ν)
          = ∑ ν : Fin 4, ∑ ρ : Fin 4,
              (∑ μ : Fin 4, g (ι_HI p) ν μ * (g (ι_HI p))⁻¹ μ ρ) *
                (L_p ν * pderiv4 ρ f_H (ι_HI p)) := by
              have hsym : ∀ μ ν, g (ι_HI p) μ ν = g (ι_HI p) ν μ :=
                fun μ ν => (hLor_p.isSymm.apply μ ν).symm
              simp only [hsym, Fin.sum_univ_four]; ring
        _ = ∑ ν : Fin 4, ∑ ρ : Fin 4,
              (g (ι_HI p) * (g (ι_HI p))⁻¹) ν ρ * (L_p ν * pderiv4 ρ f_H (ι_HI p)) := rfl
        _ = ∑ ν : Fin 4, L_p ν * pderiv4 ν f_H (ι_HI p) := by
              rw [hgg]; simp [Matrix.one_apply]
    have hsmul_left : bilinForm4 (g (ι_HI p)) (c_p • lorentzGrad4 g f_H (ι_HI p)) L_p =
        c_p * bilinForm4 (g (ι_HI p)) (lorentzGrad4 g f_H (ι_HI p)) L_p := by
      unfold bilinForm4; simp only [PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_four]; ring
    dsimp only [n_p] at hbilin1
    rw [hnp_eq, hsmul_left, hgrad_pair] at hbilin1
    have hfd_ne : fderiv ℝ f_H (ι_HI p) L_p ≠ 0 := right_ne_zero_of_mul_eq_one hbilin1
    exact mul_ne_zero hΓ_pos.ne' hfd_ne
  -- Horizon nonsingularity: det(jacobianMat4 Ξ_shell (modelShellPsi04 0 q)) ≠ 0 for all q ∈ unitSphere2
  have hdet_psi0_ne : ∀ q ∈ unitSphere2,
      (jacobianMat4 Ξ_shell (modelShellPsi04 0 q)).det ≠ 0 := by
    intro q hq
    have hq_sh := unitSphere2_subset_shellO_S2 hq
    let z₀ := modelShellPsi04 0 q
    have hz₀_U : z₀ ∈ modelShellCollar4 r_init :=
      (modelShellPsi04_properties hr_init_pos hr_init_half ha₀).1 0 h0_Ioo q hq_sh
    have hd_Ξ : DifferentiableAt ℝ Ξ_shell z₀ :=
      (hΞ0_sm.contDiffAt ((isOpen_modelShellCollar4 r_init).mem_nhds hz₀_U)).differentiableAt
        (by simp)
    apply det_jacobianMat4_ne_zero_of_fderiv_injective hd_Ξ
    intro v₁ v₂ hEq
    let δz := v₁ - v₂
    have hfd0 : fderiv ℝ Ξ_shell z₀ δz = 0 := by
      dsimp only [δz]; rw [map_sub, hEq, sub_self]
    let p := σ_S2 q
    have hp_S2 : p ∈ unitSphere2 := hσ_S2 q hq_sh
    have hp_H : ι_HI p ∈ H := hData_HI.section_mapsTo hp_S2
    have hp_Ω : ι_HI p ∈ Ω := by rw [hData_HI.horizon_def] at hp_H; exact hp_H.1
    have hLor_p := hData_HI.vacuum.lorentzian (ι_HI p) hp_Ω
    have hz₀_Ξ : Ξ_shell z₀ = ι_HI p := by
      have h1 : Ξ_shell z₀ = Ψ₀ 0 q := hΞ0_psi 0 h0_Ioo q hq_sh
      rw [h1]
      exact hΨ₀_zero_eq q hq
    -- 1. fderiv ℝ Ξ_shell z₀ (basisVec4 0) = T (ι_HI p)
    have hfd_e0 : fderiv ℝ Ξ_shell z₀ (basisVec4 0) = T (ι_HI p) := by
      have hlin : HasDerivAt (fun s : ℝ => modelShellFlowT4 s z₀) (basisVec4 0) 0 := by
        have h1 := (hasDerivAt_const (0 : ℝ) z₀).fun_add
          ((hasDerivAt_id (0 : ℝ)).smul_const (basisVec4 0))
        simpa [modelShellFlowT4] using h1
      have hd' : DifferentiableAt ℝ Ξ_shell (modelShellFlowT4 0 z₀) := by
        simpa [modelShellFlowT4] using hd_Ξ
      have hc1 := hd'.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hlin
      simp only [modelShellFlowT4, zero_smul, add_zero] at hc1
      have hfn : (fun s : ℝ => Ξ_shell (z₀ + s • basisVec4 0)) = fun s => ΦT s (ι_HI p) := by
        funext s
        rw [← hz₀_Ξ]
        exact hΞ0_flowT s z₀ hz₀_U
      change HasDerivAt (fun s : ℝ => Ξ_shell (z₀ + s • basisVec4 0)) _ 0 at hc1
      rw [hfn] at hc1
      have hc2 : HasDerivAt (fun s : ℝ => ΦT s (ι_HI p)) (T (ι_HI p)) 0 := by
        have heq : (fun s : ℝ => ΦT s (ι_HI p)) = fun s =>
            (ΦT s (ι_HI p) 0) • basisVec4 0 + (ΦT s (ι_HI p) 1) • basisVec4 1 +
            (ΦT s (ι_HI p) 2) • basisVec4 2 + (ΦT s (ι_HI p) 3) • basisVec4 3 := by
          ext s μ; fin_cases μ <;> simp [basisVec4]
        have hT_eq : T (ι_HI p) =
            (T (ι_HI p) 0) • basisVec4 0 + (T (ι_HI p) 1) • basisVec4 1 +
            (T (ι_HI p) 2) • basisVec4 2 + (T (ι_HI p) 3) • basisVec4 3 := by
          ext μ; fin_cases μ <;> simp [basisVec4]
        rw [heq, hT_eq]
        exact ((((hData_HI.flow_generator _ hp_Ω 0).smul_const _).add
          ((hData_HI.flow_generator _ hp_Ω 1).smul_const _)).add
          ((hData_HI.flow_generator _ hp_Ω 2).smul_const _)).add
          ((hData_HI.flow_generator _ hp_Ω 3).smul_const _)
      exact hc1.unique hc2
    -- 2. fderiv ℝ Ξ_shell z₀ (mkShell4 0 q) = nhekBoostScale3 a₀ q • L_p
    have hfd_eq : fderiv ℝ Ξ_shell z₀ (mkShell4 0 q) =
        nhekBoostScale3 a₀ q • sectionTransverseNull4 g T f_H ι_HI p := by
      have hcurve : (fun r : ℝ => modelShellPsi04 r q) =
          fun r : ℝ => z₀ + r • mkShell4 0 q := by
        ext r μ
        dsimp only [z₀, modelShellPsi04]
        rw [radProjS2_eq_self hq]
        fin_cases μ <;> (simp [mkShell4, mkVec4]; try ring)
      have hlin : HasDerivAt (fun r : ℝ => modelShellPsi04 r q) (mkShell4 0 q) 0 := by
        rw [hcurve]
        have h1 := (hasDerivAt_const (0 : ℝ) z₀).fun_add
          ((hasDerivAt_id (0 : ℝ)).smul_const (mkShell4 0 q))
        simpa only [id_eq, zero_add, one_smul] using h1
      have hd' : DifferentiableAt ℝ Ξ_shell (modelShellPsi04 0 q) := hd_Ξ
      have hc1 := hd'.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hlin
      have hev : (fun r : ℝ => Ξ_shell (modelShellPsi04 r q)) =ᶠ[𝓝 (0 : ℝ)]
          fun r => Ψ₀ r q := by
        filter_upwards [isOpen_Ioo.mem_nhds h0_Ioo] with r hr using hΞ0_psi r hr q hq_sh
      exact (hc1.congr_of_eventuallyEq hev.symm).unique (hΨ₀_deriv0 q hq)
    -- 3. For w_t ∈ T_q S², fderiv ℝ Ξ_shell z₀ (mkShell4 0 w_t) = (1/2) • fderiv ℝ (Ψ₀ 0) q w_t
    have hfd_tan : ∀ w_t : Vec3, inner ℝ q w_t = 0 →
        fderiv ℝ Ξ_shell z₀ (mkShell4 0 w_t) =
          (1 / 2 : ℝ) • fderiv ℝ (Ψ₀ 0) q w_t := by
      intro w_t hw_orth
      let γ_q : ℝ → Vec3 := fun t => q + ((1 / 2 : ℝ) * t) • w_t
      have hγq0 : γ_q 0 = q := by simp [γ_q]
      have hγq_cont : Continuous γ_q :=
        continuous_const.add ((continuous_const.mul continuous_id).smul continuous_const)
      have hγq_d : HasDerivAt γ_q ((1 / 2 : ℝ) • w_t) 0 := by
        have h1 := (hasDerivAt_const (0 : ℝ) q).fun_add
          (((hasDerivAt_id (0 : ℝ)).const_mul (1 / 2 : ℝ)).smul_const w_t)
        simpa only [id_eq, zero_add, mul_one] using h1
      have hq_nz : q ≠ 0 := by
        intro h0; have h1 : ‖q‖ = 1 := hq; rw [h0, norm_zero] at h1; norm_num at h1
      have hdrad_q : DifferentiableAt ℝ radProjS2 (γ_q 0) := by
        rw [hγq0]
        exact ((contDiffOn_radProjS2 fun x hx => by
          intro h0; have h1 : (1 / 2 : ℝ) < ‖x‖ := hx.1; rw [h0, norm_zero] at h1; norm_num at h1)
          |>.contDiffAt (hOpen_sh.mem_nhds hq_sh)).differentiableAt (by simp)
      have hc_rad := hdrad_q.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hγq_d
      rw [hγq0, fderiv_radProjS2 hq_nz ((1 / 2 : ℝ) • w_t), show ‖q‖ = 1 from hq,
          inv_one, one_smul, inner_smul_right, hw_orth, mul_zero, zero_div,
          zero_smul, sub_zero] at hc_rad
      let γ_z : ℝ → Vec4 := fun t => modelShellPsi04 0 (γ_q t)
      have hγz0 : γ_z 0 = z₀ := by dsimp only [γ_z, z₀]; rw [hγq0]
      have hγz_d : HasDerivAt γ_z (mkShell4 0 w_t) 0 := by
        have hfn : γ_z = fun t =>
            (2 * (radProjS2 (γ_q t) 0)) • basisVec4 1 +
            (2 * (radProjS2 (γ_q t) 1)) • basisVec4 2 +
            (2 * (radProjS2 (γ_q t) 2)) • basisVec4 3 := by
          ext t μ; fin_cases μ <;> simp [γ_z, modelShellPsi04, mkShell4, mkVec4, basisVec4]
        have hw_eq : mkShell4 0 w_t =
            (2 * (((1 / 2 : ℝ) • w_t) 0)) • basisVec4 1 +
            (2 * (((1 / 2 : ℝ) • w_t) 1)) • basisVec4 2 +
            (2 * (((1 / 2 : ℝ) • w_t) 2)) • basisVec4 3 := by
          ext μ; fin_cases μ <;> (simp [mkShell4, mkVec4, basisVec4]; try ring)
        rw [hfn, hw_eq]
        have hci : ∀ i : Fin 3,
            HasDerivAt (fun t => 2 * (radProjS2 (γ_q t) i)) (2 * (((1 / 2 : ℝ) • w_t) i)) 0 :=
          fun i => ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt 0 hc_rad).const_mul 2
        exact (((hci 0).smul_const _).add ((hci 1).smul_const _)).add ((hci 2).smul_const _)
      have hd_z : DifferentiableAt ℝ Ξ_shell (γ_z 0) := by rwa [hγz0]
      have hc_lhs := hd_z.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hγz_d
      rw [hγz0] at hc_lhs
      have harg0 : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : Vec3 => ((0 : ℝ), x)) shellO_S2 :=
        (contDiffOn_const (c := (0 : ℝ))).prodMk contDiffOn_id
      have hmaps0 : MapsTo (fun x : Vec3 => ((0 : ℝ), x)) shellO_S2 P_init :=
        fun _ hx => ⟨h0_Ioo, hx⟩
      have hΨ0_raw := hΨ₀_sm.comp harg0 hmaps0
      have hΨ0_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Ψ₀ 0) shellO_S2 :=
        hΨ0_raw.congr fun _ _ => rfl
      have hd_Ψ0 : DifferentiableAt ℝ (Ψ₀ 0) (γ_q 0) := by
        rw [hγq0]; exact (hΨ0_sm.contDiffAt (hOpen_sh.mem_nhds hq_sh)).differentiableAt (by simp)
      have hc_rhs := hd_Ψ0.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hγq_d
      rw [hγq0, map_smul] at hc_rhs
      have hev : (Ξ_shell ∘ γ_z) =ᶠ[𝓝 (0 : ℝ)] (Ψ₀ 0 ∘ γ_q) := by
        have hmem : (0 : ℝ) ∈ γ_q ⁻¹' shellO_S2 := by change γ_q 0 ∈ shellO_S2; rwa [hγq0]
        filter_upwards [(hOpen_sh.preimage hγq_cont).mem_nhds hmem] with t ht
        exact hΞ0_psi 0 h0_Ioo (γ_q t) ht
      exact (hc_lhs.congr_of_eventuallyEq hev.symm).unique hc_rhs
    -- Decompose δz = c₀ • basisVec4 0 + c_r • mkShell4 0 q + mkShell4 0 w_t
    let c₀ : ℝ := δz 0
    let c_r : ℝ := inner ℝ q (spatialVec3 δz)
    let w_t : Vec3 := sphereTangentProj3 q (spatialVec3 δz)
    have hw_orth : inner ℝ q w_t = 0 := by
      dsimp only [w_t, sphereTangentProj3]
      rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
          show ‖q‖ = 1 from hq]; ring
    have hδz_decomp : δz = c₀ • basisVec4 0 + c_r • mkShell4 0 q + mkShell4 0 w_t := by
      have hsp_decomp : spatialVec3 δz = c_r • q + w_t := by
        dsimp only [c_r, w_t, sphereTangentProj3]; abel
      conv_lhs => rw [← mkShell4_spatialVec3 δz, hsp_decomp]
      ext μ; fin_cases μ <;> simp [mkShell4, mkVec4, basisVec4, c₀]
    rw [hδz_decomp, map_add, map_add, map_smul, map_smul, hfd_e0, hfd_eq,
        hfd_tan w_t hw_orth] at hfd0
    -- Write fderiv ℝ (Ψ₀ 0) q ((1/2) • w_t) = fderiv ℝ ι_HI p u_p with ⟨p, u_p⟩ = 0
    let w_half : Vec3 := (1 / 2 : ℝ) • w_t
    have hwh_orth : inner ℝ q w_half = 0 := by
      dsimp only [w_half]; rw [inner_smul_right, hw_orth, mul_zero]
    have hfd_Ψ0_eq : fderiv ℝ (Ψ₀ 0) q w_half =
        (1 / 2 : ℝ) • fderiv ℝ (Ψ₀ 0) q w_t := by
      dsimp only [w_half]; exact map_smul _ _ _
    rw [← hfd_Ψ0_eq] at hfd0
    have hd_σ : DifferentiableAt ℝ σ_S2 q :=
      (hσ_sm.contDiffAt (hOpen_sh.mem_nhds hq_sh)).differentiableAt (by simp)
    let u_p : Vec3 := fderiv ℝ σ_S2 q w_half
    have hup_orth : inner ℝ p u_p = 0 := by
      let sqN : Vec3 → ℝ := fun x => (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2
      have hsqN_eq : ∀ x : Vec3, sqN x = ‖x‖ ^ 2 := by
        intro x; rw [PiLp.norm_sq_eq_of_L2]; simp [sqN, Fin.sum_univ_three]
      let γ_w : ℝ → Vec3 := fun t => q + t • w_half
      have hγw0 : γ_w 0 = q := by simp [γ_w]
      have hγw_cont : Continuous γ_w :=
        continuous_const.add (continuous_id.smul continuous_const)
      have hγw_d : HasDerivAt γ_w w_half 0 := by
        have h1 := (hasDerivAt_const (0 : ℝ) q).fun_add
          ((hasDerivAt_id (0 : ℝ)).smul_const w_half)
        simpa only [id_eq, zero_add, one_smul] using h1
      have hd_σ' : DifferentiableAt ℝ σ_S2 (γ_w 0) := by rwa [hγw0]
      have hc_σ := hd_σ'.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hγw_d
      rw [hγw0] at hc_σ
      have hc_i : ∀ i : Fin 3, HasDerivAt (fun t => (σ_S2 (γ_w t)) i) (u_p i) 0 :=
        fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt 0 hc_σ
      have hc_sq : ∀ i : Fin 3,
          HasDerivAt (fun t => ((σ_S2 (γ_w t)) i) ^ 2) (2 * (p i * u_p i)) 0 := by
        intro i
        have h1 := (hc_i i).fun_pow 2
        have hv : (2 : ℕ) * (σ_S2 (γ_w 0) i) ^ (2 - 1) * u_p i = 2 * (p i * u_p i) := by
          rw [hγw0]; dsimp only [p]; ring
        rwa [hv] at h1
      have hsum_d := ((hc_sq 0).fun_add (hc_sq 1)).fun_add (hc_sq 2)
      have hev1 : (fun t : ℝ => ((σ_S2 (γ_w t)) 0) ^ 2 + ((σ_S2 (γ_w t)) 1) ^ 2 +
          ((σ_S2 (γ_w t)) 2) ^ 2) =ᶠ[𝓝 (0 : ℝ)] fun _ => (1 : ℝ) := by
        have hm : (0 : ℝ) ∈ γ_w ⁻¹' shellO_S2 := by change γ_w 0 ∈ shellO_S2; rwa [hγw0]
        filter_upwards [(hOpen_sh.preimage hγw_cont).mem_nhds hm] with t ht
        change sqN (σ_S2 (γ_w t)) = 1
        rw [hsqN_eq, show ‖σ_S2 (γ_w t)‖ = 1 from hσ_S2 _ ht, one_pow]
      have h0 := (hsum_d.congr_of_eventuallyEq hev1.symm).unique (hasDerivAt_const (0 : ℝ) (1 : ℝ))
      rw [PiLp.inner_apply]
      simp only [Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
      linarith
    have hΨ0_ev : Ψ₀ 0 =ᶠ[𝓝 q] (ι_HI ∘ σ_S2) := by
      filter_upwards [hOpen_sh.mem_nhds hq_sh] with x hx
      dsimp only [Ψ₀, nhekBoostedGeodesicMap4, Function.comp_apply]
      rw [mul_zero, (h0_val (σ_S2 x) (hσ_S2 x hx)).1]
    have hfd_Ψ0_ι : fderiv ℝ (Ψ₀ 0) q w_half = fderiv ℝ ι_HI p u_p := by
      rw [hΨ0_ev.fderiv_eq]
      have hd_ι : DifferentiableAt ℝ ι_HI p :=
        (hData_HI.smooth_section.differentiable (by simp)).differentiableAt
      rw [(hd_ι.hasFDerivAt.comp q hd_σ.hasFDerivAt).fderiv]
      rfl
    -- Pair hfd0 with L_p to get c₀ = 0, then with n_p to get c_r = 0, then with itself to get w_half = 0
    let L_p := sectionTransverseNull4 g T f_H ι_HI p
    let n_p := sectionGeneratorVec4 g T ι_HI p
    have hLp_props := hL0_props.2.2 p hp_S2
    have hnp_orth := sectionGeneratorVec4_orthog_and_ne_zero hp_S2 hLor_p.isSymm
      (hData_HI.section_spacelike p hp_S2) (hData_HI.slicing_transverse p hp_S2)
    have hT_split : T (ι_HI p) = n_p + fderiv ℝ ι_HI p (sectionShiftParam3 g T ι_HI p) := by
      dsimp only [n_p]; unfold sectionGeneratorVec4 sectionShiftVec4; abel
    have hbf_lin_left : ∀ (a b : ℝ) (X Y Z W : Vec4),
        bilinForm4 (g (ι_HI p)) (a • X + b • Y + Z) W =
          a * bilinForm4 (g (ι_HI p)) X W +
          b * bilinForm4 (g (ι_HI p)) Y W +
          bilinForm4 (g (ι_HI p)) Z W := by
      intro a b X Y Z W
      unfold bilinForm4
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_four]; ring
    have hbf_symm : ∀ X Y : Vec4,
        bilinForm4 (g (ι_HI p)) X Y = bilinForm4 (g (ι_HI p)) Y X := by
      intro X Y
      have hsym : ∀ μ ν, g (ι_HI p) μ ν = g (ι_HI p) ν μ :=
        fun μ ν => (hLor_p.isSymm.apply μ ν).symm
      unfold bilinForm4; simp only [hsym, Fin.sum_univ_four]; ring
    have hLL_zero : bilinForm4 (g (ι_HI p)) L_p L_p = 0 := hLp_props.1
    have hnL_one : bilinForm4 (g (ι_HI p)) n_p L_p = 1 := hLp_props.2.1
    have hL_orth : ∀ u : Vec3, inner ℝ p u = 0 →
        bilinForm4 (g (ι_HI p)) L_p (fderiv ℝ ι_HI p u) = 0 := hLp_props.2.2
    have hn_orth : ∀ u : Vec3, inner ℝ p u = 0 →
        bilinForm4 (g (ι_HI p)) n_p (fderiv ℝ ι_HI p u) = 0 := hnp_orth.2.1
    have hTL_one : bilinForm4 (g (ι_HI p)) (T (ι_HI p)) L_p = 1 := by
      have h1 : T (ι_HI p) = (1 : ℝ) • n_p + (0 : ℝ) • L_p +
          fderiv ℝ ι_HI p (sectionShiftParam3 g T ι_HI p) := by
        rw [one_smul, zero_smul, add_zero]; exact hT_split
      rw [h1, hbf_lin_left, hnL_one, hbf_symm (fderiv ℝ ι_HI p (sectionShiftParam3 g T ι_HI p)) L_p, hL_orth _ hnp_orth.1]
      ring
    have hc₀_zero : c₀ = 0 := by
      have hp1 := congr_arg (fun V => bilinForm4 (g (ι_HI p)) V L_p) hfd0
      change bilinForm4 (g (ι_HI p))
        (c₀ • T (ι_HI p) + c_r • nhekBoostScale3 a₀ q • L_p + fderiv ℝ (Ψ₀ 0) q w_half) L_p =
        bilinForm4 (g (ι_HI p)) 0 L_p at hp1
      have hzero_bf : bilinForm4 (g (ι_HI p)) 0 L_p = 0 := by unfold bilinForm4; simp
      rw [smul_smul, hbf_lin_left, hzero_bf, hTL_one, hLL_zero,
          hfd_Ψ0_ι, hbf_symm (fderiv ℝ ι_HI p u_p) L_p, hL_orth u_p hup_orth] at hp1
      linarith
    have hcr_zero : c_r = 0 := by
      have hp2 := congr_arg (fun V => bilinForm4 (g (ι_HI p)) V n_p) hfd0
      change bilinForm4 (g (ι_HI p))
        (c₀ • T (ι_HI p) + c_r • nhekBoostScale3 a₀ q • L_p + fderiv ℝ (Ψ₀ 0) q w_half) n_p =
        bilinForm4 (g (ι_HI p)) 0 n_p at hp2
      have hzero_bf : bilinForm4 (g (ι_HI p)) 0 n_p = 0 := by unfold bilinForm4; simp
      rw [smul_smul, hbf_lin_left, hzero_bf, hc₀_zero, zero_mul, zero_add,
          hbf_symm L_p n_p, hnL_one, hfd_Ψ0_ι, hbf_symm (fderiv ℝ ι_HI p u_p) n_p,
          hn_orth u_p hup_orth, add_zero, mul_one] at hp2
      have hΓ_pos : 0 < nhekBoostScale3 a₀ q := by unfold nhekBoostScale3; positivity
      exact (mul_eq_zero.mp hp2).resolve_right hΓ_pos.ne'
    rw [hc₀_zero, hcr_zero, zero_smul, zero_smul, zero_add, zero_add] at hfd0
    have hsec0 := hsec_metric q hq w_half w_half hwh_orth hwh_orth
    rw [hfd0] at hsec0
    have hbf00 : bilinForm4 (g (Ψ₀ 0 q)) 0 0 = 0 := by unfold bilinForm4; simp
    rw [hbf00] at hsec0
    have hc1_pos : 0 < a₀ ^ 2 * (1 + (q 2) ^ 2) := by positivity
    have hc2_nn : 0 ≤ a₀ ^ 2 * ((3 + (q 2) ^ 2) / (1 + (q 2) ^ 2)) *
        (q 0 * w_half 1 - q 1 * w_half 0) * (q 0 * w_half 1 - q 1 * w_half 0) := by
      have h1 : 0 ≤ a₀ ^ 2 * ((3 + (q 2) ^ 2) / (1 + (q 2) ^ 2)) := by positivity
      have h2 : 0 ≤ (q 0 * w_half 1 - q 1 * w_half 0) ^ 2 := sq_nonneg _
      nlinarith only [h1, h2]
    have hww_nn : 0 ≤ inner ℝ w_half w_half := real_inner_self_nonneg
    have hww0 : inner ℝ w_half w_half = 0 := by
      nlinarith only [hsec0, hc1_pos, hc2_nn, hww_nn]
    have hwh_zero : w_half = 0 := inner_self_eq_zero.mp hww0
    have hwt_zero : w_t = 0 := by
      dsimp only [w_half] at hwh_zero
      exact (smul_eq_zero.mp hwh_zero).resolve_left (by norm_num)
    rw [hc₀_zero, hcr_zero, hwt_zero] at hδz_decomp
    have hδz0 : δz = 0 := by rw [hδz_decomp]; ext μ; fin_cases μ <;> simp [mkShell4]
    exact sub_eq_zero.mp hδz0
  -- Choose uniform positive bounds 0 < c_f < C_f for |dφ_f| near {0} × unitSphere2
  have hS2_comp : IsCompact unitSphere2 := isCompact_unitSphere2
  have hS2_ne : unitSphere2.Nonempty := ⟨mkVec3 1 0 0, by
    change ‖mkVec3 1 0 0‖ = 1
    have hsq : ‖mkVec3 1 0 0‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2]; simp [Fin.sum_univ_three]
    nlinarith only [norm_nonneg (mkVec3 1 0 0), hsq]⟩
  have hdφ0_raw := hdφf_cont.comp
    ((continuousOn_const (c := (0 : ℝ))).prodMk continuousOn_id)
    (fun _ hq => (show ((0 : ℝ), _) ∈ P_init from ⟨h0_Ioo, unitSphere2_subset_shellO_S2 hq⟩))
  have hdφ0_cont : ContinuousOn (fun q : Vec3 => |dφ_f (0, q)|) unitSphere2 :=
    (hdφ0_raw.congr fun _ _ => rfl).abs
  rcases hS2_comp.exists_isMinOn hS2_ne hdφ0_cont with ⟨q_min, hq_min, hmin⟩
  rcases hS2_comp.exists_isMaxOn hS2_ne hdφ0_cont with ⟨q_max, hq_max, hmax⟩
  let c_f : ℝ := |dφ_f (0, q_min)| / 2
  let C_f : ℝ := |dφ_f (0, q_max)| + 1
  have hmin_pos : 0 < |dφ_f (0, q_min)| := abs_pos.mpr (hdφf_zero_ne q_min hq_min)
  have hcf_pos : 0 < c_f := half_pos hmin_pos
  have hcf_le_Cf : c_f ≤ C_f := by
    have hle : |dφ_f (0, q_min)| ≤ |dφ_f (0, q_max)| := hmax hq_min
    dsimp only [c_f, C_f]; linarith
  -- Open tube around {0} × unitSphere2 inside P_init
  have hJdet_psi_cont : ContinuousOn
      (fun p : ℝ × Vec3 => (jacobianMat4 Ξ_shell (modelShellPsi04 p.1 p.2)).det) P_init := by
    have hJ_sm := contDiffOn_jacobianMat4 (isOpen_modelShellCollar4 r_init) hΞ0_sm
    have hdet_sm := contDiffOn_matrix4_det hJ_sm
    have hraw := hdet_sm.continuousOn.comp (contDiffOn_modelShellPsi04 r_init).continuousOn
      fun p hp => (modelShellPsi04_properties hr_init_pos hr_init_half ha₀).1 p.1 hp.1 p.2 hp.2
    exact hraw.congr fun ⟨_, _⟩ _ => rfl
  let W_good : Set (ℝ × Vec3) :=
    {p ∈ P_init | (jacobianMat4 Ξ_shell (modelShellPsi04 p.1 p.2)).det ≠ 0 ∧
      c_f < |dφ_f p| ∧ |dφ_f p| < C_f}
  have hOpenW : IsOpen W_good := by
    have h1 : IsOpen {p ∈ P_init | (jacobianMat4 Ξ_shell (modelShellPsi04 p.1 p.2)).det ≠ 0} :=
      hJdet_psi_cont.isOpen_inter_preimage hOpenP isOpen_compl_singleton
    have h2 : IsOpen {p ∈ P_init | |dφ_f p| ∈ Ioo c_f C_f} :=
      hdφf_cont.abs.isOpen_inter_preimage hOpenP isOpen_Ioo
    have hEqW : W_good =
        {p ∈ P_init | (jacobianMat4 Ξ_shell (modelShellPsi04 p.1 p.2)).det ≠ 0} ∩
        {p ∈ P_init | |dφ_f p| ∈ Ioo c_f C_f} := by
      ext p
      simp only [W_good, Set.mem_sep_iff, Set.mem_inter_iff, Set.mem_Ioo]
      tauto
    rw [hEqW]
    exact h1.inter h2
  have h0_in_W : ∀ q ∈ unitSphere2, ((0 : ℝ), q) ∈ W_good := by
    intro q hq
    have hlo : c_f < |dφ_f (0, q)| := by
      have h1 : |dφ_f (0, q_min)| ≤ |dφ_f (0, q)| := hmin hq
      dsimp only [c_f]; linarith
    have hhi : |dφ_f (0, q)| < C_f := by
      have h1 : |dφ_f (0, q)| ≤ |dφ_f (0, q_max)| := hmax hq
      dsimp only [C_f]; linarith
    exact ⟨⟨h0_Ioo, unitSphere2_subset_shellO_S2 hq⟩, hdet_psi0_ne q hq, hlo, hhi⟩
  -- Finite-subcover tube lemma over compact unitSphere2
  have hpt_nhds : ∀ q : unitSphere2,
      ∃ (ε : ℝ) (V : Set Vec3), 0 < ε ∧ IsOpen V ∧ (q : Vec3) ∈ V ∧
        Ioo (-ε) ε ×ˢ V ⊆ W_good := by
    intro q
    rcases mem_nhds_prod_iff.mp (hOpenW.mem_nhds (h0_in_W q.1 q.2)) with
      ⟨U_r, hUr, V_q, hVq, hsub⟩
    rcases Metric.mem_nhds_iff.mp hUr with ⟨ε, hε_pos, hball_sub⟩
    rcases _root_.mem_nhds_iff.mp hVq with ⟨V, hV_sub, hOpenV, hqV⟩
    refine ⟨ε, V, hε_pos, hOpenV, hqV, fun p hp => hsub ⟨hball_sub ?_, hV_sub hp.2⟩⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    exact abs_lt.mpr hp.1
  choose ε_fn V_fn hε_pos hOpenV hq_in_V hprod_sub using hpt_nhds
  have hcover : unitSphere2 ⊆ ⋃ q : unitSphere2, V_fn q :=
    fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hq_in_V ⟨x, hx⟩⟩
  rcases hS2_comp.elim_finite_subcover V_fn hOpenV hcover with ⟨F_idx, hF_cover⟩
  rcases hS2_ne with ⟨q_ne, hq_ne⟩
  rcases mem_iUnion₂.mp (hF_cover hq_ne) with ⟨i₀, hi₀, _⟩
  have hF_ne : F_idx.Nonempty := ⟨i₀, hi₀⟩
  let r_tube : ℝ := min (r_init / 2) (F_idx.inf' hF_ne ε_fn)
  have hrt_pos : 0 < r_tube :=
    lt_min (half_pos hr_init_pos) ((Finset.lt_inf'_iff hF_ne).mpr fun i _ => hε_pos i)
  let r₁ : ℝ := r_tube / 2
  have hr₁_pos : 0 < r₁ := half_pos hrt_pos
  have hr₁_lt_tube : r₁ < r_tube := half_lt_self hrt_pos
  have hr₁_lt_init : r₁ < r_init := by
    have h1 : r_tube ≤ r_init / 2 := min_le_left _ _
    linarith
  have hr₁_le_init : r₁ ≤ r_init := hr₁_lt_init.le
  have hr₁_half : r₁ ≤ 1 / 2 := le_trans hr₁_le_init hr_init_half
  have hr₁_fn : r₁ ≤ r_fn0 := le_trans hr₁_le_init hr_init_fn
  have htube_W : ∀ r ∈ Icc (-r₁) r₁, ∀ q ∈ unitSphere2, (r, q) ∈ W_good := by
    intro r hr q hq
    rcases mem_iUnion₂.mp (hF_cover hq) with ⟨i, hi, hq_Vi⟩
    have hε_le : r_tube ≤ ε_fn i := le_trans (min_le_right _ _) (Finset.inf'_le ε_fn hi)
    have hr_i : r ∈ Ioo (-ε_fn i) (ε_fn i) :=
      ⟨by linarith [hr.1, hr₁_lt_tube, hε_le], by linarith [hr.2, hr₁_lt_tube, hε_le]⟩
    exact hprod_sub i ⟨hr_i, hq_Vi⟩
  -- 1. Nonsingular Jacobian on all of modelShellCollar4 r₁ via ΦT-equivariance
  have hΞ1_sm : ContDiffOn ℝ (⊤ : ℕ∞) Ξ_shell (modelShellCollar4 r₁) :=
    hΞ0_sm.mono (modelShellCollar4_mono hr₁_le_init)
  have hΞ1_maps : MapsTo Ξ_shell (modelShellCollar4 r₁) Ω :=
    hΞ0_maps.mono_left (modelShellCollar4_mono hr₁_le_init)
  have hdet_r1 : ∀ z ∈ modelShellCollar4 r₁, (jacobianMat4 Ξ_shell z).det ≠ 0 := by
    intro z hz
    rcases (modelShellPsi04_properties hr₁_pos hr₁_half ha₀).2.2.2.2.2.1 z hz with
      ⟨v, q, hq_S2, hv_eq⟩
    let r := modelShellRfn4 z
    have hr_Icc : r ∈ Icc (-r₁) r₁ := abs_le.mp (le_of_lt hz)
    let z₀ := modelShellPsi04 r q
    have hz₀_U0 : z₀ ∈ modelShellCollar4 r_init :=
      (modelShellPsi04_properties hr_init_pos hr_init_half ha₀).1 r
        ⟨by linarith [hr_Icc.1, hr₁_lt_init], by linarith [hr_Icc.2, hr₁_lt_init]⟩
        q (unitSphere2_subset_shellO_S2 hq_S2)
    have hdet_z₀ : (jacobianMat4 Ξ_shell z₀).det ≠ 0 := (htube_W r hr_Icc q hq_S2).2.1
    have hΦT_det := jacobianMat4_flowT_det_ne_zero hOpenΩ hData_HI.smooth_flow_T
      hData_HI.flow_mapsTo hData_HI.flow_zero hData_HI.flow_add v (hΞ0_maps hz₀_U0)
    have hd_z₀ : DifferentiableAt ℝ Ξ_shell z₀ :=
      (hΞ0_sm.contDiffAt ((isOpen_modelShellCollar4 r_init).mem_nhds hz₀_U0)).differentiableAt
        (by simp)
    have hd_z : DifferentiableAt ℝ Ξ_shell z :=
      (hΞ0_sm.contDiffAt ((isOpen_modelShellCollar4 r_init).mem_nhds
        (modelShellCollar4_mono hr₁_le_init hz))).differentiableAt (by simp)
    have hd_tr : DifferentiableAt ℝ (modelShellFlowT4 v) z₀ :=
      ((contDiff_modelShellFlowT4.comp (contDiff_const.prodMk contDiff_id)).differentiable
        (by simp)).differentiableAt
    have hev_eq : (Ξ_shell ∘ modelShellFlowT4 v) =ᶠ[𝓝 z₀] (ΦT v ∘ Ξ_shell) := by
      filter_upwards [(isOpen_modelShellCollar4 r_init).mem_nhds hz₀_U0] with w hw
      exact hΞ0_flowT v w hw
    have hJ_mul : jacobianMat4 Ξ_shell z * jacobianMat4 (modelShellFlowT4 v) z₀ =
        jacobianMat4 (ΦT v) (Ξ_shell z₀) * jacobianMat4 Ξ_shell z₀ := by
      have hcoord : ∀ (F : Vec4 → Vec4) (x : Vec4), DifferentiableAt ℝ F x →
          ∀ a b : Fin 4, jacobianMat4 F x a b = (fderiv ℝ F x (basisVec4 b)) a := by
        intro F x hdF a b
        have hc := (EuclideanSpace.proj (𝕜 := ℝ) a).hasFDerivAt.comp x hdF.hasFDerivAt
        change fderiv ℝ (fun u => F u a) x (basisVec4 b) = _
        have hc' : HasFDerivAt (fun u => F u a)
            ((EuclideanSpace.proj (𝕜 := ℝ) a).comp (fderiv ℝ F x)) x := hc
        rw [hc'.fderiv]; rfl
      have hfd1 : (fderiv ℝ Ξ_shell z).comp (fderiv ℝ (modelShellFlowT4 v) z₀) =
          fderiv ℝ (Ξ_shell ∘ modelShellFlowT4 v) z₀ := by
        have hd_z' : DifferentiableAt ℝ Ξ_shell (modelShellFlowT4 v z₀) := by rwa [hv_eq]
        have hc := (hd_z'.hasFDerivAt.comp z₀ hd_tr.hasFDerivAt).fderiv.symm
        rwa [hv_eq] at hc
      have hfd2 : (fderiv ℝ (ΦT v) (Ξ_shell z₀)).comp (fderiv ℝ Ξ_shell z₀) =
          fderiv ℝ (ΦT v ∘ Ξ_shell) z₀ :=
        (hΦT_det.1.hasFDerivAt.comp z₀ hd_z₀.hasFDerivAt).fderiv.symm
      have hfd_eq : (fderiv ℝ Ξ_shell z).comp (fderiv ℝ (modelShellFlowT4 v) z₀) =
          (fderiv ℝ (ΦT v) (Ξ_shell z₀)).comp (fderiv ℝ Ξ_shell z₀) :=
        hfd1.trans (hev_eq.fderiv_eq.trans hfd2.symm)
      have hmat_comp : ∀ (F G : Vec4 → Vec4) (x : Vec4),
          DifferentiableAt ℝ G x → DifferentiableAt ℝ F (G x) →
          ∀ a b : Fin 4,
            (jacobianMat4 F (G x) * jacobianMat4 G x) a b =
              (((fderiv ℝ F (G x)).comp (fderiv ℝ G x)) (basisVec4 b)) a := by
        intro F G x hdG hdF a b
        rw [Matrix.mul_apply, ContinuousLinearMap.comp_apply]
        simp_rw [hcoord F (G x) hdF, hcoord G x hdG]
        have hvec : fderiv ℝ G x (basisVec4 b) =
            ∑ k : Fin 4, ((fderiv ℝ G x (basisVec4 b)) k) • basisVec4 k := by
          ext k; fin_cases k <;> simp [Fin.sum_univ_four, basisVec4]
        conv_rhs => rw [hvec]
        rw [map_sum]
        simp only [Fin.sum_univ_four, PiLp.add_apply, map_smul, PiLp.smul_apply, smul_eq_mul]
        ring
      ext a b
      have hd_z' : DifferentiableAt ℝ Ξ_shell (modelShellFlowT4 v z₀) := by rwa [hv_eq]
      have hl := hmat_comp Ξ_shell (modelShellFlowT4 v) z₀ hd_tr hd_z' a b
      rw [hv_eq] at hl
      rw [hl, hfd_eq, ← hmat_comp (ΦT v) Ξ_shell z₀ hd_z₀ hΦT_det.1 a b]
    have hJ_tr : jacobianMat4 (modelShellFlowT4 v) z₀ = 1 :=
      jacobianMat4_add_const (v • basisVec4 0) z₀
    rw [hJ_tr, Matrix.mul_one] at hJ_mul
    rw [hJ_mul, Matrix.det_mul]
    exact mul_ne_zero hΦT_det.2 hdet_z₀
  -- 2. Uniform f_H radial bounds via Mean Value Theorem
  have hfH_psi : ∀ r ∈ Icc (-r₁) r₁, ∀ q ∈ unitSphere2,
      c_f * |r| ≤ |f_H (Ψ₀ r q)| ∧ |f_H (Ψ₀ r q)| ≤ C_f * |r| := by
    intro r hr q hq
    have hq_sh := unitSphere2_subset_shellO_S2 hq
    have hf0 : f_H (Ψ₀ 0 q) = 0 := by
      rw [hΨ₀_zero_eq q hq]
      have hpH : ι_HI (σ_S2 q) ∈ H := hData_HI.section_mapsTo (hσ_S2 q hq_sh)
      rw [hData_HI.horizon_def] at hpH
      exact hpH.2
    by_cases hr0 : r = 0
    · subst hr0; rw [hf0, abs_zero, mul_zero, mul_zero]; exact ⟨le_rfl, le_rfl⟩
    · rcases lt_or_gt_of_ne hr0 with hr_neg | hr_pos
      · have hcont_sub : ContinuousOn (fun s => f_H (Ψ₀ s q)) (Icc r 0) :=
          fun s hs => (hdφf_hasDeriv s
            ⟨by linarith [hs.1, hr.1, hr₁_lt_init], by linarith [hs.2, hr₁_lt_init]⟩
            q hq_sh).continuousAt.continuousWithinAt
        rcases exists_hasDerivAt_eq_slope (fun s => f_H (Ψ₀ s q)) (fun s => dφ_f (s, q))
            hr_neg hcont_sub
            (fun s hs => hdφf_hasDeriv s
              ⟨by linarith [hs.1, hr.1, hr₁_lt_init], by linarith [hs.2, hr₁_lt_init]⟩ q hq_sh)
          with ⟨ξ, hξ, hslope⟩
        have hξ_Icc : ξ ∈ Icc (-r₁) r₁ := ⟨by linarith [hξ.1, hr.1], by linarith [hξ.2, hr₁_pos]⟩
        have hWξ := htube_W ξ hξ_Icc q hq
        have heq_abs : |f_H (Ψ₀ r q)| = |dφ_f (ξ, q)| * |r| := by
          have h1 : f_H (Ψ₀ r q) = dφ_f (ξ, q) * r := by
            have h0r : (0 : ℝ) - r ≠ 0 := by linarith
            rw [hf0, eq_div_iff h0r] at hslope
            linear_combination hslope
          rw [h1, abs_mul]
        rw [heq_abs]
        exact ⟨mul_le_mul_of_nonneg_right hWξ.2.2.1.le (abs_nonneg r),
               mul_le_mul_of_nonneg_right hWξ.2.2.2.le (abs_nonneg r)⟩
      · have hcont_sub : ContinuousOn (fun s => f_H (Ψ₀ s q)) (Icc 0 r) :=
          fun s hs => (hdφf_hasDeriv s
            ⟨by linarith [hs.1, hr₁_lt_init], by linarith [hs.2, hr.2, hr₁_lt_init]⟩
            q hq_sh).continuousAt.continuousWithinAt
        rcases exists_hasDerivAt_eq_slope (fun s => f_H (Ψ₀ s q)) (fun s => dφ_f (s, q))
            hr_pos hcont_sub
            (fun s hs => hdφf_hasDeriv s
              ⟨by linarith [hs.1, hr₁_lt_init], by linarith [hs.2, hr.2, hr₁_lt_init]⟩ q hq_sh)
          with ⟨ξ, hξ, hslope⟩
        have hξ_Icc : ξ ∈ Icc (-r₁) r₁ := ⟨by linarith [hξ.1, hr₁_pos], by linarith [hξ.2, hr.2]⟩
        have hWξ := htube_W ξ hξ_Icc q hq
        have heq_abs : |f_H (Ψ₀ r q)| = |dφ_f (ξ, q)| * |r| := by
          have h1 : f_H (Ψ₀ r q) = dφ_f (ξ, q) * r := by
            rw [hf0, sub_zero, sub_zero] at hslope
            field_simp [hr0] at hslope
            linarith
          rw [h1, abs_mul]
        rw [heq_abs]
        exact ⟨mul_le_mul_of_nonneg_right hWξ.2.2.1.le (abs_nonneg r),
               mul_le_mul_of_nonneg_right hWξ.2.2.2.le (abs_nonneg r)⟩
  have hfH_shell : ∀ z ∈ modelShellCollar4 r₁,
      c_f * |modelShellRfn4 z| ≤ |f_H (Ξ_shell z)| ∧
      |f_H (Ξ_shell z)| ≤ C_f * |modelShellRfn4 z| := by
    intro z hz
    rcases (modelShellPsi04_properties hr₁_pos hr₁_half ha₀).2.2.2.2.2.1 z hz with
      ⟨v, q, hq_S2, hv_eq⟩
    let r := modelShellRfn4 z
    have hr_Icc : r ∈ Icc (-r₁) r₁ := abs_le.mp (le_of_lt hz)
    have hr_init_Ioo : r ∈ Ioo (-r_init) r_init :=
      ⟨by linarith [hr_Icc.1, hr₁_lt_init], by linarith [hr_Icc.2, hr₁_lt_init]⟩
    have hψ_U0 : modelShellPsi04 r q ∈ modelShellCollar4 r_init :=
      (modelShellPsi04_properties hr_init_pos hr_init_half ha₀).1 r hr_init_Ioo q
        (unitSphere2_subset_shellO_S2 hq_S2)
    have hΞ_eq : Ξ_shell z = ΦT v (Ψ₀ r q) := by
      rw [← hv_eq]
      change Ξ_shell (modelShellFlowT4 v (modelShellPsi04 r q)) = ΦT v (Ψ₀ r q)
      dsimp only [Ξ_shell, Ψ₀, σ_S2]
      rw [hΞ0_flowT v _ hψ_U0, hΞ0_psi r hr_init_Ioo q
        (unitSphere2_subset_shellO_S2 hq_S2)]
    have hΨ_in_Ω : Ψ₀ r q ∈ Ω := hΨ₀_Ω (r, q) ⟨hr_init_Ioo, unitSphere2_subset_shellO_S2 hq_S2⟩
    rw [hΞ_eq, hData_HI.fH_stationary v (Ψ₀ r q) hΨ_in_Ω]
    exact hfH_psi r hr_Icc q hq_S2
  -- 3. Exact horizon preimage and global bijection BijOn Ξ_shell (modelShellHorizon4 r₁) H
  have hpre_H : {z ∈ modelShellCollar4 r₁ | Ξ_shell z ∈ H} = modelShellHorizon4 r₁ := by
    ext z
    simp only [modelShellHorizon4, mem_sep_iff]
    refine ⟨fun ⟨hz, hH⟩ => ⟨hz, ?_⟩, fun ⟨hz, hrf0⟩ => ⟨hz, ?_⟩⟩
    · rw [hData_HI.horizon_def] at hH
      have hbd := (hfH_shell z hz).1
      rw [hH.2, abs_zero] at hbd
      have habs0 : |modelShellRfn4 z| = 0 := by
        nlinarith only [hbd, hcf_pos, abs_nonneg (modelShellRfn4 z)]
      exact abs_eq_zero.mp habs0
    · rw [hData_HI.horizon_def]
      refine ⟨hΞ1_maps hz, ?_⟩
      have hbd := (hfH_shell z hz).2
      rw [hrf0, abs_zero, mul_zero] at hbd
      exact abs_eq_zero.mp (le_antisymm hbd (abs_nonneg _))
  have hbij_H : BijOn Ξ_shell (modelShellHorizon4 r₁) H := by
    have hmaps_H : MapsTo Ξ_shell (modelShellHorizon4 r₁) H := by
      intro z hz
      have h1 : z ∈ {w ∈ modelShellCollar4 r₁ | Ξ_shell w ∈ H} := by rwa [hpre_H]
      exact h1.2
    have hval_H : ∀ z ∈ modelShellHorizon4 r₁,
        let q := radProjS2 (spatialVec3 z)
        q ∈ unitSphere2 ∧ z = mkShell4 (z 0) ((2 : ℝ) • q) ∧
        Ξ_shell z = ΦT (z 0) (ι_HI (σ_S2 q)) := by
      intro z hz
      have hrad2 : shellRadius4 z = 2 := by
        rw [modelShellHorizon4_eq r₁ hr₁_pos] at hz; exact hz
      have hnz : spatialVec3 z ≠ 0 :=
        (modelShellCollar4_radius_bounds hr₁_half hz.1).2.2.1
      let q := radProjS2 (spatialVec3 z)
      have hq_S2 : q ∈ unitSphere2 := radProjS2_mem_unitSphere2 hnz
      have hsp_eq : spatialVec3 z = (2 : ℝ) • q := by
        dsimp only [q, radProjS2]
        have h1 : ‖spatialVec3 z‖ = 2 := hrad2
        rw [h1, smul_smul]; norm_num
      have hz_eq : z = mkShell4 (z 0) ((2 : ℝ) • q) := by
        conv_lhs => rw [← mkShell4_spatialVec3 z, hsp_eq]
      have hz_flow : z = modelShellFlowT4 (z 0) (modelShellPsi04 0 q) := by
        conv_lhs => rw [hz_eq]
        unfold modelShellFlowT4 modelShellPsi04
        rw [add_zero, radProjS2_eq_self hq_S2]
        ext μ; fin_cases μ <;> simp [mkShell4, mkVec4, basisVec4]
      have hψ0_U0 : modelShellPsi04 0 q ∈ modelShellCollar4 r_init :=
        (modelShellPsi04_properties hr_init_pos hr_init_half ha₀).1 0 h0_Ioo q
          (unitSphere2_subset_shellO_S2 hq_S2)
      have hΞ_z : Ξ_shell z = ΦT (z 0) (ι_HI (σ_S2 q)) := by
        conv_lhs => rw [hz_flow]
        have h1 : Ξ_shell (modelShellFlowT4 (z 0) (modelShellPsi04 0 q)) =
            ΦT (z 0) (Ψ₀ 0 q) := by
          dsimp only [Ξ_shell, Ψ₀, σ_S2]
          rw [hΞ0_flowT (z 0) _ hψ0_U0, hΞ0_psi 0 h0_Ioo q (unitSphere2_subset_shellO_S2 hq_S2)]
        rw [h1, hΨ₀_zero_eq q hq_S2]
      exact ⟨hq_S2, hz_eq, hΞ_z⟩
    refine ⟨hmaps_H, ?_, ?_⟩
    · intro z₁ hz₁ z₂ hz₂ hEq
      rcases hval_H z₁ hz₁ with ⟨hq₁, hz₁_eq, hΞ₁⟩
      rcases hval_H z₂ hz₂ with ⟨hq₂, hz₂_eq, hΞ₂⟩
      rw [hΞ₁, hΞ₂] at hEq
      have hsb := hData_HI.slicing_bijective (z₁ 0) (z₂ 0)
        (σ_S2 (radProjS2 (spatialVec3 z₁))) (hσ_bij.1 hq₁)
        (σ_S2 (radProjS2 (spatialVec3 z₂))) (hσ_bij.1 hq₂) hEq
      have hq_eq : radProjS2 (spatialVec3 z₁) = radProjS2 (spatialVec3 z₂) :=
        hσ_bij.2.1 hq₁ hq₂ hsb.2
      rw [hz₁_eq, hz₂_eq, hsb.1, hq_eq]
    · intro y hy
      have hy' := hy
      rw [hData_HI.horizon_slicing] at hy'
      rcases hy' with ⟨s, p, hp_S2, rfl⟩
      rcases hσ_bij.2.2 hp_S2 with ⟨q, hq_S2, hσ_q⟩
      let z : Vec4 := mkShell4 s ((2 : ℝ) • q)
      have hz_rad : shellRadius4 z = 2 := by
        unfold shellRadius4; dsimp only [z]
        rw [spatialVec3_mkShell4, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
            show ‖q‖ = 1 from hq_S2, mul_one]
      have hz_H : z ∈ modelShellHorizon4 r₁ := by
        rw [modelShellHorizon4_eq r₁ hr₁_pos]; exact hz_rad
      refine ⟨z, hz_H, ?_⟩
      have hpr_z : radProjS2 (spatialVec3 z) = q := by
        dsimp only [z]; rw [spatialVec3_mkShell4, radProjS2_smul_pos (by norm_num : (0 : ℝ) < 2),
          radProjS2_eq_self hq_S2]
      rw [(hval_H z hz_H).2.2, show z 0 = s from rfl, hpr_z]
      dsimp only [σ_S2]
      rw [hσ_q]
  -- 4. Pullback vacuum Einstein satisfaction
  have hVac_W := satisfiesEinsteinVacuum4_pullbackSym2_4 (isOpen_modelShellCollar4 r₁)
    hΞ1_sm hΞ1_maps hdet_r1 hData_HI.vacuum
  exact ⟨r₁, c_f, C_f, hr₁_pos, hr₁_half, hr₁_fn, hcf_pos, hcf_le_Cf,
    hΞ1_sm, hΞ1_maps, hdet_r1, hfH_psi, hfH_shell, hpre_H, hbij_H, hVac_W⟩

end TruthMines.RotatingDegenerateHawkingRigidity
