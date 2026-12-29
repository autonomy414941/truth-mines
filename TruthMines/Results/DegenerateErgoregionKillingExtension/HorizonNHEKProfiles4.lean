module

public import Mathlib.Analysis.Calculus.MeanValue
public import TruthMines.Results.DegenerateErgoregionKillingExtension.HorizonNHEKStructure4

/-!
# Horizon Area Moment Map, Kunduri–Lucietti Vacuum ODE Integration, and Corotating Horizon Ricci Jets

Establishes the global area moment map and local corotating horizon Ricci-ODE reduction on the
`S¹`-invariant horizon cross-section `unitSphere3` of any smooth (`C^∞`, non-analytic) 4D stationary
pure-vacuum exterior spacetime `S : RotatingDegenerateVacuumExterior4`:

1. **Global Smooth Area Moment Map `U_H : S² → [0, U_tot]` (`U_tot > 0`) and Bochner Pole Limits**:
   Proves `S.sphereFlow3`-invariance of the Riemannian area 2-form on `unitSphere3`, establishes
   symmetry of the Fréchet derivative of the radially pulled-back contraction 1-form
   `S.horizonMomentOneForm3` across `exteriorBall3 (1 / 2)`, integrates it globally via
   `exists_smooth_potential_on_exteriorBall3`, and evaluates the Bochner pole limits `±2` at the
   global extrema `u_south` (`U_H = 0`) and `u_north` (`U_H = U_tot > 0`).
2. **Kunduri–Lucietti Local Vacuum ODE Integration & Corotating Horizon Ricci Jet Evaluation**:
   Integrates the degenerate (`κ = 0`) 4D pure-vacuum horizon ODE system (`kunduri_lucietti_local_ode`)
   to quadratic polynomials `G` and `Q = G P` with `2 G G'' - (G')² = c₀²` and
   `G Q'' + Q G'' - G' Q' = 0`, and evaluates the corotating orthogonal horizon Ricci jets
   (`ricci4_corot_horizon_jet`).
-/

@[expose] public section

noncomputable section

open Filter Finset Matrix MeasureTheory Metric Set Topology
open scoped ContDiff Interval NNReal

namespace TruthMines.DegenerateErgoregionKillingExtension

/-! ### 1. Global smooth horizon area moment map `U_H` and Bochner pole limits -/

lemma det3_linear_comb2 (w E₁ E₂ : Vec3) (x₁ x₂ y₁ y₂ : ℝ) :
    det3 w (x₁ • E₁ + x₂ • E₂) (y₁ • E₁ + y₂ • E₂) =
      (x₁ * y₂ - x₂ * y₁) * det3 w E₁ E₂ := by
  simp only [det3, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

lemma cross3_cross3_left (a b c : Vec3) :
    cross3 (cross3 a b) c =
      (∑ i : Fin 3, a i * c i) • b - (∑ i : Fin 3, b i * c i) • a := by
  ext k
  fin_cases k <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, cross3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three] <;>
    ring

lemma euclid_tangent_decomp3 {u Z v : Vec3}
    (hu : u ∈ unitSphere3) (hZ_ne : Z ≠ 0)
    (huZ : (∑ i : Fin 3, u i * Z i) = 0)
    (huv : (∑ i : Fin 3, u i * v i) = 0) :
    let r2 : ℝ := euclidNormSq3 Z
    let W : Vec3 := cross3 u Z
    v = ((∑ i : Fin 3, Z i * v i) / r2) • Z + ((∑ i : Fin 3, W i * v i) / r2) • W := by
  intro r2 W
  have hr2_pos : 0 < r2 := by
    by_contra hle
    push Not at hle
    apply hZ_ne
    ext i
    have hi : Z i ^ 2 ≤ r2 := by
      dsimp only [r2, euclidNormSq3]
      exact single_le_sum (fun j _ => sq_nonneg (Z j)) (mem_univ i)
    exact sq_eq_zero_iff.mp (le_antisymm (hi.trans hle) (sq_nonneg _))
  have hr2_ne : r2 ≠ 0 := ne_of_gt hr2_pos
  have hu_sq : euclidNormSq3 u = 1 := hu
  have hW_sq : euclidNormSq3 W = r2 := by
    dsimp only [W, r2]
    rw [euclidNormSq3_cross3, hu_sq, huZ, one_mul, sq, mul_zero, sub_zero]
  have hZ_dot : (∑ i : Fin 3, Z i * Z i) = r2 := by
    dsimp only [r2, euclidNormSq3]; simp [sq]
  have hW_dot : (∑ i : Fin 3, W i * W i) = r2 := by
    rw [← hW_sq]; unfold euclidNormSq3; simp [sq]
  have huW : (∑ i : Fin 3, u i * W i) = 0 := dot_cross3_left u Z
  have hZW : (∑ i : Fin 3, Z i * W i) = 0 := dot_cross3_right u Z
  have hWZ : (∑ i : Fin 3, W i * Z i) = 0 := by simpa only [mul_comm] using hZW
  let d : Vec3 :=
    v - (((∑ i : Fin 3, Z i * v i) / r2) • Z + ((∑ i : Fin 3, W i * v i) / r2) • W)
  have hud : (∑ i : Fin 3, u i * d i) = 0 := by
    have h1 : (∑ i : Fin 3, u i * d i) =
        (∑ i : Fin 3, u i * v i) -
          ((∑ i : Fin 3, Z i * v i) / r2) * (∑ i : Fin 3, u i * Z i) -
          ((∑ i : Fin 3, W i * v i) / r2) * (∑ i : Fin 3, u i * W i) := by
      dsimp only [d]
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]
      ring
    rw [h1, huv, huZ, huW]; ring
  have hZd : (∑ i : Fin 3, Z i * d i) = 0 := by
    have h1 : (∑ i : Fin 3, Z i * d i) =
        (∑ i : Fin 3, Z i * v i) -
          ((∑ i : Fin 3, Z i * v i) / r2) * (∑ i : Fin 3, Z i * Z i) -
          ((∑ i : Fin 3, W i * v i) / r2) * (∑ i : Fin 3, Z i * W i) := by
      dsimp only [d]
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]
      ring
    rw [h1, hZ_dot, hZW]; field_simp [hr2_ne]; ring
  have hWd : (∑ i : Fin 3, W i * d i) = 0 := by
    have h1 : (∑ i : Fin 3, W i * d i) =
        (∑ i : Fin 3, W i * v i) -
          ((∑ i : Fin 3, Z i * v i) / r2) * (∑ i : Fin 3, W i * Z i) -
          ((∑ i : Fin 3, W i * v i) / r2) * (∑ i : Fin 3, W i * W i) := by
      dsimp only [d]
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]
      ring
    rw [h1, hWZ, hW_dot]; field_simp [hr2_ne]; ring
  have hcross_Wd : cross3 W d = 0 := by
    dsimp only [W]
    rw [cross3_cross3_left, hud, hZd, zero_smul, zero_smul, sub_zero]
  have hd_sq0 : euclidNormSq3 d = 0 := by
    have h0 : euclidNormSq3 (cross3 W d) = 0 := by
      rw [hcross_Wd]; unfold euclidNormSq3; simp
    rw [euclidNormSq3_cross3, hW_sq, hWd, sq, mul_zero, sub_zero] at h0
    exact (mul_eq_zero.mp h0).resolve_left hr2_ne
  have hd0 : d = 0 := by
    ext i
    have hi : d i ^ 2 ≤ euclidNormSq3 d := by
      unfold euclidNormSq3
      exact single_le_sum (fun j _ => sq_nonneg (d j)) (mem_univ i)
    rw [hd_sq0] at hi
    exact sq_eq_zero_iff.mp (le_antisymm hi (sq_nonneg _))
  exact sub_eq_zero.mp hd0

namespace RotatingDegenerateVacuumExterior4

lemma fderiv_radialProj3_on_exteriorBall3 {R : ℝ} (hR : 0 < R)
    {y : Vec3} (hy : y ∈ exteriorBall3 R) (w : Vec3) :
    fderiv ℝ radialProj3 y w = (euclidNorm3 y)⁻¹ • tangProj3 (radialProj3 y) w := by
  let _ := hR
  let r := euclidNorm3 y
  have hr_pos : 0 < r := euclidNorm3_pos_of_mem_exteriorBall3 hy
  have hrinv_pos : 0 < r⁻¹ := inv_pos.mpr hr_pos
  let u := radialProj3 y
  have hu : u ∈ unitSphere3 := radialProj3_mem_unitSphere3 (euclidNormSq3_pos_of_mem_exteriorBall3 hy)
  have hu_ext : u ∈ exteriorBall3 (1 / 2 : ℝ) := by
    change (1 / 2 : ℝ) ^ 2 < euclidNormSq3 u
    have hu1 : euclidNormSq3 u = 1 := hu
    rw [hu1]; norm_num
  have hdiff_u : DifferentiableAt ℝ radialProj3 u :=
    ((contDiffOn_radialProj3.contDiffAt
      ((isOpen_exteriorBall3 (1 / 2 : ℝ)).mem_nhds hu_ext)).of_le
      (by simp)).differentiableAt one_ne_zero
  let S_lin : Vec3 →L[ℝ] Vec3 := r⁻¹ • ContinuousLinearMap.id ℝ Vec3
  have hSy : S_lin y = u := rfl
  have hat_u : HasFDerivAt radialProj3 (fderiv ℝ radialProj3 u) (S_lin y) := by
    rw [hSy]; exact hdiff_u.hasFDerivAt
  have hcomp := hat_u.comp y (S_lin.hasFDerivAt (x := y))
  have heq : (radialProj3 ∘ S_lin) = radialProj3 := by
    ext z i
    exact congr_fun (radialProj3_smul_pos hrinv_pos z) i
  rw [heq] at hcomp
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply]
  dsimp only [S_lin]
  rw [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply, map_smul,
      fderiv_radialProj3_on_unitSphere3 hu w]

/-- Squared `S¹`-orbit norm `P_H(w) = g_S(w)(Ẑ(w), Ẑ(w))` on `unitSphere3`. -/
def horizonOrbitNormSq3 (S : RotatingDegenerateVacuumExterior4) (w : Vec3) : ℝ :=
  quadForm3 (S.sphereMetric3 w) (S.sphereGen3 w)

lemma horizonOrbitNormSq3_pos_on_regSphere3 (S : RotatingDegenerateVacuumExterior4)
    {w : Vec3} (hw : w ∈ S.regSphere3) :
    0 < S.horizonOrbitNormSq3 w :=
  S.sphereMetric3_posDef hw.1 hw.2

lemma horizonOrbitNormSq3_flow_invariant (S : RotatingDegenerateVacuumExterior4)
    (α : ℝ) {w : Vec3} (hw : w ∈ unitSphere3) :
    S.horizonOrbitNormSq3 (S.sphereFlow3 α w) = S.horizonOrbitNormSq3 w := by
  unfold horizonOrbitNormSq3 quadForm3
  rw [← S.fderiv_sphereFlow3_sphereGen3 α (S.unitSphere3_sub_sphereShell3 hw)]
  exact S.sphereFlow3_isometry_tangent α hw
    (S.sphereGen3_tangent_unitSphere3 hw) (S.sphereGen3_tangent_unitSphere3 hw)

/-- Radially pulled-back covector field representing `π_sph^* (ι_{Ẑ} ω_S)` on `exteriorBall3 (1 / 2)`. -/
def horizonMomentCovec3 (S : RotatingDegenerateVacuumExterior4) (y : Vec3) : Vec3 :=
  ((euclidNorm3 y)⁻¹ * Real.sqrt (S.sphereMetric3 (radialProj3 y)).det) •
    cross3 (radialProj3 y) (S.sphereGen3 (radialProj3 y))

/-- Radially pulled-back 1-form `β = π_sph^* (ι_{Ẑ} ω_S)` on `exteriorBall3 (1 / 2)`. -/
def horizonMomentOneForm3 (S : RotatingDegenerateVacuumExterior4) :
    Vec3 → Vec3 →L[ℝ] ℝ :=
  vecOneFormCLM3 S.horizonMomentCovec3

lemma horizonMomentOneForm3_apply (S : RotatingDegenerateVacuumExterior4) (y w : Vec3) :
    S.horizonMomentOneForm3 y w =
      (euclidNorm3 y)⁻¹ * Real.sqrt (S.sphereMetric3 (radialProj3 y)).det *
        det3 (radialProj3 y) (S.sphereGen3 (radialProj3 y)) w := by
  unfold horizonMomentOneForm3 horizonMomentCovec3
  rw [vecOneFormCLM3_apply, det3_eq_dot_cross3]
  simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

lemma horizonMomentOneForm3_on_unitSphere3 (S : RotatingDegenerateVacuumExterior4)
    {u : Vec3} (hu : u ∈ unitSphere3) (w : Vec3) :
    S.horizonMomentOneForm3 u w =
      Real.sqrt (S.sphereMetric3 u).det * det3 u (S.sphereGen3 u) w := by
  rw [S.horizonMomentOneForm3_apply, radialProj3_eq_self hu]
  have hu1 : euclidNormSq3 u = 1 := hu
  simp [euclidNorm3, hu1]

lemma contDiffOn_horizonMomentCovec3 (S : RotatingDegenerateVacuumExterior4) (i : Fin 3) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun y => S.horizonMomentCovec3 y i)
      (exteriorBall3 (1 / 2 : ℝ)) := by
  let U := exteriorBall3 (1 / 2 : ℝ)
  have hmaps_sph : MapsTo radialProj3 U S.sphereShell3 := fun y hy =>
    S.unitSphere3_sub_sphereShell3
      (radialProj3_mem_unitSphere3 (euclidNormSq3_pos_of_mem_exteriorBall3 hy))
  have hrad_cd : ContDiffOn ℝ (⊤ : ℕ∞) radialProj3 U := contDiffOn_radialProj3
  have hZ_rad : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => S.sphereGen3 (radialProj3 y)) U :=
    S.contDiffOn_sphereGen3.comp hrad_cd hmaps_sph
  have hdet_cd : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun y => (S.sphereMetric3 (radialProj3 y)).det) U :=
    (contDiffOn_matrix_det3 fun a b => S.contDiffOn_sphereMetric3 a b).comp hrad_cd hmaps_sph
  have hsqrt_cd : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun y => Real.sqrt (S.sphereMetric3 (radialProj3 y)).det) U :=
    hdet_cd.sqrt fun y hy =>
      ne_of_gt (S.sphereMetric3_det_pos
        (radialProj3_mem_unitSphere3 (euclidNormSq3_pos_of_mem_exteriorBall3 hy)))
  have hinv_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => (euclidNorm3 y)⁻¹) U := by
    have heq : (fun y : Vec3 => (euclidNorm3 y)⁻¹) = fun y => 1 / euclidNorm3 y := by
      ext y; exact (one_div _).symm
    rw [heq]
    exact contDiffOn_const.div contDiffOn_euclidNorm3 fun y hy =>
      ne_of_gt (euclidNorm3_pos_of_mem_exteriorBall3 hy)
  have hcross_i : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun y => cross3 (radialProj3 y) (S.sphereGen3 (radialProj3 y)) i) U := by
    have hr_c : ∀ k : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => radialProj3 y k) U :=
      fun k => (coordCLM3 k).contDiff.comp_contDiffOn hrad_cd
    have hZ_c : ∀ k : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => S.sphereGen3 (radialProj3 y) k) U :=
      fun k => (coordCLM3 k).contDiff.comp_contDiffOn hZ_rad
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, cross3,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    · exact ((hr_c 1).mul (hZ_c 2)).sub ((hr_c 2).mul (hZ_c 1))
    · exact ((hr_c 2).mul (hZ_c 0)).sub ((hr_c 0).mul (hZ_c 2))
    · exact ((hr_c 0).mul (hZ_c 1)).sub ((hr_c 1).mul (hZ_c 0))
  unfold horizonMomentCovec3
  simp only [Pi.smul_apply, smul_eq_mul]
  exact (hinv_cd.mul hsqrt_cd).mul hcross_i

lemma contDiffOn_horizonMomentOneForm3 (S : RotatingDegenerateVacuumExterior4) :
    ContDiffOn ℝ (⊤ : ℕ∞) S.horizonMomentOneForm3 (exteriorBall3 (1 / 2 : ℝ)) :=
  contDiffOn_vecOneFormCLM3 fun i => S.contDiffOn_horizonMomentCovec3 i

lemma pullback_radialProj3_horizonMomentOneForm3 (S : RotatingDegenerateVacuumExterior4)
    {y : Vec3} (hy : y ∈ exteriorBall3 (1 / 2 : ℝ)) :
    pullbackOneForm3 radialProj3 S.horizonMomentOneForm3 y = S.horizonMomentOneForm3 y := by
  ext w
  unfold pullbackOneForm3
  rw [ContinuousLinearMap.comp_apply,
      fderiv_radialProj3_on_exteriorBall3 (by norm_num : (0 : ℝ) < 1 / 2) hy w]
  have hu : radialProj3 y ∈ unitSphere3 :=
    radialProj3_mem_unitSphere3 (euclidNormSq3_pos_of_mem_exteriorBall3 hy)
  rw [S.horizonMomentOneForm3_on_unitSphere3 hu, S.horizonMomentOneForm3_apply]
  have hdet_tp : det3 (radialProj3 y) (S.sphereGen3 (radialProj3 y))
      ((euclidNorm3 y)⁻¹ • tangProj3 (radialProj3 y) w) =
      (euclidNorm3 y)⁻¹ * det3 (radialProj3 y) (S.sphereGen3 (radialProj3 y)) w := by
    unfold tangProj3
    simp only [det3, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring
  rw [hdet_tp]; ring

/-- `S.sphereFlow3` preserves the oriented Riemannian area 2-form on `unitSphere3`. -/
lemma sphereAreaForm3_flow_invariant (S : RotatingDegenerateVacuumExterior4)
    {u X Y : Vec3} (hu : u ∈ unitSphere3)
    (hX : (∑ i : Fin 3, u i * X i) = 0)
    (hY : (∑ i : Fin 3, u i * Y i) = 0) (α : ℝ) :
    Real.sqrt (S.sphereMetric3 (S.sphereFlow3 α u)).det *
      det3 (S.sphereFlow3 α u)
        (fderiv ℝ (S.sphereFlow3 α) u X) (fderiv ℝ (S.sphereFlow3 α) u Y) =
    Real.sqrt (S.sphereMetric3 u).det * det3 u X Y := by
  obtain ⟨e₁, e₂, he₁_orth, he₂_orth, he₁_unit, he₂_unit, he₁_e₂, hdet_pos, hvol_one⟩ :=
    S.exists_oriented_orthonormal_tangent_frame hu
  have hX_exp := S.tangent_eq_orthonormal_expansion hu he₁_orth he₂_orth
    he₁_unit he₂_unit he₁_e₂ hdet_pos hX
  have hY_exp := S.tangent_eq_orthonormal_expansion hu he₁_orth he₂_orth
    he₁_unit he₂_unit he₁_e₂ hdet_pos hY
  let J : ℝ → ℝ := fun β =>
    Real.sqrt (S.sphereMetric3 (S.sphereFlow3 β u)).det *
      det3 (S.sphereFlow3 β u)
        (fderiv ℝ (S.sphereFlow3 β) u e₁) (fderiv ℝ (S.sphereFlow3 β) u e₂)
  have hJ_sq : ∀ β : ℝ, J β ^ 2 = 1 := by
    intro β
    let w := S.sphereFlow3 β u
    have hw : w ∈ unitSphere3 := S.sphereFlow3_preserves_unitSphere3 β hu
    obtain ⟨f₁, f₂, hf₁_orth, hf₂_orth, hf₁_unit, hf₂_unit, hf₁_f₂, hfdet_pos, hfvol_one⟩ :=
      S.exists_oriented_orthonormal_tangent_frame hw
    let E₁ := fderiv ℝ (S.sphereFlow3 β) u e₁
    let E₂ := fderiv ℝ (S.sphereFlow3 β) u e₂
    have hE₁_orth : (∑ i : Fin 3, w i * E₁ i) = 0 :=
      S.fderiv_sphereFlow3_tangent β hu he₁_orth
    have hE₂_orth : (∑ i : Fin 3, w i * E₂ i) = 0 :=
      S.fderiv_sphereFlow3_tangent β hu he₂_orth
    have hE₁_exp := S.tangent_eq_orthonormal_expansion hw hf₁_orth hf₂_orth
      hf₁_unit hf₂_unit hf₁_f₂ hfdet_pos hE₁_orth
    have hE₂_exp := S.tangent_eq_orthonormal_expansion hw hf₁_orth hf₂_orth
      hf₁_unit hf₂_unit hf₁_f₂ hfdet_pos hE₂_orth
    let a11 := bilinForm3 (S.sphereMetric3 w) f₁ E₁
    let a21 := bilinForm3 (S.sphereMetric3 w) f₂ E₁
    let a12 := bilinForm3 (S.sphereMetric3 w) f₁ E₂
    let a22 := bilinForm3 (S.sphereMetric3 w) f₂ E₂
    have hsymm_w : (S.sphereMetric3 w).IsSymm :=
      S.sphereMetric3_symm (S.unitSphere3_sub_sphereShell3 hw)
    have hf₂_f₁ : bilinForm3 (S.sphereMetric3 w) f₂ f₁ = 0 := by
      have h21 : bilinForm3 (S.sphereMetric3 w) f₂ f₁ =
          bilinForm3 (S.sphereMetric3 w) f₁ f₂ := by
        unfold bilinForm3
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
        have hij : S.sphereMetric3 w i j = S.sphereMetric3 w j i := by
          have := congr_fun (congr_fun hsymm_w j) i
          simpa [Matrix.transpose_apply] using this
        rw [hij]; ring
      rw [h21, hf₁_f₂]
    have hnorm1 : a11 ^ 2 + a21 ^ 2 = 1 := by
      have hq : quadForm3 (S.sphereMetric3 w) E₁ = 1 := by
        unfold quadForm3
        rw [S.sphereFlow3_isometry_tangent β hu he₁_orth he₁_orth]
        exact he₁_unit
      have hexp : quadForm3 (S.sphereMetric3 w) (a11 • f₁ + a21 • f₂) =
          a11 ^ 2 * quadForm3 (S.sphereMetric3 w) f₁ +
            a21 ^ 2 * quadForm3 (S.sphereMetric3 w) f₂ +
            a11 * a21 * (bilinForm3 (S.sphereMetric3 w) f₁ f₂ +
              bilinForm3 (S.sphereMetric3 w) f₂ f₁) := by
        unfold quadForm3 bilinForm3
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]
        ring
      change E₁ = a11 • f₁ + a21 • f₂ at hE₁_exp
      rw [hE₁_exp, hexp, hf₁_unit, hf₂_unit, hf₁_f₂, hf₂_f₁] at hq
      linarith
    have hnorm2 : a12 ^ 2 + a22 ^ 2 = 1 := by
      have hq : quadForm3 (S.sphereMetric3 w) E₂ = 1 := by
        unfold quadForm3
        rw [S.sphereFlow3_isometry_tangent β hu he₂_orth he₂_orth]
        exact he₂_unit
      have hexp : quadForm3 (S.sphereMetric3 w) (a12 • f₁ + a22 • f₂) =
          a12 ^ 2 * quadForm3 (S.sphereMetric3 w) f₁ +
            a22 ^ 2 * quadForm3 (S.sphereMetric3 w) f₂ +
            a12 * a22 * (bilinForm3 (S.sphereMetric3 w) f₁ f₂ +
              bilinForm3 (S.sphereMetric3 w) f₂ f₁) := by
        unfold quadForm3 bilinForm3
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]
        ring
      change E₂ = a12 • f₁ + a22 • f₂ at hE₂_exp
      rw [hE₂_exp, hexp, hf₁_unit, hf₂_unit, hf₁_f₂, hf₂_f₁] at hq
      linarith
    have horth12 : a11 * a12 + a21 * a22 = 0 := by
      have hb : bilinForm3 (S.sphereMetric3 w) E₁ E₂ = 0 := by
        rw [S.sphereFlow3_isometry_tangent β hu he₁_orth he₂_orth, he₁_e₂]
      have hexp : bilinForm3 (S.sphereMetric3 w) (a11 • f₁ + a21 • f₂) (a12 • f₁ + a22 • f₂) =
          a11 * a12 * quadForm3 (S.sphereMetric3 w) f₁ +
            a21 * a22 * quadForm3 (S.sphereMetric3 w) f₂ +
            a11 * a22 * bilinForm3 (S.sphereMetric3 w) f₁ f₂ +
            a21 * a12 * bilinForm3 (S.sphereMetric3 w) f₂ f₁ := by
        unfold quadForm3 bilinForm3
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]
        ring
      change E₁ = a11 • f₁ + a21 • f₂ at hE₁_exp
      change E₂ = a12 • f₁ + a22 • f₂ at hE₂_exp
      rw [hE₁_exp, hE₂_exp, hexp, hf₁_unit, hf₂_unit, hf₁_f₂, hf₂_f₁] at hb
      linarith
    have hJ_val : J β = a11 * a22 - a21 * a12 := by
      change Real.sqrt (S.sphereMetric3 w).det * det3 w E₁ E₂ = _
      change E₁ = a11 • f₁ + a21 • f₂ at hE₁_exp
      change E₂ = a12 • f₁ + a22 • f₂ at hE₂_exp
      rw [hE₁_exp, hE₂_exp, det3_linear_comb2]
      calc Real.sqrt (S.sphereMetric3 w).det * ((a11 * a22 - a21 * a12) * det3 w f₁ f₂)
          = (a11 * a22 - a21 * a12) * (Real.sqrt (S.sphereMetric3 w).det * det3 w f₁ f₂) := by ring
        _ = (a11 * a22 - a21 * a12) * 1 := by rw [hfvol_one]
        _ = a11 * a22 - a21 * a12 := mul_one _
    rw [hJ_val]
    calc (a11 * a22 - a21 * a12) ^ 2
        = (a11 ^ 2 + a21 ^ 2) * (a12 ^ 2 + a22 ^ 2) - (a11 * a12 + a21 * a22) ^ 2 := by ring
      _ = 1 * 1 - 0 ^ 2 := by rw [hnorm1, hnorm2, horth12]
      _ = 1 := by norm_num
  have hsh : u ∈ S.sphereShell3 := S.unitSphere3_sub_sphereShell3 hu
  have hJ0 : J 0 = 1 := by
    have hev0 : S.sphereFlow3 0 =ᶠ[nhds u] id := by
      filter_upwards [S.isOpen_sphereShell3.mem_nhds hsh] with z hz
      exact S.sphereFlow3_zero hz
    have hfd0 : fderiv ℝ (S.sphereFlow3 0) u = ContinuousLinearMap.id ℝ Vec3 :=
      ((hasFDerivAt_id u).congr_of_eventuallyEq hev0).fderiv
    dsimp only [J]
    rw [S.sphereFlow3_zero hsh, hfd0, ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply]
    exact hvol_one
  have hJ_cont : Continuous J := by
    let F_fl : ℝ × Vec3 → Vec3 := fun p => S.sphereFlow3 p.1 p.2
    have hopen : IsOpen ((Set.univ : Set ℝ) ×ˢ S.sphereShell3) :=
      isOpen_univ.prod S.isOpen_sphereShell3
    have hdf_F : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ F_fl) ((Set.univ : Set ℝ) ×ˢ S.sphereShell3) :=
      S.contDiffOn_sphereFlow3.fderiv_of_isOpen hopen (by simp)
    have hDF_eq : ∀ (β : ℝ) (v : Vec3),
        fderiv ℝ (S.sphereFlow3 β) u v = fderiv ℝ F_fl (β, u) ((0 : ℝ), v) := by
      intro β v
      have hFp_d : DifferentiableAt ℝ F_fl (β, u) :=
        ((S.contDiffOn_sphereFlow3.contDiffAt (hopen.mem_nhds ⟨trivial, hsh⟩)).of_le
          (by simp)).differentiableAt one_ne_zero
      have hin : HasFDerivAt (fun z : Vec3 => (β, z)) (ContinuousLinearMap.inr ℝ ℝ Vec3) u :=
        (hasFDerivAt_const β u).prodMk (hasFDerivAt_id u)
      have hcomp := hFp_d.hasFDerivAt.comp u hin
      change HasFDerivAt (S.sphereFlow3 β) _ u at hcomp
      rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
    have hw_c : Continuous (fun β : ℝ => S.sphereFlow3 β u) :=
      S.contDiffOn_sphereFlow3.continuousOn.comp_continuous
        (continuous_id.prodMk continuous_const) fun β => ⟨trivial, hsh⟩
    have hE_c : ∀ v : Vec3, Continuous (fun β : ℝ => fderiv ℝ (S.sphereFlow3 β) u v) := by
      intro v
      have heq_fn : (fun β : ℝ => fderiv ℝ (S.sphereFlow3 β) u v) =
          fun β : ℝ => fderiv ℝ F_fl (β, u) ((0 : ℝ), v) := by
        ext β k; rw [hDF_eq β v]
      rw [heq_fn]
      exact ((ContinuousLinearMap.apply ℝ Vec3 ((0 : ℝ), v)).continuous.comp_continuousOn
        hdf_F.continuousOn).comp_continuous
        (continuous_id.prodMk continuous_const) fun β => ⟨trivial, hsh⟩
    have hdet_g_c : Continuous (fun β : ℝ => Real.sqrt (S.sphereMetric3 (S.sphereFlow3 β u)).det) := by
      have hm_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun z => (S.sphereMetric3 z).det) S.sphereShell3 :=
        contDiffOn_matrix_det3 fun i j => S.contDiffOn_sphereMetric3 i j
      exact Real.continuous_sqrt.comp (hm_cd.continuousOn.comp_continuous hw_c fun β =>
        S.sphereFlow3_maps_shell β hsh)
    have hdet3_c : Continuous (fun β : ℝ =>
        det3 (S.sphereFlow3 β u)
          (fderiv ℝ (S.sphereFlow3 β) u e₁) (fderiv ℝ (S.sphereFlow3 β) u e₂)) := by
      have hc0 := fun i : Fin 3 => (continuous_apply i).comp hw_c
      have hc1 := fun i : Fin 3 => (continuous_apply i).comp (hE_c e₁)
      have hc2 := fun i : Fin 3 => (continuous_apply i).comp (hE_c e₂)
      dsimp only [det3]
      fun_prop
    exact hdet_g_c.mul hdet3_c
  have hJ_α : J α = 1 := by
    rcases sq_eq_one_iff.mp (hJ_sq α) with h1 | hneg1
    · exact h1
    · exfalso
      have h0_mem : (0 : ℝ) ∈ Set.uIcc (J 0) (J α) := by
        rw [hJ0, hneg1, Set.uIcc_of_ge (by norm_num : (-1 : ℝ) ≤ 1)]
        exact ⟨by norm_num, by norm_num⟩
      obtain ⟨c, -, hJc⟩ := intermediate_value_uIcc hJ_cont.continuousOn h0_mem
      have hc1 := hJ_sq c
      rw [hJc] at hc1
      norm_num at hc1
  let x₁ := bilinForm3 (S.sphereMetric3 u) e₁ X
  let x₂ := bilinForm3 (S.sphereMetric3 u) e₂ X
  let y₁ := bilinForm3 (S.sphereMetric3 u) e₁ Y
  let y₂ := bilinForm3 (S.sphereMetric3 u) e₂ Y
  change X = x₁ • e₁ + x₂ • e₂ at hX_exp
  change Y = y₁ • e₁ + y₂ • e₂ at hY_exp
  rw [hX_exp, hY_exp, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
      det3_linear_comb2, det3_linear_comb2]
  calc Real.sqrt (S.sphereMetric3 (S.sphereFlow3 α u)).det *
        ((x₁ * y₂ - x₂ * y₁) *
          det3 (S.sphereFlow3 α u)
            (fderiv ℝ (S.sphereFlow3 α) u e₁) (fderiv ℝ (S.sphereFlow3 α) u e₂))
      = (x₁ * y₂ - x₂ * y₁) * J α := by dsimp only [J]; ring
    _ = (x₁ * y₂ - x₂ * y₁) * 1 := by rw [hJ_α]
    _ = (x₁ * y₂ - x₂ * y₁) * (Real.sqrt (S.sphereMetric3 u).det * det3 u e₁ e₂) := by
        rw [hvol_one]
    _ = Real.sqrt (S.sphereMetric3 u).det * ((x₁ * y₂ - x₂ * y₁) * det3 u e₁ e₂) := by ring
/-- Closedness (`fderiv ℝ β y w₁ w₂ = fderiv ℝ β y w₂ w₁`) of `S.horizonMomentOneForm3` on
`exteriorBall3 (1 / 2)`. -/
lemma fderiv_horizonMomentOneForm3_symm (S : RotatingDegenerateVacuumExterior4)
    {y : Vec3} (hy : y ∈ exteriorBall3 (1 / 2 : ℝ)) (w₁ w₂ : Vec3) :
    fderiv ℝ S.horizonMomentOneForm3 y w₁ w₂ =
      fderiv ℝ S.horizonMomentOneForm3 y w₂ w₁ := by
  let U := exteriorBall3 (1 / 2 : ℝ)
  have hU_open : IsOpen U := isOpen_exteriorBall3 (1 / 2 : ℝ)
  let η := S.horizonMomentCovec3
  let β := S.horizonMomentOneForm3
  have hfderiv_β_apply : ∀ {z : Vec3}, z ∈ U → ∀ a b : Vec3,
      fderiv ℝ β z a b = ∑ i : Fin 3, b i * fderiv ℝ (fun q => η q i) z a := by
    intro z hz a b
    have hd_i : ∀ i : Fin 3,
        HasFDerivAt (fun q => (η q i) • coordCLM3 i)
          ((fderiv ℝ (fun q => η q i) z).smulRight (coordCLM3 i)) z := by
      intro i
      have hdiff : DifferentiableAt ℝ (fun q => η q i) z :=
        (((S.contDiffOn_horizonMomentCovec3 i).contDiffAt (hU_open.mem_nhds hz)).of_le
          (by simp)).differentiableAt one_ne_zero
      exact hdiff.hasFDerivAt.smul_const (coordCLM3 i)
    have hd_all : HasFDerivAt β
        (∑ i : Fin 3, (fderiv ℝ (fun q => η q i) z).smulRight (coordCLM3 i)) z := by
      dsimp only [β, horizonMomentOneForm3]
      unfold vecOneFormCLM3
      exact HasFDerivAt.fun_sum fun i _ => hd_i i
    rw [hd_all.fderiv]
    simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
      FunLike.coe_smul, Pi.smul_apply, coordCLM3_apply, smul_eq_mul, mul_comm]
  -- Step 1: On `unitSphere3`, `(fderiv ℝ β u (Ẑ u)) v = (fderiv ℝ β u v) (Ẑ u)` for tangent `v`
  have hsymm_Z : ∀ {u v : Vec3}, u ∈ unitSphere3 →
      (∑ i : Fin 3, u i * v i) = 0 →
      fderiv ℝ β u (S.sphereGen3 u) v = fderiv ℝ β u v (S.sphereGen3 u) := by
    intro u v hu hv_orth
    have hsh : u ∈ S.sphereShell3 := S.unitSphere3_sub_sphereShell3 hu
    have hu_U : u ∈ U := by
      change (1 / 2 : ℝ) ^ 2 < euclidNormSq3 u
      have hu1 : euclidNormSq3 u = 1 := hu
      rw [hu1]; norm_num
    let F_fl : ℝ × Vec3 → Vec3 := fun p => S.sphereFlow3 p.1 p.2
    have hopen_fl : IsOpen ((Set.univ : Set ℝ) ×ˢ S.sphereShell3) :=
      isOpen_univ.prod S.isOpen_sphereShell3
    have hF_cd_at : ContDiffAt ℝ (⊤ : ℕ∞) F_fl (0, u) :=
      S.contDiffOn_sphereFlow3.contDiffAt (hopen_fl.mem_nhds ⟨trivial, hsh⟩)
    have hDF_eq : ∀ α : ℝ,
        fderiv ℝ (S.sphereFlow3 α) u v = fderiv ℝ F_fl (α, u) ((0 : ℝ), v) := by
      intro α
      have hFp_d : DifferentiableAt ℝ F_fl (α, u) :=
        ((S.contDiffOn_sphereFlow3.contDiffAt (hopen_fl.mem_nhds ⟨trivial, hsh⟩)).of_le
          (by simp)).differentiableAt one_ne_zero
      have hin : HasFDerivAt (fun z : Vec3 => (α, z)) (ContinuousLinearMap.inr ℝ ℝ Vec3) u :=
        (hasFDerivAt_const α u).prodMk (hasFDerivAt_id u)
      have hcomp := hFp_d.hasFDerivAt.comp u hin
      change HasFDerivAt (S.sphereFlow3 α) _ u at hcomp
      rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
    have hDF_0 : fderiv ℝ F_fl (0, u) ((0 : ℝ), v) = v := by
      rw [← hDF_eq 0]
      have hev0 : S.sphereFlow3 0 =ᶠ[nhds u] id := by
        filter_upwards [S.isOpen_sphereShell3.mem_nhds hsh] with z hz
        exact S.sphereFlow3_zero hz
      rw [((hasFDerivAt_id u).congr_of_eventuallyEq hev0).fderiv, ContinuousLinearMap.id_apply]
    -- Derivative of `α ↦ fderiv ℝ F_fl (α, u) (0, v)` at `α = 0` equals `fderiv ℝ S.sphereGen3 u v`
    have hDF_deriv0 : HasDerivAt
        (fun α : ℝ => fderiv ℝ F_fl (α, u) ((0 : ℝ), v))
        (fderiv ℝ S.sphereGen3 u v) 0 := by
      have hdf_at : DifferentiableAt ℝ (fderiv ℝ F_fl) (0, u) :=
        (hF_cd_at.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
      have hin_α : HasDerivAt (fun α : ℝ => (α, u)) ((1 : ℝ), (0 : Vec3)) 0 :=
        (hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const 0 u)
      have hcomp1 := hdf_at.hasFDerivAt.comp_hasDerivAt 0 hin_α
      have hcomp2 := (ContinuousLinearMap.apply ℝ Vec3 ((0 : ℝ), v)).hasFDerivAt.comp_hasDerivAt
        0 hcomp1
      change HasDerivAt (fun α : ℝ => fderiv ℝ F_fl (α, u) ((0 : ℝ), v))
        (fderiv ℝ (fderiv ℝ F_fl) (0, u) ((1 : ℝ), (0 : Vec3)) ((0 : ℝ), v)) 0 at hcomp2
      have hsymm2 :
          fderiv ℝ (fderiv ℝ F_fl) (0, u) ((1 : ℝ), (0 : Vec3)) ((0 : ℝ), v) =
          fderiv ℝ (fderiv ℝ F_fl) (0, u) ((0 : ℝ), v) ((1 : ℝ), (0 : Vec3)) :=
        (hF_cd_at.isSymmSndFDerivAt (by simp)).eq ((1 : ℝ), (0 : Vec3)) ((0 : ℝ), v)
      have hZ_fderiv : fderiv ℝ S.sphereGen3 u v =
          fderiv ℝ (fderiv ℝ F_fl) (0, u) ((0 : ℝ), v) ((1 : ℝ), (0 : Vec3)) := by
        have hin_z : HasFDerivAt (fun z : Vec3 => ((0 : ℝ), z))
            (ContinuousLinearMap.inr ℝ ℝ Vec3) u :=
          (hasFDerivAt_const (0 : ℝ) u).prodMk (hasFDerivAt_id u)
        have hc_z := ((ContinuousLinearMap.apply ℝ Vec3 ((1 : ℝ), (0 : Vec3))).hasFDerivAt.comp
          (0, u) hdf_at.hasFDerivAt).comp u hin_z
        have hev_Z : (fun z : Vec3 => fderiv ℝ F_fl (0, z) ((1 : ℝ), (0 : Vec3))) =ᶠ[nhds u]
            S.sphereGen3 := by
          filter_upwards [S.isOpen_sphereShell3.mem_nhds hsh] with z hz
          exact (S.sphereGen3_eq_fderiv hz).symm
        have hZ_hd := hc_z.congr_of_eventuallyEq hev_Z.symm
        rw [hZ_hd.fderiv]
        rfl
      rwa [hsymm2, ← hZ_fderiv] at hcomp2
    -- Constant function `g₁(α) = β(sphereFlow3 α u)(fderiv (sphereFlow3 α) u v)`
    let g₁ : ℝ → ℝ := fun α =>
      ∑ i : Fin 3, fderiv ℝ F_fl (α, u) ((0 : ℝ), v) i * η (S.sphereFlow3 α u) i
    have hg₁_const : ∀ α : ℝ, g₁ α = g₁ 0 := by
      intro α
      have hg₁_eq : ∀ β_ang : ℝ,
          g₁ β_ang = Real.sqrt (S.sphereMetric3 (S.sphereFlow3 β_ang u)).det *
            det3 (S.sphereFlow3 β_ang u)
              (fderiv ℝ (S.sphereFlow3 β_ang) u (S.sphereGen3 u))
              (fderiv ℝ (S.sphereFlow3 β_ang) u v) := by
        intro β_ang
        have hw : S.sphereFlow3 β_ang u ∈ unitSphere3 :=
          S.sphereFlow3_preserves_unitSphere3 β_ang hu
        dsimp only [g₁]
        rw [← vecOneFormCLM3_apply η]
        change S.horizonMomentOneForm3 (S.sphereFlow3 β_ang u)
          (fderiv ℝ F_fl (β_ang, u) ((0 : ℝ), v)) = _
        rw [S.horizonMomentOneForm3_on_unitSphere3 hw,
            ← hDF_eq β_ang, ← S.fderiv_sphereFlow3_sphereGen3 β_ang hsh]
      rw [hg₁_eq α, hg₁_eq 0,
          S.sphereAreaForm3_flow_invariant hu (S.sphereGen3_tangent_unitSphere3 hu) hv_orth α,
          S.sphereAreaForm3_flow_invariant hu (S.sphereGen3_tangent_unitSphere3 hu) hv_orth 0]
    have hg₁_hd1 : HasDerivAt g₁ 0 0 := by
      have hconst : g₁ = fun _ => g₁ 0 := funext hg₁_const
      rw [hconst]
      exact hasDerivAt_const 0 (g₁ 0)
    have hg₁_hd2 : HasDerivAt g₁
        (∑ i : Fin 3,
          (fderiv ℝ S.sphereGen3 u v i * η u i +
            v i * fderiv ℝ (fun q => η q i) u (S.sphereGen3 u))) 0 := by
      dsimp only [g₁]
      refine HasDerivAt.fun_sum fun i _ => ?_
      have hd_left : HasDerivAt (fun α : ℝ => fderiv ℝ F_fl (α, u) ((0 : ℝ), v) i)
          (fderiv ℝ S.sphereGen3 u v i) 0 :=
        (coordCLM3 i).hasFDerivAt.comp_hasDerivAt 0 hDF_deriv0
      have hfl0 : HasDerivAt (fun α : ℝ => S.sphereFlow3 α u) (S.sphereGen3 u) 0 := by
        have h0 := S.hasDerivAt_sphereFlow3 hsh 0
        rwa [← S.sphereGen3_eq_fderiv hsh] at h0
      have hη_d : DifferentiableAt ℝ (fun q => η q i) u :=
        (((S.contDiffOn_horizonMomentCovec3 i).contDiffAt (hU_open.mem_nhds hu_U)).of_le
          (by simp)).differentiableAt one_ne_zero
      have hat_η : HasFDerivAt (fun q => η q i) (fderiv ℝ (fun q => η q i) u)
          (S.sphereFlow3 0 u) := by
        rw [S.sphereFlow3_zero hsh]; exact hη_d.hasFDerivAt
      have hd_right : HasDerivAt (fun α : ℝ => η (S.sphereFlow3 α u) i)
          (fderiv ℝ (fun q => η q i) u (S.sphereGen3 u)) 0 :=
        HasFDerivAt.comp_hasDerivAt 0 (l := fun q : Vec3 => η q i)
          (f := fun α : ℝ => S.sphereFlow3 α u) hat_η hfl0
      have hmul := hd_left.fun_mul hd_right
      rwa [S.sphereFlow3_zero hsh, hDF_0] at hmul
    have heq1 := hg₁_hd2.unique hg₁_hd1
    -- Constant function `g₂(s) = β(γ s)(Ẑ (γ s)) = 0` along `γ = unitSphere3Curve u v`
    let γ := unitSphere3Curve u v
    let g₂ : ℝ → ℝ := fun s => ∑ i : Fin 3, S.sphereGen3 (γ s) i * η (γ s) i
    have hg₂_zero : ∀ s : ℝ, g₂ s = 0 := by
      intro s
      have hγs : γ s ∈ unitSphere3 := unitSphere3Curve_mem hu hv_orth s
      dsimp only [g₂]
      rw [← vecOneFormCLM3_apply η]
      change S.horizonMomentOneForm3 (γ s) (S.sphereGen3 (γ s)) = 0
      rw [S.horizonMomentOneForm3_on_unitSphere3 hγs]
      have hdet0 : det3 (γ s) (S.sphereGen3 (γ s)) (S.sphereGen3 (γ s)) = 0 := by
        simp only [det3]; ring
      rw [hdet0, mul_zero]
    have hg₂_hd1 : HasDerivAt g₂ 0 0 := by
      have hconst : g₂ = fun _ => 0 := funext hg₂_zero
      rw [hconst]
      exact hasDerivAt_const 0 0
    have hg₂_hd2 : HasDerivAt g₂
        (∑ i : Fin 3,
          (fderiv ℝ S.sphereGen3 u v i * η u i +
            S.sphereGen3 u i * fderiv ℝ (fun q => η q i) u v)) 0 := by
      dsimp only [g₂]
      have hγ0 : γ 0 = u := unitSphere3Curve_zero u v
      have hγ_hd : HasDerivAt γ v 0 := hasDerivAt_unitSphere3Curve u v
      have hZ_d : DifferentiableAt ℝ S.sphereGen3 u :=
        ((S.contDiffOn_sphereGen3.contDiffAt (S.isOpen_sphereShell3.mem_nhds hsh)).of_le
          (by simp)).differentiableAt one_ne_zero
      have hat_Z : HasFDerivAt S.sphereGen3 (fderiv ℝ S.sphereGen3 u) (γ 0) := by
        rw [hγ0]; exact hZ_d.hasFDerivAt
      have hZγ_hd : HasDerivAt (fun s => S.sphereGen3 (γ s)) (fderiv ℝ S.sphereGen3 u v) 0 :=
        hat_Z.comp_hasDerivAt 0 hγ_hd
      refine HasDerivAt.fun_sum fun i _ => ?_
      have hd_left : HasDerivAt (fun s => S.sphereGen3 (γ s) i)
          (fderiv ℝ S.sphereGen3 u v i) 0 :=
        (coordCLM3 i).hasFDerivAt.comp_hasDerivAt 0 hZγ_hd
      have hη_d : DifferentiableAt ℝ (fun q => η q i) u :=
        (((S.contDiffOn_horizonMomentCovec3 i).contDiffAt (hU_open.mem_nhds hu_U)).of_le
          (by simp)).differentiableAt one_ne_zero
      have hat_η : HasFDerivAt (fun q => η q i) (fderiv ℝ (fun q => η q i) u) (γ 0) := by
        rw [hγ0]; exact hη_d.hasFDerivAt
      have hd_right : HasDerivAt (fun s => η (γ s) i)
          (fderiv ℝ (fun q => η q i) u v) 0 :=
        hat_η.comp_hasDerivAt 0 hγ_hd
      have hmul := hd_left.fun_mul hd_right
      rwa [hγ0] at hmul
    have heq2 := hg₂_hd2.unique hg₂_hd1
    rw [hfderiv_β_apply hu_U, hfderiv_β_apply hu_U]
    simp only [Fin.sum_univ_three] at heq1 heq2 ⊢
    linarith
  -- Step 2: Extend to arbitrary tangent pairs `v₁, v₂` on `S.regSphere3` via `{Ẑ u, u × Ẑ u}`
  have hsymm_reg : ∀ {u v₁ v₂ : Vec3}, u ∈ S.regSphere3 →
      (∑ i : Fin 3, u i * v₁ i) = 0 →
      (∑ i : Fin 3, u i * v₂ i) = 0 →
      fderiv ℝ β u v₁ v₂ = fderiv ℝ β u v₂ v₁ := by
    intro u v₁ v₂ ⟨hu, hZ_ne⟩ hv₁ hv₂
    let Z := S.sphereGen3 u
    let W := cross3 u Z
    have huZ : (∑ i : Fin 3, u i * Z i) = 0 := S.sphereGen3_tangent_unitSphere3 hu
    have huW : (∑ i : Fin 3, u i * W i) = 0 := dot_cross3_left u Z
    have hZW_symm : fderiv ℝ β u Z W = fderiv ℝ β u W Z := hsymm_Z hu huW
    have hv₁_eq := euclid_tangent_decomp3 hu hZ_ne huZ hv₁
    have hv₂_eq := euclid_tangent_decomp3 hu hZ_ne huZ hv₂
    let a₁ := (∑ i : Fin 3, Z i * v₁ i) / euclidNormSq3 Z
    let b₁ := (∑ i : Fin 3, W i * v₁ i) / euclidNormSq3 Z
    let a₂ := (∑ i : Fin 3, Z i * v₂ i) / euclidNormSq3 Z
    let b₂ := (∑ i : Fin 3, W i * v₂ i) / euclidNormSq3 Z
    change v₁ = a₁ • Z + b₁ • W at hv₁_eq
    change v₂ = a₂ • Z + b₂ • W at hv₂_eq
    rw [hv₁_eq, hv₂_eq]
    simp only [map_add, map_smul, _root_.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    linear_combination (a₁ * b₂ - b₁ * a₂) * hZW_symm
  -- Step 3: Extend to all `u ∈ unitSphere3` and tangent `v₁, v₂` by density of `S.regSphere3`
  have hsymm_sph : ∀ {u v₁ v₂ : Vec3}, u ∈ unitSphere3 →
      (∑ i : Fin 3, u i * v₁ i) = 0 →
      (∑ i : Fin 3, u i * v₂ i) = 0 →
      fderiv ℝ β u v₁ v₂ = fderiv ℝ β u v₂ v₁ := by
    intro u v₁ v₂ hu hv₁ hv₂
    let D_fn : Vec3 → ℝ := fun z =>
      fderiv ℝ β z (tangProj3 z v₁) (tangProj3 z v₂) -
        fderiv ℝ β z (tangProj3 z v₂) (tangProj3 z v₁)
    have hD_cont : ContinuousOn D_fn U := by
      have hdf_β : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ β) U :=
        S.contDiffOn_horizonMomentOneForm3.fderiv_of_isOpen hU_open (by simp)
      have htp_cd : ∀ v : Vec3, ContDiff ℝ (⊤ : ℕ∞) (fun z : Vec3 => tangProj3 z v) := by
        intro v
        rw [contDiff_pi]
        intro k
        unfold tangProj3
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        exact contDiff_const.sub
          ((ContDiff.sum fun i _ => (coordCLM3 i).contDiff.mul contDiff_const).mul
            (coordCLM3 k).contDiff)
      have hterm_cd : ∀ a b : Vec3,
          ContDiffOn ℝ (⊤ : ℕ∞)
            (fun z : Vec3 => fderiv ℝ β z (tangProj3 z a) (tangProj3 z b)) U := by
        intro a b
        exact ((hdf_β.clm_apply (htp_cd a).contDiffOn).clm_apply (htp_cd b).contDiffOn)
      exact ((hterm_cd v₁ v₂).sub (hterm_cd v₂ v₁)).continuousOn
    have hu_U : u ∈ U := by
      change (1 / 2 : ℝ) ^ 2 < euclidNormSq3 u
      have hu1 : euclidNormSq3 u = 1 := hu
      rw [hu1]; norm_num
    have hD_zero_reg : ∀ z ∈ S.regSphere3, D_fn z = 0 := by
      intro z hz
      dsimp only [D_fn]
      rw [hsymm_reg hz (tangProj3_orth hz.1 v₁) (tangProj3_orth hz.1 v₂), sub_self]
    have hD_u : D_fn u = 0 := by
      have hcl : u ∈ closure S.regSphere3 := S.unitSphere3_sub_closure_regSphere3 hu
      rw [mem_closure_iff_seq_limit] at hcl
      obtain ⟨z_seq, hz_reg, hz_lim⟩ := hcl
      have hlim_D : Tendsto (D_fn ∘ z_seq) atTop (nhds (D_fn u)) :=
        (hD_cont.continuousAt (hU_open.mem_nhds hu_U)).tendsto.comp hz_lim
      have heq0 : (D_fn ∘ z_seq) = fun _ => (0 : ℝ) := by
        ext n; exact hD_zero_reg (z_seq n) (hz_reg n)
      rw [heq0] at hlim_D
      exact tendsto_nhds_unique hlim_D tendsto_const_nhds
    dsimp only [D_fn] at hD_u
    rw [tangProj3_eq_self_of_orth hv₁, tangProj3_eq_self_of_orth hv₂] at hD_u
    exact sub_eq_zero.mp hD_u
  -- Step 4: Pull back along `radialProj3 : U → unitSphere3` via `pullback_radialProj3_horizonMomentOneForm3`
  have hev_pb : pullbackOneForm3 radialProj3 β =ᶠ[nhds y] β := by
    filter_upwards [hU_open.mem_nhds hy] with z hz
    exact S.pullback_radialProj3_horizonMomentOneForm3 hz
  have hfd_pb_eq : fderiv ℝ β y = fderiv ℝ (pullbackOneForm3 radialProj3 β) y := by
    have hmaps_U : MapsTo radialProj3 U U := fun z hz => by
      have hu : radialProj3 z ∈ unitSphere3 :=
        radialProj3_mem_unitSphere3 (euclidNormSq3_pos_of_mem_exteriorBall3 hz)
      change (1 / 2 : ℝ) ^ 2 < euclidNormSq3 (radialProj3 z)
      have hu1 : euclidNormSq3 (radialProj3 z) = 1 := hu
      rw [hu1]; norm_num
    have hpb_cd : ContDiffOn ℝ (⊤ : ℕ∞) (pullbackOneForm3 radialProj3 β) U :=
      contDiffOn_pullbackOneForm3 hU_open hU_open hmaps_U contDiffOn_radialProj3
        S.contDiffOn_horizonMomentOneForm3
    have hpb_diff : DifferentiableAt ℝ (pullbackOneForm3 radialProj3 β) y :=
      ((hpb_cd.contDiffAt (hU_open.mem_nhds hy)).of_le (by simp)).differentiableAt one_ne_zero
    exact (hpb_diff.hasFDerivAt.congr_of_eventuallyEq hev_pb.symm).fderiv
  rw [hfd_pb_eq]
  have hu_y : radialProj3 y ∈ unitSphere3 :=
    radialProj3_mem_unitSphere3 (euclidNormSq3_pos_of_mem_exteriorBall3 hy)
  have hu_y_U : radialProj3 y ∈ U := by
    change (1 / 2 : ℝ) ^ 2 < euclidNormSq3 (radialProj3 y)
    have hu1 : euclidNormSq3 (radialProj3 y) = 1 := hu_y
    rw [hu1]; norm_num
  have hφ_at : ContDiffAt ℝ (⊤ : ℕ∞) radialProj3 y :=
    contDiffOn_radialProj3.contDiffAt (hU_open.mem_nhds hy)
  have hβ_at : ContDiffAt ℝ (⊤ : ℕ∞) β (radialProj3 y) :=
    S.contDiffOn_horizonMomentOneForm3.contDiffAt (hU_open.mem_nhds hu_y_U)
  have hφ_hd : HasFDerivAt radialProj3 (fderiv ℝ radialProj3 y) y :=
    ((hφ_at.of_le (by simp)).differentiableAt one_ne_zero).hasFDerivAt
  have hdφ_hd : HasFDerivAt (fderiv ℝ radialProj3) (fderiv ℝ (fderiv ℝ radialProj3) y) y :=
    ((hφ_at.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero).hasFDerivAt
  have hβφ_hd : HasFDerivAt (fun z => β (radialProj3 z))
      ((fderiv ℝ β (radialProj3 y)).comp (fderiv ℝ radialProj3 y)) y :=
    (((hβ_at.of_le (by simp)).differentiableAt one_ne_zero).hasFDerivAt).comp y hφ_hd
  have hpb_hd := hβφ_hd.clm_comp hdφ_hd
  change HasFDerivAt (pullbackOneForm3 radialProj3 β) _ y at hpb_hd
  rw [hpb_hd.fderiv]
  simp only [_root_.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply]
  have horth_df : ∀ w : Vec3,
      (∑ i : Fin 3, (radialProj3 y) i * (fderiv ℝ radialProj3 y w) i) = 0 := by
    intro w
    rw [fderiv_radialProj3_on_exteriorBall3 (by norm_num : (0 : ℝ) < 1 / 2) hy w]
    have hlin : (∑ i : Fin 3, (radialProj3 y) i *
        ((euclidNorm3 y)⁻¹ • tangProj3 (radialProj3 y) w) i) =
        (euclidNorm3 y)⁻¹ * (∑ i : Fin 3, (radialProj3 y) i * tangProj3 (radialProj3 y) w i) := by
      simp only [Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
    rw [hlin, tangProj3_orth hu_y w, mul_zero]
  rw [(hφ_at.isSymmSndFDerivAt (by simp)).eq w₁ w₂,
      hsymm_sph hu_y (horth_df w₁) (horth_df w₂)]
/-- Bochner pole asymptotics for any smooth potential `Φ` of `S.horizonMomentOneForm3` around a zero
`u₀ ∈ unitSphere3` of `S.sphereGen3`: along the normalized Bochner pole curve `γ_pole` with weight
`m ∈ {+1, -1}`, `(Φ(γ_pole t) - Φ u₀) / t² → -(m : ℝ) / 2` and
`P_H(γ_pole t) / (Φ(γ_pole t) - Φ u₀) → -2 * (m : ℝ)` as `t → 0` (`t ≠ 0`). -/
lemma bochner_pole_moment_asymptotics (S : RotatingDegenerateVacuumExterior4)
    {Φ : Vec3 → ℝ}
    (hΦ_hd : ∀ y ∈ exteriorBall3 (1 / 2 : ℝ), HasFDerivAt Φ (S.horizonMomentOneForm3 y) y)
    {u₀ : Vec3} (hu₀ : u₀ ∈ unitSphere3) (hzero : S.sphereGen3 u₀ = 0) :
    ∃ (m : ℤ) (δ₁ : ℝ) (γ_pole : ℝ → Vec3),
      (m = 1 ∨ m = -1) ∧
      0 < δ₁ ∧
      ContDiffOn ℝ (⊤ : ℕ∞) γ_pole (Metric.ball 0 δ₁) ∧
      γ_pole 0 = u₀ ∧
      (∀ t : ℝ, |t| < δ₁ → γ_pole t ∈ unitSphere3) ∧
      (∀ t : ℝ, 0 < |t| → |t| < δ₁ → γ_pole t ∈ S.regSphere3) ∧
      Tendsto (fun t : ℝ => (Φ (γ_pole t) - Φ u₀) / t ^ 2)
        (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (-(m : ℝ) / 2)) ∧
      Tendsto (fun t : ℝ => S.horizonOrbitNormSq3 (γ_pole t) / (Φ (γ_pole t) - Φ u₀))
        (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (-2 * (m : ℝ))) := by
  obtain ⟨e₁, e₂, m, _, δ₁, γ_pole, v₂,
      -, -, -, he₂_unit, -, hvol_one, hm_pm1,
      -, -, -, hδ₁_pos, hγ_cd, hv₂_cont, hγ_0, hγ_deriv_0, hv₂_0,
      hγ_sph, hZ_γ, hγ_reg⟩ :=
    S.bochner_pole_curve hu₀ hzero
  have hm_sq : (m : ℝ) ^ 2 = 1 := by
    rcases hm_pm1 with rfl | rfl <;> norm_num
  have hm_ne : (m : ℝ) ≠ 0 := by
    rcases hm_pm1 with rfl | rfl <;> norm_num
  let f : ℝ → ℝ := fun t => Φ (γ_pole t) - Φ u₀
  let γ' : ℝ → Vec3 := fun t => deriv γ_pole t
  have hγ'_cont : ContinuousOn γ' (Metric.ball 0 δ₁) := by
    have hdf : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ γ_pole) (Metric.ball 0 δ₁) :=
      hγ_cd.fderiv_of_isOpen Metric.isOpen_ball (by simp)
    have heq : γ' = fun t => fderiv ℝ γ_pole t (1 : ℝ) := by
      ext t i; rfl
    rw [heq]
    exact ((ContinuousLinearMap.apply ℝ Vec3 (1 : ℝ)).contDiff.comp_contDiffOn hdf).continuousOn
  have hγ'_0 : γ' 0 = e₁ := hγ_deriv_0.deriv
  let h_vol : ℝ → ℝ := fun t =>
    Real.sqrt (S.sphereMetric3 (γ_pole t)).det * det3 (γ_pole t) (γ' t) (v₂ t)
  have hh_0 : h_vol 0 = 1 := by
    dsimp only [h_vol]
    rw [hγ_0, hγ'_0, hv₂_0]
    exact hvol_one
  have hh_cont0 : ContinuousAt h_vol 0 := by
    have h0_mem : (0 : ℝ) ∈ Metric.ball (0 : ℝ) δ₁ := Metric.mem_ball_self hδ₁_pos
    have hγ_c0 : ContinuousAt γ_pole 0 :=
      hγ_cd.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds h0_mem)
    have hγ'_c0 : ContinuousAt γ' 0 :=
      hγ'_cont.continuousAt (Metric.isOpen_ball.mem_nhds h0_mem)
    have hv₂_c0 : ContinuousAt v₂ 0 :=
      hv₂_cont.continuousAt (Metric.isOpen_ball.mem_nhds h0_mem)
    have hsh0 : u₀ ∈ S.sphereShell3 := S.unitSphere3_sub_sphereShell3 hu₀
    have hm_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun z => (S.sphereMetric3 z).det) S.sphereShell3 :=
      contDiffOn_matrix_det3 fun i j => S.contDiffOn_sphereMetric3 i j
    have hsqrt_c0 : ContinuousAt (fun t => Real.sqrt (S.sphereMetric3 (γ_pole t)).det) 0 := by
      refine Real.continuous_sqrt.continuousAt.comp ?_
      refine (hm_cd.continuousOn.continuousAt ?_).comp hγ_c0
      rw [hγ_0]; exact S.isOpen_sphereShell3.mem_nhds hsh0
    have hdet3_c0 : ContinuousAt (fun t => det3 (γ_pole t) (γ' t) (v₂ t)) 0 := by
      have hc0 := fun i : Fin 3 => (continuous_apply i).continuousAt.comp hγ_c0
      have hc1 := fun i : Fin 3 => (continuous_apply i).continuousAt.comp hγ'_c0
      have hc2 := fun i : Fin 3 => (continuous_apply i).continuousAt.comp hv₂_c0
      simp only [det3]
      fun_prop
    exact hsqrt_c0.mul hdet3_c0
  have hf_0 : f 0 = 0 := by dsimp only [f]; rw [hγ_0, sub_self]
  have hf_hd : ∀ t : ℝ, |t| < δ₁ → HasDerivAt f (-(m : ℝ) * t * h_vol t) t := by
    intro t ht
    have ht_ball : t ∈ Metric.ball (0 : ℝ) δ₁ := by
      rwa [Metric.mem_ball, Real.dist_eq, sub_zero]
    have hγt_sph : γ_pole t ∈ unitSphere3 := hγ_sph t ht
    have hγt_U : γ_pole t ∈ exteriorBall3 (1 / 2 : ℝ) := by
      change (1 / 2 : ℝ) ^ 2 < euclidNormSq3 (γ_pole t)
      have h1 : euclidNormSq3 (γ_pole t) = 1 := hγt_sph
      rw [h1]; norm_num
    have hγ_d : HasDerivAt γ_pole (γ' t) t :=
      (((hγ_cd.contDiffAt (Metric.isOpen_ball.mem_nhds ht_ball)).of_le
        (by simp)).differentiableAt one_ne_zero).hasDerivAt
    have hcomp := ((hΦ_hd (γ_pole t) hγt_U).comp_hasDerivAt t hγ_d).sub_const (Φ u₀)
    refine hcomp.congr_deriv ?_
    rw [S.horizonMomentOneForm3_on_unitSphere3 hγt_sph, hZ_γ t ht]
    dsimp only [h_vol]
    simp only [det3, Pi.smul_apply, smul_eq_mul]
    ring
  -- Cauchy's Mean Value Theorem gives `f t / t ^ 2 → -(m : ℝ) / 2`
  have hf_lim : Tendsto (fun t : ℝ => f t / t ^ 2)
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (-(m : ℝ) / 2)) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    have hh_ca := Metric.continuousAt_iff.mp hh_cont0
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := hh_ca ε hε
    refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, ?_⟩
    intro t ht_ne ht_dist
    have ht0 : t ≠ 0 := Set.mem_compl_singleton_iff.mp ht_ne
    rw [Real.dist_eq, sub_zero] at ht_dist
    have ht_lt1 : |t| < δ₁ := lt_of_lt_of_le ht_dist (min_le_left _ _)
    have ht_lt2 : |t| < δ₂ := lt_of_lt_of_le ht_dist (min_le_right _ _)
    have hex_c : ∃ c : ℝ, |c| < |t| ∧ f t / t ^ 2 = (-(m : ℝ) / 2) * h_vol c := by
      let g_sq : ℝ → ℝ := fun s => s ^ 2
      have hg_hd : ∀ s : ℝ, HasDerivAt g_sq (2 * s) s := by
        intro s
        have hsq : g_sq = fun x => x * x := by ext x; dsimp [g_sq]; ring
        rw [hsq]
        convert (hasDerivAt_id' s).fun_mul (hasDerivAt_id' s) using 1
        ring
      rcases lt_or_gt_of_ne ht0 with ht_neg | ht_pos
      · have hf_cont : ContinuousOn f (Set.Icc t 0) := fun s hs =>
          (hf_hd s (by rw [abs_of_nonpos hs.2]; rw [abs_of_neg ht_neg] at ht_lt1; linarith [hs.1, hs.2])).continuousAt.continuousWithinAt
        obtain ⟨c, hc_Ioo, hratio⟩ := exists_ratio_hasDerivAt_eq_ratio_slope
          f (fun s => -(m : ℝ) * s * h_vol s) ht_neg hf_cont
          (fun s hs => hf_hd s (by rw [abs_of_neg hs.2]; rw [abs_of_neg ht_neg] at ht_lt1; linarith [hs.1, hs.2]))
          g_sq (fun s => 2 * s) (continuous_pow 2).continuousOn (fun s _ => hg_hd s)
        have hc_ne : c ≠ 0 := ne_of_lt hc_Ioo.2
        have htsq_ne : t ^ 2 ≠ 0 := pow_ne_zero 2 ht0
        dsimp only [g_sq] at hratio
        rw [hf_0, zero_pow two_ne_zero, zero_sub, zero_sub] at hratio
        refine ⟨c, ?_, ?_⟩
        · rw [abs_of_neg hc_Ioo.2, abs_of_neg ht_neg]; linarith [hc_Ioo.1]
        · have h1 : f t * (2 * c) = t ^ 2 * (-(m : ℝ) * c * h_vol c) := by linarith
          have h2 : c * (2 * f t + t ^ 2 * ((m : ℝ) * h_vol c)) = 0 := by linarith
          have h3 := (mul_eq_zero.mp h2).resolve_left hc_ne
          field_simp [htsq_ne]; linarith
      · have hf_cont : ContinuousOn f (Set.Icc 0 t) := fun s hs =>
          (hf_hd s (by rw [abs_of_nonneg hs.1]; rw [abs_of_pos ht_pos] at ht_lt1; linarith [hs.1, hs.2])).continuousAt.continuousWithinAt
        obtain ⟨c, hc_Ioo, hratio⟩ := exists_ratio_hasDerivAt_eq_ratio_slope
          f (fun s => -(m : ℝ) * s * h_vol s) ht_pos hf_cont
          (fun s hs => hf_hd s (by rw [abs_of_pos hs.1]; rw [abs_of_pos ht_pos] at ht_lt1; linarith [hs.1, hs.2]))
          g_sq (fun s => 2 * s) (continuous_pow 2).continuousOn (fun s _ => hg_hd s)
        have hc_ne : c ≠ 0 := ne_of_gt hc_Ioo.1
        have htsq_ne : t ^ 2 ≠ 0 := pow_ne_zero 2 ht0
        dsimp only [g_sq] at hratio
        rw [hf_0, zero_pow two_ne_zero, sub_zero, sub_zero] at hratio
        refine ⟨c, ?_, ?_⟩
        · rw [abs_of_pos hc_Ioo.1, abs_of_pos ht_pos]; exact hc_Ioo.2
        · have h2 : c * (2 * f t + t ^ 2 * ((m : ℝ) * h_vol c)) = 0 := by linarith
          have h3 := (mul_eq_zero.mp h2).resolve_left hc_ne
          field_simp [htsq_ne]; linarith
    obtain ⟨c, hc_lt, hft_eq⟩ := hex_c
    rw [Real.dist_eq, hft_eq]
    have hdiff_eq : |(-(m : ℝ) / 2) * h_vol c - (-(m : ℝ) / 2)| =
        (|(m : ℝ)| / 2) * |h_vol c - 1| := by
      have hsub : (-(m : ℝ) / 2) * h_vol c - (-(m : ℝ) / 2) = (-(m : ℝ) / 2) * (h_vol c - 1) := by
        ring
      rw [hsub, abs_mul, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hm_abs : |(m : ℝ)| = 1 := by
      rcases hm_pm1 with rfl | rfl <;> norm_num
    rw [hdiff_eq, hm_abs]
    have hc_dist : dist c 0 < δ₂ := by
      rw [Real.dist_eq, sub_zero]; exact lt_trans hc_lt ht_lt2
    have hhc := hδ₂ hc_dist
    rw [Real.dist_eq, hh_0] at hhc
    linarith
  -- Also `P_H(γ_pole t) / t ^ 2 → 1` as `t → 0` (`t ≠ 0`)
  have hP_lim : Tendsto (fun t : ℝ => S.horizonOrbitNormSq3 (γ_pole t) / t ^ 2)
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 1) := by
    let q_fn : ℝ → ℝ := fun t => quadForm3 (S.sphereMetric3 (γ_pole t)) (v₂ t)
    have hq_0 : q_fn 0 = 1 := by
      dsimp only [q_fn]; rw [hγ_0, hv₂_0]; exact he₂_unit
    have hq_cont0 : ContinuousAt q_fn 0 := by
      have h0_mem : (0 : ℝ) ∈ Metric.ball (0 : ℝ) δ₁ := Metric.mem_ball_self hδ₁_pos
      have hγ_c0 : ContinuousAt γ_pole 0 :=
        hγ_cd.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds h0_mem)
      have hv₂_c0 : ContinuousAt v₂ 0 :=
        hv₂_cont.continuousAt (Metric.isOpen_ball.mem_nhds h0_mem)
      have hsh0 : u₀ ∈ S.sphereShell3 := S.unitSphere3_sub_sphereShell3 hu₀
      dsimp only [q_fn]
      unfold quadForm3 bilinForm3
      refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
      have hg_ij : ContinuousAt (fun t => S.sphereMetric3 (γ_pole t) i j) 0 := by
        refine ((S.contDiffOn_sphereMetric3 i j).continuousOn.continuousAt ?_).comp hγ_c0
        rw [hγ_0]; exact S.isOpen_sphereShell3.mem_nhds hsh0
      have hv_i : ContinuousAt (fun t => v₂ t i) 0 :=
        (continuous_apply i).continuousAt.comp hv₂_c0
      have hv_j : ContinuousAt (fun t => v₂ t j) 0 :=
        (continuous_apply j).continuousAt.comp hv₂_c0
      exact (hv_i.mul hg_ij).mul hv_j
    have hev_P : (fun t : ℝ => S.horizonOrbitNormSq3 (γ_pole t) / t ^ 2) =ᶠ[nhdsWithin 0 {(0 : ℝ)}ᶜ]
        q_fn := by
      have hball_nhds : Metric.ball (0 : ℝ) δ₁ ∈ nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ :=
        mem_nhdsWithin_of_mem_nhds (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ₁_pos))
      filter_upwards [hball_nhds, self_mem_nhdsWithin] with t ht_ball ht_ne
      have ht_lt : |t| < δ₁ := by rwa [Metric.mem_ball, Real.dist_eq, sub_zero] at ht_ball
      have ht0 : t ≠ 0 := Set.mem_compl_singleton_iff.mp ht_ne
      have htsq_ne : t ^ 2 ≠ 0 := pow_ne_zero 2 ht0
      dsimp only [horizonOrbitNormSq3, q_fn]
      rw [hZ_γ t ht_lt]
      have hsmul_q : quadForm3 (S.sphereMetric3 (γ_pole t)) (((m : ℝ) * t) • v₂ t) =
          (m : ℝ) ^ 2 * t ^ 2 * quadForm3 (S.sphereMetric3 (γ_pole t)) (v₂ t) := by
        unfold quadForm3 bilinForm3
        simp only [Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]
        ring
      rw [hsmul_q, hm_sq, one_mul, mul_div_cancel_left₀ _ htsq_ne]
    have hq_lim : Tendsto q_fn (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 1) := by
      rw [← hq_0]
      exact hq_cont0.mono_left nhdsWithin_le_nhds
    exact hq_lim.congr' hev_P.symm
  -- Quotient `(P_H / t²) / (f / t²) → 1 / (-m / 2) = -2 m`
  have hquot_lim : Tendsto (fun t : ℝ => S.horizonOrbitNormSq3 (γ_pole t) / f t)
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (-2 * (m : ℝ))) := by
    have hlim_ne : (-(m : ℝ) / 2) ≠ 0 := div_ne_zero (neg_ne_zero.mpr hm_ne) two_ne_zero
    have hdiv := hP_lim.div hf_lim hlim_ne
    have hval : (1 : ℝ) / (-(m : ℝ) / 2) = -2 * (m : ℝ) := by
      rcases hm_pm1 with rfl | rfl <;> norm_num
    rw [hval] at hdiv
    have hev_div : (fun t : ℝ => (S.horizonOrbitNormSq3 (γ_pole t) / t ^ 2) / (f t / t ^ 2))
        =ᶠ[nhdsWithin 0 {(0 : ℝ)}ᶜ]
        fun t : ℝ => S.horizonOrbitNormSq3 (γ_pole t) / f t := by
      filter_upwards [self_mem_nhdsWithin] with t ht_ne
      have ht0 : t ≠ 0 := Set.mem_compl_singleton_iff.mp ht_ne
      have htsq_ne : t ^ 2 ≠ 0 := pow_ne_zero 2 ht0
      exact div_div_div_cancel_right₀ htsq_ne (S.horizonOrbitNormSq3 (γ_pole t)) (f t)
    exact hdiv.congr' hev_div
  exact ⟨m, δ₁, γ_pole, hm_pm1, hδ₁_pos, hγ_cd, hγ_0, hγ_sph, hγ_reg, hf_lim, hquot_lim⟩
/-- Global smooth (`C^∞`) `S¹`-invariant horizon area moment map `U_H : Vec3 → ℝ` on
`exteriorBall3 (1 / 2)` normalized to `[0, U_tot]` (`U_tot > 0`) on `unitSphere3`, together with
its global extrema `u_south` (`U_H = 0`) and `u_north` (`U_H = U_tot`) and normalized Bochner pole
curves realizing `P_H / U_H → +2` and `P_H / (U_H - U_tot) → -2`. -/
lemma exists_horizon_moment_map (S : RotatingDegenerateVacuumExterior4) :
    ∃ (U_H : Vec3 → ℝ) (U_tot : ℝ) (u_south u_north : Vec3)
      (δ_south δ_north : ℝ) (γ_south γ_north : ℝ → Vec3),
      0 < U_tot ∧
      ContDiffOn ℝ (⊤ : ℕ∞) U_H (exteriorBall3 (1 / 2 : ℝ)) ∧
      (∀ y ∈ exteriorBall3 (1 / 2 : ℝ), HasFDerivAt U_H (S.horizonMomentOneForm3 y) y) ∧
      (∀ α : ℝ, ∀ w ∈ unitSphere3, U_H (S.sphereFlow3 α w) = U_H w) ∧
      (∀ w ∈ unitSphere3, 0 ≤ U_H w ∧ U_H w ≤ U_tot) ∧
      u_south ∈ unitSphere3 ∧ S.sphereGen3 u_south = 0 ∧ U_H u_south = 0 ∧
      u_north ∈ unitSphere3 ∧ S.sphereGen3 u_north = 0 ∧ U_H u_north = U_tot ∧
      0 < δ_south ∧ ContinuousAt γ_south 0 ∧ γ_south 0 = u_south ∧
      (∀ t : ℝ, 0 < |t| → |t| < δ_south → γ_south t ∈ S.regSphere3) ∧
      Tendsto (fun t : ℝ => S.horizonOrbitNormSq3 (γ_south t) / U_H (γ_south t))
        (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 2) ∧
      0 < δ_north ∧ ContinuousAt γ_north 0 ∧ γ_north 0 = u_north ∧
      (∀ t : ℝ, 0 < |t| → |t| < δ_north → γ_north t ∈ S.regSphere3) ∧
      Tendsto (fun t : ℝ => S.horizonOrbitNormSq3 (γ_north t) / (U_H (γ_north t) - U_tot))
        (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (-2)) := by
  obtain ⟨Φ, hΦ_cd, hΦ_hd⟩ := exists_smooth_potential_on_exteriorBall3
    (by norm_num : (0 : ℝ) < 1 / 2)
    S.contDiffOn_horizonMomentOneForm3
    fun y hy x z => S.fderiv_horizonMomentOneForm3_symm hy x z
  have hsph_sub : unitSphere3 ⊆ exteriorBall3 (1 / 2 : ℝ) := by
    intro w hw
    change (1 / 2 : ℝ) ^ 2 < euclidNormSq3 w
    have h1 : euclidNormSq3 w = 1 := hw
    rw [h1]; norm_num
  have hΦ_cont_sph : ContinuousOn Φ unitSphere3 :=
    hΦ_cd.continuousOn.mono hsph_sub
  have hsph_ne : unitSphere3.Nonempty :=
    ⟨![1, 0, 0], by change euclidNormSq3 ![1, 0, 0] = 1; simp [euclidNormSq3, Fin.sum_univ_three]⟩
  obtain ⟨u_south, hu_south, hmin_south⟩ :=
    isCompact_unitSphere3.exists_isMinOn hsph_ne hΦ_cont_sph
  obtain ⟨u_north, hu_north, hmax_north⟩ :=
    isCompact_unitSphere3.exists_isMaxOn hsph_ne hΦ_cont_sph
  -- At any extremum `u_* ∈ unitSphere3` of `Φ` on `unitSphere3`, `S.sphereGen3 u_* = 0`
  have hzero_of_deriv0 : ∀ {u : Vec3}, u ∈ unitSphere3 →
      (∀ v : Vec3, (∑ i : Fin 3, u i * v i) = 0 → S.horizonMomentOneForm3 u v = 0) →
      S.sphereGen3 u = 0 := by
    intro u hu hvan
    let W := cross3 u (S.sphereGen3 u)
    have hW_orth : (∑ i : Fin 3, u i * W i) = 0 := dot_cross3_left u (S.sphereGen3 u)
    have h0 := hvan W hW_orth
    rw [S.horizonMomentOneForm3_on_unitSphere3 hu, det3_eq_dot_cross3] at h0
    have hsqrt_ne : Real.sqrt (S.sphereMetric3 u).det ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.mpr (S.sphereMetric3_det_pos hu))
    have hW_sq0 : euclidNormSq3 W = 0 := by
      have hdot0 : (∑ i : Fin 3, W i * W i) = 0 := (mul_eq_zero.mp h0).resolve_left hsqrt_ne
      unfold euclidNormSq3; simpa only [sq] using hdot0
    have hZ_sq0 : euclidNormSq3 (S.sphereGen3 u) = 0 := by
      have hu1 : euclidNormSq3 u = 1 := hu
      have huZ : (∑ i : Fin 3, u i * S.sphereGen3 u i) = 0 :=
        S.sphereGen3_tangent_unitSphere3 hu
      rw [euclidNormSq3_cross3, hu1, huZ, one_mul, sq, mul_zero, sub_zero] at hW_sq0
      exact hW_sq0
    ext i
    have hi : S.sphereGen3 u i ^ 2 ≤ euclidNormSq3 (S.sphereGen3 u) := by
      unfold euclidNormSq3
      exact single_le_sum (fun j _ => sq_nonneg (S.sphereGen3 u j)) (mem_univ i)
    rw [hZ_sq0] at hi
    exact sq_eq_zero_iff.mp (le_antisymm hi (sq_nonneg _))
  have hZ_south : S.sphereGen3 u_south = 0 := by
    refine hzero_of_deriv0 hu_south fun v hv_orth => ?_
    let γ := unitSphere3Curve u_south v
    have hγ_hd : HasDerivAt (Φ ∘ γ) (S.horizonMomentOneForm3 u_south v) 0 := by
      have hat : HasFDerivAt Φ (S.horizonMomentOneForm3 u_south) (γ 0) := by
        dsimp only [γ]; rw [unitSphere3Curve_zero]; exact hΦ_hd u_south (hsph_sub hu_south)
      exact hat.comp_hasDerivAt 0 (hasDerivAt_unitSphere3Curve u_south v)
    have hmin_γ : IsLocalMin (Φ ∘ γ) 0 := by
      refine Filter.Eventually.of_forall fun t => ?_
      dsimp only [Function.comp, γ]
      rw [unitSphere3Curve_zero]
      exact hmin_south (unitSphere3Curve_mem hu_south hv_orth t)
    exact (hmin_γ.deriv_eq_zero.symm.trans hγ_hd.deriv).symm
  have hZ_north : S.sphereGen3 u_north = 0 := by
    refine hzero_of_deriv0 hu_north fun v hv_orth => ?_
    let γ := unitSphere3Curve u_north v
    have hγ_hd : HasDerivAt (Φ ∘ γ) (S.horizonMomentOneForm3 u_north v) 0 := by
      have hat : HasFDerivAt Φ (S.horizonMomentOneForm3 u_north) (γ 0) := by
        dsimp only [γ]; rw [unitSphere3Curve_zero]; exact hΦ_hd u_north (hsph_sub hu_north)
      exact hat.comp_hasDerivAt 0 (hasDerivAt_unitSphere3Curve u_north v)
    have hmax_γ : IsLocalMax (Φ ∘ γ) 0 := by
      refine Filter.Eventually.of_forall fun t => ?_
      dsimp only [Function.comp, γ]
      rw [unitSphere3Curve_zero]
      exact hmax_north (unitSphere3Curve_mem hu_north hv_orth t)
    exact (hmax_γ.deriv_eq_zero.symm.trans hγ_hd.deriv).symm
  -- Apply Bochner pole asymptotics at `u_south` (`m_s = -1`) and `u_north` (`m_n = 1`)
  obtain ⟨m_s, δ_south, γ_south, hm_s_pm, hδs_pos, hγs_cd, hγs_0, hγs_sph, hγs_reg, hfs_lim, hqs_lim⟩ :=
    S.bochner_pole_moment_asymptotics hΦ_hd hu_south hZ_south
  obtain ⟨m_n, δ_north, γ_north, hm_n_pm, hδn_pos, hγn_cd, hγn_0, hγn_sph, hγn_reg, hfn_lim, hqn_lim⟩ :=
    S.bochner_pole_moment_asymptotics hΦ_hd hu_north hZ_north
  have hm_s_eq : m_s = -1 := by
    rcases hm_s_pm with rfl | rfl
    · exfalso
      have hneg : (-(1 : ℤ) : ℝ) / 2 < 0 := by norm_num
      have hev_lt := (tendsto_order.mp hfs_lim).2 0 (by push_cast at hneg ⊢; norm_num)
      have hball_nhds : Metric.ball (0 : ℝ) δ_south ∈ nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ :=
        mem_nhdsWithin_of_mem_nhds (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδs_pos))
      have hne_nhds : (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ).NeBot := by infer_instance
      obtain ⟨t, ⟨ht_lt0, ht_ball⟩⟩ := (hev_lt.and hball_nhds).exists
      have ht_abs : |t| < δ_south := by rwa [Real.dist_eq, sub_zero] at ht_ball
      have hge0 : 0 ≤ (Φ (γ_south t) - Φ u_south) / t ^ 2 :=
        div_nonneg (sub_nonneg.mpr (hmin_south (hγs_sph t ht_abs))) (sq_nonneg t)
      linarith
    · rfl
  have hm_n_eq : m_n = 1 := by
    rcases hm_n_pm with rfl | rfl
    · rfl
    · exfalso
      have hev_gt := (tendsto_order.mp hfn_lim).1 0 (by norm_num)
      have hball_nhds : Metric.ball (0 : ℝ) δ_north ∈ nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ :=
        mem_nhdsWithin_of_mem_nhds (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδn_pos))
      have hne_nhds : (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ).NeBot := by infer_instance
      obtain ⟨t, ⟨ht_gt0, ht_ball⟩⟩ := (hev_gt.and hball_nhds).exists
      have ht_abs : |t| < δ_north := by rwa [Real.dist_eq, sub_zero] at ht_ball
      have hle0 : (Φ (γ_north t) - Φ u_north) / t ^ 2 ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg
          (sub_nonpos.mpr (hmax_north (hγn_sph t ht_abs))) (sq_nonneg t)
      linarith
  -- Strict positivity `U_tot := Φ u_north - Φ u_south > 0`
  let U_H : Vec3 → ℝ := fun y => Φ y - Φ u_south
  let U_tot : ℝ := Φ u_north - Φ u_south
  have hU_tot_pos : 0 < U_tot := by
    rw [hm_s_eq] at hfs_lim
    have hev_gt := (tendsto_order.mp hfs_lim).1 0 (by norm_num)
    have hball_nhds : Metric.ball (0 : ℝ) δ_south ∈ nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ :=
      mem_nhdsWithin_of_mem_nhds (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδs_pos))
    have hne_nhds : (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ).NeBot := by infer_instance
    obtain ⟨t, ⟨⟨ht_gt0, ht_ball⟩, ht_ne⟩⟩ := ((hev_gt.and hball_nhds).and self_mem_nhdsWithin).exists
    have ht_abs : |t| < δ_south := by rwa [Real.dist_eq, sub_zero] at ht_ball
    have ht0 : t ≠ 0 := Set.mem_compl_singleton_iff.mp ht_ne
    have htsq_pos : 0 < t ^ 2 := sq_pos_of_ne_zero ht0
    have hnum_pos : 0 < Φ (γ_south t) - Φ u_south := by
      have h1 := mul_pos ht_gt0 htsq_pos
      rwa [div_mul_cancel₀ _ (ne_of_gt htsq_pos)] at h1
    have hle_max : Φ (γ_south t) ≤ Φ u_north := hmax_north (hγs_sph t ht_abs)
    dsimp only [U_tot]; linarith
  -- `S¹`-invariance of `U_H` on `unitSphere3`
  have hU_flow : ∀ α : ℝ, ∀ w ∈ unitSphere3, U_H (S.sphereFlow3 α w) = U_H w := by
    intro α w hw
    have hw_sh : w ∈ S.sphereShell3 := S.unitSphere3_sub_sphereShell3 hw
    have hderiv0 : ∀ β : ℝ, HasDerivAt (fun t => U_H (S.sphereFlow3 t w)) 0 β := by
      intro β
      have hwβ : S.sphereFlow3 β w ∈ unitSphere3 := S.sphereFlow3_preserves_unitSphere3 β hw
      have hfl_hd : HasDerivAt (fun t => S.sphereFlow3 t w) (S.sphereGen3 (S.sphereFlow3 β w)) β := by
        have h1 := S.hasDerivAt_sphereFlow3 hw_sh β
        -- Shift from `β` via `sphereFlow3_add`
        have hev_sh : (fun s => S.sphereFlow3 (β + s) w) =
            fun s => S.sphereFlow3 s (S.sphereFlow3 β w) := by
          ext s k
          rw [add_comm, S.sphereFlow3_add s β hw_sh]
        have h0 := S.hasDerivAt_sphereFlow3 (S.unitSphere3_sub_sphereShell3 hwβ) 0
        rw [← S.sphereGen3_eq_fderiv (S.unitSphere3_sub_sphereShell3 hwβ), ← hev_sh] at h0
        rw [hasDerivAt_iff_tendsto_slope_zero] at h0 ⊢
        simpa only [zero_add, add_zero] using h0
      have hU_hd : HasFDerivAt U_H (S.horizonMomentOneForm3 (S.sphereFlow3 β w))
          (S.sphereFlow3 β w) :=
        (hΦ_hd _ (hsph_sub hwβ)).sub_const (Φ u_south)
      have hcomp := hU_hd.comp_hasDerivAt β hfl_hd
      refine hcomp.congr_deriv ?_
      rw [S.horizonMomentOneForm3_on_unitSphere3 hwβ]
      have hd0 : det3 (S.sphereFlow3 β w)
          (S.sphereGen3 (S.sphereFlow3 β w)) (S.sphereGen3 (S.sphereFlow3 β w)) = 0 := by
        simp only [det3]; ring
      rw [hd0, mul_zero]
    have hconst := is_const_of_deriv_eq_zero
      (fun β => (hderiv0 β).differentiableAt)
      (fun β => (hderiv0 β).deriv) α 0
    rwa [S.sphereFlow3_zero hw_sh] at hconst
  rw [hm_s_eq] at hqs_lim
  rw [hm_n_eq] at hqn_lim
  have hqs_val : (-2 : ℝ) * ((-1 : ℤ) : ℝ) = 2 := by norm_num
  have hqn_val : (-2 : ℝ) * ((1 : ℤ) : ℝ) = -2 := by norm_num
  rw [hqs_val] at hqs_lim
  rw [hqn_val] at hqn_lim
  have hqn_lim' : Tendsto
      (fun t : ℝ => S.horizonOrbitNormSq3 (γ_north t) / (U_H (γ_north t) - U_tot))
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (-2)) := by
    have heq : (fun t : ℝ => S.horizonOrbitNormSq3 (γ_north t) / (U_H (γ_north t) - U_tot)) =
        fun t : ℝ => S.horizonOrbitNormSq3 (γ_north t) / (Φ (γ_north t) - Φ u_north) := by
      ext t; dsimp only [U_H, U_tot]; ring_nf
    rwa [heq]
  refine ⟨U_H, U_tot, u_south, u_north, δ_south, δ_north, γ_south, γ_north,
    hU_tot_pos, hΦ_cd.sub contDiffOn_const,
    fun y hy => (hΦ_hd y hy).sub_const (Φ u_south),
    hU_flow,
    fun w hw => ⟨sub_nonneg.mpr (hmin_south hw), sub_le_sub_right (hmax_north hw) _⟩,
    hu_south, hZ_south, sub_self _,
    hu_north, hZ_north, rfl,
    hδs_pos, hγs_cd.continuousOn.continuousAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδs_pos)), hγs_0, hγs_reg, hqs_lim,
    hδn_pos, hγn_cd.continuousOn.continuousAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδn_pos)), hγn_0, hγn_reg, hqn_lim'⟩

end RotatingDegenerateVacuumExterior4

/-! ### 2. Corotating horizon Ricci jet & Kunduri–Lucietti vacuum ODE integration -/

lemma eq_const_of_hasDerivAt_zero_on_Ioo {a b : ℝ} {f : ℝ → ℝ}
    (hf : ∀ x ∈ Set.Ioo a b, HasDerivAt f 0 x)
    {x₁ x₂ : ℝ} (hx₁ : x₁ ∈ Set.Ioo a b) (hx₂ : x₂ ∈ Set.Ioo a b) :
    f x₁ = f x₂ := by
  have hlt : ∀ {u v : ℝ}, u ∈ Set.Ioo a b → v ∈ Set.Ioo a b → u < v → f u = f v := by
    intro u v hu hv huv
    have hsub : Set.Icc u v ⊆ Set.Ioo a b := fun z hz =>
      ⟨lt_of_lt_of_le hu.1 hz.1, lt_of_le_of_lt hz.2 hv.2⟩
    have hcont : ContinuousOn f (Set.Icc u v) := fun z hz =>
      (hf z (hsub hz)).continuousAt.continuousWithinAt
    obtain ⟨c, -, hslope⟩ := exists_ratio_hasDerivAt_eq_ratio_slope
      f (fun _ => (0 : ℝ)) huv hcont (fun z hz => hf z (hsub ⟨le_of_lt hz.1, le_of_lt hz.2⟩))
      id (fun _ => (1 : ℝ)) continuous_id.continuousOn (fun z _ => hasDerivAt_id z)
    dsimp only [id] at hslope
    linarith
  rcases lt_trichotomy x₁ x₂ with h12 | rfl | h21
  · exact hlt hx₁ hx₂ h12
  · rfl
  · exact (hlt hx₂ hx₁ h21).symm

lemma contDiffOn_deriv_of_isOpen {U : Set ℝ} (hU : IsOpen U) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) :
    ContDiffOn ℝ (⊤ : ℕ∞) (deriv f) U := by
  have hdf : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ f) U :=
    hf.fderiv_of_isOpen hU (by simp)
  have heq : deriv f = fun x => fderiv ℝ f x (1 : ℝ) := by
    ext x; rfl
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.comp_contDiffOn hdf

lemma hasDerivAt_deriv_on_open {U : Set ℝ} (hU : IsOpen U) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) {x : ℝ} (hx : x ∈ U) :
    HasDerivAt f (deriv f x) x :=
  (((hf.contDiffAt (hU.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero).hasDerivAt

/-- Local integration of the degenerate (`κ = 0`) 4D pure-vacuum horizon ODE system around `u₀`:
produces positive `G` and `Q = G * P` on `(u₀ - δ / 2, u₀ + δ / 2)` that equal explicit quadratic
polynomials centered at `u₀`, with `2 G G'' - (G')² = (B_φ(u₀) / P(u₀))²` and
`B_φ(u) = (B_φ(u₀) / P(u₀)) * Q(u) / G(u)²`. -/
lemma kunduri_lucietti_local_ode {u₀ δ : ℝ} (hδ : 0 < δ)
    {P B_u B_φ : ℝ → ℝ}
    (hP_cd : ContDiffOn ℝ (⊤ : ℕ∞) P (Set.Ioo (u₀ - δ) (u₀ + δ)))
    (hBu_cd : ContDiffOn ℝ (⊤ : ℕ∞) B_u (Set.Ioo (u₀ - δ) (u₀ + δ)))
    (hBφ_cd : ContDiffOn ℝ (⊤ : ℕ∞) B_φ (Set.Ioo (u₀ - δ) (u₀ + δ)))
    (hP_pos : ∀ u ∈ Set.Ioo (u₀ - δ) (u₀ + δ), 0 < P u)
    (h_uφ : ∀ u ∈ Set.Ioo (u₀ - δ) (u₀ + δ),
      B_φ u * B_u u * P u + B_φ u * deriv P u - deriv B_φ u * P u = 0)
    (h_uu : ∀ u ∈ Set.Ioo (u₀ - δ) (u₀ + δ),
      B_u u ^ 2 * P u - B_u u * deriv P u - 2 * deriv B_u u * P u + deriv (deriv P) u = 0)
    (h_φφ : ∀ u ∈ Set.Ioo (u₀ - δ) (u₀ + δ),
      B_φ u ^ 2 - B_u u * P u * deriv P u + P u * deriv (deriv P) u = 0) :
    let g₁ : ℝ := -B_u u₀
    let g₂ : ℝ := B_u u₀ ^ 2 - deriv B_u u₀
    let q₀ : ℝ := P u₀
    let q₁ : ℝ := deriv P u₀ - B_u u₀ * P u₀
    let q₂ : ℝ := deriv (deriv P) u₀ - 2 * B_u u₀ * deriv P u₀ +
      (B_u u₀ ^ 2 - deriv B_u u₀) * P u₀
    let c₀ : ℝ := B_φ u₀ / P u₀
    let G_poly : ℝ → ℝ := fun u => 1 + g₁ * (u - u₀) + (1 / 2 : ℝ) * g₂ * (u - u₀) ^ 2
    let Q_poly : ℝ → ℝ := fun u => q₀ + q₁ * (u - u₀) + (1 / 2 : ℝ) * q₂ * (u - u₀) ^ 2
    2 * g₂ - g₁ ^ 2 = c₀ ^ 2 ∧
    q₂ + q₀ * g₂ - g₁ * q₁ = 0 ∧
    ∀ u ∈ Set.Ioo (u₀ - δ / 2) (u₀ + δ / 2),
      0 < G_poly u ∧
      Q_poly u = G_poly u * P u ∧
      deriv G_poly u = -B_u u * G_poly u ∧
      B_φ u = c₀ * P u / G_poly u := by
  intro g₁ g₂ q₀ q₁ q₂ c₀ G_poly Q_poly
  let I := Set.Ioo (u₀ - δ) (u₀ + δ)
  let I' := Set.Ioo (u₀ - δ / 2) (u₀ + δ / 2)
  have hI_open : IsOpen I := isOpen_Ioo
  have hI'_sub : I' ⊆ I := fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hu₀_I' : u₀ ∈ I' := ⟨by linarith, by linarith⟩
  have hu₀_I : u₀ ∈ I := hI'_sub hu₀_I'
  have hP'_cd : ContDiffOn ℝ (⊤ : ℕ∞) (deriv P) I := contDiffOn_deriv_of_isOpen hI_open hP_cd
  have hP''_cd : ContDiffOn ℝ (⊤ : ℕ∞) (deriv (deriv P)) I :=
    contDiffOn_deriv_of_isOpen hI_open hP'_cd
  have hBu'_cd : ContDiffOn ℝ (⊤ : ℕ∞) (deriv B_u) I := contDiffOn_deriv_of_isOpen hI_open hBu_cd
  -- Clamp `B_u` to `[u₀ - δ / 2, u₀ + δ / 2]` so it is globally continuous on `ℝ`
  let clamp_fn : ℝ → ℝ := fun s => max (u₀ - δ / 2) (min (u₀ + δ / 2) s)
  have hclamp_cont : Continuous clamp_fn :=
    continuous_const.max (continuous_const.min continuous_id)
  have hclamp_mem : ∀ s : ℝ, clamp_fn s ∈ I := by
    intro s
    dsimp only [clamp_fn, I]
    have hle : u₀ - δ / 2 ≤ u₀ + δ / 2 := by linarith
    have h1 : u₀ - δ / 2 ≤ max (u₀ - δ / 2) (min (u₀ + δ / 2) s) := le_max_left _ _
    have h2 : max (u₀ - δ / 2) (min (u₀ + δ / 2) s) ≤ u₀ + δ / 2 :=
      max_le hle (min_le_left _ _)
    exact ⟨by linarith, by linarith⟩
  have hclamp_eq : ∀ u ∈ I', clamp_fn u = u := by
    intro u hu
    dsimp only [clamp_fn]
    rw [min_eq_right (le_of_lt hu.2), max_eq_right (le_of_lt hu.1)]
  let B_cl : ℝ → ℝ := fun s => B_u (clamp_fn s)
  have hB_cl_cont : Continuous B_cl :=
    hBu_cd.continuousOn.comp_continuous hclamp_cont hclamp_mem
  let I_int : ℝ → ℝ := fun u => ∫ s in u₀..u, B_cl s
  have hI_int_0 : I_int u₀ = 0 := intervalIntegral.integral_same
  have hI_int_hd : ∀ u ∈ I', HasDerivAt I_int (B_u u) u := by
    intro u hu
    have hd := intervalIntegral.integral_hasDerivAt_right
      (hB_cl_cont.intervalIntegrable u₀ u)
      (hB_cl_cont.stronglyMeasurableAtFilter MeasureTheory.volume (nhds u))
      hB_cl_cont.continuousAt
    dsimp only [B_cl] at hd
    rwa [hclamp_eq u hu] at hd
  let G : ℝ → ℝ := fun u => Real.exp (-I_int u)
  have hG_pos : ∀ u : ℝ, 0 < G u := fun u => Real.exp_pos _
  have hG_0 : G u₀ = 1 := by dsimp only [G]; rw [hI_int_0, neg_zero, Real.exp_zero]
  let G₁ : ℝ → ℝ := fun u => -B_u u * G u
  let G₂ : ℝ → ℝ := fun u => (B_u u ^ 2 - deriv B_u u) * G u
  have hG_hd : ∀ u ∈ I', HasDerivAt G (G₁ u) u := by
    intro u hu
    have hneg := (hI_int_hd u hu).fun_neg
    have hexp := HasFDerivAt.comp_hasDerivAt u (l := Real.exp)
      (f := fun x => -I_int x) (Real.hasDerivAt_exp (-I_int u)).hasFDerivAt hneg
    have hval : (ContinuousLinearMap.toSpanSingleton ℝ (Real.exp (-I_int u))) (-B_u u) =
        G₁ u := by
      dsimp only [G₁, G]; simp
    change HasDerivAt G _ u at hexp
    rwa [hval] at hexp
  have hG₁_hd : ∀ u ∈ I', HasDerivAt G₁ (G₂ u) u := by
    intro u hu
    have hBu_d := hasDerivAt_deriv_on_open hI_open hBu_cd (hI'_sub hu)
    have hm := hBu_d.fun_neg.fun_mul (hG_hd u hu)
    refine hm.congr_deriv ?_
    dsimp only [G₁, G₂]; ring
  -- Algebraic elimination `B_φ² = P² * (B_u² - 2 B_u')` on `I`
  have hBφ_sq : ∀ u ∈ I, B_φ u ^ 2 = P u ^ 2 * (B_u u ^ 2 - 2 * deriv B_u u) := by
    intro u hu
    have e2 := h_uu u hu
    have e3 := h_φφ u hu
    linear_combination -P u * e2 + e3
  -- Constant `C_fn u = B_φ u * G u / P u` on `I'`
  let C_fn : ℝ → ℝ := fun u => (B_φ u * G u) / P u
  have hC_0 : C_fn u₀ = c₀ := by
    dsimp only [C_fn, c₀]; rw [hG_0, mul_one]
  have hC_const : ∀ u ∈ I', C_fn u = c₀ := by
    intro u hu
    rw [← hC_0]
    refine eq_const_of_hasDerivAt_zero_on_Ioo ?_ hu hu₀_I'
    intro x hx
    have hxI := hI'_sub hx
    have hP_ne : P x ≠ 0 := ne_of_gt (hP_pos x hxI)
    have hBφ_d := hasDerivAt_deriv_on_open hI_open hBφ_cd hxI
    have hP_d := hasDerivAt_deriv_on_open hI_open hP_cd hxI
    have hnum_d := hBφ_d.fun_mul (hG_hd x hx)
    have hdiv_d := hnum_d.fun_div hP_d hP_ne
    refine hdiv_d.congr_deriv ?_
    have he1 := h_uφ x hxI
    have hnum0 : (deriv B_φ x * G x + B_φ x * G₁ x) * P x - B_φ x * G x * deriv P x = 0 := by
      dsimp only [G₁]
      linear_combination -G x * he1
    rw [hnum0, zero_div]
  -- Discriminant identity `2 * G u * G₂ u - (G₁ u) ^ 2 = c₀ ^ 2` on `I'`
  have hdisc_G : ∀ u ∈ I', 2 * G u * G₂ u - G₁ u ^ 2 = c₀ ^ 2 := by
    intro u hu
    have hxI := hI'_sub hu
    have hP_ne : P u ≠ 0 := ne_of_gt (hP_pos u hxI)
    have hc_eq := hC_const u hu
    have hsq_c : c₀ ^ 2 = (B_φ u ^ 2 * G u ^ 2) / P u ^ 2 := by
      rw [← hc_eq]; dsimp only [C_fn]; ring
    rw [hsq_c, hBφ_sq u hxI]
    dsimp only [G₁, G₂]
    field_simp [hP_ne]
    ring
  have hdisc_0 : 2 * g₂ - g₁ ^ 2 = c₀ ^ 2 := by
    have h0 := hdisc_G u₀ hu₀_I'
    dsimp only [G₁, G₂] at h0
    rw [hG_0] at h0
    dsimp only [g₁, g₂]
    linarith
  -- Differentiate `2 * G * G₂ - G₁ ^ 2 = c₀ ^ 2` to deduce `HasDerivAt G₂ 0 u` on `I'`
  have hG₂_hd0 : ∀ u ∈ I', HasDerivAt G₂ 0 u := by
    intro u hu
    have hxI := hI'_sub hu
    have hBu_d := hasDerivAt_deriv_on_open hI_open hBu_cd hxI
    have hBu'_d := hasDerivAt_deriv_on_open hI_open hBu'_cd hxI
    let g₃ : ℝ :=
      (2 * B_u u * deriv B_u u - deriv (deriv B_u) u) * G u +
        (B_u u ^ 2 - deriv B_u u) * G₁ u
    have hG₂_d : HasDerivAt G₂ g₃ u := by
      have hsq_Bu : HasDerivAt (fun x => B_u x ^ 2) (2 * B_u u * deriv B_u u) u := by
        have heq : (fun x => B_u x ^ 2) = fun x => B_u x * B_u x := by ext x; ring
        rw [heq]
        convert hBu_d.fun_mul hBu_d using 1; ring
      exact ((hsq_Bu.fun_sub hBu'_d).fun_mul (hG_hd u hu)).congr_deriv rfl
    have hlhs_d : HasDerivAt (fun x => 2 * G x * G₂ x - G₁ x ^ 2) (2 * G u * g₃) u := by
      have h1 : HasDerivAt (fun x => 2 * G x * G₂ x) (2 * G₁ u * G₂ u + 2 * G u * g₃) u := by
        have hm := ((hG_hd u hu).const_mul 2).fun_mul hG₂_d
        refine hm.congr_deriv ?_; ring
      have h2 : HasDerivAt (fun x => G₁ x ^ 2) (2 * G₁ u * G₂ u) u := by
        have heq : (fun x => G₁ x ^ 2) = fun x => G₁ x * G₁ x := by ext x; ring
        rw [heq]
        convert (hG₁_hd u hu).fun_mul (hG₁_hd u hu) using 1; ring
      exact (h1.fun_sub h2).congr_deriv (by ring)
    have hev_c : (fun x => 2 * G x * G₂ x - G₁ x ^ 2) =ᶠ[nhds u] fun _ => c₀ ^ 2 := by
      filter_upwards [isOpen_Ioo.mem_nhds hu] with x hx
      exact hdisc_G x hx
    have h0_eq : 2 * G u * g₃ = 0 :=
      (hlhs_d.congr_of_eventuallyEq hev_c.symm).unique (hasDerivAt_const u (c₀ ^ 2))
    have hg₃_0 : g₃ = 0 :=
      (mul_eq_zero.mp h0_eq).resolve_left (mul_ne_zero two_ne_zero (ne_of_gt (hG_pos u)))
    rwa [hg₃_0] at hG₂_d
  have hG₂_0 : G₂ u₀ = g₂ := by dsimp only [G₂, g₂]; rw [hG_0, mul_one]
  have hG₁_0 : G₁ u₀ = g₁ := by dsimp only [G₁, g₁]; rw [hG_0, mul_one]
  have hG₂_const : ∀ u ∈ I', G₂ u = g₂ := by
    intro u hu; rw [← hG₂_0]; exact eq_const_of_hasDerivAt_zero_on_Ioo hG₂_hd0 hu hu₀_I'
  have hG₁_lin : ∀ u ∈ I', G₁ u = g₁ + g₂ * (u - u₀) := by
    intro u hu
    let f1 : ℝ → ℝ := fun x => G₁ x - (g₁ + g₂ * (x - u₀))
    have hf1_0 : f1 u₀ = 0 := by dsimp only [f1]; rw [hG₁_0]; ring
    have hf1_eq : f1 u = f1 u₀ := by
      refine eq_const_of_hasDerivAt_zero_on_Ioo ?_ hu hu₀_I'
      intro x hx
      have hlin_d : HasDerivAt (fun z => g₁ + g₂ * (z - u₀)) g₂ x := by
        simpa using (((hasDerivAt_id' x).sub_const u₀).const_mul g₂).const_add g₁
      have hd := (hG₁_hd x hx).fun_sub hlin_d
      rw [hG₂_const x hx, sub_self] at hd
      exact hd
    rw [hf1_0] at hf1_eq; dsimp only [f1] at hf1_eq; linarith
  have hG_poly_hd : ∀ u : ℝ, HasDerivAt G_poly (g₁ + g₂ * (u - u₀)) u := by
    intro u
    have hsub : HasDerivAt (fun z => z - u₀) 1 u := (hasDerivAt_id' u).sub_const u₀
    have hsq : HasDerivAt (fun z => (z - u₀) ^ 2) (2 * (u - u₀)) u := by
      have heq : (fun z => (z - u₀) ^ 2) = fun z => (z - u₀) * (z - u₀) := by ext z; ring
      rw [heq]; convert hsub.fun_mul hsub using 1; ring
    have h1 : HasDerivAt (fun z => 1 + g₁ * (z - u₀)) g₁ u := by
      simpa using (hsub.const_mul g₁).const_add 1
    have h2 : HasDerivAt (fun z => (1 / 2 : ℝ) * g₂ * (z - u₀) ^ 2) (g₂ * (u - u₀)) u := by
      convert hsq.const_mul ((1 / 2 : ℝ) * g₂) using 1; ring
    exact h1.fun_add h2
  have hG_eq_poly : ∀ u ∈ I', G u = G_poly u := by
    intro u hu
    let f0 : ℝ → ℝ := fun x => G x - G_poly x
    have hf0_0 : f0 u₀ = 0 := by dsimp only [f0, G_poly]; rw [hG_0]; ring
    have hf0_eq : f0 u = f0 u₀ := by
      refine eq_const_of_hasDerivAt_zero_on_Ioo ?_ hu hu₀_I'
      intro x hx
      have hd := (hG_hd x hx).fun_sub (hG_poly_hd x)
      rw [hG₁_lin x hx, sub_self] at hd
      exact hd
    rw [hf0_0] at hf0_eq; dsimp only [f0] at hf0_eq; linarith
  -- Now integrate `Q = G * P`!
  let Q : ℝ → ℝ := fun u => G u * P u
  let Q₁ : ℝ → ℝ := fun u => G₁ u * P u + G u * deriv P u
  let Q₂ : ℝ → ℝ := fun u => G₂ u * P u + 2 * G₁ u * deriv P u + G u * deriv (deriv P) u
  have hQ_0 : Q u₀ = q₀ := by dsimp only [Q, q₀]; rw [hG_0, one_mul]
  have hQ₁_0 : Q₁ u₀ = q₁ := by dsimp only [Q₁, q₁]; rw [hG₁_0, hG_0]; ring
  have hQ₂_0 : Q₂ u₀ = q₂ := by dsimp only [Q₂, q₂]; rw [hG₂_0, hG₁_0, hG_0]; ring
  have hQ_hd : ∀ u ∈ I', HasDerivAt Q (Q₁ u) u := by
    intro u hu
    exact ((hG_hd u hu).fun_mul (hasDerivAt_deriv_on_open hI_open hP_cd (hI'_sub hu))).congr_deriv rfl
  have hQ₁_hd : ∀ u ∈ I', HasDerivAt Q₁ (Q₂ u) u := by
    intro u hu
    have hxI := hI'_sub hu
    have hP_d := hasDerivAt_deriv_on_open hI_open hP_cd hxI
    have hP'_d := hasDerivAt_deriv_on_open hI_open hP'_cd hxI
    have hm1 := (hG₁_hd u hu).fun_mul hP_d
    have hm2 := (hG_hd u hu).fun_mul hP'_d
    exact (hm1.fun_add hm2).congr_deriv (by dsimp only [Q₂]; ring)
  have hGQ_rel : ∀ u ∈ I', G u * Q₂ u + Q u * G₂ u - G₁ u * Q₁ u = 0 := by
    intro u hu
    have he2 := h_uu u (hI'_sub hu)
    dsimp only [Q, Q₁, Q₂, G₁, G₂]
    linear_combination G u ^ 2 * he2
  have hGQ_0 : q₂ + q₀ * g₂ - g₁ * q₁ = 0 := by
    have h0 := hGQ_rel u₀ hu₀_I'
    rw [hG_0, hQ_0, hQ₁_0, hQ₂_0, hG₁_0, hG₂_0] at h0
    linarith
  have hQ₂_hd0 : ∀ u ∈ I', HasDerivAt Q₂ 0 u := by
    intro u hu
    have hxI := hI'_sub hu
    have hP_d := hasDerivAt_deriv_on_open hI_open hP_cd hxI
    have hP'_d := hasDerivAt_deriv_on_open hI_open hP'_cd hxI
    have hP''_d := hasDerivAt_deriv_on_open hI_open hP''_cd hxI
    let q₃ : ℝ :=
      G₂ u * deriv P u + 2 * (G₂ u * deriv P u + G₁ u * deriv (deriv P) u) +
        (G₁ u * deriv (deriv P) u + G u * deriv (deriv (deriv P)) u)
    have hQ₂_d : HasDerivAt Q₂ q₃ u := by
      have hm1 := (hG₂_hd0 u hu).fun_mul hP_d
      have hm2 := ((hG₁_hd u hu).const_mul 2).fun_mul hP'_d
      have hm3 := (hG_hd u hu).fun_mul hP''_d
      refine ((hm1.fun_add hm2).fun_add hm3).congr_deriv ?_
      dsimp only [q₃]; ring
    have hlhs_d : HasDerivAt (fun x => G x * Q₂ x + Q x * G₂ x - G₁ x * Q₁ x)
        (G u * q₃) u := by
      have ha1 := (hG_hd u hu).fun_mul hQ₂_d
      have ha2 := (hQ_hd u hu).fun_mul (hG₂_hd0 u hu)
      have ha3 := (hG₁_hd u hu).fun_mul (hQ₁_hd u hu)
      exact ((ha1.fun_add ha2).fun_sub ha3).congr_deriv (by ring)
    have hev0 : (fun x => G x * Q₂ x + Q x * G₂ x - G₁ x * Q₁ x) =ᶠ[nhds u] fun _ => 0 := by
      filter_upwards [isOpen_Ioo.mem_nhds hu] with x hx
      exact hGQ_rel x hx
    have h0_eq : G u * q₃ = 0 :=
      (hlhs_d.congr_of_eventuallyEq hev0.symm).unique (hasDerivAt_const u 0)
    have hq₃_0 : q₃ = 0 := (mul_eq_zero.mp h0_eq).resolve_left (ne_of_gt (hG_pos u))
    rwa [hq₃_0] at hQ₂_d
  have hQ₂_const : ∀ u ∈ I', Q₂ u = q₂ := by
    intro u hu; rw [← hQ₂_0]; exact eq_const_of_hasDerivAt_zero_on_Ioo hQ₂_hd0 hu hu₀_I'
  have hQ₁_lin : ∀ u ∈ I', Q₁ u = q₁ + q₂ * (u - u₀) := by
    intro u hu
    let f1 : ℝ → ℝ := fun x => Q₁ x - (q₁ + q₂ * (x - u₀))
    have hf1_0 : f1 u₀ = 0 := by dsimp only [f1]; rw [hQ₁_0]; ring
    have hf1_eq : f1 u = f1 u₀ := by
      refine eq_const_of_hasDerivAt_zero_on_Ioo ?_ hu hu₀_I'
      intro x hx
      have hlin_d : HasDerivAt (fun z => q₁ + q₂ * (z - u₀)) q₂ x := by
        simpa using (((hasDerivAt_id' x).sub_const u₀).const_mul q₂).const_add q₁
      have hd := (hQ₁_hd x hx).fun_sub hlin_d
      rw [hQ₂_const x hx, sub_self] at hd
      exact hd
    rw [hf1_0] at hf1_eq; dsimp only [f1] at hf1_eq; linarith
  have hQ_poly_hd : ∀ u : ℝ, HasDerivAt Q_poly (q₁ + q₂ * (u - u₀)) u := by
    intro u
    have hsub : HasDerivAt (fun z => z - u₀) 1 u := (hasDerivAt_id' u).sub_const u₀
    have hsq : HasDerivAt (fun z => (z - u₀) ^ 2) (2 * (u - u₀)) u := by
      have heq : (fun z => (z - u₀) ^ 2) = fun z => (z - u₀) * (z - u₀) := by ext z; ring
      rw [heq]; convert hsub.fun_mul hsub using 1; ring
    have h1 : HasDerivAt (fun z => q₀ + q₁ * (z - u₀)) q₁ u := by
      simpa using (hsub.const_mul q₁).const_add q₀
    have h2 : HasDerivAt (fun z => (1 / 2 : ℝ) * q₂ * (z - u₀) ^ 2) (q₂ * (u - u₀)) u := by
      convert hsq.const_mul ((1 / 2 : ℝ) * q₂) using 1; ring
    exact h1.fun_add h2
  have hQ_eq_poly : ∀ u ∈ I', Q u = Q_poly u := by
    intro u hu
    let f0 : ℝ → ℝ := fun x => Q x - Q_poly x
    have hf0_0 : f0 u₀ = 0 := by dsimp only [f0, Q_poly]; rw [hQ_0]; ring
    have hf0_eq : f0 u = f0 u₀ := by
      refine eq_const_of_hasDerivAt_zero_on_Ioo ?_ hu hu₀_I'
      intro x hx
      have hd := (hQ_hd x hx).fun_sub (hQ_poly_hd x)
      rw [hQ₁_lin x hx, sub_self] at hd
      exact hd
    rw [hf0_0] at hf0_eq; dsimp only [f0] at hf0_eq; linarith
  refine ⟨hdisc_0, hGQ_0, fun u hu => ?_⟩
  have hGu_eq := hG_eq_poly u hu
  have hQu_eq := hQ_eq_poly u hu
  have hGu_pos : 0 < G_poly u := by rw [← hGu_eq]; exact hG_pos u
  refine ⟨hGu_pos, ?_, ?_, ?_⟩
  · rw [← hQu_eq, ← hGu_eq]
  · rw [(hG_poly_hd u).deriv, ← hG₁_lin u hu, ← hGu_eq]
  · have hc_eq := hC_const u hu
    dsimp only [C_fn] at hc_eq
    have hP_ne : P u ≠ 0 := ne_of_gt (hP_pos u (hI'_sub hu))
    have hG_ne : G_poly u ≠ 0 := ne_of_gt hGu_pos
    rw [hGu_eq] at hc_eq
    have h1 : B_φ u * G_poly u = c₀ * P u := (div_eq_iff hP_ne).mp hc_eq
    exact eq_div_of_mul_eq hG_ne h1

/-- Horizon metric matrix `[[0, 1, 0, 0], [1, 0, 0, 0], [0, 0, p⁻¹, 0], [0, 0, 0, p]]` in
corotating orthogonal `(v, R, u, φ)` coordinates at `R = 0`. -/
def corotHorizonMat4 (p : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 1, 0, 0;
     1, 0, 0, 0;
     0, 0, p⁻¹, 0;
     0, 0, 0, p]

/-- Inverse horizon metric matrix `[[0, 1, 0, 0], [1, 0, 0, 0], [0, 0, p, 0], [0, 0, 0, p⁻¹]]`. -/
def corotHorizonInvMat4 (p : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 1, 0, 0;
     1, 0, 0, 0;
     0, 0, p, 0;
     0, 0, 0, p⁻¹]

lemma corotHorizonMat4_mul_inv {p : ℝ} (hp : p ≠ 0) :
    corotHorizonMat4 p * corotHorizonInvMat4 p = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [corotHorizonMat4, corotHorizonInvMat4, Matrix.mul_apply, Fin.sum_univ_four, hp]

lemma corotHorizonMat4_isUnit_det {p : ℝ} (hp : p ≠ 0) :
    IsUnit (corotHorizonMat4 p).det := by
  have hmul := congr_arg Matrix.det (corotHorizonMat4_mul_inv hp)
  rw [Matrix.det_mul, Matrix.det_one] at hmul
  exact IsUnit.of_mul_eq_one _ hmul

lemma corotHorizonMat4_inv {p : ℝ} (hp : p ≠ 0) :
    (corotHorizonMat4 p)⁻¹ = corotHorizonInvMat4 p :=
  Matrix.inv_eq_right_inv (corotHorizonMat4_mul_inv hp)

def corotDh1Mat4 (bu bφ c22 c23 c33 : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0, bu, bφ;
     0, 0, 0, 0;
     bu, 0, c22, c23;
     bφ, 0, c23, c33]

def corotDh2Mat4 (p pp : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0, 0, 0;
     0, 0, 0, 0;
     0, 0, -pp / p ^ 2, 0;
     0, 0, 0, pp]

def corotDhMat4 (p pp bu bφ c22 c23 c33 : ℝ) : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ
  | 0 => 0
  | 1 => corotDh1Mat4 bu bφ c22 c23 c33
  | 2 => corotDh2Mat4 p pp
  | 3 => 0

def corotGam0 (p pp bu bφ c22 c23 c33 : ℝ) (σ μ ν : Fin 4) : ℝ :=
  (1 / 2 : ℝ) * ∑ ρ : Fin 4, corotHorizonInvMat4 p σ ρ *
    (corotDhMat4 p pp bu bφ c22 c23 c33 μ ν ρ +
     corotDhMat4 p pp bu bφ c22 c23 c33 ν μ ρ -
     corotDhMat4 p pp bu bφ c22 c23 c33 ρ μ ν)

def corotGam0Mat4 (p pp bu bφ c22 c23 c33 : ℝ) : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ
  | 0 => !![0, 0, -bu / 2, -bφ / 2;
            0, 0, 0, 0;
            -bu / 2, 0, -c22 / 2, -c23 / 2;
            -bφ / 2, 0, -c23 / 2, -c33 / 2]
  | 1 => !![0, 0, 0, 0;
            0, 0, bu / 2, bφ / 2;
            0, bu / 2, 0, 0;
            0, bφ / 2, 0, 0]
  | 2 => !![0, bu * p / 2, 0, 0;
            bu * p / 2, 0, c22 * p / 2, c23 * p / 2;
            0, c22 * p / 2, -p * (pp / p ^ 2) / 2, 0;
            0, c23 * p / 2, 0, -p * pp / 2]
  | 3 => !![0, p⁻¹ * bφ / 2, 0, 0;
            p⁻¹ * bφ / 2, 0, p⁻¹ * c23 / 2, p⁻¹ * c33 / 2;
            0, p⁻¹ * c23 / 2, 0, p⁻¹ * pp / 2;
            0, p⁻¹ * c33 / 2, p⁻¹ * pp / 2, 0]

lemma corotGam0_eq_mat (p pp bu bφ c22 c23 c33 : ℝ) (σ μ ν : Fin 4) :
    corotGam0 p pp bu bφ c22 c23 c33 σ μ ν =
      corotGam0Mat4 p pp bu bφ c22 c23 c33 σ μ ν := by
  fin_cases σ <;> fin_cases μ <;> fin_cases ν <;>
    simp only [corotGam0, corotGam0Mat4, corotHorizonInvMat4, corotDhMat4,
      corotDh1Mat4, corotDh2Mat4, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.sum_univ_four, Matrix.of_apply, Matrix.zero_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons] <;>
    ring

lemma pderiv4_two_eq_deriv {f : Vec4 → ℝ} {u : ℝ}
    (hf : DifferentiableAt ℝ f ![0, 0, u, 0]) :
    pderiv4 2 f ![0, 0, u, 0] = deriv (fun s : ℝ => f ![0, 0, s, 0]) u := by
  unfold pderiv4
  have hin : HasDerivAt (fun s : ℝ => (![0, 0, s, 0] : Vec4)) (basisVec4 2) u := by
    have heq : (fun s : ℝ => (![0, 0, s, 0] : Vec4)) = fun s : ℝ => s • basisVec4 2 := by
      ext s k; fin_cases k <;> simp [basisVec4]
    rw [heq]
    simpa using (hasDerivAt_id' u).smul_const (basisVec4 2)
  exact (hf.hasFDerivAt.comp_hasDerivAt u hin).deriv.symm

lemma pderiv4_shift_vec4 {f : Vec4 → ℝ} (v x : Vec4) (m : Fin 4)
    (hf : DifferentiableAt ℝ f (x + v)) :
    pderiv4 m (fun y => f (y + v)) x = pderiv4 m f (x + v) := by
  unfold pderiv4
  have htr : HasFDerivAt (fun y : Vec4 => y + v) (ContinuousLinearMap.id ℝ Vec4) x :=
    (hasFDerivAt_id x).add_const v
  have hcomp := hf.hasFDerivAt.comp x htr
  change HasFDerivAt (fun y => f (y + v)) _ x at hcomp
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]

/-- Evaluation of the four horizon Ricci components `Ric_{uφ}`, `Ric_{uu}`, `Ric_{φφ}`, `Ric_{vR}`
at `R = 0` for any smooth symmetric `(v, φ)`-invariant 4D metric `h` on a `(v, φ)`-cylinder `U`
in corotating orthogonal `(v, R, u, φ)` coordinates. -/
lemma ricci4_corot_horizon_jet {U : Set Vec4} (hU : IsOpen U)
    (hU_cyl : ∀ x : Vec4, x ∈ U ↔ (![0, x 1, x 2, 0] : Vec4) ∈ U)
    {I_u : Set ℝ} (hI_u : IsOpen I_u)
    {h : Sym2Field4} {P B_u B_φ A : ℝ → ℝ}
    (hh_cd : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => h x μ ν) U)
    (hh_symm : ∀ x ∈ U, (h x).IsSymm)
    (hh_indep : ∀ x ∈ U, h x = h ![0, x 1, x 2, 0])
    (hP_cd : ContDiffOn ℝ (⊤ : ℕ∞) P I_u)
    (hBu_cd : ContDiffOn ℝ (⊤ : ℕ∞) B_u I_u)
    (hBφ_cd : ContDiffOn ℝ (⊤ : ℕ∞) B_φ I_u)
    (hP_pos : ∀ u ∈ I_u, 0 < P u)
    (hq_mem : ∀ u ∈ I_u, (![0, 0, u, 0] : Vec4) ∈ U)
    (hh_0 : ∀ u ∈ I_u, h ![0, 0, u, 0] = corotHorizonMat4 (P u))
    (hdR_00 : ∀ u ∈ I_u, pderiv4 1 (fun y => h y 0 0) ![0, 0, u, 0] = 0)
    (hdR_1 : ∀ u ∈ I_u, ∀ μ : Fin 4, pderiv4 1 (fun y => h y 1 μ) ![0, 0, u, 0] = 0)
    (hdR_02 : ∀ u ∈ I_u, pderiv4 1 (fun y => h y 0 2) ![0, 0, u, 0] = B_u u)
    (hdR_03 : ∀ u ∈ I_u, pderiv4 1 (fun y => h y 0 3) ![0, 0, u, 0] = B_φ u)
    (hdRR_00 : ∀ u ∈ I_u, pderiv4 1 (pderiv4 1 (fun y => h y 0 0)) ![0, 0, u, 0] = -2 * A u)
    {u : ℝ} (hu : u ∈ I_u) :
    let q_u : Vec4 := ![0, 0, u, 0]
    ricci4 h q_u 2 3 =
      -(B_φ u * B_u u * P u + B_φ u * deriv P u - deriv B_φ u * P u) / (2 * P u) ∧
    ricci4 h q_u 2 2 =
      -(B_u u ^ 2 * P u - B_u u * deriv P u - 2 * deriv B_u u * P u +
        deriv (deriv P) u) / (2 * P u) ∧
    ricci4 h q_u 3 3 =
      -(B_φ u ^ 2 - B_u u * P u * deriv P u + P u * deriv (deriv P) u) / 2 ∧
    ricci4 h q_u 0 1 =
      -(2 * A u * P u + B_φ u ^ 2 + B_u u ^ 2 * P u ^ 2 - B_u u * P u * deriv P u -
        deriv B_u u * P u ^ 2) / (2 * P u) := by
  intro q_u
  have hqu_U : q_u ∈ U := hq_mem u hu
  have hP_ne : P u ≠ 0 := ne_of_gt (hP_pos u hu)
  have hh_diff : ∀ {x : Vec4}, x ∈ U → ∀ μ ν : Fin 4,
      DifferentiableAt ℝ (fun y => h y μ ν) x := fun hx μ ν =>
    (((hh_cd μ ν).contDiffAt (hU.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero
  have hh_cd2 : ∀ {x : Vec4}, x ∈ U → ∀ μ ν : Fin 4,
      ContDiffAt ℝ 2 (fun y => h y μ ν) x := fun hx μ ν =>
    ((hh_cd μ ν).contDiffAt (hU.mem_nhds hx)).of_le (by simp)
  -- Shift invariance along `k = 0` (`v`) and `k = 3` (`φ`)
  have hshift_U : ∀ {x : Vec4}, x ∈ U → ∀ (t : ℝ) {k : Fin 4}, (k = 0 ∨ k = 3) →
      x + t • basisVec4 k ∈ U := by
    intro x hx t k hk
    have h1 : (x + t • basisVec4 k) 1 = x 1 := by
      rcases hk with rfl | rfl <;> simp [basisVec4]
    have h2 : (x + t • basisVec4 k) 2 = x 2 := by
      rcases hk with rfl | rfl <;> simp [basisVec4]
    rw [hU_cyl, h1, h2, ← hU_cyl]
    exact hx
  have hshift_h : ∀ {x : Vec4}, x ∈ U → ∀ (t : ℝ) {k : Fin 4}, (k = 0 ∨ k = 3) →
      h (x + t • basisVec4 k) = h x := by
    intro x hx t k hk
    have h1 : (x + t • basisVec4 k) 1 = x 1 := by
      rcases hk with rfl | rfl <;> simp [basisVec4]
    have h2 : (x + t • basisVec4 k) 2 = x 2 := by
      rcases hk with rfl | rfl <;> simp [basisVec4]
    rw [hh_indep _ (hshift_U hx t hk), h1, h2, ← hh_indep x hx]
  have hp03_h : ∀ {x : Vec4}, x ∈ U → ∀ {k : Fin 4}, (k = 0 ∨ k = 3) →
      ∀ μ ν : Fin 4, pderiv4 k (fun y => h y μ ν) x = 0 := by
    intro x hx k hk μ ν
    have hconst : (fun t : ℝ => h (x + t • basisVec4 k) μ ν) = fun _ => h x μ ν := by
      ext t; rw [hshift_h hx t hk]
    have hd_curve : HasDerivAt (fun t : ℝ => h (x + t • basisVec4 k) μ ν)
        (pderiv4 k (fun y => h y μ ν) x) 0 := by
      have hat : HasFDerivAt (fun y => h y μ ν) (fderiv ℝ (fun y => h y μ ν) x)
          (x + (0 : ℝ) • basisVec4 k) := by
        simpa using (hh_diff hx μ ν).hasFDerivAt
      exact hat.comp_hasDerivAt 0 (hasDerivAt_shift_basisVec4 x k 0)
    rw [hconst] at hd_curve
    exact hd_curve.unique (hasDerivAt_const 0 (h x μ ν))
  have hp03_gam : ∀ {k : Fin 4}, (k = 0 ∨ k = 3) →
      ∀ σ μ ν : Fin 4, pderiv4 k (fun y => christoffel4 h y σ μ ν) q_u = 0 := by
    intro k hk σ μ ν
    have hG_qu : IsUnit (h q_u).det := by
      rw [hh_0 u hu]; exact corotHorizonMat4_isUnit_det hP_ne
    have hgam_diff : DifferentiableAt ℝ (fun y => christoffel4 h y σ μ ν) q_u :=
      differentiableAt_christoffel4_on hU
        (fun a b => (hh_cd a b).of_le (by simp)) hqu_U hG_qu σ μ ν
    have hconst : (fun t : ℝ => christoffel4 h (q_u + t • basisVec4 k) σ μ ν) =
        fun _ => christoffel4 h q_u σ μ ν := by
      ext t
      unfold christoffel4
      rw [hshift_h hqu_U t hk]
      congr 1
      refine Finset.sum_congr rfl fun ρ _ => ?_
      have hp_eq : ∀ m a b : Fin 4,
          pderiv4 m (fun y => h y a b) (q_u + t • basisVec4 k) =
            pderiv4 m (fun y => h y a b) q_u := by
        intro m a b
        rw [← pderiv4_shift_vec4 (t • basisVec4 k) q_u m
          (hh_diff (hshift_U hqu_U t hk) a b)]
        refine pderiv4_eq_of_eventuallyEq ?_ m
        filter_upwards [hU.mem_nhds hqu_U] with z hz
        rw [hshift_h hz t hk]
      rw [hp_eq μ ν ρ, hp_eq ν μ ρ, hp_eq ρ μ ν]
    have hd_curve : HasDerivAt (fun t : ℝ => christoffel4 h (q_u + t • basisVec4 k) σ μ ν)
        (pderiv4 k (fun y => christoffel4 h y σ μ ν) q_u) 0 := by
      have hat : HasFDerivAt (fun y => christoffel4 h y σ μ ν)
          (fderiv ℝ (fun y => christoffel4 h y σ μ ν) q_u)
          (q_u + (0 : ℝ) • basisVec4 k) := by
        simpa using hgam_diff.hasFDerivAt
      exact hat.comp_hasDerivAt 0 (hasDerivAt_shift_basisVec4 q_u k 0)
    rw [hconst] at hd_curve
    exact hd_curve.unique (hasDerivAt_const 0 (christoffel4 h q_u σ μ ν))
  -- Table of `pderiv4 m h` and `christoffel4 h` along `q_s = ![0, 0, s, 0]` for all `s ∈ I_u`
  let C22 : ℝ → ℝ := fun s => pderiv4 1 (fun y => h y 2 2) ![0, 0, s, 0]
  let C23 : ℝ → ℝ := fun s => pderiv4 1 (fun y => h y 2 3) ![0, 0, s, 0]
  let C33 : ℝ → ℝ := fun s => pderiv4 1 (fun y => h y 3 3) ![0, 0, s, 0]
  have hp_symm : ∀ {x : Vec4}, x ∈ U → ∀ m a b : Fin 4,
      pderiv4 m (fun y => h y a b) x = pderiv4 m (fun y => h y b a) x := by
    intro x hx m a b
    refine pderiv4_eq_of_eventuallyEq ?_ m
    filter_upwards [hU.mem_nhds hx] with z hz
    have hs := congr_fun (congr_fun (hh_symm z hz) b) a
    simpa [Matrix.transpose_apply] using hs
  have hdh_table : ∀ {s : ℝ}, s ∈ I_u → ∀ m a b : Fin 4,
      pderiv4 m (fun y => h y a b) ![0, 0, s, 0] =
        corotDhMat4 (P s) (deriv P s) (B_u s) (B_φ s) (C22 s) (C23 s) (C33 s) m a b := by
    intro s hs m a b
    have hqs_U : (![0, 0, s, 0] : Vec4) ∈ U := hq_mem s hs
    have hPs_ne : P s ≠ 0 := ne_of_gt (hP_pos s hs)
    have hPs_d : HasDerivAt P (deriv P s) s := hasDerivAt_deriv_on_open hI_u hP_cd hs
    fin_cases m
    · exact hp03_h hqs_U (Or.inl rfl) a b
    · dsimp only [corotDhMat4]
      fin_cases a <;> fin_cases b <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, corotDh1Mat4,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
          Matrix.tail_cons] <;>
        try rfl
      · exact hdR_00 s hs
      · rw [hp_symm hqs_U 1 0 1]; exact hdR_1 s hs 0
      · exact hdR_02 s hs
      · exact hdR_03 s hs
      · exact hdR_1 s hs 0
      · exact hdR_1 s hs 1
      · exact hdR_1 s hs 2
      · exact hdR_1 s hs 3
      · rw [hp_symm hqs_U 1 2 0]; exact hdR_02 s hs
      · rw [hp_symm hqs_U 1 2 1]; exact hdR_1 s hs 2
      · rw [hp_symm hqs_U 1 3 0]; exact hdR_03 s hs
      · rw [hp_symm hqs_U 1 3 1]; exact hdR_1 s hs 3
      · rw [hp_symm hqs_U 1 3 2]
    · change pderiv4 2 (fun y => h y a b) ![0, 0, s, 0] = corotDh2Mat4 (P s) (deriv P s) a b
      rw [pderiv4_two_eq_deriv (hh_diff hqs_U a b)]
      have hev_mat : (fun t : ℝ => h ![0, 0, t, 0] a b) =ᶠ[nhds s]
          fun t : ℝ => corotHorizonMat4 (P t) a b := by
        filter_upwards [hI_u.mem_nhds hs] with t ht
        rw [hh_0 t ht]
      rw [hev_mat.deriv_eq]
      fin_cases a <;> fin_cases b <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, corotHorizonMat4, corotDh2Mat4,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
          Matrix.tail_cons, deriv_const]
      exact (hPs_d.fun_inv hPs_ne).deriv
    · exact hp03_h hqs_U (Or.inr rfl) a b
  have hgam_table : ∀ {s : ℝ}, s ∈ I_u → ∀ σ μ ν : Fin 4,
      christoffel4 h ![0, 0, s, 0] σ μ ν =
        corotGam0 (P s) (deriv P s) (B_u s) (B_φ s) (C22 s) (C23 s) (C33 s) σ μ ν := by
    intro s hs σ μ ν
    have hPs_ne : P s ≠ 0 := ne_of_gt (hP_pos s hs)
    unfold christoffel4 corotGam0
    rw [hh_0 s hs, corotHorizonMat4_inv hPs_ne]
    congr 1
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [hdh_table hs μ ν ρ, hdh_table hs ν μ ρ, hdh_table hs ρ μ ν]
  -- Derivatives `pderiv4 2 (christoffel4 h)` at `q_u` via `pderiv4_two_eq_deriv` + `hgam_table`
  have hG_qu : IsUnit (h q_u).det := by
    rw [hh_0 u hu]; exact corotHorizonMat4_isUnit_det hP_ne
  have hp2_gam : ∀ σ μ ν : Fin 4,
      pderiv4 2 (fun y => christoffel4 h y σ μ ν) q_u =
        deriv (fun s : ℝ =>
          corotGam0 (P s) (deriv P s) (B_u s) (B_φ s) (C22 s) (C23 s) (C33 s) σ μ ν) u := by
    intro σ μ ν
    have hd_g : DifferentiableAt ℝ (fun y => christoffel4 h y σ μ ν) q_u :=
      differentiableAt_christoffel4_on hU
        (fun a b => (hh_cd a b).of_le (by simp)) hqu_U hG_qu σ μ ν
    rw [pderiv4_two_eq_deriv hd_g]
    have hev : (fun s : ℝ => christoffel4 h ![0, 0, s, 0] σ μ ν) =ᶠ[nhds u]
        fun s : ℝ => corotGam0 (P s) (deriv P s) (B_u s) (B_φ s) (C22 s) (C23 s) (C33 s) σ μ ν := by
      filter_upwards [hI_u.mem_nhds hu] with s hs
      exact hgam_table hs σ μ ν
    exact hev.deriv_eq
  have hP'_cd : ContDiffOn ℝ (⊤ : ℕ∞) (deriv P) I_u := contDiffOn_deriv_of_isOpen hI_u hP_cd
  have hP_d : HasDerivAt P (deriv P u) u := hasDerivAt_deriv_on_open hI_u hP_cd hu
  have hP'_d : HasDerivAt (deriv P) (deriv (deriv P) u) u :=
    hasDerivAt_deriv_on_open hI_u hP'_cd hu
  have hBu_d : HasDerivAt B_u (deriv B_u u) u := hasDerivAt_deriv_on_open hI_u hBu_cd hu
  have hBφ_d : HasDerivAt B_φ (deriv B_φ u) u := hasDerivAt_deriv_on_open hI_u hBφ_cd hu
  have hp2_232 : pderiv4 2 (fun y => christoffel4 h y 2 3 2) q_u = 0 := by
    rw [hp2_gam 2 3 2]
    have heq : (fun s : ℝ =>
        corotGam0 (P s) (deriv P s) (B_u s) (B_φ s) (C22 s) (C23 s) (C33 s) 2 3 2) =
        fun _ => (0 : ℝ) := by
      ext s; rw [corotGam0_eq_mat]; simp [corotGam0Mat4]
    rw [heq, deriv_const]
  have hp2_002 : pderiv4 2 (fun y => christoffel4 h y 0 0 2) q_u = -deriv B_u u / 2 := by
    rw [hp2_gam 0 0 2]
    have heq : (fun s : ℝ =>
        corotGam0 (P s) (deriv P s) (B_u s) (B_φ s) (C22 s) (C23 s) (C33 s) 0 0 2) =
        fun s => -(1 / 2 : ℝ) * B_u s := by
      ext s; rw [corotGam0_eq_mat]; simp [corotGam0Mat4]; ring
    rw [heq, (hBu_d.const_mul (-(1 / 2 : ℝ))).deriv]; ring
  have hp2_112 : pderiv4 2 (fun y => christoffel4 h y 1 1 2) q_u = deriv B_u u / 2 := by
    rw [hp2_gam 1 1 2]
    have heq : (fun s : ℝ =>
        corotGam0 (P s) (deriv P s) (B_u s) (B_φ s) (C22 s) (C23 s) (C33 s) 1 1 2) =
        fun s => (1 / 2 : ℝ) * B_u s := by
      ext s; rw [corotGam0_eq_mat]; simp [corotGam0Mat4]; ring
    rw [heq, (hBu_d.const_mul (1 / 2 : ℝ)).deriv]; ring
  have hp2_332 : pderiv4 2 (fun y => christoffel4 h y 3 3 2) q_u =
      (deriv (deriv P) u * P u - deriv P u ^ 2) / (2 * P u ^ 2) := by
    rw [hp2_gam 3 3 2]
    have heq : (fun s : ℝ =>
        corotGam0 (P s) (deriv P s) (B_u s) (B_φ s) (C22 s) (C23 s) (C33 s) 3 3 2) =
        fun s => (1 / 2 : ℝ) * (deriv P s / P s) := by
      ext s; rw [corotGam0_eq_mat]; simp [corotGam0Mat4]; ring
    rw [heq, ((hP'_d.fun_div hP_d hP_ne).const_mul (1 / 2 : ℝ)).deriv]
    field_simp [hP_ne]
  have hp2_233 : pderiv4 2 (fun y => christoffel4 h y 2 3 3) q_u =
      -(deriv P u ^ 2 + P u * deriv (deriv P) u) / 2 := by
    rw [hp2_gam 2 3 3]
    have heq : (fun s : ℝ =>
        corotGam0 (P s) (deriv P s) (B_u s) (B_φ s) (C22 s) (C23 s) (C33 s) 2 3 3) =
        fun s => -(1 / 2 : ℝ) * (P s * deriv P s) := by
      ext s; rw [corotGam0_eq_mat]; simp [corotGam0Mat4]; ring
    rw [heq, ((hP_d.fun_mul hP'_d).const_mul (-(1 / 2 : ℝ))).deriv]; ring
  have hp2_210 : pderiv4 2 (fun y => christoffel4 h y 2 1 0) q_u =
      (deriv B_u u * P u + B_u u * deriv P u) / 2 := by
    rw [hp2_gam 2 1 0]
    have heq : (fun s : ℝ =>
        corotGam0 (P s) (deriv P s) (B_u s) (B_φ s) (C22 s) (C23 s) (C33 s) 2 1 0) =
        fun s => (1 / 2 : ℝ) * (B_u s * P s) := by
      ext s; rw [corotGam0_eq_mat]; simp [corotGam0Mat4]; ring
    rw [heq, ((hBu_d.fun_mul hP_d).const_mul (1 / 2 : ℝ)).deriv]; ring
  -- General expansion of `pderiv4 1 (christoffel4 h)` at `q_u`
  have hp1_gam : ∀ σ μ ν : Fin 4,
      pderiv4 1 (fun y => christoffel4 h y σ μ ν) q_u =
        (1 / 2 : ℝ) * ∑ ρ : Fin 4,
          ((- ∑ p : Fin 4, ∑ q : Fin 4,
              corotHorizonInvMat4 (P u) σ p *
                corotDhMat4 (P u) (deriv P u) (B_u u) (B_φ u) (C22 u) (C23 u) (C33 u) 1 p q *
                corotHorizonInvMat4 (P u) q ρ) *
            (corotDhMat4 (P u) (deriv P u) (B_u u) (B_φ u) (C22 u) (C23 u) (C33 u) μ ν ρ +
             corotDhMat4 (P u) (deriv P u) (B_u u) (B_φ u) (C22 u) (C23 u) (C33 u) ν μ ρ -
             corotDhMat4 (P u) (deriv P u) (B_u u) (B_φ u) (C22 u) (C23 u) (C33 u) ρ μ ν) +
          corotHorizonInvMat4 (P u) σ ρ *
            (pderiv4 1 (pderiv4 μ (fun y => h y ν ρ)) q_u +
             pderiv4 1 (pderiv4 ν (fun y => h y μ ρ)) q_u -
             pderiv4 1 (pderiv4 ρ (fun y => h y μ ν)) q_u)) := by
    intro σ μ ν
    unfold christoffel4
    have hdp_diff : ∀ m a b : Fin 4,
        DifferentiableAt ℝ (pderiv4 m (fun y => h y a b)) q_u := fun m a b =>
      (contDiffAt_pderiv4 m (hh_cd2 hqu_U a b) (n := 1) (by norm_num)).differentiableAt one_ne_zero
    have hbr_diff : ∀ ρ : Fin 4,
        DifferentiableAt ℝ (fun y =>
          pderiv4 μ (fun z => h z ν ρ) y + pderiv4 ν (fun z => h z μ ρ) y -
            pderiv4 ρ (fun z => h z μ ν) y) q_u := fun ρ =>
      ((hdp_diff μ ν ρ).fun_add (hdp_diff ν μ ρ)).fun_sub (hdp_diff ρ μ ν)
    have hinv_diff : ∀ ρ : Fin 4,
        DifferentiableAt ℝ (fun y => (h y)⁻¹ σ ρ) q_u := fun ρ =>
      differentiableAt_matrix_inv_entry4 (fun a b => hh_diff hqu_U a b) hG_qu σ ρ
    have hsum_diff : DifferentiableAt ℝ (fun y => ∑ ρ : Fin 4, (h y)⁻¹ σ ρ *
        (pderiv4 μ (fun z => h z ν ρ) y + pderiv4 ν (fun z => h z μ ρ) y -
          pderiv4 ρ (fun z => h z μ ν) y)) q_u :=
      DifferentiableAt.fun_sum fun ρ _ => (hinv_diff ρ).fun_mul (hbr_diff ρ)
    have hcmul := pderiv4_mul (differentiableAt_const (1 / 2 : ℝ)) hsum_diff 1
    change pderiv4 1 (fun y => (1 / 2 : ℝ) * _) q_u = _ at hcmul ⊢
    rw [hcmul, pderiv4_const, zero_mul, zero_add]
    congr 1
    have hpsum := pderiv4_sum Finset.univ
      (f := fun (ρ : Fin 4) (y : Vec4) => (h y)⁻¹ σ ρ *
        (pderiv4 μ (fun z => h z ν ρ) y + pderiv4 ν (fun z => h z μ ρ) y -
          pderiv4 ρ (fun z => h z μ ν) y))
      (fun ρ _ => (hinv_diff ρ).fun_mul (hbr_diff ρ)) 1
    rw [hpsum]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [pderiv4_mul (hinv_diff ρ) (hbr_diff ρ) 1,
        pderiv4_matrix_inv_entry4 hG_qu (fun a b => hh_diff hqu_U a b) 1 σ ρ,
        pderiv4_sub ((hdp_diff μ ν ρ).fun_add (hdp_diff ν μ ρ)) (hdp_diff ρ μ ν) 1,
        pderiv4_add (hdp_diff μ ν ρ) (hdp_diff ν μ ρ) 1,
        hh_0 u hu, corotHorizonMat4_inv hP_ne,
        hdh_table hu μ ν ρ, hdh_table hu ν μ ρ, hdh_table hu ρ μ ν]
    congr 2
    congr 1
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rw [hdh_table hu 1 p q]
  -- Helpers for mixed second derivatives `pderiv4 1 (pderiv4 0/2/3 h)` at `q_u`
  have hp1_p03 : ∀ {k : Fin 4}, (k = 0 ∨ k = 3) → ∀ a b : Fin 4,
      pderiv4 1 (pderiv4 k (fun y => h y a b)) q_u = 0 := by
    intro k hk a b
    have hev0 : pderiv4 k (fun y => h y a b) =ᶠ[nhds q_u] fun _ => (0 : ℝ) := by
      filter_upwards [hU.mem_nhds hqu_U] with z hz
      exact hp03_h hz hk a b
    rw [pderiv4_eq_of_eventuallyEq hev0 1, pderiv4_const]
  have hp1_p2_30 : pderiv4 1 (pderiv4 2 (fun y => h y 3 0)) q_u = deriv B_φ u := by
    rw [pderiv4_comm 1 2 (hh_cd2 hqu_U 3 0)]
    have hdp_d : DifferentiableAt ℝ (pderiv4 1 (fun y => h y 3 0)) q_u :=
      (contDiffAt_pderiv4 1 (hh_cd2 hqu_U 3 0) (n := 1) (by norm_num)).differentiableAt one_ne_zero
    rw [pderiv4_two_eq_deriv hdp_d]
    have hev : (fun s : ℝ => pderiv4 1 (fun y => h y 3 0) ![0, 0, s, 0]) =ᶠ[nhds u] B_φ := by
      filter_upwards [hI_u.mem_nhds hu] with s hs
      rw [hp_symm (hq_mem s hs) 1 3 0, hdR_03 s hs]
    exact hev.deriv_eq
  have hp1_p2_20 : pderiv4 1 (pderiv4 2 (fun y => h y 2 0)) q_u = deriv B_u u := by
    rw [pderiv4_comm 1 2 (hh_cd2 hqu_U 2 0)]
    have hdp_d : DifferentiableAt ℝ (pderiv4 1 (fun y => h y 2 0)) q_u :=
      (contDiffAt_pderiv4 1 (hh_cd2 hqu_U 2 0) (n := 1) (by norm_num)).differentiableAt one_ne_zero
    rw [pderiv4_two_eq_deriv hdp_d]
    have hev : (fun s : ℝ => pderiv4 1 (fun y => h y 2 0) ![0, 0, s, 0]) =ᶠ[nhds u] B_u := by
      filter_upwards [hI_u.mem_nhds hu] with s hs
      rw [hp_symm (hq_mem s hs) 1 2 0, hdR_02 s hs]
    exact hev.deriv_eq
  have hp1_symm2 : ∀ m a b : Fin 4,
      pderiv4 1 (pderiv4 m (fun y => h y a b)) q_u =
        pderiv4 1 (pderiv4 m (fun y => h y b a)) q_u := by
    intro m a b
    refine pderiv4_eq_of_eventuallyEq ?_ 1
    filter_upwards [hU.mem_nhds hqu_U] with z hz
    exact hp_symm hz m a b
  -- Evaluate the 6 required `pderiv4 1 (christoffel4 h)` components at `q_u`
  have hp1_132 : pderiv4 1 (fun y => christoffel4 h y 1 3 2) q_u =
      (-B_φ u * deriv P u + deriv B_φ u * P u) / (2 * P u) := by
    rw [hp1_gam 1 3 2]
    simp only [corotHorizonInvMat4, corotDhMat4, corotDh1Mat4, corotDh2Mat4,
      Fin.sum_univ_four, Matrix.of_apply, Matrix.zero_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons]
    rw [hp1_p03 (Or.inr rfl) 2 0, hp1_p03 (Or.inl rfl) 3 2, hp1_p2_30]
    field_simp [hP_ne]; ring
  have hp1_122 : pderiv4 1 (fun y => christoffel4 h y 1 2 2) q_u =
      (B_u u * deriv P u + 2 * deriv B_u u * P u) / (2 * P u) := by
    rw [hp1_gam 1 2 2]
    simp only [corotHorizonInvMat4, corotDhMat4, corotDh1Mat4, corotDh2Mat4,
      Fin.sum_univ_four, Matrix.of_apply, Matrix.zero_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons]
    rw [hp1_p03 (Or.inl rfl) 2 2, hp1_p2_20]
    field_simp [hP_ne]; ring
  have hp1_133 : pderiv4 1 (fun y => christoffel4 h y 1 3 3) q_u =
      B_u u * P u * deriv P u / 2 := by
    rw [hp1_gam 1 3 3]
    simp only [corotHorizonInvMat4, corotDhMat4, corotDh1Mat4, corotDh2Mat4,
      Fin.sum_univ_four, Matrix.of_apply, Matrix.zero_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons]
    rw [hp1_p03 (Or.inr rfl) 3 0, hp1_p03 (Or.inl rfl) 3 3]
    field_simp [hP_ne]; ring
  have hp1_000 : pderiv4 1 (fun y => christoffel4 h y 0 0 0) q_u = A u := by
    rw [hp1_gam 0 0 0]
    simp only [corotHorizonInvMat4, corotDhMat4, corotDh1Mat4, corotDh2Mat4,
      Fin.sum_univ_four, Matrix.of_apply, Matrix.zero_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons]
    rw [hp1_p03 (Or.inl rfl) 0 1, hdRR_00 u hu]
    ring
  have hp1_220 : pderiv4 1 (fun y => christoffel4 h y 2 2 0) q_u =
      B_u u ^ 2 * P u / 2 := by
    rw [hp1_gam 2 2 0]
    simp only [corotHorizonInvMat4, corotDhMat4, corotDh1Mat4, corotDh2Mat4,
      Fin.sum_univ_four, Matrix.of_apply, Matrix.zero_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons]
    rw [hp1_p03 (Or.inl rfl) 2 2, hp1_symm2 2 0 2]
    ring
  have hp1_330 : pderiv4 1 (fun y => christoffel4 h y 3 3 0) q_u =
      B_φ u ^ 2 / (2 * P u) := by
    rw [hp1_gam 3 3 0]
    simp only [corotHorizonInvMat4, corotDhMat4, corotDh1Mat4, corotDh2Mat4,
      Fin.sum_univ_four, Matrix.of_apply, Matrix.zero_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons]
    rw [hp1_p03 (Or.inl rfl) 3 3, hp1_symm2 3 0 3]
    field_simp [hP_ne]; ring
  -- Finally assemble the 4 Ricci components `ricci4 h q_u μ ν`!
  have hgam_qu : ∀ σ μ ν : Fin 4,
      christoffel4 h q_u σ μ ν =
        corotGam0Mat4 (P u) (deriv P u) (B_u u) (B_φ u) (C22 u) (C23 u) (C33 u) σ μ ν := by
    intro σ μ ν
    rw [hgam_table hu σ μ ν, corotGam0_eq_mat]
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- `ricci4 h q_u 2 3`
    unfold ricci4 riemann4
    simp only [Fin.sum_univ_four]
    rw [hp03_gam (Or.inl rfl) 0 3 2, hp03_gam (Or.inr rfl) 0 0 2,
        hp1_132, hp03_gam (Or.inr rfl) 1 1 2,
        hp2_232, hp03_gam (Or.inr rfl) 2 2 2,
        hp03_gam (Or.inr rfl) 3 3 2]
    simp only [hgam_qu, corotGam0Mat4,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    field_simp [hP_ne]; ring
  · -- `ricci4 h q_u 2 2`
    unfold ricci4 riemann4
    simp only [Fin.sum_univ_four]
    have hcancel222 :
        pderiv4 2 (fun y => christoffel4 h y 2 2 2) q_u -
          pderiv4 2 (fun y => christoffel4 h y 2 2 2) q_u = 0 := sub_self _
    rw [hp03_gam (Or.inl rfl) 0 2 2, hp2_002,
        hp1_122, hp2_112,
        hcancel222,
        hp03_gam (Or.inr rfl) 3 2 2, hp2_332]
    simp only [hgam_qu, corotGam0Mat4,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    field_simp [hP_ne]; ring
  · -- `ricci4 h q_u 3 3`
    unfold ricci4 riemann4
    simp only [Fin.sum_univ_four]
    rw [hp03_gam (Or.inl rfl) 0 3 3, hp03_gam (Or.inr rfl) 0 0 3,
        hp1_133, hp03_gam (Or.inr rfl) 1 1 3,
        hp2_233, hp03_gam (Or.inr rfl) 2 2 3,
        hp03_gam (Or.inr rfl) 3 3 3]
    simp only [hgam_qu, corotGam0Mat4,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    field_simp [hP_ne]; ring
  · -- `ricci4 h q_u 0 1`
    unfold ricci4 riemann4
    simp only [Fin.sum_univ_four]
    have hcancel110 :
        pderiv4 1 (fun y => christoffel4 h y 1 1 0) q_u -
          pderiv4 1 (fun y => christoffel4 h y 1 1 0) q_u = 0 := sub_self _
    rw [hp03_gam (Or.inl rfl) 0 1 0, hp1_000,
        hcancel110,
        hp2_210, hp1_220,
        hp03_gam (Or.inr rfl) 3 1 0, hp1_330]
    simp only [hgam_qu, corotGam0Mat4,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    field_simp [hP_ne]; ring

end TruthMines.DegenerateErgoregionKillingExtension

