module

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TruthMines.Core.Analysis.ODE.Nemytskii
public import TruthMines.Results.RotatingDegenerateHawkingRigidity.BoostedCollarMetric

/-!
# Step 1A Foundation: Parametric `2π`-Integrals, Sphere Zeros, and 1D Near-Horizon Einstein ODE Classification

Uses the following four analytical pillars for constructing the calibrated two-sided stationary Gaussian null
collar (`StationaryGaussianNullCollar4`) from `RotatingMeanDegenerateHorizonData4`:

1. **Smooth compact and invariant ODE flows**, now supplied by
   `TruthMines.Core.Analysis.ODE.InvariantFlow`: existence, uniqueness,
   local/global flow group law, and joint `C^∞` smoothness.
2. **Smooth Parametric `[0, 2π]`-Averaging Operator (`contDiffOn_parametric_twoPi_integral`)**:
   establishes `ContDiffOn ℝ (⊤ : ℕ∞)` regularity of parametric `[0, 2π]` integrals used in the
   intrinsic Hollands–Ishibashi periodic reslicing and `S¹` orbit averaging.
3. **Calculus Hairy Ball Theorem on `unitSphere2` (`exists_zero_of_smooth_tangent_field_on_unitSphere2`)**:
   Milnor's 3D spherical-shell Jacobian polynomial proof that every `C¹` tangent vector field on
   `unitSphere2` vanishes at some pole `p₀ ∈ unitSphere2`.
4. **1D Pure-Vacuum Near-Horizon ODE Classification (`near_horizon_axisymmetric_vacuum_ode_unique`)**:
   solves the axisymmetric 4D pure-vacuum degenerate horizon Ricci equations on `[-1, 1]` to obtain
   the exact extremal Kerr / NHEK horizon profiles `Γ_DL(y) = a₀²(1 + y²)` and
   `P(y) = 2(1 - y²)/(1 + y²)`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Filter Finset Function intervalIntegral Matrix MeasureTheory Metric Set
open scoped ContDiff NNReal Pointwise Real Topology

namespace TruthMines.Results.RotatingDegenerateHawkingRigidity

/-! ### Part 1: Smooth parametric integration

The uniform local and complete invariant flow constructions and
autonomous uniqueness are supplied by `Core.Analysis.ODE.InvariantFlow`.
-/

open TruthMines.Core.Analysis.ODE
  (UnitTime pathOpen nemytskii nemytskii_apply contDiffAt_nemytskii
    clampUnit clampUnit_val_of_mem volterraCLM volterraCLM_apply)

/-- **All-Order `C^∞` Smoothness of Parametric `[0, 2π]` Integrals**:
For any `C^∞` map `K : E × ℝ → W` on `Ω_E ×ˢ univ` (`IsOpen Ω_E`, `E`
finite-dimensional inner product space, `W` Banach space), the integral
over the fixed angular interval depends smoothly on the parameter. -/
theorem contDiffOn_parametric_twoPi_integral {E W : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    {Ω_E : Set E} (hOpen : IsOpen Ω_E)
    {K : E × ℝ → W} (hK : ContDiffOn ℝ (⊤ : ℕ∞) K (Ω_E ×ˢ (Set.univ : Set ℝ))) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => ∫ θ in (0 : ℝ)..(2 * Real.pi), K (x, θ)) Ω_E := by
  let b : C(UnitTime, E × ℝ) :=
    ⟨fun s => (0, Real.pi * s.val + Real.pi),
      continuous_const.prodMk ((continuous_const.mul continuous_subtype_val).add continuous_const)⟩
  let L : E →L[ℝ] C(UnitTime, E × ℝ) :=
    (ContinuousLinearMap.const ℝ UnitTime).comp (ContinuousLinearMap.inl ℝ E ℝ)
  let embed : E → C(UnitTime, E × ℝ) := fun x => L x + b
  have hembed_sm : ContDiff ℝ (⊤ : ℕ∞) embed := L.contDiff.add contDiff_const
  have hembed_apply (x : E) (s : UnitTime) :
      embed x s = (x, Real.pi * s.val + Real.pi) := by
    change (x, (0 : ℝ)) + ((0 : E), Real.pi * s.val + Real.pi) = _
    simp
  have hpath (x : E) (hx : x ∈ Ω_E) :
      embed x ∈ pathOpen UnitTime (Ω_E ×ˢ (Set.univ : Set ℝ)) := by
    intro s
    rw [hembed_apply]
    exact ⟨hx, trivial⟩
  have hcomp : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => nemytskii K (embed x)) Ω_E := by
    intro x hx
    exact ((contDiffAt_nemytskii (by simp) (hOpen.prod isOpen_univ) hK
      (hpath x hx)).comp x hembed_sm.contDiffAt).contDiffWithinAt
  let sp : UnitTime := ⟨1, by norm_num, by norm_num⟩
  let sn : UnitTime := ⟨-1, by norm_num, by norm_num⟩
  let ev : C(UnitTime, W) →L[ℝ] W :=
    ContinuousMap.evalCLM ℝ sp - ContinuousMap.evalCLM ℝ sn
  let I : E → W := fun x =>
    Real.pi • ev (volterraCLM W (nemytskii K (embed x)))
  have hI : ContDiffOn ℝ (⊤ : ℕ∞) I Ω_E :=
    contDiffOn_const.smul
      (ev.contDiff.comp_contDiffOn ((volterraCLM W).contDiff.comp_contDiffOn hcomp))
  refine hI.congr fun x hx => ?_
  symm
  let f : ℝ → W := fun τ => nemytskii K (embed x) (clampUnit τ)
  have hc : Continuous f := (nemytskii K (embed x)).continuous.comp
    (by unfold clampUnit; exact continuous_projIcc)
  have hdiff : ev (volterraCLM W (nemytskii K (embed x))) =
      ∫ τ in (-1 : ℝ)..1, K (x, Real.pi * τ + Real.pi) := by
    change (∫ τ in (0 : ℝ)..(1 : ℝ), f τ) -
      (∫ τ in (0 : ℝ)..(-1 : ℝ), f τ) = _
    have h1 : (∫ τ in (0 : ℝ)..(1 : ℝ), f τ) - (∫ τ in (0 : ℝ)..(-1 : ℝ), f τ) =
        (∫ τ in (-1 : ℝ)..(0 : ℝ), f τ) + (∫ τ in (0 : ℝ)..(1 : ℝ), f τ) := by
      rw [intervalIntegral.integral_symm (-1 : ℝ) 0]
      abel
    rw [h1, intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (-1) 0) (hc.intervalIntegrable 0 1)]
    refine intervalIntegral.integral_congr fun τ hτ => ?_
    have hτ_mem : τ ∈ Set.Icc (-1 : ℝ) 1 := by
      rwa [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hτ
    dsimp [f]
    rw [nemytskii_apply hK.continuousOn (hpath x hx), hembed_apply,
      clampUnit_val_of_mem hτ_mem]
  have hsub := intervalIntegral.integral_comp_mul_add
    (fun θ => K (x, θ)) Real.pi_ne_zero Real.pi (a := (-1 : ℝ)) (b := (1 : ℝ))
  have ha : Real.pi * (-1 : ℝ) + Real.pi = 0 := by ring
  have hb : Real.pi * (1 : ℝ) + Real.pi = 2 * Real.pi := by ring
  rw [ha, hb] at hsub
  dsimp [I]
  rw [hdiff, hsub, smul_smul, mul_inv_cancel₀ Real.pi_ne_zero, one_smul]

/-! ### Part 2: Calculus Hairy Ball Theorem on `unitSphere2` -/

/-- `(√(1 + t²))³` cannot agree with any cubic polynomial `c₀ + c₁ t + c₂ t² + c₃ t³` on `(-δ, δ)`
for `δ > 0`. -/
private lemma not_sqrt_one_add_sq_cubed_eq_cubic {c₀ c₁ c₂ c₃ δ : ℝ}
    (hδ : 0 < δ)
    (hpoly : ∀ t : ℝ, |t| < δ →
      (Real.sqrt (1 + t ^ 2)) ^ 3 = c₀ + c₁ * t + c₂ * t ^ 2 + c₃ * t ^ 3) :
    False := by
  let τ : ℝ := min (δ / 3) (1 / 4)
  have hτ_pos : 0 < τ := lt_min (by linarith) (by norm_num)
  have hτ_le : τ ≤ 1 / 4 := min_le_right _ _
  have hτ_le_δ : τ ≤ δ / 3 := min_le_left _ _
  have h0 := hpoly 0 (by rw [abs_zero]; exact hδ)
  have hp1 := hpoly τ (by rw [abs_of_pos hτ_pos]; linarith)
  have hm1 := hpoly (-τ) (by rw [abs_neg, abs_of_pos hτ_pos]; linarith)
  have hp2 := hpoly (2 * τ) (by rw [abs_of_pos (by linarith)]; linarith)
  have hm2 := hpoly (-(2 * τ)) (by rw [abs_neg, abs_of_pos (by linarith)]; linarith)
  have hc0 : c₀ = 1 := by
    have hs0 : (Real.sqrt (1 + (0 : ℝ) ^ 2)) ^ 3 = 1 := by norm_num
    linarith [h0, hs0]
  let u : ℝ := τ ^ 2
  have hu_pos : 0 < u := sq_pos_of_pos hτ_pos
  have hu_le : u ≤ 1 / 16 := by dsimp [u]; nlinarith
  have hrel : 2 * (Real.sqrt (1 + 4 * u)) ^ 3 + 6 = 8 * (Real.sqrt (1 + u)) ^ 3 := by
    have he1 : 1 + (-τ) ^ 2 = 1 + u := by dsimp [u]; ring
    have he2 : 1 + (2 * τ) ^ 2 = 1 + 4 * u := by dsimp [u]; ring
    have he3 : 1 + (-(2 * τ)) ^ 2 = 1 + 4 * u := by dsimp [u]; ring
    have he0 : 1 + τ ^ 2 = 1 + u := rfl
    rw [he0] at hp1
    rw [he1] at hm1
    rw [he2] at hp2
    rw [he3] at hm2
    linarith [hp1, hm1, hp2, hm2, hc0]
  have hub : (Real.sqrt (1 + u)) ^ 3 ≤ (1 + u / 2) ^ 3 := by
    have hs : Real.sqrt (1 + u) ≤ 1 + u / 2 :=
      Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hs 3
  have hlb : (1 + 2 * u - 2 * u ^ 2) ^ 3 ≤ (Real.sqrt (1 + 4 * u)) ^ 3 := by
    have hnn : 0 ≤ 1 + 2 * u - 2 * u ^ 2 := by nlinarith
    have hsq : (1 + 2 * u - 2 * u ^ 2) ^ 2 ≤ 1 + 4 * u := by
      have hdiff : 1 + 4 * u - (1 + 2 * u - 2 * u ^ 2) ^ 2 = 4 * u ^ 3 * (2 - u) := by ring
      have hpos : 0 ≤ 4 * u ^ 3 * (2 - u) :=
        mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hu_pos.le 3)) (by linarith)
      linarith
    exact pow_le_pow_left₀ hnn (Real.le_sqrt_of_sq_le hsq) 3
  have hgap : 8 * (1 + u / 2) ^ 3 < 2 * (1 + 2 * u - 2 * u ^ 2) ^ 3 + 6 := by
    have hdiff : 2 * (1 + 2 * u - 2 * u ^ 2) ^ 3 + 6 - 8 * (1 + u / 2) ^ 3 =
        u ^ 2 * (6 - 33 * u - 24 * u ^ 2 + 48 * u ^ 3 - 16 * u ^ 4) := by ring
    have hu2 : u ^ 2 ≤ 1 / 256 := by nlinarith
    have hu3 : 0 ≤ u ^ 3 := pow_nonneg hu_pos.le 3
    have hu4 : u ^ 4 ≤ 1 / 65536 := by nlinarith
    have hfac : 0 < 6 - 33 * u - 24 * u ^ 2 + 48 * u ^ 3 - 16 * u ^ 4 := by linarith
    have hpos : 0 < u ^ 2 * (6 - 33 * u - 24 * u ^ 2 + 48 * u ^ 3 - 16 * u ^ 4) :=
      mul_pos (sq_pos_of_pos hu_pos) hfac
    linarith
  linarith

private def clmMat3 (A : Vec3 →L[ℝ] Vec3) : Matrix (Fin 3) (Fin 3) ℝ :=
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  LinearMap.toMatrix b b (A : Vec3 →ₗ[ℝ] Vec3)

private def clmDetCoeff1 (A : Vec3 →L[ℝ] Vec3) : ℝ :=
  let m := clmMat3 A
  m 0 0 + m 1 1 + m 2 2

private def clmDetCoeff2 (A : Vec3 →L[ℝ] Vec3) : ℝ :=
  let m := clmMat3 A
  (m 0 0 * m 1 1 - m 0 1 * m 1 0) +
  (m 0 0 * m 2 2 - m 0 2 * m 2 0) +
  (m 1 1 * m 2 2 - m 1 2 * m 2 1)

private def clmDetCoeff3 (A : Vec3 →L[ℝ] Vec3) : ℝ :=
  let m := clmMat3 A
  m 0 0 * m 1 1 * m 2 2 - m 0 0 * m 1 2 * m 2 1 -
  m 0 1 * m 1 0 * m 2 2 + m 0 1 * m 1 2 * m 2 0 +
  m 0 2 * m 1 0 * m 2 1 - m 0 2 * m 1 1 * m 2 0

private lemma det_id_add_smul_vec3 (A : Vec3 →L[ℝ] Vec3) (t : ℝ) :
    (ContinuousLinearMap.id ℝ Vec3 + t • A).det =
      1 + clmDetCoeff1 A * t + clmDetCoeff2 A * t ^ 2 + clmDetCoeff3 A * t ^ 3 := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have hdet : (ContinuousLinearMap.id ℝ Vec3 + t • A).det =
      (LinearMap.toMatrix b b ((ContinuousLinearMap.id ℝ Vec3 + t • A : Vec3 →L[ℝ] Vec3) :
        Vec3 →ₗ[ℝ] Vec3)).det :=
    (LinearMap.det_toMatrix b _).symm
  rw [hdet]
  have hcoe : ((ContinuousLinearMap.id ℝ Vec3 + t • A : Vec3 →L[ℝ] Vec3) : Vec3 →ₗ[ℝ] Vec3) =
      LinearMap.id + t • (A : Vec3 →ₗ[ℝ] Vec3) := rfl
  rw [hcoe, map_add, map_smul, LinearMap.toMatrix_id]
  change ((1 : Matrix (Fin 3) (Fin 3) ℝ) + t • clmMat3 A).det = _
  rw [Matrix.det_fin_three]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    Fin.isValue, ↓reduceIte, Fin.reduceEq, one_ne_zero, zero_ne_one]
  dsimp [clmDetCoeff1, clmDetCoeff2, clmDetCoeff3]
  ring

private lemma clmMat3_eq_inner (A : Vec3 →L[ℝ] Vec3) (i j : Fin 3) :
    clmMat3 A i j =
      inner ℝ ((EuclideanSpace.basisFun (Fin 3) ℝ) i)
        (A ((EuclideanSpace.basisFun (Fin 3) ℝ) j)) := by
  dsimp [clmMat3]
  simp [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply]

private lemma continuous_clmMat3_entry (i j : Fin 3) :
    Continuous (fun A : Vec3 →L[ℝ] Vec3 => clmMat3 A i j) := by
  have heq : (fun A : Vec3 →L[ℝ] Vec3 => clmMat3 A i j) =
      fun A : Vec3 →L[ℝ] Vec3 =>
        inner ℝ ((EuclideanSpace.basisFun (Fin 3) ℝ) i)
          (A ((EuclideanSpace.basisFun (Fin 3) ℝ) j)) := by
    ext A; exact clmMat3_eq_inner A i j
  rw [heq]
  exact continuous_const.inner (continuous_id.clm_apply continuous_const)

private lemma abs_clmMat3_entry_le (A : Vec3 →L[ℝ] Vec3) (i j : Fin 3) :
    |clmMat3 A i j| ≤ ‖A‖ := by
  let ob := EuclideanSpace.basisFun (Fin 3) ℝ
  rw [clmMat3_eq_inner]
  calc |inner ℝ (ob i) (A (ob j))|
      ≤ ‖ob i‖ * ‖A (ob j)‖ := abs_real_inner_le_norm _ _
    _ = ‖A (ob j)‖ := by rw [ob.orthonormal.1 i, one_mul]
    _ ≤ ‖A‖ * ‖ob j‖ := A.le_opNorm (ob j)
    _ = ‖A‖ := by rw [ob.orthonormal.1 j, mul_one]

/-- **Milnor's 3D Calculus Hairy Ball Theorem on `unitSphere2`**:
Every `C¹` vector field `u_s : Vec3 → Vec3` on an open neighborhood `O_S2` of `unitSphere2` that
is everywhere tangent to `unitSphere2` (`⟨q, u_s q⟩ = 0` for all `q ∈ unitSphere2`) vanishes at
some point `q ∈ unitSphere2`. -/
theorem exists_zero_of_smooth_tangent_field_on_unitSphere2
    {O_S2 : Set Vec3} {u_s : Vec3 → Vec3}
    (hO_open : IsOpen O_S2) (hS2_sub : unitSphere2 ⊆ O_S2)
    (hu_C1 : ContDiffOn ℝ 1 u_s O_S2)
    (hu_tan : ∀ q ∈ unitSphere2, inner ℝ q (u_s q) = 0) :
    ∃ q ∈ unitSphere2, u_s q = 0 := by
  by_contra h_no
  have h_all : ∀ q ∈ unitSphere2, u_s q ≠ 0 := fun q hq h0 => h_no ⟨q, hq, h0⟩
  let π_S : Vec3 → Vec3 := fun x => ‖x‖⁻¹ • x
  have hπ_mem : ∀ {x : Vec3}, x ≠ 0 → π_S x ∈ unitSphere2 := by
    intro x hx
    change ‖‖x‖⁻¹ • x‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  have hπ_C1 : ∀ {x : Vec3}, x ≠ 0 → ContDiffAt ℝ 1 π_S x := by
    intro x hx
    exact (((contDiffAt_id : ContDiffAt ℝ 1 id x).norm ℝ hx).inv
      (norm_ne_zero_iff.mpr hx)).smul contDiffAt_id
  let W_raw : Vec3 → Vec3 := fun x => (‖x‖ / ‖u_s (π_S x)‖) • u_s (π_S x)
  have hW_raw_C1 : ∀ {x : Vec3}, x ≠ 0 → ContDiffAt ℝ 1 W_raw x := by
    intro x hx
    have hmem := hπ_mem hx
    have hu_at : ContDiffAt ℝ 1 u_s (π_S x) :=
      hu_C1.contDiffAt (hO_open.mem_nhds (hS2_sub hmem))
    have hu_comp : ContDiffAt ℝ 1 (fun z => u_s (π_S z)) x :=
      hu_at.comp x (hπ_C1 hx)
    have hu_nz : u_s (π_S x) ≠ 0 := h_all (π_S x) hmem
    exact (((contDiffAt_id : ContDiffAt ℝ 1 id x).norm ℝ hx).div
      (hu_comp.norm ℝ hu_nz) (norm_ne_zero_iff.mpr hu_nz)).smul hu_comp
  have hW_raw_orth : ∀ {x : Vec3}, x ≠ 0 → inner ℝ x (W_raw x) = 0 := by
    intro x hx
    have hx_eq : x = ‖x‖ • π_S x := by
      dsimp [π_S]
      rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx), one_smul]
    calc inner ℝ x (W_raw x)
        = inner ℝ (‖x‖ • π_S x) ((‖x‖ / ‖u_s (π_S x)‖) • u_s (π_S x)) := by
            nth_rw 1 [hx_eq]
      _ = ‖x‖ * ((‖x‖ / ‖u_s (π_S x)‖) * inner ℝ (π_S x) (u_s (π_S x))) := by
            rw [real_inner_smul_left, real_inner_smul_right]
      _ = 0 := by rw [hu_tan (π_S x) (hπ_mem hx), mul_zero, mul_zero]
  have hW_raw_norm : ∀ {x : Vec3}, x ≠ 0 → ‖W_raw x‖ = ‖x‖ := by
    intro x hx
    have hu_nz : ‖u_s (π_S x)‖ ≠ 0 := norm_ne_zero_iff.mpr (h_all (π_S x) (hπ_mem hx))
    dsimp [W_raw]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg x) (norm_nonneg _)),
      div_mul_cancel₀ _ hu_nz]
  let φ₀ : ContDiffBump (0 : Vec3) := ⟨1 / 3, 2 / 3, by norm_num, by norm_num⟩
  let W : Vec3 → Vec3 := fun x => (1 - φ₀ x) • W_raw x
  have hW_C1 : ContDiff ℝ 1 W := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx_ball : x ∈ ball (0 : Vec3) (1 / 3)
    · have hev : W =ᶠ[𝓝 x] fun _ => (0 : Vec3) := by
        filter_upwards [isOpen_ball.mem_nhds hx_ball] with y hy
        have h1 : φ₀ y = 1 := φ₀.one_of_mem_closedBall (ball_subset_closedBall hy)
        dsimp [W]
        rw [h1, sub_self, zero_smul]
      exact (contDiffAt_const (c := (0 : Vec3))).congr_of_eventuallyEq hev
    · have hx_ne : x ≠ 0 := by
        intro h0
        apply hx_ball
        rw [h0]
        exact mem_ball_self (by norm_num)
      have hφ_C1 : ContDiffAt ℝ 1 (fun z => 1 - φ₀ z) x :=
        contDiffAt_const.sub ((φ₀.contDiff (n := 1)).contDiffAt)
      exact hφ_C1.smul (hW_raw_C1 hx_ne)
  have hW_eq_raw : ∀ {x : Vec3}, (2 / 3 : ℝ) ≤ ‖x‖ → W x = W_raw x := by
    intro x hx
    have h0 : φ₀ x = 0 := φ₀.zero_of_le_dist (by simpa [dist_zero_right] using hx)
    dsimp [W]
    rw [h0, sub_zero, one_smul]
  have hW_orth : ∀ {x : Vec3}, (2 / 3 : ℝ) ≤ ‖x‖ → inner ℝ x (W x) = 0 := by
    intro x hx
    have hx_ne : x ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    rw [hW_eq_raw hx]
    exact hW_raw_orth hx_ne
  have hW_norm : ∀ {x : Vec3}, (2 / 3 : ℝ) ≤ ‖x‖ → ‖W x‖ = ‖x‖ := by
    intro x hx
    have hx_ne : x ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    rw [hW_eq_raw hx]
    exact hW_raw_norm hx_ne
  have hfderiv_cont : Continuous (fderiv ℝ W) :=
    hW_C1.continuous_fderiv one_ne_zero
  have hW_diff : Differentiable ℝ W := hW_C1.differentiable one_ne_zero
  rcases (isCompact_closedBall (0 : Vec3) 3).exists_bound_of_continuousOn
      hfderiv_cont.continuousOn with ⟨M, hM⟩
  let L_real : ℝ := max M 0
  let L : ℝ≥0 := ⟨L_real, le_max_right M 0⟩
  have hM_le : ∀ x ∈ closedBall (0 : Vec3) 3, ‖fderiv ℝ W x‖ ≤ (L : ℝ) := fun x hx =>
    le_trans (hM x hx) (le_max_left M 0)
  have hLip : LipschitzOnWith L W (closedBall (0 : Vec3) 3) := by
    refine (convex_closedBall (0 : Vec3) 3).lipschitzOnWith_of_nnnorm_fderiv_le
      (fun x _ => hW_diff x) (fun x hx => ?_)
    exact_mod_cast hM_le x hx
  have hLip_norm : ∀ {x y : Vec3}, x ∈ closedBall (0 : Vec3) 3 →
      y ∈ closedBall (0 : Vec3) 3 → ‖W x - W y‖ ≤ (L : ℝ) * ‖x - y‖ := by
    intro x y hx hy
    simpa [dist_eq_norm] using hLip.dist_le_mul x hx y hy
  let K_sh : Set Vec3 := closedBall (0 : Vec3) 2 ∩ (ball (0 : Vec3) 1)ᶜ
  have hK_mem_iff : ∀ {x : Vec3}, x ∈ K_sh ↔ 1 ≤ ‖x‖ ∧ ‖x‖ ≤ 2 := by
    intro x
    simp only [K_sh, mem_inter_iff, mem_closedBall_zero_iff, mem_compl_iff,
      mem_ball_zero_iff, not_lt, and_comm]
  have hK_meas : MeasurableSet K_sh :=
    measurableSet_closedBall.inter measurableSet_ball.compl
  have hK_compact : IsCompact K_sh :=
    (isCompact_closedBall (0 : Vec3) 2).inter_right isOpen_ball.isClosed_compl
  have hK_sub_B3 : K_sh ⊆ closedBall (0 : Vec3) 3 := by
    intro x hx
    rw [mem_closedBall_zero_iff]
    linarith [(hK_mem_iff.mp hx).2]
  let V₀ : ℝ := volume.real K_sh
  have hV₀_pos : 0 < V₀ := by
    let e0 : Vec3 := (EuclideanSpace.basisFun (Fin 3) ℝ) 0
    have he0_norm : ‖e0‖ = 1 := (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.1 0
    let x₀ : Vec3 := (3 / 2 : ℝ) • e0
    have hx₀_norm : ‖x₀‖ = 3 / 2 := by
      dsimp [x₀]; rw [norm_smul, Real.norm_eq_abs, he0_norm]; norm_num
    have hball_sub : ball x₀ (1 / 4) ⊆ K_sh := by
      intro x hx
      rw [mem_ball, dist_eq_norm] at hx
      rw [hK_mem_iff]
      have h_up : ‖x‖ ≤ ‖x₀‖ + ‖x - x₀‖ := norm_le_insert' x x₀
      have h_lo : ‖x₀‖ ≤ ‖x - x₀‖ + ‖x‖ := by
        calc ‖x₀‖ = ‖(x₀ - x) + x‖ := by abel_nf
          _ ≤ ‖x₀ - x‖ + ‖x‖ := norm_add_le _ _
          _ = ‖x - x₀‖ + ‖x‖ := by rw [norm_sub_rev]
      constructor <;> linarith
    have hpos_ball : 0 < volume (ball x₀ (1 / 4)) :=
      isOpen_ball.measure_pos volume (nonempty_ball.mpr (by norm_num))
    have hpos_K : 0 < volume K_sh := lt_of_lt_of_le hpos_ball (measure_mono hball_sub)
    have hlt_top : volume K_sh < ⊤ := hK_compact.measure_lt_top
    dsimp [V₀]
    rw [measureReal_def]
    exact ENNReal.toReal_pos hpos_K.ne' hlt_top.ne
  let F : ℝ → Vec3 → Vec3 := fun t x => x + t • W x
  have hF_norm : ∀ {t : ℝ} {x : Vec3}, (2 / 3 : ℝ) ≤ ‖x‖ →
      ‖F t x‖ = Real.sqrt (1 + t ^ 2) * ‖x‖ := by
    intro t x hx
    have hsq : ‖F t x‖ ^ 2 = (Real.sqrt (1 + t ^ 2) * ‖x‖) ^ 2 := by
      dsimp [F]
      rw [norm_add_sq_real, real_inner_smul_right, hW_orth hx, mul_zero, mul_zero, add_zero,
        norm_smul, Real.norm_eq_abs, hW_norm hx, mul_pow, mul_pow,
        Real.sq_sqrt (by positivity), sq_abs]
      ring
    have hnn : 0 ≤ Real.sqrt (1 + t ^ 2) * ‖x‖ :=
      mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
    nlinarith [norm_nonneg (F t x), hnn, hsq]
  let B_det : ℝ := 3 * (L : ℝ) + 6 * (L : ℝ) ^ 2 + 6 * (L : ℝ) ^ 3 + 1
  have hB_pos : 0 < B_det := by
    have hL_nn : 0 ≤ (L : ℝ) := L.2
    positivity
  let δ : ℝ := min (1 / 10) (min (1 / (2 * ((L : ℝ) + 1))) (1 / (2 * B_det)))
  have hδ_pos : 0 < δ := by
    have hL_nn : 0 ≤ (L : ℝ) := L.2
    refine lt_min (by norm_num) (lt_min ?_ ?_)
    · positivity
    · positivity
  let g₁ : Vec3 → ℝ := fun x => clmDetCoeff1 (fderiv ℝ W x)
  let g₂ : Vec3 → ℝ := fun x => clmDetCoeff2 (fderiv ℝ W x)
  let g₃ : Vec3 → ℝ := fun x => clmDetCoeff3 (fderiv ℝ W x)
  have hmat_cont : ∀ i j : Fin 3, Continuous (fun x => clmMat3 (fderiv ℝ W x) i j) :=
    fun i j => (continuous_clmMat3_entry i j).comp hfderiv_cont
  have hg₁_cont : Continuous g₁ :=
    ((hmat_cont 0 0).add (hmat_cont 1 1)).add (hmat_cont 2 2)
  have hg₂_cont : Continuous g₂ :=
    (((hmat_cont 0 0).mul (hmat_cont 1 1)).sub ((hmat_cont 0 1).mul (hmat_cont 1 0))).add
      (((hmat_cont 0 0).mul (hmat_cont 2 2)).sub ((hmat_cont 0 2).mul (hmat_cont 2 0))) |>.add
      (((hmat_cont 1 1).mul (hmat_cont 2 2)).sub ((hmat_cont 1 2).mul (hmat_cont 2 1)))
  have hg₃_cont : Continuous g₃ :=
    (((((hmat_cont 0 0).mul (hmat_cont 1 1)).mul (hmat_cont 2 2)).sub
      (((hmat_cont 0 0).mul (hmat_cont 1 2)).mul (hmat_cont 2 1))).sub
      (((hmat_cont 0 1).mul (hmat_cont 1 0)).mul (hmat_cont 2 2)) |>.add
      (((hmat_cont 0 1).mul (hmat_cont 1 2)).mul (hmat_cont 2 0)) |>.add
      (((hmat_cont 0 2).mul (hmat_cont 1 0)).mul (hmat_cont 2 1))).sub
      (((hmat_cont 0 2).mul (hmat_cont 1 1)).mul (hmat_cont 2 0))
  have hint_1 : IntegrableOn (fun _ : Vec3 => (1 : ℝ)) K_sh volume :=
    continuous_const.continuousOn.integrableOn_compact hK_compact
  have hint_g₁ : IntegrableOn g₁ K_sh volume :=
    hg₁_cont.continuousOn.integrableOn_compact hK_compact
  have hint_g₂ : IntegrableOn g₂ K_sh volume :=
    hg₂_cont.continuousOn.integrableOn_compact hK_compact
  have hint_g₃ : IntegrableOn g₃ K_sh volume :=
    hg₃_cont.continuousOn.integrableOn_compact hK_compact
  let I₁ : ℝ := ∫ x in K_sh, g₁ x
  let I₂ : ℝ := ∫ x in K_sh, g₂ x
  let I₃ : ℝ := ∫ x in K_sh, g₃ x
  refine not_sqrt_one_add_sq_cubed_eq_cubic (c₀ := 1) (c₁ := I₁ / V₀)
    (c₂ := I₂ / V₀) (c₃ := I₃ / V₀) hδ_pos fun t ht => ?_
  have ht_10 : |t| < 1 / 10 := lt_of_lt_of_le ht (min_le_left _ _)
  have ht_L : |t| < 1 / (2 * ((L : ℝ) + 1)) :=
    lt_of_lt_of_le ht (le_trans (min_le_right _ _) (min_le_left _ _))
  have ht_B : |t| < 1 / (2 * B_det) :=
    lt_of_lt_of_le ht (le_trans (min_le_right _ _) (min_le_right _ _))
  have hL_nn : 0 ≤ (L : ℝ) := L.2
  have htL_half : |t| * (L : ℝ) ≤ 1 / 2 := by
    have h1 : |t| * (2 * ((L : ℝ) + 1)) < 1 :=
      (lt_div_iff₀ (by positivity)).mp ht_L
    nlinarith [abs_nonneg t]
  have hF_inj : InjOn (F t) K_sh := by
    intro x₁ hx₁ x₂ hx₂ hEq
    have hdiff : x₁ - x₂ = t • (W x₂ - W x₁) := by
      have h0 : (x₁ + t • W x₁) - (x₂ + t • W x₂) = 0 := sub_eq_zero.mpr hEq
      calc x₁ - x₂ = (x₁ + t • W x₁) - (x₂ + t • W x₂) + t • (W x₂ - W x₁) := by module
        _ = t • (W x₂ - W x₁) := by rw [h0, zero_add]
    have hnorm_le : ‖x₁ - x₂‖ ≤ (1 / 2) * ‖x₁ - x₂‖ := by
      calc ‖x₁ - x₂‖ = ‖t • (W x₂ - W x₁)‖ := by rw [hdiff]
        _ = |t| * ‖W x₂ - W x₁‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ |t| * ((L : ℝ) * ‖x₂ - x₁‖) :=
            mul_le_mul_of_nonneg_left
              (hLip_norm (hK_sub_B3 hx₂) (hK_sub_B3 hx₁)) (abs_nonneg t)
        _ = (|t| * (L : ℝ)) * ‖x₁ - x₂‖ := by rw [norm_sub_rev]; ring
        _ ≤ (1 / 2) * ‖x₁ - x₂‖ :=
            mul_le_mul_of_nonneg_right htL_half (norm_nonneg _)
    have hzero : ‖x₁ - x₂‖ = 0 := by linarith [norm_nonneg (x₁ - x₂)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hzero)
  let r_t : ℝ := Real.sqrt (1 + t ^ 2)
  have hr_ge1 : 1 ≤ r_t := by
    dsimp [r_t]
    exact Real.le_sqrt_of_sq_le (by nlinarith)
  have hr_pos : 0 < r_t := lt_of_lt_of_le one_pos hr_ge1
  have hr_le : r_t ≤ 11 / 10 := by
    dsimp [r_t]
    refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
    have htsq : t ^ 2 < 1 / 100 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg t]
    linarith
  have hF_img : F t '' K_sh = r_t • K_sh := by
    apply Set.Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      rcases hK_mem_iff.mp hx with ⟨hx1, hx2⟩
      refine ⟨r_t⁻¹ • F t x, ?_, smul_inv_smul₀ hr_pos.ne' (F t x)⟩
      rw [hK_mem_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr_pos,
        hF_norm (by linarith : (2 / 3 : ℝ) ≤ ‖x‖)]
      change 1 ≤ r_t⁻¹ * (r_t * ‖x‖) ∧ r_t⁻¹ * (r_t * ‖x‖) ≤ 2
      rw [inv_mul_cancel_left₀ hr_pos.ne']
      exact ⟨hx1, hx2⟩
    · rintro _ ⟨z, hz, rfl⟩
      rcases hK_mem_iff.mp hz with ⟨hz1, hz2⟩
      let y : Vec3 := r_t • z
      have hy_norm : ‖y‖ = r_t * ‖z‖ := by
        dsimp [y]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos]
      have hy_lo : 1 ≤ ‖y‖ := by
        rw [hy_norm]; nlinarith
      have hy_hi : ‖y‖ ≤ 11 / 5 := by
        rw [hy_norm]; nlinarith
      let S_aux : Set Vec3 := closedBall (0 : Vec3) 3 ∩ (ball (0 : Vec3) (2 / 3))ᶜ
      have hS_closed : IsClosed S_aux :=
        isClosed_closedBall.inter isOpen_ball.isClosed_compl
      have hS_mem : ∀ {w : Vec3}, w ∈ S_aux ↔ (2 / 3 : ℝ) ≤ ‖w‖ ∧ ‖w‖ ≤ 3 := by
        intro w
        simp only [S_aux, mem_inter_iff, mem_closedBall_zero_iff, mem_compl_iff,
          mem_ball_zero_iff, not_lt, and_comm]
      let Φ : Vec3 → Vec3 := fun w => y - t • W w
      have hΦ_maps : ∀ {w : Vec3}, w ∈ S_aux → Φ w ∈ S_aux := by
        intro w hw
        rcases hS_mem.mp hw with ⟨hw_lo, hw_hi⟩
        rw [hS_mem]
        have htw : ‖t • W w‖ ≤ 3 / 10 := by
          rw [norm_smul, Real.norm_eq_abs, hW_norm hw_lo]
          nlinarith [abs_nonneg t, norm_nonneg w]
        have h1 : ‖y - t • W w‖ ≤ ‖y‖ + ‖t • W w‖ := norm_sub_le y (t • W w)
        have h2 : ‖y‖ ≤ ‖y - t • W w‖ + ‖t • W w‖ := by
          calc ‖y‖ = ‖(y - t • W w) + t • W w‖ := by abel_nf
            _ ≤ ‖y - t • W w‖ + ‖t • W w‖ := norm_add_le _ _
        dsimp [Φ]
        constructor <;> linarith
      have hΦ_lip : ∀ {w₁ w₂ : Vec3}, w₁ ∈ S_aux → w₂ ∈ S_aux →
          dist (Φ w₁) (Φ w₂) ≤ (1 / 2) * dist w₁ w₂ := by
        intro w₁ w₂ hw₁ hw₂
        have hB₁ : w₁ ∈ closedBall (0 : Vec3) 3 := by
          rw [mem_closedBall_zero_iff]; exact (hS_mem.mp hw₁).2
        have hB₂ : w₂ ∈ closedBall (0 : Vec3) 3 := by
          rw [mem_closedBall_zero_iff]; exact (hS_mem.mp hw₂).2
        rw [dist_eq_norm, dist_eq_norm]
        have hsub : Φ w₁ - Φ w₂ = t • (W w₂ - W w₁) := by dsimp [Φ]; module
        calc ‖Φ w₁ - Φ w₂‖ = |t| * ‖W w₂ - W w₁‖ := by
              rw [hsub, norm_smul, Real.norm_eq_abs]
          _ ≤ |t| * ((L : ℝ) * ‖w₂ - w₁‖) :=
              mul_le_mul_of_nonneg_left (hLip_norm hB₂ hB₁) (abs_nonneg t)
          _ = (|t| * (L : ℝ)) * ‖w₁ - w₂‖ := by rw [norm_sub_rev]; ring
          _ ≤ (1 / 2) * ‖w₁ - w₂‖ :=
              mul_le_mul_of_nonneg_right htL_half (norm_nonneg _)
      let seq : ℕ → Vec3 := fun n => Nat.rec z (fun _ acc => Φ acc) n
      have hz_S : z ∈ S_aux := hS_mem.mpr ⟨by linarith, by linarith⟩
      have hseq_S : ∀ n : ℕ, seq n ∈ S_aux := by
        intro n
        induction n with
        | zero => exact hz_S
        | succ n ih => exact hΦ_maps ih
      have hstep : ∀ n : ℕ, dist (seq n) (seq (n + 1)) ≤
          dist (seq 0) (seq 1) * (1 / 2 : ℝ) ^ n := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          have h1 : dist (seq (n + 1)) (seq (n + 2)) ≤ (1 / 2) * dist (seq n) (seq (n + 1)) :=
            hΦ_lip (hseq_S n) (hseq_S (n + 1))
          calc dist (seq (n + 1)) (seq (n + 2))
              ≤ (1 / 2) * (dist (seq 0) (seq 1) * (1 / 2 : ℝ) ^ n) :=
                le_trans h1 (mul_le_mul_of_nonneg_left ih (by norm_num))
            _ = dist (seq 0) (seq 1) * (1 / 2 : ℝ) ^ (n + 1) := by ring
      have hcauchy : CauchySeq seq :=
        cauchySeq_of_le_geometric (1 / 2) (dist (seq 0) (seq 1)) (by norm_num) hstep
      rcases cauchySeq_tendsto_of_complete hcauchy with ⟨x_star, hx_tendsto⟩
      have hx_S : x_star ∈ S_aux :=
        hS_closed.mem_of_tendsto hx_tendsto (Eventually.of_forall hseq_S)
      have hΦ_cont : Continuous Φ :=
        continuous_const.sub (hW_diff.continuous.const_smul t)
      have hx_succ : Tendsto (fun n => seq (n + 1)) atTop (𝓝 x_star) :=
        (tendsto_add_atTop_iff_nat 1).mpr hx_tendsto
      have hx_Φ : Tendsto (fun n => seq (n + 1)) atTop (𝓝 (Φ x_star)) :=
        (hΦ_cont.tendsto x_star).comp hx_tendsto
      have hfix : x_star = Φ x_star := tendsto_nhds_unique hx_succ hx_Φ
      have hFx_eq : F t x_star = y := by
        dsimp [F, Φ] at hfix ⊢
        calc x_star + t • W x_star = (y - t • W x_star) + t • W x_star := by
              nth_rw 1 [hfix]
          _ = y := sub_add_cancel y _
      have hx_norm_eq : ‖x_star‖ = ‖z‖ := by
        have h1 : ‖F t x_star‖ = r_t * ‖x_star‖ := hF_norm (hS_mem.mp hx_S).1
        rw [hFx_eq, hy_norm] at h1
        exact mul_left_cancel₀ hr_pos.ne' h1.symm
      have hx_K : x_star ∈ K_sh := by
        rw [hK_mem_iff, hx_norm_eq]
        exact ⟨hz1, hz2⟩
      exact ⟨x_star, hx_K, hFx_eq⟩
  let F' : Vec3 → Vec3 →L[ℝ] Vec3 := fun x => ContinuousLinearMap.id ℝ Vec3 + t • fderiv ℝ W x
  have hF_fderiv : ∀ x ∈ K_sh, HasFDerivWithinAt (F t) (F' x) K_sh x := by
    intro x _
    exact (hasFDerivAt_id x |>.add ((hW_diff x).hasFDerivAt.const_smul t)).hasFDerivWithinAt
  have hdet_eq : ∀ x ∈ K_sh, |(F' x).det| =
      1 + g₁ x * t + g₂ x * t ^ 2 + g₃ x * t ^ 3 := by
    intro x hx
    have hpoly_x : (F' x).det = 1 + g₁ x * t + g₂ x * t ^ 2 + g₃ x * t ^ 3 :=
      det_id_add_smul_vec3 (fderiv ℝ W x) t
    have hA_le : ‖fderiv ℝ W x‖ ≤ (L : ℝ) := hM_le x (hK_sub_B3 hx)
    have hm_le : ∀ i j : Fin 3, |clmMat3 (fderiv ℝ W x) i j| ≤ (L : ℝ) :=
      fun i j => le_trans (abs_clmMat3_entry_le (fderiv ℝ W x) i j) hA_le
    have hg1_le : |g₁ x| ≤ 3 * (L : ℝ) := by
      dsimp [g₁, clmDetCoeff1]
      have h01 := abs_add_le (clmMat3 (fderiv ℝ W x) 0 0) (clmMat3 (fderiv ℝ W x) 1 1)
      have h012 := abs_add_le (clmMat3 (fderiv ℝ W x) 0 0 + clmMat3 (fderiv ℝ W x) 1 1)
        (clmMat3 (fderiv ℝ W x) 2 2)
      linarith [hm_le 0 0, hm_le 1 1, hm_le 2 2]
    have hprod2 : ∀ i₁ j₁ i₂ j₂ : Fin 3,
        |clmMat3 (fderiv ℝ W x) i₁ j₁ * clmMat3 (fderiv ℝ W x) i₂ j₂| ≤ (L : ℝ) ^ 2 := by
      intro i₁ j₁ i₂ j₂
      rw [abs_mul, sq]
      exact mul_le_mul (hm_le i₁ j₁) (hm_le i₂ j₂) (abs_nonneg _) hL_nn
    have hg2_le : |g₂ x| ≤ 6 * (L : ℝ) ^ 2 := by
      dsimp [g₂, clmDetCoeff2]
      have hsub2 : ∀ a b : ℝ, |a - b| ≤ |a| + |b| := fun a b => by
        simpa [sub_eq_add_neg] using abs_add_le a (-b)
      have ha := le_trans (hsub2 _ _) (add_le_add (hprod2 0 0 1 1) (hprod2 0 1 1 0))
      have hb := le_trans (hsub2 _ _) (add_le_add (hprod2 0 0 2 2) (hprod2 0 2 2 0))
      have hc := le_trans (hsub2 _ _) (add_le_add (hprod2 1 1 2 2) (hprod2 1 2 2 1))
      have hab := le_trans (abs_add_le _ _) (add_le_add ha hb)
      have habc := le_trans (abs_add_le _ _) (add_le_add hab hc)
      linarith
    have hprod3 : ∀ i₁ j₁ i₂ j₂ i₃ j₃ : Fin 3,
        |clmMat3 (fderiv ℝ W x) i₁ j₁ * clmMat3 (fderiv ℝ W x) i₂ j₂ *
          clmMat3 (fderiv ℝ W x) i₃ j₃| ≤ (L : ℝ) ^ 3 := by
      intro i₁ j₁ i₂ j₂ i₃ j₃
      rw [abs_mul]
      calc |clmMat3 (fderiv ℝ W x) i₁ j₁ * clmMat3 (fderiv ℝ W x) i₂ j₂| *
              |clmMat3 (fderiv ℝ W x) i₃ j₃|
          ≤ (L : ℝ) ^ 2 * (L : ℝ) :=
            mul_le_mul (hprod2 i₁ j₁ i₂ j₂) (hm_le i₃ j₃) (abs_nonneg _) (sq_nonneg _)
        _ = (L : ℝ) ^ 3 := by ring
    have hg3_le : |g₃ x| ≤ 6 * (L : ℝ) ^ 3 := by
      dsimp [g₃, clmDetCoeff3]
      have hsub2 : ∀ a b : ℝ, |a - b| ≤ |a| + |b| := fun a b => by
        simpa [sub_eq_add_neg] using abs_add_le a (-b)
      have t1 := hprod3 0 0 1 1 2 2
      have t2 := hprod3 0 0 1 2 2 1
      have t3 := hprod3 0 1 1 0 2 2
      have t4 := hprod3 0 1 1 2 2 0
      have t5 := hprod3 0 2 1 0 2 1
      have t6 := hprod3 0 2 1 1 2 0
      have s1 := le_trans (hsub2 _ _) (add_le_add t1 t2)
      have s2 := le_trans (hsub2 _ _) (add_le_add s1 t3)
      have s3 := le_trans (abs_add_le _ _) (add_le_add s2 t4)
      have s4 := le_trans (abs_add_le _ _) (add_le_add s3 t5)
      have s5 := le_trans (hsub2 _ _) (add_le_add s4 t6)
      linarith
    have ht1 : |t| ≤ 1 := by linarith
    have ht2 : |t ^ 2| ≤ |t| := by
      rw [abs_pow]
      nlinarith [abs_nonneg t]
    have ht3 : |t ^ 3| ≤ |t| := by
      rw [abs_pow]
      have h2 : |t| ^ 2 ≤ |t| := by nlinarith [abs_nonneg t]
      calc |t| ^ 3 = |t| ^ 2 * |t| := by ring
        _ ≤ |t| * 1 := mul_le_mul h2 ht1 (abs_nonneg t) (abs_nonneg t)
        _ = |t| := mul_one _
    have hrem : |g₁ x * t + g₂ x * t ^ 2 + g₃ x * t ^ 3| < 1 / 2 := by
      have h1 : |g₁ x * t| ≤ 3 * (L : ℝ) * |t| := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right hg1_le (abs_nonneg t)
      have h2 : |g₂ x * t ^ 2| ≤ 6 * (L : ℝ) ^ 2 * |t| := by
        rw [abs_mul]
        exact mul_le_mul hg2_le ht2 (abs_nonneg _) (by positivity)
      have h3 : |g₃ x * t ^ 3| ≤ 6 * (L : ℝ) ^ 3 * |t| := by
        rw [abs_mul]
        exact mul_le_mul hg3_le ht3 (abs_nonneg _) (by positivity)
      have hsum : |g₁ x * t + g₂ x * t ^ 2 + g₃ x * t ^ 3| ≤ B_det * |t| := by
        have ha := le_trans (abs_add_le _ _) (add_le_add h1 h2)
        have hb := le_trans (abs_add_le _ _) (add_le_add ha h3)
        dsimp [B_det]
        nlinarith [abs_nonneg t]
      have hBt : B_det * |t| < 1 / 2 := by
        have h' : |t| * (2 * B_det) < 1 := (lt_div_iff₀ (by positivity)).mp ht_B
        linarith
      exact lt_of_le_of_lt hsum hBt
    have hpos : 0 ≤ 1 + g₁ x * t + g₂ x * t ^ 2 + g₃ x * t ^ 3 := by
      linarith [(abs_lt.mp hrem).1]
    rw [hpoly_x, abs_of_nonneg hpos]
  have hint_jac := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul
    volume hK_meas hF_fderiv hF_inj (fun _ : Vec3 => (1 : ℝ))
  rw [hF_img, MeasureTheory.setIntegral_one_eq_measureReal] at hint_jac
  have hvol_smul : volume.real (r_t • K_sh) = r_t ^ 3 * V₀ := by
    have hfinrank : Module.finrank ℝ Vec3 = 3 := by
      simp [Vec3]
    rw [measureReal_def, MeasureTheory.Measure.addHaar_smul_of_nonneg volume hr_pos.le K_sh,
      hfinrank, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr_pos.le 3)]
    rfl
  rw [hvol_smul] at hint_jac
  have hrhs : (∫ x in K_sh, |(F' x).det| • (1 : ℝ)) =
      V₀ + I₁ * t + I₂ * t ^ 2 + I₃ * t ^ 3 := by
    have hcongr : EqOn (fun x => |(F' x).det| • (1 : ℝ))
        (fun x => (1 : ℝ) + t * g₁ x + t ^ 2 * g₂ x + t ^ 3 * g₃ x) K_sh := by
      intro x hx
      dsimp only
      rw [smul_eq_mul, mul_one, hdet_eq x hx]
      ring
    rw [setIntegral_congr_fun hK_meas hcongr]
    have hi12 : IntegrableOn (fun x => (1 : ℝ) + t * g₁ x) K_sh volume :=
      hint_1.add (hint_g₁.const_mul t)
    have hi123 : IntegrableOn (fun x => ((1 : ℝ) + t * g₁ x) + t ^ 2 * g₂ x) K_sh volume :=
      hi12.add (hint_g₂.const_mul (t ^ 2))
    rw [integral_add hi123 (hint_g₃.const_mul (t ^ 3)),
      integral_add hi12 (hint_g₂.const_mul (t ^ 2)),
      integral_add hint_1 (hint_g₁.const_mul t),
      MeasureTheory.setIntegral_one_eq_measureReal,
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const_mul]
    dsimp [V₀, I₁, I₂, I₃]
    ring
  rw [hrhs] at hint_jac
  have hV₀_ne : V₀ ≠ 0 := hV₀_pos.ne'
  dsimp [r_t] at hint_jac
  calc (Real.sqrt (1 + t ^ 2)) ^ 3
      = (V₀ + I₁ * t + I₂ * t ^ 2 + I₃ * t ^ 3) / V₀ := by
          rw [← hint_jac, mul_div_cancel_right₀ _ hV₀_ne]
    _ = 1 + I₁ / V₀ * t + I₂ / V₀ * t ^ 2 + I₃ / V₀ * t ^ 3 := by
          field_simp [hV₀_ne]

/-! ### Part 3: 1D Pure-Vacuum Near-Horizon ODE Classification -/

/-- Derivative of a quadratic polynomial `s ↦ a + b * s + c * s ^ 2`. -/
private lemma hasDerivAt_quad (a b c y : ℝ) :
    HasDerivAt (fun s : ℝ => a + b * s + c * s ^ 2) (b + 2 * c * y) y := by
  have hp_id : HasDerivAt (fun s : ℝ => b * s) (b * 1) y :=
    (hasDerivAt_id y).const_mul b
  have hp1 : HasDerivAt (fun s : ℝ => a + b * s) (0 + b * 1) y :=
    (hasDerivAt_const y a).add hp_id
  have hsq : HasDerivAt (fun s : ℝ => s ^ 2) ((2 : ℕ) * y ^ (2 - 1)) y :=
    hasDerivAt_pow 2 y
  have hp2 : HasDerivAt (fun s : ℝ => c * s ^ 2) (c * ((2 : ℕ) * y ^ (2 - 1))) y :=
    hsq.const_mul c
  convert hp1.add hp2 using 1
  push_cast
  ring

/-- Derivative of an affine-linear polynomial `s ↦ a + b * s`. -/
private lemma hasDerivAt_lin (a b y : ℝ) :
    HasDerivAt (fun s : ℝ => a + b * s) b y := by
  have h := hasDerivAt_quad a b 0 y
  have hfun : (fun s : ℝ => a + b * s + 0 * s ^ 2) = fun s : ℝ => a + b * s := by
    ext s; ring
  have hval : b + 2 * 0 * y = b := by ring
  rwa [hfun, hval] at h

/-- Continuous functions on `Icc (-1, 1)` that agree on `Ioo (-1, 1)` agree on `Icc (-1, 1)`. -/
private lemma eqOn_Icc_of_eqOn_Ioo {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1 : ℝ) 1)) (hg : ContinuousOn g (Icc (-1 : ℝ) 1))
    (heq : EqOn f g (Ioo (-1 : ℝ) 1)) :
    EqOn f g (Icc (-1 : ℝ) 1) := by
  have hClosed : IsClosed {y : Icc (-1 : ℝ) 1 | f (y : ℝ) = g (y : ℝ)} :=
    isClosed_eq hf.domRestrict hg.domRestrict
  let U_sub : Set (Icc (-1 : ℝ) 1) := Subtype.val ⁻¹' Ioo (-1 : ℝ) 1
  have hU_sub : U_sub ⊆ {y : Icc (-1 : ℝ) 1 | f (y : ℝ) = g (y : ℝ)} :=
    fun y hy => heq hy
  have hcl_sub := hClosed.closure_subset_iff.mpr hU_sub
  intro y hy
  change (⟨y, hy⟩ : Icc (-1 : ℝ) 1) ∈ {z : Icc (-1 : ℝ) 1 | f (z : ℝ) = g (z : ℝ)}
  refine hcl_sub (mem_closure_iff_nhds.mpr fun V hV => ?_)
  rcases Metric.mem_nhds_iff.mp hV with ⟨ε, hε, hball⟩
  let δ : ℝ := min (ε / 2) (1 / 2)
  have hδ : 0 < δ := lt_min (half_pos hε) (by norm_num)
  let y' : ℝ := if (y : ℝ) ≤ 0 then y + δ else y - δ
  have hy'_Ioo : y' ∈ Ioo (-1 : ℝ) 1 := by
    dsimp only [y']
    split_ifs with hle
    · exact ⟨by linarith [hy.1], by linarith [min_le_right (ε / 2) (1 / 2)]⟩
    · exact ⟨by linarith [min_le_right (ε / 2) (1 / 2)], by linarith [hy.2]⟩
  have hdist : dist (⟨y', Ioo_subset_Icc_self hy'_Ioo⟩ : Icc (-1 : ℝ) 1) ⟨y, hy⟩ < ε := by
    rw [Subtype.dist_eq, Real.dist_eq]
    dsimp only [y']
    split_ifs with hle
    · rw [add_sub_cancel_left, abs_of_pos hδ]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
    · rw [sub_sub_cancel_left, abs_neg, abs_of_pos hδ]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  exact ⟨⟨y', Ioo_subset_Icc_self hy'_Ioo⟩, hball hdist, hy'_Ioo⟩

/-- Any scalar function on `Ioo (-1, 1)` with vanishing derivative everywhere on `Ioo (-1, 1)`
equals its value at `0` on `Ioo (-1, 1)`. -/
private lemma eq_at_zero_of_hasDerivAt_zero_Ioo {f : ℝ → ℝ}
    (hdf : ∀ y ∈ Ioo (-1 : ℝ) 1, HasDerivAt f 0 y) :
    ∀ y ∈ Ioo (-1 : ℝ) 1, f y = f 0 := by
  have hdiff : DifferentiableOn ℝ f (Ioo (-1 : ℝ) 1) :=
    fun y hy => (hdf y hy).differentiableAt.differentiableWithinAt
  have hfderiv0 : ∀ y ∈ Ioo (-1 : ℝ) 1, fderivWithin ℝ f (Ioo (-1 : ℝ) 1) y = 0 := by
    intro y hy
    rw [fderivWithin_of_isOpen isOpen_Ioo hy]
    ext
    rw [(hdf y hy).hasFDerivAt.fderiv]
    simp
  have h0 : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  intro y hy
  exact (convex_Ioo (-1 : ℝ) 1).is_const_of_fderivWithin_eq_zero hdiff hfderiv0 hy h0

/-- Any continuous function on `Icc (-1, 1)` whose 3rd derivative vanishes on `Ioo (-1, 1)` is a
quadratic polynomial `A₀ + A₁ y + A₂ y²` on all of `Icc (-1, 1)`. -/
private lemma eq_quadratic_on_Icc_of_third_deriv_zero {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc (-1 : ℝ) 1))
    (hf_d1 : ∀ y ∈ Ioo (-1 : ℝ) 1, DifferentiableAt ℝ f y)
    (hf_d2 : ∀ y ∈ Ioo (-1 : ℝ) 1, DifferentiableAt ℝ (deriv f) y)
    (hf_d3 : ∀ y ∈ Ioo (-1 : ℝ) 1, HasDerivAt (deriv (deriv f)) 0 y) :
    let A₀ := f 0
    let A₁ := deriv f 0
    let A₂ := deriv (deriv f) 0 / 2
    ∀ y ∈ Icc (-1 : ℝ) 1, f y = A₀ + A₁ * y + A₂ * y ^ 2 := by
  intro A₀ A₁ A₂
  have hd2_const : ∀ y ∈ Ioo (-1 : ℝ) 1, deriv (deriv f) y = 2 * A₂ := by
    intro y hy
    rw [eq_at_zero_of_hasDerivAt_zero_Ioo hf_d3 y hy]
    dsimp [A₂]; ring
  have hd1_lin : ∀ y ∈ Ioo (-1 : ℝ) 1, deriv f y = A₁ + 2 * A₂ * y := by
    have hg : ∀ y ∈ Ioo (-1 : ℝ) 1,
        HasDerivAt (fun s => deriv f s - 2 * A₂ * s) 0 y := by
      intro y hy
      have h1 : HasDerivAt (deriv f) (2 * A₂) y := by
        rw [← hd2_const y hy]; exact (hf_d2 y hy).hasDerivAt
      have h2 : HasDerivAt (fun s : ℝ => 2 * A₂ * s) (2 * A₂) y := by
        have h := hasDerivAt_lin 0 (2 * A₂) y
        have hfun : (fun s : ℝ => 0 + 2 * A₂ * s) = fun s : ℝ => 2 * A₂ * s := by ext s; ring
        rwa [hfun] at h
      have hsub : HasDerivAt (fun s => deriv f s - 2 * A₂ * s) (2 * A₂ - 2 * A₂) y := h1.sub h2
      rwa [sub_self] at hsub
    intro y hy
    have h0 := eq_at_zero_of_hasDerivAt_zero_Ioo hg y hy
    dsimp [A₁] at h0 ⊢
    linarith
  have hf_Ioo : ∀ y ∈ Ioo (-1 : ℝ) 1, f y = A₀ + A₁ * y + A₂ * y ^ 2 := by
    have hg : ∀ y ∈ Ioo (-1 : ℝ) 1,
        HasDerivAt (fun s => f s - (A₀ + A₁ * s + A₂ * s ^ 2)) 0 y := by
      intro y hy
      have h1 : HasDerivAt f (A₁ + 2 * A₂ * y) y := by
        rw [← hd1_lin y hy]; exact (hf_d1 y hy).hasDerivAt
      have hpoly : HasDerivAt (fun s : ℝ => A₀ + A₁ * s + A₂ * s ^ 2) (A₁ + 2 * A₂ * y) y :=
        hasDerivAt_quad A₀ A₁ A₂ y
      have hsub : HasDerivAt (fun s => f s - (A₀ + A₁ * s + A₂ * s ^ 2))
          ((A₁ + 2 * A₂ * y) - (A₁ + 2 * A₂ * y)) y := h1.sub hpoly
      rwa [sub_self] at hsub
    intro y hy
    have h0 := eq_at_zero_of_hasDerivAt_zero_Ioo hg y hy
    dsimp [A₀] at h0 ⊢
    linarith
  let Q : ℝ → ℝ := fun y => A₀ + A₁ * y + A₂ * y ^ 2
  have hQ_cont : ContinuousOn Q (Icc (-1 : ℝ) 1) :=
    (continuous_const.add (continuous_const.mul continuous_id)).add
      (continuous_const.mul (continuous_pow 2)) |>.continuousOn
  exact eqOn_Icc_of_eqOn_Ioo hf_cont hQ_cont (fun y hy => hf_Ioo y hy)

/-- Integrating-factor reduction (`Γ(y) = exp(-∫_0^y h_y)`) for the 1D near-horizon pure-vacuum
ODE system: proves `Γ(y) = 1 + A₁ y + A₂ y²` on `[-1, 1]` with constant `k² = 4 A₂ - A₁²`. -/
private lemma near_horizon_integrating_factor_quadratic
    {P h_y h_φ : ℝ → ℝ}
    (hhy_cont : ContinuousOn h_y (Icc (-1 : ℝ) 1))
    (hP_d1 : ∀ y ∈ Ioo (-1 : ℝ) 1, DifferentiableAt ℝ P y)
    (hhy_d1 : ∀ y ∈ Ioo (-1 : ℝ) 1, DifferentiableAt ℝ h_y y)
    (hhy_d2 : ∀ y ∈ Ioo (-1 : ℝ) 1, DifferentiableAt ℝ (deriv h_y) y)
    (hhφ_d1 : ∀ y ∈ Ioo (-1 : ℝ) 1, DifferentiableAt ℝ h_φ y)
    (hP_pos : ∀ y ∈ Ioo (-1 : ℝ) 1, 0 < P y)
    (heq_yφ : ∀ y ∈ Ioo (-1 : ℝ) 1,
      deriv h_φ y - (deriv P y / P y) * h_φ y - h_y y * h_φ y = 0)
    (heq_yy : ∀ y ∈ Ioo (-1 : ℝ) 1,
      -(deriv (deriv P) y) / (2 * P y) + deriv h_y y +
        (deriv P y / (2 * P y)) * h_y y - (1 / 2) * (h_y y) ^ 2 = 0)
    (heq_φφ : ∀ y ∈ Ioo (-1 : ℝ) 1,
      -(1 / 2) * P y * deriv (deriv P) y +
        (P y * deriv P y / 2) * h_y y - (1 / 2) * (h_φ y) ^ 2 = 0) :
    ∃ A₁ A₂ k : ℝ,
      k ^ 2 = 4 * A₂ - A₁ ^ 2 ∧
      (∀ y ∈ Icc (-1 : ℝ) 1, 0 < 1 + A₁ * y + A₂ * y ^ 2) ∧
      (∀ y ∈ Ioo (-1 : ℝ) 1,
        -(A₁ + 2 * A₂ * y) = h_y y * (1 + A₁ * y + A₂ * y ^ 2)) ∧
      (∀ y ∈ Ioo (-1 : ℝ) 1,
        (1 + A₁ * y + A₂ * y ^ 2) * h_φ y = k * P y) := by
  let h_ext : ℝ → ℝ := (Icc (-1 : ℝ) 1).domRestrict h_y ∘ clampUnit
  have hh_ext_cont : Continuous h_ext :=
    (continuousOn_iff_continuous_domRestrict.mp hhy_cont).comp (by unfold clampUnit; exact continuous_projIcc)
  have hh_ext_eq : ∀ s ∈ Icc (-1 : ℝ) 1, h_ext s = h_y s := by
    intro s hs
    dsimp [h_ext]
    rw [clampUnit_val_of_mem hs]
  let H_prim : ℝ → ℝ := fun y => ∫ s in (0 : ℝ)..y, h_ext s
  have hH_cont : Continuous H_prim := by
    have hderiv_all : ∀ y : ℝ, HasDerivAt H_prim (h_ext y) y := fun y =>
      intervalIntegral.integral_hasDerivAt_right (hh_ext_cont.intervalIntegrable 0 y)
        (hh_ext_cont.stronglyMeasurableAtFilter volume (𝓝 y)) hh_ext_cont.continuousAt
    exact Differentiable.continuous fun y => (hderiv_all y).differentiableAt
  have hH_deriv : ∀ y ∈ Ioo (-1 : ℝ) 1, HasDerivAt H_prim (h_y y) y := by
    intro y hy
    have hd := intervalIntegral.integral_hasDerivAt_right (hh_ext_cont.intervalIntegrable 0 y)
      (hh_ext_cont.stronglyMeasurableAtFilter volume (𝓝 y)) hh_ext_cont.continuousAt
    rwa [hh_ext_eq y (Ioo_subset_Icc_self hy)] at hd
  let Γ : ℝ → ℝ := fun y => Real.exp (-H_prim y)
  have hΓ_cont : ContinuousOn Γ (Icc (-1 : ℝ) 1) :=
    (Real.continuous_exp.comp hH_cont.neg).continuousOn
  have hΓ_pos : ∀ y : ℝ, 0 < Γ y := fun y => Real.exp_pos _
  have hΓ_0 : Γ 0 = 1 := by
    dsimp [Γ, H_prim]; rw [intervalIntegral.integral_same, neg_zero, Real.exp_zero]
  have hΓ_d1_has : ∀ y ∈ Ioo (-1 : ℝ) 1, HasDerivAt Γ (-h_y y * Γ y) y := by
    intro y hy
    have h1 := ((hH_deriv y hy).neg).exp
    convert h1 using 1
    dsimp [Γ]; ring
  have hΓ_d1_eq : ∀ y ∈ Ioo (-1 : ℝ) 1, deriv Γ y = -h_y y * Γ y :=
    fun y hy => (hΓ_d1_has y hy).deriv
  have hΓ_d2_has : ∀ y ∈ Ioo (-1 : ℝ) 1,
      HasDerivAt (deriv Γ) ((-deriv h_y y + (h_y y) ^ 2) * Γ y) y := by
    intro y hy
    have hev : deriv Γ =ᶠ[𝓝 y] fun s => -h_y s * Γ s := by
      filter_upwards [isOpen_Ioo.mem_nhds hy] with s hs
      exact hΓ_d1_eq s hs
    have hd_prod : HasDerivAt (fun s => -h_y s * Γ s)
        (-deriv h_y y * Γ y + -h_y y * (-h_y y * Γ y)) y :=
      (hhy_d1 y hy).hasDerivAt.neg.mul (hΓ_d1_has y hy)
    have hval : -deriv h_y y * Γ y + -h_y y * (-h_y y * Γ y) =
        (-deriv h_y y + (h_y y) ^ 2) * Γ y := by ring
    rw [hval] at hd_prod
    exact hd_prod.congr_of_eventuallyEq hev
  have hΓ_d2_eq : ∀ y ∈ Ioo (-1 : ℝ) 1,
      deriv (deriv Γ) y = (-deriv h_y y + (h_y y) ^ 2) * Γ y :=
    fun y hy => (hΓ_d2_has y hy).deriv
  let Q_rot : ℝ → ℝ := fun y => Γ y * h_φ y / P y
  have hQ_deriv0 : ∀ y ∈ Ioo (-1 : ℝ) 1, HasDerivAt Q_rot 0 y := by
    intro y hy
    have hPy : P y ≠ 0 := (hP_pos y hy).ne'
    have hd_num : HasDerivAt (fun s => Γ s * h_φ s)
        ((-h_y y * Γ y) * h_φ y + Γ y * deriv h_φ y) y :=
      (hΓ_d1_has y hy).mul (hhφ_d1 y hy).hasDerivAt
    have hd_div := hd_num.div (hP_d1 y hy).hasDerivAt hPy
    have hyφ := heq_yφ y hy
    have hval : (((-h_y y * Γ y) * h_φ y + Γ y * deriv h_φ y) * P y -
        (Γ y * h_φ y) * deriv P y) / (P y) ^ 2 = 0 := by
      have hnum : ((-h_y y * Γ y) * h_φ y + Γ y * deriv h_φ y) * P y -
          (Γ y * h_φ y) * deriv P y =
          Γ y * P y * (deriv h_φ y - (deriv P y / P y) * h_φ y - h_y y * h_φ y) := by
        field_simp [hPy]; ring
      rw [hnum, hyφ, mul_zero, zero_div]
    rwa [hval] at hd_div
  let k : ℝ := Q_rot 0
  have hΓ_hφ : ∀ y ∈ Ioo (-1 : ℝ) 1, Γ y * h_φ y = k * P y := by
    intro y hy
    have hPy : P y ≠ 0 := (hP_pos y hy).ne'
    have h1 : Q_rot y = k := eq_at_zero_of_hasDerivAt_zero_Ioo hQ_deriv0 y hy
    dsimp [Q_rot] at h1
    exact (div_eq_iff hPy).mp h1
  have hΓ_quad_ode : ∀ y ∈ Ioo (-1 : ℝ) 1,
      2 * Γ y * deriv (deriv Γ) y - (deriv Γ y) ^ 2 = k ^ 2 := by
    intro y hy
    have hPy : P y ≠ 0 := (hP_pos y hy).ne'
    have hΓy : Γ y ≠ 0 := (hΓ_pos y).ne'
    have hyy := heq_yy y hy
    have hφφ := heq_φφ y hy
    have hhφ_eq : h_φ y = k * P y / Γ y := by
      rw [eq_div_iff hΓy, mul_comm]; exact hΓ_hφ y hy
    rw [hΓ_d2_eq y hy, hΓ_d1_eq y hy]
    have hcomb : deriv h_y y - (1 / 2) * (h_y y) ^ 2 + (1 / 2) * (h_φ y / P y) ^ 2 = 0 := by
      have h1 : -(deriv (deriv P) y) / (2 * P y) + (deriv P y / (2 * P y)) * h_y y =
          (1 / 2) * (h_φ y / P y) ^ 2 := by
        have h2 : -(1 / 2) * P y * deriv (deriv P) y + (P y * deriv P y / 2) * h_y y =
            (1 / 2) * (h_φ y) ^ 2 := by linarith [hφφ]
        field_simp [hPy] at h2 ⊢
        linarith
      linarith [hyy, h1]
    have hk_ratio : h_φ y / P y = k / Γ y := by
      rw [hhφ_eq]; field_simp [hPy, hΓy]
    rw [hk_ratio] at hcomb
    have hmul_Γ : (-2 * deriv h_y y + (h_y y) ^ 2) * (Γ y) ^ 2 = k ^ 2 := by
      have h2 := congr_arg (fun z => -2 * (Γ y) ^ 2 * z) hcomb
      field_simp [hΓy] at h2
      linarith
    calc 2 * Γ y * ((-deriv h_y y + (h_y y) ^ 2) * Γ y) - (-h_y y * Γ y) ^ 2
        = (-2 * deriv h_y y + (h_y y) ^ 2) * (Γ y) ^ 2 := by ring
      _ = k ^ 2 := hmul_Γ
  have hΓ_d3_zero : ∀ y ∈ Ioo (-1 : ℝ) 1, HasDerivAt (deriv (deriv Γ)) 0 y := by
    intro y hy
    have hΓy : Γ y ≠ 0 := (hΓ_pos y).ne'
    have hdd_diff : DifferentiableAt ℝ (deriv (deriv Γ)) y := by
      have hev : deriv (deriv Γ) =ᶠ[𝓝 y]
          fun s => (-deriv h_y s + (h_y s) ^ 2) * Γ s := by
        filter_upwards [isOpen_Ioo.mem_nhds hy] with s hs
        exact hΓ_d2_eq s hs
      have hd_rhs : DifferentiableAt ℝ (fun s => (-deriv h_y s + (h_y s) ^ 2) * Γ s) y :=
        (((hhy_d2 y hy).neg).add ((hhy_d1 y hy).pow 2)).mul (hΓ_d1_has y hy).differentiableAt
      exact hd_rhs.congr_of_eventuallyEq hev
    have hev_const : (fun s => 2 * Γ s * deriv (deriv Γ) s - (deriv Γ s) ^ 2) =ᶠ[𝓝 y]
        fun _ => k ^ 2 := by
      filter_upwards [isOpen_Ioo.mem_nhds hy] with s hs
      exact hΓ_quad_ode s hs
    have hd_lhs : HasDerivAt (fun s => 2 * Γ s * deriv (deriv Γ) s - (deriv Γ s) ^ 2)
        (2 * Γ y * deriv (deriv (deriv Γ)) y) y := by
      have hd1 : HasDerivAt (fun s => 2 * Γ s) (2 * deriv Γ y) y := by
        have h := (hΓ_d1_has y hy).const_mul 2
        rw [← hΓ_d1_eq y hy] at h; exact h
      have hd2 : HasDerivAt (fun s => (deriv Γ s) ^ 2) (2 * deriv Γ y * deriv (deriv Γ) y) y := by
        have h := ((hΓ_d2_has y hy).pow 2)
        rw [← hΓ_d2_eq y hy] at h
        convert h using 1; ring
      have hd_p := (hd1.mul hdd_diff.hasDerivAt).sub hd2
      convert hd_p using 1; ring
    have hd_rhs : HasDerivAt (fun _ : ℝ => k ^ 2) 0 y := hasDerivAt_const y (k ^ 2)
    have heq0 : 2 * Γ y * deriv (deriv (deriv Γ)) y = 0 :=
      hd_lhs.unique (hd_rhs.congr_of_eventuallyEq hev_const)
    have hd3_eq0 : deriv (deriv (deriv Γ)) y = 0 := by
      have h2Γ : 2 * Γ y ≠ 0 := mul_ne_zero two_ne_zero hΓy
      exact (mul_eq_zero.mp heq0).resolve_left h2Γ
    rw [← hd3_eq0]
    exact hdd_diff.hasDerivAt
  let A₁ : ℝ := deriv Γ 0
  let A₂ : ℝ := deriv (deriv Γ) 0 / 2
  have hΓ_poly : ∀ y ∈ Icc (-1 : ℝ) 1, Γ y = 1 + A₁ * y + A₂ * y ^ 2 := by
    have hq := eq_quadratic_on_Icc_of_third_deriv_zero hΓ_cont
      (fun y hy => (hΓ_d1_has y hy).differentiableAt)
      (fun y hy => (hΓ_d2_has y hy).differentiableAt)
      hΓ_d3_zero
    intro y hy
    have h := hq y hy
    rwa [hΓ_0] at h
  have hk_sq : k ^ 2 = 4 * A₂ - A₁ ^ 2 := by
    have h0_in : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have h0 := hΓ_quad_ode 0 h0_in
    rw [hΓ_0] at h0
    dsimp [A₁, A₂]
    linarith
  refine ⟨A₁, A₂, k, hk_sq, ?_, ?_, ?_⟩
  · intro y hy
    rw [← hΓ_poly y hy]
    exact hΓ_pos y
  · intro y hy
    have hev1 : Γ =ᶠ[𝓝 y] fun s => 1 + A₁ * s + A₂ * s ^ 2 := by
      filter_upwards [isOpen_Ioo.mem_nhds hy] with s hs
      exact hΓ_poly s (Ioo_subset_Icc_self hs)
    have hd1_y : deriv Γ y = A₁ + 2 * A₂ * y :=
      ((hasDerivAt_quad 1 A₁ A₂ y).congr_of_eventuallyEq hev1).deriv
    have h1 := hΓ_d1_eq y hy
    rw [hd1_y, hΓ_poly y (Ioo_subset_Icc_self hy)] at h1
    linarith
  · intro y hy
    rw [← hΓ_poly y (Ioo_subset_Icc_self hy)]
    exact hΓ_hφ y hy

/-- **1D Pure-Vacuum Axisymmetric Degenerate Horizon ODE Uniqueness**:
Any smooth axisymmetric 2-sphere horizon geometry `γ_0 = R_0² (dy² / P(y) + P(y) dφ²)` with regular
poles (`P(±1) = 0`, `P'(-1) = 2`, `P'(1) = -2`, `P > 0` on `(-1, 1)`) and corotating shift 1-form
`(h_y(y), h_φ(y))` satisfying the 4D pure-vacuum near-horizon Ricci equations on `(-1, 1)` is
uniquely the extremal Kerr / NHEK horizon geometry:
- `P(y) = 2 * (1 - y ^ 2) / (1 + y ^ 2)`,
- `h_y(y) = -2 * y / (1 + y ^ 2)`,
- `(h_φ(y)) ^ 2 = (4 * (1 - y ^ 2) / (1 + y ^ 2) ^ 2) ^ 2` (specifically `h_φ = 4(1-y²)/(1+y²)²`
  or `h_φ = -4(1-y²)/(1+y²)²`). -/
theorem near_horizon_axisymmetric_vacuum_ode_unique
    {P h_y h_φ : ℝ → ℝ}
    (hP_cont : ContinuousOn P (Icc (-1 : ℝ) 1))
    (hhy_cont : ContinuousOn h_y (Icc (-1 : ℝ) 1))
    (hP_C3 : ContDiffOn ℝ 3 P (Ioo (-1 : ℝ) 1))
    (hhy_C2 : ContDiffOn ℝ 2 h_y (Ioo (-1 : ℝ) 1))
    (hhφ_C1 : ContDiffOn ℝ 1 h_φ (Ioo (-1 : ℝ) 1))
    (hP_pos : ∀ y ∈ Ioo (-1 : ℝ) 1, 0 < P y)
    (hP_neg1 : P (-1) = 0)
    (hP_pos1 : P 1 = 0)
    (hdP_neg1 : HasDerivWithinAt P 2 (Icc (-1 : ℝ) 1) (-1))
    (hdP_pos1 : HasDerivWithinAt P (-2) (Icc (-1 : ℝ) 1) 1)
    (heq_yφ : ∀ y ∈ Ioo (-1 : ℝ) 1,
      deriv h_φ y - (deriv P y / P y) * h_φ y - h_y y * h_φ y = 0)
    (heq_yy : ∀ y ∈ Ioo (-1 : ℝ) 1,
      -(deriv (deriv P) y) / (2 * P y) + deriv h_y y +
        (deriv P y / (2 * P y)) * h_y y - (1 / 2) * (h_y y) ^ 2 = 0)
    (heq_φφ : ∀ y ∈ Ioo (-1 : ℝ) 1,
      -(1 / 2) * P y * deriv (deriv P) y +
        (P y * deriv P y / 2) * h_y y - (1 / 2) * (h_φ y) ^ 2 = 0) :
    (∀ y ∈ Icc (-1 : ℝ) 1, P y = 2 * (1 - y ^ 2) / (1 + y ^ 2)) ∧
    (∀ y ∈ Icc (-1 : ℝ) 1, h_y y = -2 * y / (1 + y ^ 2)) ∧
    (∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      ∀ y ∈ Ioo (-1 : ℝ) 1, h_φ y = σ * (4 * (1 - y ^ 2) / (1 + y ^ 2) ^ 2)) := by
  have hP_d1 : ∀ y ∈ Ioo (-1 : ℝ) 1, DifferentiableAt ℝ P y := fun y hy =>
    ((hP_C3.of_le (by norm_num : (1 : ℕ∞ω) ≤ 3)).contDiffAt
      (isOpen_Ioo.mem_nhds hy)).differentiableAt one_ne_zero
  have hP_d2 : ∀ y ∈ Ioo (-1 : ℝ) 1, DifferentiableAt ℝ (deriv P) y := by
    have hc : ContDiffOn ℝ 2 (deriv P) (Ioo (-1 : ℝ) 1) := by
      have h1 : ContDiffOn ℝ ((2 : ℕ∞ω) + 1) P (Ioo (-1 : ℝ) 1) := by exact_mod_cast hP_C3
      exact h1.deriv_of_isOpen isOpen_Ioo le_rfl
    intro y hy
    exact ((hc.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).contDiffAt
      (isOpen_Ioo.mem_nhds hy)).differentiableAt one_ne_zero
  have hP_d3 : ∀ y ∈ Ioo (-1 : ℝ) 1, DifferentiableAt ℝ (deriv (deriv P)) y := by
    have hc1 : ContDiffOn ℝ 2 (deriv P) (Ioo (-1 : ℝ) 1) := by
      have h1 : ContDiffOn ℝ ((2 : ℕ∞ω) + 1) P (Ioo (-1 : ℝ) 1) := by exact_mod_cast hP_C3
      exact h1.deriv_of_isOpen isOpen_Ioo le_rfl
    have hc2 : ContDiffOn ℝ 1 (deriv (deriv P)) (Ioo (-1 : ℝ) 1) := by
      have h2 : ContDiffOn ℝ ((1 : ℕ∞ω) + 1) (deriv P) (Ioo (-1 : ℝ) 1) := by exact_mod_cast hc1
      exact h2.deriv_of_isOpen isOpen_Ioo le_rfl
    intro y hy
    exact (hc2.contDiffAt (isOpen_Ioo.mem_nhds hy)).differentiableAt one_ne_zero
  have hhy_d1 : ∀ y ∈ Ioo (-1 : ℝ) 1, DifferentiableAt ℝ h_y y := fun y hy =>
    ((hhy_C2.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).contDiffAt
      (isOpen_Ioo.mem_nhds hy)).differentiableAt one_ne_zero
  have hhy_d2 : ∀ y ∈ Ioo (-1 : ℝ) 1, DifferentiableAt ℝ (deriv h_y) y := by
    have hc : ContDiffOn ℝ 1 (deriv h_y) (Ioo (-1 : ℝ) 1) := by
      have h1 : ContDiffOn ℝ ((1 : ℕ∞ω) + 1) h_y (Ioo (-1 : ℝ) 1) := by exact_mod_cast hhy_C2
      exact h1.deriv_of_isOpen isOpen_Ioo le_rfl
    intro y hy
    exact (hc.contDiffAt (isOpen_Ioo.mem_nhds hy)).differentiableAt one_ne_zero
  have hhφ_d1 : ∀ y ∈ Ioo (-1 : ℝ) 1, DifferentiableAt ℝ h_φ y := fun y hy =>
    (hhφ_C1.contDiffAt (isOpen_Ioo.mem_nhds hy)).differentiableAt one_ne_zero
  rcases near_horizon_integrating_factor_quadratic hhy_cont hP_d1 hhy_d1 hhy_d2 hhφ_d1
      hP_pos heq_yφ heq_yy heq_φφ with ⟨A₁, A₂, k, hk_sq, hΓp_pos, hhy_rel, hΓp_hφ⟩
  -- β(y) := (1 + A₁ y + A₂ y²) * P(y) satisfies Γ_p β'' - Γ_p' β' + Γ_p'' β = 0 and β''' = 0
  let Γ_p : ℝ → ℝ := fun y => 1 + A₁ * y + A₂ * y ^ 2
  have hΓp_d1 : ∀ y : ℝ, HasDerivAt Γ_p (A₁ + 2 * A₂ * y) y :=
    fun y => hasDerivAt_quad 1 A₁ A₂ y
  let β : ℝ → ℝ := fun y => Γ_p y * P y
  have hβ_cont : ContinuousOn β (Icc (-1 : ℝ) 1) :=
    ((continuous_const.add (continuous_const.mul continuous_id)).add
      (continuous_const.mul (continuous_pow 2))).continuousOn.mul hP_cont
  have hβ_d1_has : ∀ y ∈ Ioo (-1 : ℝ) 1,
      HasDerivAt β ((A₁ + 2 * A₂ * y) * P y + Γ_p y * deriv P y) y :=
    fun y hy => (hΓp_d1 y).mul (hP_d1 y hy).hasDerivAt
  have hβ_d2_has : ∀ y ∈ Ioo (-1 : ℝ) 1,
      HasDerivAt (deriv β)
        (2 * A₂ * P y + 2 * (A₁ + 2 * A₂ * y) * deriv P y + Γ_p y * deriv (deriv P) y) y := by
    intro y hy
    have hev : deriv β =ᶠ[𝓝 y] fun s => (A₁ + 2 * A₂ * s) * P s + Γ_p s * deriv P s := by
      filter_upwards [isOpen_Ioo.mem_nhds hy] with s hs
      exact (hβ_d1_has s hs).deriv
    have hlin : HasDerivAt (fun s : ℝ => A₁ + 2 * A₂ * s) (2 * A₂) y :=
      hasDerivAt_lin A₁ (2 * A₂) y
    have hd : HasDerivAt (fun s => (A₁ + 2 * A₂ * s) * P s + Γ_p s * deriv P s)
        ((2 * A₂ * P y + (A₁ + 2 * A₂ * y) * deriv P y) +
          ((A₁ + 2 * A₂ * y) * deriv P y + Γ_p y * deriv (deriv P) y)) y :=
      (hlin.mul (hP_d1 y hy).hasDerivAt).add ((hΓp_d1 y).mul (hP_d2 y hy).hasDerivAt)
    have hval : (2 * A₂ * P y + (A₁ + 2 * A₂ * y) * deriv P y) +
        ((A₁ + 2 * A₂ * y) * deriv P y + Γ_p y * deriv (deriv P) y) =
        2 * A₂ * P y + 2 * (A₁ + 2 * A₂ * y) * deriv P y + Γ_p y * deriv (deriv P) y := by ring
    rw [hval] at hd
    exact hd.congr_of_eventuallyEq hev
  have hβ_ode : ∀ y ∈ Ioo (-1 : ℝ) 1,
      Γ_p y * deriv (deriv β) y - (A₁ + 2 * A₂ * y) * deriv β y + 2 * A₂ * β y = 0 := by
    intro y hy
    have hPy : P y ≠ 0 := (hP_pos y hy).ne'
    have hΓp_ne : Γ_p y ≠ 0 := (hΓp_pos y (Ioo_subset_Icc_self hy)).ne'
    have hy_eq : h_y y = -(A₁ + 2 * A₂ * y) / Γ_p y := by
      rw [eq_div_iff hΓp_ne]
      exact (hhy_rel y hy).symm
    have hhφ_sq : (h_φ y) ^ 2 = k ^ 2 * (P y) ^ 2 / (Γ_p y) ^ 2 := by
      have h1 : Γ_p y * h_φ y = k * P y := hΓp_hφ y hy
      rw [eq_div_iff (pow_ne_zero 2 hΓp_ne)]
      calc (h_φ y) ^ 2 * (Γ_p y) ^ 2 = (Γ_p y * h_φ y) ^ 2 := by ring
        _ = (k * P y) ^ 2 := by rw [h1]
        _ = k ^ 2 * (P y) ^ 2 := by ring
    have hφφ := heq_φφ y hy
    rw [hy_eq, hhφ_sq] at hφφ
    have hP_ode : (Γ_p y) ^ 2 * deriv (deriv P) y +
        Γ_p y * (A₁ + 2 * A₂ * y) * deriv P y + k ^ 2 * P y = 0 := by
      have hm := congr_arg (fun z => -2 * (Γ_p y) ^ 2 / P y * z) hφφ
      field_simp [hPy, hΓp_ne] at hm
      nlinarith [hm, hP_pos y hy]
    rw [(hβ_d2_has y hy).deriv, (hβ_d1_has y hy).deriv]
    calc Γ_p y * (2 * A₂ * P y + 2 * (A₁ + 2 * A₂ * y) * deriv P y + Γ_p y * deriv (deriv P) y) -
          (A₁ + 2 * A₂ * y) * ((A₁ + 2 * A₂ * y) * P y + Γ_p y * deriv P y) + 2 * A₂ * β y
        = (Γ_p y) ^ 2 * deriv (deriv P) y +
            Γ_p y * (A₁ + 2 * A₂ * y) * deriv P y + (4 * A₂ - A₁ ^ 2) * P y := by
          dsimp [β, Γ_p]; ring
      _ = (Γ_p y) ^ 2 * deriv (deriv P) y +
            Γ_p y * (A₁ + 2 * A₂ * y) * deriv P y + k ^ 2 * P y := by rw [← hk_sq]
      _ = 0 := hP_ode
  have hβ_d3_zero : ∀ y ∈ Ioo (-1 : ℝ) 1, HasDerivAt (deriv (deriv β)) 0 y := by
    intro y hy
    have hdd_diff : DifferentiableAt ℝ (deriv (deriv β)) y := by
      have hev : deriv (deriv β) =ᶠ[𝓝 y] fun s =>
          2 * A₂ * P s + 2 * (A₁ + 2 * A₂ * s) * deriv P s + Γ_p s * deriv (deriv P) s := by
        filter_upwards [isOpen_Ioo.mem_nhds hy] with s hs
        exact (hβ_d2_has s hs).deriv
      have hlin_d : DifferentiableAt ℝ (fun s : ℝ => 2 * (A₁ + 2 * A₂ * s)) y :=
        (differentiableAt_const A₁ |>.add (differentiableAt_id.const_mul (2 * A₂))).const_mul 2
      have hd_rhs : DifferentiableAt ℝ
          (fun s => 2 * A₂ * P s + 2 * (A₁ + 2 * A₂ * s) * deriv P s +
            Γ_p s * deriv (deriv P) s) y :=
        (((hP_d1 y hy).const_mul (2 * A₂)).add (hlin_d.mul (hP_d2 y hy))).add
          ((hΓp_d1 y).differentiableAt.mul (hP_d3 y hy))
      exact hd_rhs.congr_of_eventuallyEq hev
    have hev0 : (fun s =>
        Γ_p s * deriv (deriv β) s - (A₁ + 2 * A₂ * s) * deriv β s + 2 * A₂ * β s) =ᶠ[𝓝 y]
        fun _ => (0 : ℝ) := by
      filter_upwards [isOpen_Ioo.mem_nhds hy] with s hs
      exact hβ_ode s hs
    have hlin : HasDerivAt (fun s : ℝ => A₁ + 2 * A₂ * s) (2 * A₂) y :=
      hasDerivAt_lin A₁ (2 * A₂) y
    have hd1_β : HasDerivAt β (deriv β y) y := (hβ_d1_has y hy).differentiableAt.hasDerivAt
    have hd2_β : HasDerivAt (deriv β) (deriv (deriv β) y) y :=
      (hβ_d2_has y hy).differentiableAt.hasDerivAt
    have hd_lhs : HasDerivAt
        (fun s => Γ_p s * deriv (deriv β) s - (A₁ + 2 * A₂ * s) * deriv β s + 2 * A₂ * β s)
        (Γ_p y * deriv (deriv (deriv β)) y) y := by
      have hp := (((hΓp_d1 y).mul hdd_diff.hasDerivAt).sub (hlin.mul hd2_β)).add
        (hd1_β.const_mul (2 * A₂))
      convert hp using 1; ring
    have heq0 : Γ_p y * deriv (deriv (deriv β)) y = 0 :=
      hd_lhs.unique ((hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq hev0)
    have hΓp_ne : Γ_p y ≠ 0 := (hΓp_pos y (Ioo_subset_Icc_self hy)).ne'
    have hd3 : deriv (deriv (deriv β)) y = 0 := (mul_eq_zero.mp heq0).resolve_left hΓp_ne
    rw [← hd3]; exact hdd_diff.hasDerivAt
  let B₀ : ℝ := β 0
  let B₁ : ℝ := deriv β 0
  let B₂ : ℝ := deriv (deriv β) 0 / 2
  have hβ_poly : ∀ y ∈ Icc (-1 : ℝ) 1, β y = B₀ + B₁ * y + B₂ * y ^ 2 :=
    eq_quadratic_on_Icc_of_third_deriv_zero hβ_cont
      (fun y hy => (hβ_d1_has y hy).differentiableAt)
      (fun y hy => (hβ_d2_has y hy).differentiableAt)
      hβ_d3_zero
  -- Pole boundary conditions at y = ±1 uniquely determine A₁ = 0, A₂ = 1, B₀ = 2, B₁ = 0, B₂ = -2
  have hβ_neg1 : β (-1) = 0 := by dsimp [β]; rw [hP_neg1, mul_zero]
  have hβ_pos1 : β 1 = 0 := by dsimp [β]; rw [hP_pos1, mul_zero]
  have hB1 : B₁ = 0 := by
    have hm1 := hβ_poly (-1) ⟨by norm_num, by norm_num⟩
    have hp1 := hβ_poly 1 ⟨by norm_num, by norm_num⟩
    rw [hβ_neg1] at hm1; rw [hβ_pos1] at hp1
    linarith
  have hB2 : B₂ = -B₀ := by
    have hp1 := hβ_poly 1 ⟨by norm_num, by norm_num⟩
    rw [hβ_pos1, hB1] at hp1
    linarith
  have hB0_pos : 0 < B₀ := by
    have h0 : B₀ = Γ_p 0 * P 0 := rfl
    have hΓp0 : Γ_p 0 = 1 := by dsimp [Γ_p]; ring
    rw [h0, hΓp0, one_mul]
    exact hP_pos 0 ⟨by norm_num, by norm_num⟩
  let β_q : ℝ → ℝ := fun y => B₀ * (1 - y ^ 2)
  have hβ_eq_q : EqOn β β_q (Icc (-1 : ℝ) 1) := by
    intro y hy
    rw [hβ_poly y hy, hB1, hB2]; dsimp [β_q]; ring
  have hdβq : ∀ y : ℝ, HasDerivAt β_q (-2 * B₀ * y) y := by
    intro y
    have h := hasDerivAt_quad B₀ 0 (-B₀) y
    have hfun : (fun s : ℝ => B₀ + 0 * s + -B₀ * s ^ 2) = β_q := by ext s; dsimp [β_q]; ring
    have hval : 0 + 2 * (-B₀) * y = -2 * B₀ * y := by ring
    rwa [hfun, hval] at h
  have hud_neg1 : UniqueDiffWithinAt ℝ (Icc (-1 : ℝ) 1) (-1) :=
    uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 1) (-1) ⟨le_rfl, by norm_num⟩
  have hud_pos1 : UniqueDiffWithinAt ℝ (Icc (-1 : ℝ) 1) 1 :=
    uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 1) 1 ⟨by norm_num, le_rfl⟩
  have hbc_neg1 : 2 * B₀ = 2 * (1 - A₁ + A₂) := by
    have hd_prod : HasDerivWithinAt β
        ((A₁ + 2 * A₂ * (-1)) * P (-1) + Γ_p (-1) * 2) (Icc (-1 : ℝ) 1) (-1) :=
      (hΓp_d1 (-1)).hasDerivWithinAt.mul hdP_neg1
    rw [hP_neg1, mul_zero, zero_add] at hd_prod
    have hd_poly : HasDerivWithinAt β (-2 * B₀ * (-1)) (Icc (-1 : ℝ) 1) (-1) :=
      ((hdβq (-1)).hasDerivWithinAt).congr hβ_eq_q (hβ_eq_q ⟨le_rfl, by norm_num⟩)
    have heq : -2 * B₀ * (-1) = Γ_p (-1) * 2 :=
      (hd_poly.derivWithin hud_neg1).symm.trans (hd_prod.derivWithin hud_neg1)
    dsimp [Γ_p] at heq
    linarith
  have hbc_pos1 : -2 * B₀ = -2 * (1 + A₁ + A₂) := by
    have hd_prod : HasDerivWithinAt β
        ((A₁ + 2 * A₂ * 1) * P 1 + Γ_p 1 * (-2)) (Icc (-1 : ℝ) 1) 1 :=
      (hΓp_d1 1).hasDerivWithinAt.mul hdP_pos1
    rw [hP_pos1, mul_zero, zero_add] at hd_prod
    have hd_poly : HasDerivWithinAt β (-2 * B₀ * 1) (Icc (-1 : ℝ) 1) 1 :=
      ((hdβq 1).hasDerivWithinAt).congr hβ_eq_q (hβ_eq_q ⟨by norm_num, le_rfl⟩)
    have heq : -2 * B₀ * 1 = Γ_p 1 * (-2) :=
      (hd_poly.derivWithin hud_pos1).symm.trans (hd_prod.derivWithin hud_pos1)
    dsimp [Γ_p] at heq
    linarith
  have hA1 : A₁ = 0 := by linarith [hbc_neg1, hbc_pos1]
  have hB0_eq : B₀ = 1 + A₂ := by linarith [hbc_pos1, hA1]
  have hA2 : A₂ = 1 := by
    have h0_in : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hode0 := hβ_ode 0 h0_in
    have hΓp0 : Γ_p 0 = 1 := by dsimp [Γ_p]; ring
    have hddβ0 : deriv (deriv β) 0 = -2 * B₀ := by
      have h1 : B₂ = deriv (deriv β) 0 / 2 := rfl
      linarith [hB2, h1]
    have hβ0 : β 0 = B₀ := rfl
    rw [hΓp0, hA1, hddβ0, hβ0] at hode0
    nlinarith [hB0_pos, hode0]
  have hB0_val : B₀ = 2 := by linarith [hB0_eq, hA2]
  have hP_final : ∀ y ∈ Icc (-1 : ℝ) 1, P y = 2 * (1 - y ^ 2) / (1 + y ^ 2) := by
    intro y hy
    have h1y2 : (1 : ℝ) + y ^ 2 ≠ 0 := by nlinarith
    have hβ_y : (1 + y ^ 2) * P y = 2 * (1 - y ^ 2) := by
      have h1 := hβ_eq_q hy
      dsimp [β, Γ_p, β_q] at h1
      rw [hA1, hA2, hB0_val] at h1
      linarith
    rw [eq_div_iff h1y2, mul_comm]
    exact hβ_y
  have hhy_final : ∀ y ∈ Icc (-1 : ℝ) 1, h_y y = -2 * y / (1 + y ^ 2) := by
    have hhy_Ioo : ∀ y ∈ Ioo (-1 : ℝ) 1, h_y y = -2 * y / (1 + y ^ 2) := by
      intro y hy
      have h1y2 : (1 : ℝ) + y ^ 2 ≠ 0 := by nlinarith
      have h1 := hhy_rel y hy
      rw [hA1, hA2] at h1
      rw [eq_div_iff h1y2]
      linarith
    let h_target : ℝ → ℝ := fun y => -2 * y / (1 + y ^ 2)
    have ht_cont : ContinuousOn h_target (Icc (-1 : ℝ) 1) := by
      refine ContinuousOn.div ((continuous_const.mul continuous_id).continuousOn)
        ((continuous_const.add (continuous_pow 2)).continuousOn) ?_
      intro y _; nlinarith
    exact eqOn_Icc_of_eqOn_Ioo hhy_cont ht_cont (fun y hy => hhy_Ioo y hy)
  have hk_four : k ^ 2 = 4 := by
    rw [hk_sq, hA1, hA2]; ring
  have hk_cases : k = 2 ∨ k = -2 := by
    have hsq : (k - 2) * (k + 2) = 0 := by nlinarith [hk_four]
    rcases mul_eq_zero.mp hsq with h1 | h2
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  refine ⟨hP_final, hhy_final, ?_⟩
  rcases hk_cases with hk2 | hkm2
  · refine ⟨1, Or.inl rfl, fun y hy => ?_⟩
    have h1y2 : (1 : ℝ) + y ^ 2 ≠ 0 := by nlinarith
    have h1 := hΓp_hφ y hy
    rw [hA1, hA2, hP_final y (Ioo_subset_Icc_self hy), hk2] at h1
    have h1' : (1 + y ^ 2) * h_φ y = 2 * (2 * (1 - y ^ 2) / (1 + y ^ 2)) := by linarith
    have hφ_eq : h_φ y = (2 * (2 * (1 - y ^ 2) / (1 + y ^ 2))) / (1 + y ^ 2) := by
      rw [eq_div_iff h1y2, mul_comm]; exact h1'
    rw [hφ_eq, mul_div_assoc, div_div, ← sq]
    ring
  · refine ⟨-1, Or.inr rfl, fun y hy => ?_⟩
    have h1y2 : (1 : ℝ) + y ^ 2 ≠ 0 := by nlinarith
    have h1 := hΓp_hφ y hy
    rw [hA1, hA2, hP_final y (Ioo_subset_Icc_self hy), hkm2] at h1
    have h1' : (1 + y ^ 2) * h_φ y = -2 * (2 * (1 - y ^ 2) / (1 + y ^ 2)) := by linarith
    have hφ_eq : h_φ y = (-2 * (2 * (1 - y ^ 2) / (1 + y ^ 2))) / (1 + y ^ 2) := by
      rw [eq_div_iff h1y2, mul_comm]; exact h1'
    rw [hφ_eq, mul_div_assoc, div_div, ← sq]
    ring

/-- Exact algebraic radial calibration identity for the extremal Kerr / NHEK horizon profiles:
with `P(y) = 2(1 - y²)/(1 + y²)`, `h_y(y) = -2y/(1 + y²)`, `h_φ(y) = ±4(1 - y²)/(1 + y²)²`,
`R_0² = 2 a₀²`, `Γ_DL(y) = a₀²(1 + y²)`, and
`F_aff(y) = (1/2) |h|_{γ_0}² - (1/2) ∂_y ((P / (2 a₀²)) h_y)`, the boosted radial invariant
`|h_boost|_{γ_0}² - Γ_DL(y)² * F_aff(y)` equals `+Γ_DL(y) = a₀²(1 + y²)` identically. -/
lemma near_horizon_extremal_kerr_radial_calibration {a₀ σ y : ℝ}
    (ha₀ : a₀ ≠ 0) (hσ : σ = 1 ∨ σ = -1) :
    let P := 2 * (1 - y ^ 2) / (1 + y ^ 2)
    let h_y := -2 * y / (1 + y ^ 2)
    let h_φ := σ * (4 * (1 - y ^ 2) / (1 + y ^ 2) ^ 2)
    let Γ_DL := a₀ ^ 2 * (1 + y ^ 2)
    let norm_h_sq :=
      (P / (2 * a₀ ^ 2)) * h_y ^ 2 + 4 * (1 - y ^ 2) / (a₀ ^ 2 * (1 + y ^ 2) ^ 3)
    let div_h := -2 * (1 - 6 * y ^ 2 + y ^ 4) / (a₀ ^ 2 * (1 + y ^ 2) ^ 3)
    let F_aff := (1 / 2) * norm_h_sq - (1 / 2) * div_h
    let norm_hboost_sq := 4 * a₀ ^ 2 * (1 - y ^ 2) / (1 + y ^ 2)
    h_φ ^ 2 = 16 * (1 - y ^ 2) ^ 2 / (1 + y ^ 2) ^ 4 ∧
    norm_hboost_sq - Γ_DL ^ 2 * F_aff = Γ_DL := by
  have h1y2 : (1 : ℝ) + y ^ 2 ≠ 0 := by nlinarith
  have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  refine ⟨?_, ?_⟩
  · field_simp [h1y2]
    rw [hσ2]
    ring
  · field_simp [ha₀, h1y2]
    ring

end TruthMines.Results.RotatingDegenerateHawkingRigidity
