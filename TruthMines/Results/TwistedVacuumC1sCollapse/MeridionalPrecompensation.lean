module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import TruthMines.Results.TwistedVacuumC1sCollapse.CoreBottlenecks
public import TruthMines.Results.TwistedVacuumC1sCollapse.Statement

/-!
# Meridional-Drift Pre-Compensated Outgoing-Cone Characteristic Data Infrastructure

Foundational two-chart `S²` `SL(2, ℝ)` screen-conjugation algebra, exact determinant-preserving
Lorentzian glued-metric assembly, stereographic overlap transition calculus, and backward
meridional-drift Grönwall contraction for Part 1 (`IsPrecompensatedShortPulseConeData4`) of
`Claim.twisted_vacuum_c1s_below_threshold_collapse`.

## Main Verified Components
1. `srGluedMatrix4_isLorentzian`: exact completion of the square proving `IsLorentzianMatrix4`
   for `srGluedMatrix4 γ b_shift I_ang I_u` over arbitrary symmetric positive-definite `2 × 2`
   screen metrics `γ`, shifts `b_shift`, and lapse integrals `(I_ang, I_u)`.
2. `stereoJacobian2` and `stereoJacobian4_eq_blockDiag`: exact Fréchet derivative evaluation of
   the 4D stereographic transition `(u, v̂, X, Y) ↦ (u, v̂, X / r², -Y / r²)` on `X² + Y² ≠ 0`.
3. `sl2PolarShearConjugator2` and `precompensatedScreenDeform2`: smooth `SL(2, ℝ)` polar-frame
   screen conjugation `S(σ) = I_2 + (e^σ - 1) P_r + (e^{-σ} - 1) P_φ` satisfying
   `det S(σ) = 1`, `J_2 * S_N(σ) = S_S(σ) * J_2` across the stereographic overlap annulus,
   exact determinant preservation `det (S(σ) γ₀ S(σ)) = det γ₀` for arbitrary off-diagonal
   background screen metrics `γ₀`, and two-chart `4 × 4` metric compatibility
   `precompensatedGluedMetric4_isTwoChartS2Metric`.
4. `meridionalBackwardOrbit_abs_bound`: backward differential-inequality bound along horizon
   meridional-drift trajectories `dy/ds = η_merid(y)` (`0 ≤ s ≤ s_*`), proving that backward
   evolution from `s_*` to `0` contracts colatitude magnitude when `y * η_merid(y) ≥ 0`.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Matrix
open scoped ContDiff Topology BigOperators

namespace TruthMines.Results.TwistedVacuumC1sCollapse

open TruthMines.Core.Geometry.Lorentzian

/-! ### 1. Exact Lorentzian Index-One Signature for General `srGluedMatrix4` Metrics -/

/-- Exact positive-definiteness of a symmetric `2 × 2` matrix `γ` with `0 < γ 0 0` and
`0 < γ 0 0 * γ 1 1 - (γ 0 1) ^ 2`. -/
theorem posDef2_of_symm_pos (γ : Matrix (Fin 2) (Fin 2) ℝ)
    (hsym : γ.IsSymm) (h00 : 0 < γ 0 0) (hdet : 0 < γ 0 0 * γ 1 1 - (γ 0 1) ^ 2) :
    (∀ ξ : Fin 2 → ℝ, 0 ≤ ξ 0 * (γ 0 0 * ξ 0 + γ 0 1 * ξ 1) +
        ξ 1 * (γ 1 0 * ξ 0 + γ 1 1 * ξ 1)) ∧
    (∀ ξ : Fin 2 → ℝ,
      ξ 0 * (γ 0 0 * ξ 0 + γ 0 1 * ξ 1) + ξ 1 * (γ 1 0 * ξ 0 + γ 1 1 * ξ 1) = 0 →
      ξ 0 = 0 ∧ ξ 1 = 0) := by
  have h10 : γ 1 0 = γ 0 1 := by
    have h := congr_fun (congr_fun hsym 0) 1
    simpa [Matrix.transpose_apply] using h
  have hsq_id : ∀ ξ : Fin 2 → ℝ,
      γ 0 0 * (ξ 0 * (γ 0 0 * ξ 0 + γ 0 1 * ξ 1) + ξ 1 * (γ 1 0 * ξ 0 + γ 1 1 * ξ 1)) =
        (γ 0 0 * ξ 0 + γ 0 1 * ξ 1) ^ 2 + (γ 0 0 * γ 1 1 - (γ 0 1) ^ 2) * (ξ 1) ^ 2 := by
    intro ξ
    rw [h10]
    ring
  refine ⟨fun ξ => ?_, fun ξ hzero => ?_⟩
  · have hmul_nn :
        0 ≤ γ 0 0 * (ξ 0 * (γ 0 0 * ξ 0 + γ 0 1 * ξ 1) + ξ 1 * (γ 1 0 * ξ 0 + γ 1 1 * ξ 1)) := by
      rw [hsq_id ξ]
      exact add_nonneg (sq_nonneg _) (mul_nonneg (le_of_lt hdet) (sq_nonneg _))
    exact nonneg_of_mul_nonneg_right hmul_nn h00
  · have hmul_z :
        (γ 0 0 * ξ 0 + γ 0 1 * ξ 1) ^ 2 + (γ 0 0 * γ 1 1 - (γ 0 1) ^ 2) * (ξ 1) ^ 2 = 0 := by
      rw [← hsq_id ξ, hzero, mul_zero]
    have hξ1_sq : (ξ 1) ^ 2 = 0 := by
      nlinarith [sq_nonneg (γ 0 0 * ξ 0 + γ 0 1 * ξ 1), sq_nonneg (ξ 1)]
    have hξ1 : ξ 1 = 0 := sq_eq_zero_iff.mp hξ1_sq
    have hlin : γ 0 0 * ξ 0 = 0 := by
      rw [hξ1] at hmul_z
      have hsq0 : (γ 0 0 * ξ 0) ^ 2 = 0 := by linarith
      exact sq_eq_zero_iff.mp hsq0
    exact ⟨(mul_eq_zero.mp hlin).resolve_left (ne_of_gt h00), hξ1⟩

/-- Explicit `2 × 2` inverse entries of a symmetric `2 × 2` matrix `γ` with non-zero determinant. -/
theorem inv2_apply_of_symm (γ : Matrix (Fin 2) (Fin 2) ℝ)
    (hsym : γ.IsSymm) (hdet : γ 0 0 * γ 1 1 - (γ 0 1) ^ 2 ≠ 0) :
    let D := γ 0 0 * γ 1 1 - (γ 0 1) ^ 2
    (γ⁻¹) 0 0 = γ 1 1 / D ∧
    (γ⁻¹) 0 1 = -γ 0 1 / D ∧
    (γ⁻¹) 1 0 = -γ 0 1 / D ∧
    (γ⁻¹) 1 1 = γ 0 0 / D := by
  have h10 : γ 1 0 = γ 0 1 := by
    have h := congr_fun (congr_fun hsym 0) 1
    simpa [Matrix.transpose_apply] using h
  let B : Matrix (Fin 2) (Fin 2) ℝ := fun i j =>
    let D := γ 0 0 * γ 1 1 - (γ 0 1) ^ 2
    match i, j with
    | 0, 0 => γ 1 1 / D
    | 0, 1 => -γ 0 1 / D
    | 1, 0 => -γ 0 1 / D
    | 1, 1 => γ 0 0 / D
  have hmul : γ * B = 1 := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    have hj : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
    · dsimp [B]
      try rw [h10]
      simp only [Matrix.one_apply, Fin.isValue, zero_ne_one, one_ne_zero, ↓reduceIte]
      field_simp [hdet]
      try ring
  have hdet_mat : γ.det ≠ 0 := by
    rw [Matrix.det_fin_two, h10]
    simpa [pow_two] using hdet
  have hinv_eq : γ⁻¹ = B := by
    have hleft : γ⁻¹ * (γ * B) = γ⁻¹ * 1 := congrArg (γ⁻¹ * ·) hmul
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet_mat),
      Matrix.one_mul, Matrix.mul_one] at hleft
    exact hleft.symm
  rw [hinv_eq]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Every `srGluedMatrix4 γ b_shift I_ang I_u` over a symmetric positive-definite `2 × 2` screen
metric `γ` has Lorentzian index-one signature `(-, +, +, +)`. -/
theorem srGluedMatrix4_isLorentzian
    (γ : Matrix (Fin 2) (Fin 2) ℝ) (b_shift I_ang : Fin 2 → ℝ) (I_u : ℝ)
    (hsym : γ.IsSymm) (h00 : 0 < γ 0 0) (hdet : 0 < γ 0 0 * γ 1 1 - (γ 0 1) ^ 2) :
    IsLorentzianMatrix4 (srGluedMatrix4 γ b_shift I_ang I_u) := by
  have h10 : γ 1 0 = γ 0 1 := by
    have h := congr_fun (congr_fun hsym 0) 1
    simpa [Matrix.transpose_apply] using h
  have hdet_ne : γ 0 0 * γ 1 1 - (γ 0 1) ^ 2 ≠ 0 := ne_of_gt hdet
  obtain ⟨hi00, hi01, hi10, hi11⟩ := inv2_apply_of_symm γ hsym hdet_ne
  let A := srGluedMatrix4 γ b_shift I_ang I_u
  have hAsym : A.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, srGluedMatrix4, Matrix.transpose_apply, h10]
  let b_eff := srEffectiveShift2 γ b_shift I_ang
  let I_eff := srEffectiveLapse γ b_shift I_ang I_u
  let t : Fin 4 → ℝ := fun μ =>
    match μ with
    | 0 => 1 / 2
    | 1 => 1 / 2 - I_eff
    | 2 => (1 / 2) * b_eff 0
    | 3 => (1 / 2) * b_eff 1
  have hbilin : ∀ u w : Fin 4 → ℝ,
      dotProduct u (A.mulVec w) =
        -2 * (u 0 * (w 1 + 2 * I_eff * w 0) + (u 1 + 2 * I_eff * u 0) * w 0) +
        ((u 2 - u 0 * b_eff 0) * (γ 0 0 * (w 2 - w 0 * b_eff 0) + γ 0 1 * (w 3 - w 0 * b_eff 1)) +
         (u 3 - u 0 * b_eff 1) * (γ 1 0 * (w 2 - w 0 * b_eff 0) + γ 1 1 * (w 3 - w 0 * b_eff 1))) := by
    intro u w
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_four, Fin.isValue,
      A, srGluedMatrix4, b_eff, srEffectiveShift2, I_eff, srEffectiveLapse,
      Fin.sum_univ_two, hi00, hi01, hi10, hi11, h10]
    field_simp [hdet_ne]
    ring
  refine ⟨hAsym, t, ?_, ?_⟩
  · rw [hbilin t t]
    dsimp [t]
    ring
  · intro w htw hw_ne
    rw [hbilin t w] at htw
    have hβ : w 1 + 2 * I_eff * w 0 = -w 0 := by
      dsimp [t] at htw
      linarith
    rw [hbilin w w, hβ]
    let ξ : Fin 2 → ℝ := fun C => if C = 0 then w 2 - w 0 * b_eff 0 else w 3 - w 0 * b_eff 1
    obtain ⟨hpos_nn, hpos_eq⟩ := posDef2_of_symm_pos γ hsym h00 hdet
    have hξ_nn := hpos_nn ξ
    dsimp [ξ] at hξ_nn
    have hsum_nn :
        0 ≤ 4 * (w 0) ^ 2 +
          ((w 2 - w 0 * b_eff 0) * (γ 0 0 * (w 2 - w 0 * b_eff 0) + γ 0 1 * (w 3 - w 0 * b_eff 1)) +
           (w 3 - w 0 * b_eff 1) * (γ 1 0 * (w 2 - w 0 * b_eff 0) + γ 1 1 * (w 3 - w 0 * b_eff 1))) := by
      linarith [sq_nonneg (w 0)]
    have hrew :
        -2 * (w 0 * -w 0 + -w 0 * w 0) = 4 * (w 0) ^ 2 := by ring
    rw [hrew]
    rcases lt_or_eq_of_le hsum_nn with hlt | heq
    · exact hlt
    · exfalso
      have hw0_sq : (w 0) ^ 2 = 0 := by linarith [sq_nonneg (w 0)]
      have hw0 : w 0 = 0 := sq_eq_zero_iff.mp hw0_sq
      have hw1 : w 1 = 0 := by
        rw [hw0] at hβ
        linarith
      have hξ_z : ξ 0 * (γ 0 0 * ξ 0 + γ 0 1 * ξ 1) + ξ 1 * (γ 1 0 * ξ 0 + γ 1 1 * ξ 1) = 0 := by
        dsimp [ξ]
        linarith
      obtain ⟨hξ0, hξ1⟩ := hpos_eq ξ hξ_z
      dsimp [ξ] at hξ0 hξ1
      rw [hw0] at hξ0 hξ1
      have hw2 : w 2 = 0 := by linarith
      have hw3 : w 3 = 0 := by linarith
      apply hw_ne
      ext μ
      fin_cases μ <;> simp [hw0, hw1, hw2, hw3]

/-! ### 2. Explicit Stereographic Overlap Jacobian Calculus -/

/-- Exact `2 × 2` Jacobian matrix of `stereoInv2 (X, Y) = (X / r², -Y / r²)` on `X² + Y² ≠ 0`. -/
def stereoJacobian2 (X Y : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let r2 := X ^ 2 + Y ^ 2
  fun A B =>
    match A, B with
    | 0, 0 => (Y ^ 2 - X ^ 2) / r2 ^ 2
    | 0, 1 => (-2 * X * Y) / r2 ^ 2
    | 1, 0 => (2 * X * Y) / r2 ^ 2
    | 1, 1 => (Y ^ 2 - X ^ 2) / r2 ^ 2

/-- Block-diagonal `4 × 4` form `diag(I_2, stereoJacobian2 X Y)` of `stereoJacobian4`. -/
def stereoJacobianBlock4 (X Y : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let J2 := stereoJacobian2 X Y
  fun α μ =>
    match α, μ with
    | 0, 0 => 1
    | 1, 1 => 1
    | 2, 2 => J2 0 0
    | 2, 3 => J2 0 1
    | 3, 2 => J2 1 0
    | 3, 3 => J2 1 1
    | _, _ => 0

/-- Evaluation of `Coordinate.partialAlong basisVec4` via `HasFDerivAt`. -/
theorem partialAlong_basisVec4_of_hasFDerivAt
    {f : Vec4 → ℝ} {L : Vec4 →L[ℝ] ℝ} {x : Vec4}
    (hf : HasFDerivAt f L x) (μ : Fin 4) :
    Coordinate.partialAlong basisVec4 μ f x = L (basisVec4 μ) := by
  unfold Coordinate.partialAlong
  rw [hf.fderiv]

/-- Coordinate projection `z ↦ z i` on `Vec4` is differentiable everywhere with Fréchet derivative
`EuclideanSpace.proj i`. -/
theorem differentiableAt_vec4_coord (i : Fin 4) (x : Vec4) :
    DifferentiableAt ℝ (fun z : Vec4 => z i) x :=
  (EuclideanSpace.proj i : Vec4 →L[ℝ] ℝ).differentiableAt

/-- Directional derivative `Coordinate.partialAlong basisVec4 μ (fun z => z i) x`. -/
theorem partialAlong_vec4_coord (i μ : Fin 4) (x : Vec4) :
    Coordinate.partialAlong basisVec4 μ (fun z : Vec4 => z i) x = if i = μ then 1 else 0 := by
  unfold Coordinate.partialAlong
  change (fderiv ℝ ⇑(EuclideanSpace.proj i : Vec4 →L[ℝ] ℝ) x) (basisVec4 μ) =
    if i = μ then 1 else 0
  rw [(EuclideanSpace.proj i : Vec4 →L[ℝ] ℝ).hasFDerivAt.fderiv]
  change (PiLp.single 2 μ (1 : ℝ) : Vec4) i = if i = μ then 1 else 0
  simp [PiLp.single_apply]

theorem partialAlong_vec4_add {f g : Vec4 → ℝ} {x : Vec4}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (μ : Fin 4) :
    Coordinate.partialAlong basisVec4 μ (fun z => f z + g z) x =
      Coordinate.partialAlong basisVec4 μ f x + Coordinate.partialAlong basisVec4 μ g x := by
  unfold Coordinate.partialAlong
  rw [(hf.hasFDerivAt.fun_add hg.hasFDerivAt).fderiv]
  rfl

theorem partialAlong_vec4_neg {f : Vec4 → ℝ} {x : Vec4}
    (hf : DifferentiableAt ℝ f x) (μ : Fin 4) :
    Coordinate.partialAlong basisVec4 μ (fun z => -f z) x =
      -Coordinate.partialAlong basisVec4 μ f x := by
  unfold Coordinate.partialAlong
  rw [hf.hasFDerivAt.fun_neg.fderiv]
  rfl

theorem partialAlong_vec4_mul {f g : Vec4 → ℝ} {x : Vec4}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (μ : Fin 4) :
    Coordinate.partialAlong basisVec4 μ (fun z => f z * g z) x =
      f x * Coordinate.partialAlong basisVec4 μ g x +
        g x * Coordinate.partialAlong basisVec4 μ f x := by
  unfold Coordinate.partialAlong
  rw [(hf.hasFDerivAt.fun_mul hg.hasFDerivAt).fderiv]
  simp

theorem partialAlong_vec4_inv {f : Vec4 → ℝ} {x : Vec4}
    (hf : DifferentiableAt ℝ f x) (hne : f x ≠ 0) (μ : Fin 4) :
    Coordinate.partialAlong basisVec4 μ (fun z => (f z)⁻¹) x =
      -(Coordinate.partialAlong basisVec4 μ f x) / (f x) ^ 2 := by
  unfold Coordinate.partialAlong
  have hcomp := (hasDerivAt_inv hne).comp_hasFDerivAt x hf.hasFDerivAt
  have hfun : ((fun t : ℝ => t⁻¹) ∘ f) = (fun z => (f z)⁻¹) := rfl
  rw [← hfun, hcomp.fderiv]
  simp [div_eq_mul_inv, mul_comm]

/-- Exact evaluation of `stereoJacobian4 x = stereoJacobianBlock4 (x 2) (x 3)` whenever
`(x 2) ^ 2 + (x 3) ^ 2 ≠ 0` (in particular on `inStereoAnnulus2 (x 2) (x 3)`). -/
theorem stereoJacobian4_eq_block (x : Vec4) (hr : x 2 ^ 2 + x 3 ^ 2 ≠ 0) :
    stereoJacobian4 x = stereoJacobianBlock4 (x 2) (x 3) := by
  have hd2 := differentiableAt_vec4_coord 2 x
  have hd3 := differentiableAt_vec4_coord 3 x
  have hdr2 : DifferentiableAt ℝ (fun z : Vec4 => z 2 * z 2 + z 3 * z 3) x :=
    (hd2.fun_mul hd2).fun_add (hd3.fun_mul hd3)
  have hrinv : DifferentiableAt ℝ (fun z : Vec4 => (z 2 * z 2 + z 3 * z 3)⁻¹) x :=
    hdr2.inv (by simpa [pow_two] using hr)
  have hpr2 : ∀ μ : Fin 4,
      Coordinate.partialAlong basisVec4 μ (fun z : Vec4 => z 2 * z 2 + z 3 * z 3) x =
        2 * x 2 * (if (2 : Fin 4) = μ then 1 else 0) +
        2 * x 3 * (if (3 : Fin 4) = μ then 1 else 0) := by
    intro μ
    rw [partialAlong_vec4_add (hd2.fun_mul hd2) (hd3.fun_mul hd3),
      partialAlong_vec4_mul hd2 hd2, partialAlong_vec4_mul hd3 hd3,
      partialAlong_vec4_coord, partialAlong_vec4_coord]
    ring
  ext α μ
  unfold stereoJacobian4
  have hα : α = 0 ∨ α = 1 ∨ α = 2 ∨ α = 3 := by fin_cases α <;> simp
  have hμ : μ = 0 ∨ μ = 1 ∨ μ = 2 ∨ μ = 3 := by fin_cases μ <;> simp
  rcases hα with rfl | rfl | rfl | rfl
  · have hfn : (fun z : Vec4 => stereoTransition4 z 0) = (fun z : Vec4 => z 0) := by
      ext z; simp [stereoTransition4, coord4]
    rw [hfn, partialAlong_vec4_coord]
    rcases hμ with rfl | rfl | rfl | rfl <;> simp [stereoJacobianBlock4]
  · have hfn : (fun z : Vec4 => stereoTransition4 z 1) = (fun z : Vec4 => z 1) := by
      ext z; simp [stereoTransition4, coord4]
    rw [hfn, partialAlong_vec4_coord]
    rcases hμ with rfl | rfl | rfl | rfl <;> simp [stereoJacobianBlock4]
  · have hfn : (fun z : Vec4 => stereoTransition4 z 2) =
        (fun z : Vec4 => z 2 * (z 2 * z 2 + z 3 * z 3)⁻¹) := by
      ext z; simp [stereoTransition4, stereoInv2, coord4, pow_two, div_eq_mul_inv]
    rw [hfn, partialAlong_vec4_mul hd2 hrinv,
      partialAlong_vec4_inv hdr2 (by simpa [pow_two] using hr),
      hpr2, partialAlong_vec4_coord]
    have hr' : x 2 * x 2 + x 3 * x 3 ≠ 0 := by simpa [pow_two] using hr
    rcases hμ with rfl | rfl | rfl | rfl <;>
    · simp [stereoJacobianBlock4, stereoJacobian2, pow_two]
      try field_simp [hr']
      try ring
  · have hfn : (fun z : Vec4 => stereoTransition4 z 3) =
        (fun z : Vec4 => (-z 3) * (z 2 * z 2 + z 3 * z 3)⁻¹) := by
      ext z; simp [stereoTransition4, stereoInv2, coord4, pow_two, div_eq_mul_inv]
    rw [hfn, partialAlong_vec4_mul hd3.fun_neg hrinv,
      partialAlong_vec4_neg hd3,
      partialAlong_vec4_inv hdr2 (by simpa [pow_two] using hr),
      hpr2, partialAlong_vec4_coord]
    have hr' : x 2 * x 2 + x 3 * x 3 ≠ 0 := by simpa [pow_two] using hr
    rcases hμ with rfl | rfl | rfl | rfl <;>
    · simp [stereoJacobianBlock4, stereoJacobian2, pow_two]
      try field_simp [hr']
      try ring

/-! ### 3. Two-Chart `SL(2, ℝ)` Polar Screen Conjugation and Exact Determinant Preservation -/

/-- Smooth `SL(2, ℝ)` radial/azimuthal screen conjugator
`S(σ, X, Y) = I_2 + (e^σ - 1) P_r(X, Y) + (e^{-σ} - 1) P_φ(X, Y)`:
equals `I_2` whenever `σ = 0` (including at the pole `(X, Y) = (0, 0)` because `(0 : ℝ) / 0 = 0`),
is symmetric positive-definite with determinant `1` whenever `X² + Y² ≠ 0` or `σ = 0`, and
intertwines `stereoJacobian2` across the stereographic overlap annulus `1/4 < X² + Y² < 4`. -/
def sl2PolarShearConjugator2 (σ X Y : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let r2 := X ^ 2 + Y ^ 2
  let cr := (Real.exp σ - 1) / r2
  let cp := (Real.exp (-σ) - 1) / r2
  fun A B =>
    match A, B with
    | 0, 0 => 1 + cr * X ^ 2 + cp * Y ^ 2
    | 0, 1 => (cr - cp) * X * Y
    | 1, 0 => (cr - cp) * X * Y
    | 1, 1 => 1 + cr * Y ^ 2 + cp * X ^ 2

@[simp]
theorem sl2PolarShearConjugator2_zero (X Y : ℝ) :
    sl2PolarShearConjugator2 0 X Y = 1 := by
  ext A B
  fin_cases A <;> fin_cases B <;> simp [sl2PolarShearConjugator2]

theorem sl2PolarShearConjugator2_isSymm (σ X Y : ℝ) :
    (sl2PolarShearConjugator2 σ X Y).IsSymm := by
  ext A B
  fin_cases A <;> fin_cases B <;> simp [sl2PolarShearConjugator2, Matrix.transpose_apply]

theorem sl2PolarShearConjugator2_det_eq_one (σ X Y : ℝ)
    (h : σ = 0 ∨ X ^ 2 + Y ^ 2 ≠ 0) :
    let S := sl2PolarShearConjugator2 σ X Y
    S 0 0 * S 1 1 - (S 0 1) ^ 2 = 1 := by
  rcases h with rfl | hr
  · simp [sl2PolarShearConjugator2]
  · dsimp only [sl2PolarShearConjugator2]
    have hexp : Real.exp σ * Real.exp (-σ) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    field_simp [hr]
    linear_combination (X ^ 2 + Y ^ 2) ^ 2 * hexp

theorem sl2PolarShearConjugator2_mul_neg (σ X Y : ℝ)
    (h : σ = 0 ∨ X ^ 2 + Y ^ 2 ≠ 0) :
    sl2PolarShearConjugator2 σ X Y * sl2PolarShearConjugator2 (-σ) X Y = 1 := by
  rcases h with rfl | hr
  · simp
  · have hexp : Real.exp σ * Real.exp (-σ) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    ext A B
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    have hA : A = 0 ∨ A = 1 := by fin_cases A <;> simp
    have hB : B = 0 ∨ B = 1 := by fin_cases B <;> simp
    rcases hA with rfl | rfl <;> rcases hB with rfl | rfl <;>
    · dsimp only [sl2PolarShearConjugator2]
      simp only [neg_neg, Matrix.one_apply, Fin.isValue, zero_ne_one, one_ne_zero, ↓reduceIte]
      field_simp [hr]
      first
      | linear_combination (X ^ 4 + X ^ 2 * Y ^ 2) * hexp + Y ^ 2 * (X ^ 2 + Y ^ 2) * hexp
      | linear_combination (Y ^ 4 + X ^ 2 * Y ^ 2) * hexp + X ^ 2 * (X ^ 2 + Y ^ 2) * hexp
      | ring

/-- Exact `(1, 1)`-tensor intertwining identity `J_2(X, Y) * S(σ, X, Y) = S(σ, X', Y') * J_2(X, Y)`
across `S² \ {N, S}` (`X² + Y² ≠ 0`). -/
theorem sl2PolarShearConjugator2_intertwine_stereo (σ X Y : ℝ)
    (hr : X ^ 2 + Y ^ 2 ≠ 0) :
    let p := stereoInv2 X Y
    stereoJacobian2 X Y * sl2PolarShearConjugator2 σ X Y =
      sl2PolarShearConjugator2 σ p.1 p.2 * stereoJacobian2 X Y := by
  dsimp only [stereoInv2]
  have hrp : (X / (X ^ 2 + Y ^ 2)) ^ 2 + (-Y / (X ^ 2 + Y ^ 2)) ^ 2 ≠ 0 := by
    have hcalc : (X / (X ^ 2 + Y ^ 2)) ^ 2 + (-Y / (X ^ 2 + Y ^ 2)) ^ 2 = 1 / (X ^ 2 + Y ^ 2) := by
      field_simp [hr]
    rw [hcalc]
    exact one_div_ne_zero hr
  ext A B
  rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  fin_cases A <;> fin_cases B <;>
  · dsimp only [stereoJacobian2, sl2PolarShearConjugator2]
    field_simp [hr, hrp]
    try ring

/-- Determinant-preserving `SL(2, ℝ)` screen metric deformation `γ_f = S(σ) * γ₀ * S(σ)`. -/
def precompensatedScreenDeform2 (γ₀ : Matrix (Fin 2) (Fin 2) ℝ) (σ X Y : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  let S := sl2PolarShearConjugator2 σ X Y
  S * γ₀ * S

/-- Exact determinant preservation `det (precompensatedScreenDeform2 γ₀ σ X Y) = det γ₀` and
preservation of symmetry + strict positive-definiteness for arbitrary off-diagonal `γ₀`. -/
theorem precompensatedScreenDeform2_det_and_pos
    (γ₀ : Matrix (Fin 2) (Fin 2) ℝ) (σ X Y : ℝ)
    (hσ : σ = 0 ∨ X ^ 2 + Y ^ 2 ≠ 0)
    (hsym : γ₀.IsSymm) (h00 : 0 < γ₀ 0 0) (hdet : 0 < γ₀ 0 0 * γ₀ 1 1 - (γ₀ 0 1) ^ 2) :
    let γ_f := precompensatedScreenDeform2 γ₀ σ X Y
    γ_f.IsSymm ∧
    γ_f 0 0 * γ_f 1 1 - (γ_f 0 1) ^ 2 = γ₀ 0 0 * γ₀ 1 1 - (γ₀ 0 1) ^ 2 ∧
    0 < γ_f 0 0 ∧
    0 < γ_f 0 0 * γ_f 1 1 - (γ_f 0 1) ^ 2 := by
  have h10 : γ₀ 1 0 = γ₀ 0 1 := by
    have h := congr_fun (congr_fun hsym 0) 1
    simpa [Matrix.transpose_apply] using h
  let S := sl2PolarShearConjugator2 σ X Y
  have hS_sym : S.IsSymm := sl2PolarShearConjugator2_isSymm σ X Y
  have hS10 : S 1 0 = S 0 1 := by
    have h := congr_fun (congr_fun hS_sym 0) 1
    simpa [Matrix.transpose_apply] using h
  have hS_det : S 0 0 * S 1 1 - (S 0 1) ^ 2 = 1 := sl2PolarShearConjugator2_det_eq_one σ X Y hσ
  have hγf_sym : (precompensatedScreenDeform2 γ₀ σ X Y).IsSymm := by
    dsimp [precompensatedScreenDeform2]
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, hS_sym.eq, hsym.eq, Matrix.mul_assoc]
  have hγf10 : precompensatedScreenDeform2 γ₀ σ X Y 1 0 = precompensatedScreenDeform2 γ₀ σ X Y 0 1 := by
    have h := congr_fun (congr_fun hγf_sym 0) 1
    simpa [Matrix.transpose_apply] using h
  have hdet_eq :
      precompensatedScreenDeform2 γ₀ σ X Y 0 0 * precompensatedScreenDeform2 γ₀ σ X Y 1 1 -
        (precompensatedScreenDeform2 γ₀ σ X Y 0 1) ^ 2 =
      γ₀ 0 0 * γ₀ 1 1 - (γ₀ 0 1) ^ 2 := by
    have hm : (S * γ₀ * S).det = S.det * γ₀.det * S.det := by
      rw [Matrix.det_mul, Matrix.det_mul]
    have hSd : S.det = 1 := by
      rw [Matrix.det_fin_two, hS10]
      linarith
    have hγf_d : (precompensatedScreenDeform2 γ₀ σ X Y).det = γ₀.det := by
      dsimp [precompensatedScreenDeform2]
      rw [hm, hSd]
      ring
    rw [Matrix.det_fin_two, Matrix.det_fin_two, hγf10, h10] at hγf_d
    linarith
  have h00_pos : 0 < precompensatedScreenDeform2 γ₀ σ X Y 0 0 := by
    obtain ⟨hpos_nn, hpos_eq⟩ := posDef2_of_symm_pos γ₀ hsym h00 hdet
    let ξ : Fin 2 → ℝ := fun C => if C = 0 then S 0 0 else S 1 0
    have hval :
        precompensatedScreenDeform2 γ₀ σ X Y 0 0 =
          ξ 0 * (γ₀ 0 0 * ξ 0 + γ₀ 0 1 * ξ 1) + ξ 1 * (γ₀ 1 0 * ξ 0 + γ₀ 1 1 * ξ 1) := by
      dsimp [precompensatedScreenDeform2, ξ]
      change (S * γ₀ * S) 0 0 = _
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, hS10]
      ring
    rw [hval]
    rcases lt_or_eq_of_le (hpos_nn ξ) with hlt | heq
    · exact hlt
    · exfalso
      obtain ⟨h0, h1⟩ := hpos_eq ξ heq.symm
      dsimp [ξ] at h0 h1
      rw [hS10] at h1
      rw [h0, h1] at hS_det
      norm_num at hS_det
  exact ⟨hγf_sym, hdet_eq, h00_pos, by linarith⟩

/-- `replaceScreenBlock4` on any `srGluedMatrix4` over a symmetric `γ₀` rewrites identically as an
`srGluedMatrix4` with zero shift and effective angular/retarded lapse `(I_ang', I_u')`. -/
theorem replaceScreenBlock4_eq_srGluedMatrix4
    (γ₀ γ_f : Matrix (Fin 2) (Fin 2) ℝ) (b_shift I_ang : Fin 2 → ℝ) (I_u : ℝ) :
    let G := srGluedMatrix4 γ₀ b_shift I_ang I_u
    replaceScreenBlock4 G γ_f =
      srGluedMatrix4 γ_f (fun _ => 0)
        (fun A => (-1 / 4 : ℝ) * G 0 (if A = 0 then 2 else 3))
        ((-1 / 8 : ℝ) * G 0 0) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
  · simp [replaceScreenBlock4, srGluedMatrix4]
    try ring

/-- Two-chart `4 × 4` glued metric obtained from `bg.metric` by replacing only its `2 × 2` screen
block `{2, 3} × {2, 3}` with `precompensatedScreenDeform2 (bg.g_ang b x) (σ b x) (x 2) (x 3)`. -/
def precompensatedGluedMetric4
    {N_bg : ℕ} {γ_SR C_hor c_twist c_drift : ℝ}
    (bg : TwistedSRGluedCollar4 N_bg γ_SR C_hor c_twist c_drift)
    (σ : Bool → Vec4 → ℝ) : TwoChartSym2Field4 :=
  fun b x =>
    replaceScreenBlock4 (bg.metric b x)
      (precompensatedScreenDeform2 (bg.g_ang b x) (σ b x) (x 2) (x 3))

/-- Whenever `σ` vanishes at `(X, Y) = (0, 0)` and is chart-invariant across the stereographic
overlap annulus (`σ false x = σ true (stereoTransition4 x)`), `precompensatedGluedMetric4 bg σ` is
a valid `IsTwoChartS2MetricOn4 bg.domainUV` preserving `det γ_f = det bg.g_ang` everywhere. -/
theorem precompensatedGluedMetric4_isTwoChartS2Metric
    {N_bg : ℕ} {γ_SR C_hor c_twist c_drift : ℝ}
    (bg : TwistedSRGluedCollar4 N_bg γ_SR C_hor c_twist c_drift)
    (σ : Bool → Vec4 → ℝ)
    (hσ_pole : ∀ (b : Bool), ∀ x ∈ chartDomain4 bg.domainUV,
      x 2 ^ 2 + x 3 ^ 2 = 0 → σ b x = 0)
    (hσ_glue : ∀ x : Vec4, (x 0, x 1) ∈ bg.domainUV → inStereoAnnulus2 (x 2) (x 3) →
      σ false x = σ true (stereoTransition4 x)) :
    IsTwoChartS2MetricOn4 bg.domainUV (precompensatedGluedMetric4 bg σ) := by
  refine ⟨fun b x hx => ?_, fun x hx_uv hann => ?_⟩
  · have hor : σ b x = 0 ∨ x 2 ^ 2 + x 3 ^ 2 ≠ 0 := by
      by_cases hz : x 2 ^ 2 + x 3 ^ 2 = 0
      · exact Or.inl (hσ_pole b x hx hz)
      · exact Or.inr hz
    obtain ⟨h0sym, h0pos, h0det⟩ := bg.h_ang_symm_pos b x hx
    obtain ⟨hfsym, _, hfpos, hfdet⟩ :=
      precompensatedScreenDeform2_det_and_pos (bg.g_ang b x) (σ b x) (x 2) (x 3) hor h0sym h0pos h0det
    dsimp [precompensatedGluedMetric4, TwistedSRGluedCollar4.metric]
    rw [replaceScreenBlock4_eq_srGluedMatrix4]
    exact srGluedMatrix4_isLorentzian _ _ _ _ hfsym hfpos hfdet
  · have hr : x 2 ^ 2 + x 3 ^ 2 ≠ 0 := by
      unfold inStereoAnnulus2 at hann
      linarith
    have hJ : stereoJacobian4 x = stereoJacobianBlock4 (x 2) (x 3) :=
      stereoJacobian4_eq_block x hr
    have hbg_glue := bg.h_two_chart.2 x hx_uv hann
    rw [hJ] at hbg_glue ⊢
    let J2 := stereoJacobian2 (x 2) (x 3)
    let x' := stereoTransition4 x
    have hx'_coords : x' 2 = (stereoInv2 (x 2) (x 3)).1 ∧ x' 3 = (stereoInv2 (x 2) (x 3)).2 := by
      simp [x', stereoTransition4, coord4]
    have hσ_eq : σ false x = σ true x' := hσ_glue x hx_uv hann
    have hint : J2 * sl2PolarShearConjugator2 (σ true x') (x 2) (x 3) =
        sl2PolarShearConjugator2 (σ true x') (x' 2) (x' 3) * J2 := by
      rw [hx'_coords.1, hx'_coords.2]
      exact sl2PolarShearConjugator2_intertwine_stereo (σ true x') (x 2) (x 3) hr
    have hint_T :
        sl2PolarShearConjugator2 (σ true x') (x 2) (x 3) * J2.transpose =
          J2.transpose * sl2PolarShearConjugator2 (σ true x') (x' 2) (x' 3) := by
      have hT := congrArg Matrix.transpose hint
      rw [Matrix.transpose_mul, Matrix.transpose_mul,
        (sl2PolarShearConjugator2_isSymm (σ true x') (x 2) (x 3)).eq,
        (sl2PolarShearConjugator2_isSymm (σ true x') (x' 2) (x' 3)).eq] at hT
      exact hT
    have hg22 := congr_fun (congr_fun hbg_glue 2) 2
    have hg23 := congr_fun (congr_fun hbg_glue 2) 3
    have hg32 := congr_fun (congr_fun hbg_glue 3) 2
    have hg33 := congr_fun (congr_fun hbg_glue 3) 3
    have hscreen_bg : bg.g_ang false x = J2.transpose * bg.g_ang true x' * J2 := by
      ext A B
      fin_cases A <;> fin_cases B
      · simpa [Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two,
          stereoJacobianBlock4, TwistedSRGluedCollar4.metric, srGluedMatrix4, J2, x'] using hg22
      · simpa [Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two,
          stereoJacobianBlock4, TwistedSRGluedCollar4.metric, srGluedMatrix4, J2, x'] using hg23
      · simpa [Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two,
          stereoJacobianBlock4, TwistedSRGluedCollar4.metric, srGluedMatrix4, J2, x'] using hg32
      · simpa [Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two,
          stereoJacobianBlock4, TwistedSRGluedCollar4.metric, srGluedMatrix4, J2, x'] using hg33
    have hscreen_def :
        precompensatedScreenDeform2 (bg.g_ang false x) (σ false x) (x 2) (x 3) =
          J2.transpose *
            precompensatedScreenDeform2 (bg.g_ang true x') (σ true x') (x' 2) (x' 3) * J2 := by
      dsimp [precompensatedScreenDeform2]
      rw [hσ_eq, hscreen_bg]
      calc sl2PolarShearConjugator2 (σ true x') (x 2) (x 3) *
            (J2.transpose * bg.g_ang true x' * J2) *
            sl2PolarShearConjugator2 (σ true x') (x 2) (x 3)
          = (sl2PolarShearConjugator2 (σ true x') (x 2) (x 3) * J2.transpose) *
            bg.g_ang true x' *
            (J2 * sl2PolarShearConjugator2 (σ true x') (x 2) (x 3)) := by
              simp only [Matrix.mul_assoc]
        _ = (J2.transpose * sl2PolarShearConjugator2 (σ true x') (x' 2) (x' 3)) *
            bg.g_ang true x' *
            (sl2PolarShearConjugator2 (σ true x') (x' 2) (x' 3) * J2) := by
              rw [hint_T, hint]
        _ = J2.transpose *
            (sl2PolarShearConjugator2 (σ true x') (x' 2) (x' 3) * bg.g_ang true x' *
              sl2PolarShearConjugator2 (σ true x') (x' 2) (x' 3)) * J2 := by
              simp only [Matrix.mul_assoc]
    ext i j
    have hij_bg := congr_fun (congr_fun hbg_glue i) j
    fin_cases i <;> fin_cases j
    · simpa [precompensatedGluedMetric4, TwistedSRGluedCollar4.metric, replaceScreenBlock4,
        stereoJacobianBlock4, Matrix.mul_apply, Fin.sum_univ_four] using hij_bg
    · simpa [precompensatedGluedMetric4, TwistedSRGluedCollar4.metric, replaceScreenBlock4,
        stereoJacobianBlock4, Matrix.mul_apply, Fin.sum_univ_four] using hij_bg
    · simpa [precompensatedGluedMetric4, TwistedSRGluedCollar4.metric, replaceScreenBlock4,
        stereoJacobianBlock4, Matrix.mul_apply, Fin.sum_univ_four] using hij_bg
    · simpa [precompensatedGluedMetric4, TwistedSRGluedCollar4.metric, replaceScreenBlock4,
        stereoJacobianBlock4, Matrix.mul_apply, Fin.sum_univ_four] using hij_bg
    · simpa [precompensatedGluedMetric4, TwistedSRGluedCollar4.metric, replaceScreenBlock4,
        stereoJacobianBlock4, Matrix.mul_apply, Fin.sum_univ_four] using hij_bg
    · simpa [precompensatedGluedMetric4, TwistedSRGluedCollar4.metric, replaceScreenBlock4,
        stereoJacobianBlock4, Matrix.mul_apply, Fin.sum_univ_four] using hij_bg
    · simpa [precompensatedGluedMetric4, TwistedSRGluedCollar4.metric, replaceScreenBlock4,
        stereoJacobianBlock4, Matrix.mul_apply, Fin.sum_univ_four] using hij_bg
    · simpa [precompensatedGluedMetric4, TwistedSRGluedCollar4.metric, replaceScreenBlock4,
        stereoJacobianBlock4, Matrix.mul_apply, Fin.sum_univ_four] using hij_bg
    · simpa [precompensatedGluedMetric4, TwistedSRGluedCollar4.metric, replaceScreenBlock4,
        stereoJacobianBlock4, Matrix.mul_apply, Fin.sum_univ_four] using hij_bg
    · simpa [precompensatedGluedMetric4, TwistedSRGluedCollar4.metric, replaceScreenBlock4,
        stereoJacobianBlock4, Matrix.mul_apply, Fin.sum_univ_four] using hij_bg
    · have h00 := congr_fun (congr_fun hscreen_def 0) 0
      simpa [precompensatedGluedMetric4, replaceScreenBlock4, stereoJacobianBlock4,
        Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two, J2, x'] using h00
    · have h01 := congr_fun (congr_fun hscreen_def 0) 1
      simpa [precompensatedGluedMetric4, replaceScreenBlock4, stereoJacobianBlock4,
        Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two, J2, x'] using h01
    · simpa [precompensatedGluedMetric4, TwistedSRGluedCollar4.metric, replaceScreenBlock4,
        stereoJacobianBlock4, Matrix.mul_apply, Fin.sum_univ_four] using hij_bg
    · simpa [precompensatedGluedMetric4, TwistedSRGluedCollar4.metric, replaceScreenBlock4,
        stereoJacobianBlock4, Matrix.mul_apply, Fin.sum_univ_four] using hij_bg
    · have h10 := congr_fun (congr_fun hscreen_def 1) 0
      simpa [precompensatedGluedMetric4, replaceScreenBlock4, stereoJacobianBlock4,
        Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two, J2, x'] using h10
    · have h11 := congr_fun (congr_fun hscreen_def 1) 1
      simpa [precompensatedGluedMetric4, replaceScreenBlock4, stereoJacobianBlock4,
        Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two, J2, x'] using h11

/-! ### 4. Backward Meridional-Drift Difference Contraction -/

/-- Exact backward Grönwall derivative inequality for two trajectories `γ₁, γ₂` of `η_merid`:
whenever `(γ₁ s - γ₂ s) * (η_merid (γ₁ s) - η_merid (γ₂ s)) ≤ ν_eq * (γ₁ s - γ₂ s) ^ 2`
(which holds by the mean value theorem whenever `deriv η_merid ≤ ν_eq`), the weighted squared
separation `exp(-2 * ν_eq * s) * (γ₁ s - γ₂ s) ^ 2` has non-positive derivative `≤ 0` forward in
`s` (hence expands by at most `exp(ν_eq * s_*) = (-u_star)^{-ν_eq}` forward and contracts backward). -/
theorem meridionalDrift_weightedSqDiff_deriv_nonpos
    (γ₁ γ₂ η_merid : ℝ → ℝ) (ν_eq s : ℝ) (I : Set ℝ)
    (h1 : HasDerivWithinAt γ₁ (η_merid (γ₁ s)) I s)
    (h2 : HasDerivWithinAt γ₂ (η_merid (γ₂ s)) I s)
    (hmon : (γ₁ s - γ₂ s) * (η_merid (γ₁ s) - η_merid (γ₂ s)) ≤ ν_eq * (γ₁ s - γ₂ s) ^ 2) :
    ∃ d : ℝ,
      HasDerivWithinAt (fun t => Real.exp (-2 * ν_eq * t) * (γ₁ t - γ₂ t) ^ 2) d I s ∧
      d ≤ 0 := by
  have hexp :
      HasDerivWithinAt (fun t => Real.exp (-2 * ν_eq * t))
        (-2 * ν_eq * Real.exp (-2 * ν_eq * s)) I s := by
    simpa [mul_comm] using ((hasDerivWithinAt_id s I).const_mul (-2 * ν_eq)).exp
  have hdiff : HasDerivWithinAt (fun t => γ₁ t - γ₂ t) (η_merid (γ₁ s) - η_merid (γ₂ s)) I s :=
    h1.sub h2
  have hsq :
      HasDerivWithinAt (fun t => (γ₁ t - γ₂ t) ^ 2)
        (2 * (γ₁ s - γ₂ s) * (η_merid (γ₁ s) - η_merid (γ₂ s))) I s := by
    have hm := hdiff.mul hdiff
    simp only [← pow_two] at hm
    convert hm using 1
    ring
  refine ⟨(-2 * ν_eq * Real.exp (-2 * ν_eq * s)) * (γ₁ s - γ₂ s) ^ 2 +
      Real.exp (-2 * ν_eq * s) * (2 * (γ₁ s - γ₂ s) * (η_merid (γ₁ s) - η_merid (γ₂ s))),
    hexp.mul hsq, ?_⟩
  have hexp_pos : 0 < Real.exp (-2 * ν_eq * s) := Real.exp_pos _
  nlinarith

end TruthMines.Results.TwistedVacuumC1sCollapse
