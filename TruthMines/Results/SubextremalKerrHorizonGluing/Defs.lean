module

public import TruthMines.Results.SubextremalKerrHorizonGluing.Statement

public import TruthMines.BlackHoleUniqueness.PolarCharts4

/-!
# Kerr coordinate identities

Use the public bridge and matching predicates directly. The polar-data representation
below is definitionally equal to the explicit metric in the specification.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix Real Set
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing

open TruthMines.BlackHoleUniqueness

/-! ### 1. Levi-Civita covariant derivative of 4D Ricci curvature and two-chart `S²` coverage -/

/-- Levi-Civita covariant derivative `(∇_α Ric)_{μν}(x)` of the 4D Ricci tensor `ricci4 g`.
Along an outgoing null hypersurface `{u = 0}` in double-null gauge, vanishing of `ricci4 g` and
`covDerivRicci4 g` encodes both the 10-component tangential/transversal 4D Einstein vacuum null
structure equations and the incoming null Bianchi transport equation `D̂(Ω⁻² α_bar)`. -/
def covDerivRicci4 (g : Sym2Field4) (x : Vec4) (α μ ν : Fin 4) : ℝ :=
  pderiv4 α (fun z => ricci4 g z μ ν) x -
    (∑ lam : Fin 4, christoffel4 g x lam α μ * ricci4 g x lam ν) -
    (∑ lam : Fin 4, christoffel4 g x lam α ν * ricci4 g x μ lam)

/-- Half-turn rotation `R_π : (x₀, x₁, X, Y) ↦ (x₀, x₁, -X, -Y)` (`φ ↦ φ + π`) about the axis
in North and South stereographic charts. -/
def halfTurnPolar4 (z : Vec4) : Vec4 :=
  mkVec4 (z 0) (z 1) (-z 2) (-z 3)

@[simp] lemma halfTurnPolar4_involutive (z : Vec4) :
    halfTurnPolar4 (halfTurnPolar4 z) = z := by
  ext i; fin_cases i <;> simp [halfTurnPolar4]

/-- The two stereographic open disks `{X² + Y² < 4}` cover `S²` completely with wide equatorial
annulus overlap `{1/4 < X² + Y² < 4}` preserved by `stereoTransition4`. -/
lemma stereoDisk4_cover_and_overlap (z : Vec4) :
    ((z 2) ^ 2 + (z 3) ^ 2 < 4 ∨
      ((z 2) ^ 2 + (z 3) ^ 2 ≠ 0 ∧
        (stereoTransition4 z 2) ^ 2 + (stereoTransition4 z 3) ^ 2 < 4)) ∧
    ((1 / 4 : ℝ) < (z 2) ^ 2 + (z 3) ^ 2 ∧ (z 2) ^ 2 + (z 3) ^ 2 < 4 →
      (1 / 4 : ℝ) < (stereoTransition4 z 2) ^ 2 + (stereoTransition4 z 3) ^ 2 ∧
      (stereoTransition4 z 2) ^ 2 + (stereoTransition4 z 3) ^ 2 < 4) := by
  set ρ2 := (z 2) ^ 2 + (z 3) ^ 2
  have hnorm : ρ2 ≠ 0 →
      (stereoTransition4 z 2) ^ 2 + (stereoTransition4 z 3) ^ 2 = 1 / ρ2 := by
    intro hne
    simp only [stereoTransition4, mkVec4_two, mkVec4_three]
    dsimp [ρ2] at hne ⊢
    field_simp [hne]
  refine ⟨?_, ?_⟩
  · by_cases hlt : ρ2 < 4
    · exact Or.inl hlt
    · have hge : 4 ≤ ρ2 := not_lt.mp hlt
      have hpos : 0 < ρ2 := by linarith
      have hne : ρ2 ≠ 0 := ne_of_gt hpos
      refine Or.inr ⟨hne, ?_⟩
      rw [hnorm hne, div_lt_iff₀ hpos]
      linarith
  · rintro ⟨hlow, hhigh⟩
    have hpos : 0 < ρ2 := by linarith
    have hne : ρ2 ≠ 0 := ne_of_gt hpos
    rw [hnorm hne]
    refine ⟨?_, ?_⟩
    · rw [lt_div_iff₀ hpos]; linarith
    · rw [div_lt_iff₀ hpos]; linarith

/-! ### 2. Subextremal Kerr event-horizon parameters and global two-chart polar metric -/

/-- Kerr outer event-horizon radius `r_+(M, a) = M + √(M² - a²)`. -/
def kerrOuterHorizonRadius (M a : ℝ) : ℝ :=
  M + Real.sqrt (M ^ 2 - a ^ 2)

/-- Kerr horizon angular velocity `Ω_ℋ(M, a) = a / (2 M r_+(M, a))`. -/
def kerrHorizonAngularVelocity (M a : ℝ) : ℝ :=
  a / (2 * M * kerrOuterHorizonRadius M a)

/-- Kerr event-horizon surface gravity `κ_ℋ(M, a) = √(M² - a²) / (2 M r_+(M, a))`. -/
def kerrSurfaceGravity (M a : ℝ) : ℝ :=
  Real.sqrt (M ^ 2 - a ^ 2) / (2 * M * kerrOuterHorizonRadius M a)

/-- Kerr polynomial `Σ(a, r, y) = r² + a² y²`. -/
def kerrSigma (a r y : ℝ) : ℝ :=
  r ^ 2 + a ^ 2 * y ^ 2

/-- Kerr horizon function `Δ(M, a, r) = r² - 2 M r + a²`. -/
def kerrDelta (M a r : ℝ) : ℝ :=
  r ^ 2 - 2 * M * r + a ^ 2

lemma kerrOuterHorizonRadius_pos {M a : ℝ} (hM : 0 < M) :
    0 < kerrOuterHorizonRadius M a := by
  unfold kerrOuterHorizonRadius
  linarith [Real.sqrt_nonneg (M ^ 2 - a ^ 2)]

lemma kerrDelta_outerHorizonRadius {M a : ℝ} (ha : |a| ≤ M) :
    kerrDelta M a (kerrOuterHorizonRadius M a) = 0 := by
  have hM0 : 0 ≤ M := le_trans (abs_nonneg a) ha
  have hsub : 0 ≤ M ^ 2 - a ^ 2 := by
    rw [sub_nonneg]; exact sq_le_sq.mpr (by rwa [abs_of_nonneg hM0])
  unfold kerrDelta kerrOuterHorizonRadius
  have hsq : (Real.sqrt (M ^ 2 - a ^ 2)) ^ 2 = M ^ 2 - a ^ 2 := Real.sq_sqrt hsub
  nlinarith [hsq]

lemma kerrSurfaceGravity_pos {M a : ℝ} (hM : 0 < M) (ha : |a| < M) :
    0 < kerrSurfaceGravity M a := by
  have hM0 : 0 ≤ M := le_of_lt hM
  have hsub : 0 < M ^ 2 - a ^ 2 := by
    rw [sub_pos]; exact sq_lt_sq.mpr (by rwa [abs_of_nonneg hM0])
  unfold kerrSurfaceGravity
  exact div_pos (Real.sqrt_pos.mpr hsub)
    (mul_pos (mul_pos (by norm_num) hM) (kerrOuterHorizonRadius_pos hM))

/-- Factored axisymmetric polar data for the 4D ingoing Kerr spacetime `(M, a)` (`0 ≤ M`),
including flat 4D Minkowski (`M = a = 0`) and Schwarzschild (`a = 0`), with exact rational
conical-regularity quotients `Qpos` and `Qneg` across `y = ±1`. -/
def kerrIngoingPolarData4 (M a : ℝ) : AxisymPolarData4 where
  F00 := fun r y => -(1 - 2 * M * r / kerrSigma a r y)
  F01 := fun _ _ => 1
  F11 := fun _ _ => 0
  F02 := fun _ _ => 0
  H03 := fun r y => -2 * M * a * r / kerrSigma a r y
  H13 := fun _ _ => -a
  H22 := fun r y => kerrSigma a r y
  H23 := fun _ _ => 0
  H33 := fun r y =>
    ((r ^ 2 + a ^ 2) ^ 2 - a ^ 2 * kerrDelta M a r * (1 - y ^ 2)) / kerrSigma a r y
  Qpos := fun r y =>
    -((1 + y) * a ^ 2 * (kerrSigma a r y + 2 * M * r)) / kerrSigma a r y
  Qneg := fun r y =>
    -((1 - y) * a ^ 2 * (kerrSigma a r y + 2 * M * r)) / kerrSigma a r y
  hQpos := by
    intro r y
    dsimp only [kerrSigma, kerrDelta]
    by_cases hS : r ^ 2 + a ^ 2 * y ^ 2 = 0
    · simp [hS]
    · field_simp [hS]; ring
  hQneg := by
    intro r y
    dsimp only [kerrSigma, kerrDelta]
    by_cases hS : r ^ 2 + a ^ 2 * y ^ 2 = 0
    · simp [hS]
    · field_simp [hS]; ring

/-- Global North (`isNorth = true`) and South (`isNorth = false`) 4D stereographic polar ingoing
Kerr metric in `(v, r, X, Y)` coordinates across both poles `(X, Y) = (0, 0)` of `S²`. -/
def kerrIngoingPolarMetric4 (isNorth : Bool) (M a : ℝ) : Sym2Field4 :=
  stereoSym2OfPolarData4 isNorth (kerrIngoingPolarData4 M a)

/-- Exterior/horizon open domain `{z = (v, r, X, Y) ∈ ℝ⁴ | r > 0}` on which `Σ = r² + a² y_±² > 0`
and `kerrIngoingPolarMetric4 isNorth M a` is smooth and Lorentzian for all `(M, a)`. -/
def kerrPositiveRadiusDomain4 : Set Vec4 :=
  {z : Vec4 | 0 < z 1}

/-- Azimuthal Killing generator `∂_φ = -Y ∂_X + X ∂_Y` in stereographic polar coordinates. -/
def axialPolarVec4 : VecField4 :=
  fun z => mkVec4 0 0 (-z 3) (z 2)

/-- Horizon Killing generator `ξ_ℋ = ∂_v + Ω_ℋ(M, a) ∂_φ` in stereographic polar coordinates. -/
def horizonKillingPolarVec4 (M a : ℝ) : VecField4 :=
  fun z => mkVec4 1 0 (-kerrHorizonAngularVelocity M a * z 3)
    (kerrHorizonAngularVelocity M a * z 2)

/-- Exact North-South stereographic chart compatibility of `kerrIngoingPolarMetric4` on
`{X² + Y² ≠ 0}`. -/
lemma pullback_stereoTransition4_kerrIngoingPolarMetric4 (M a : ℝ) {z : Vec4}
    (hz : (z 2) ^ 2 + (z 3) ^ 2 ≠ 0) :
    pullbackSym2_4 stereoTransition4 (kerrIngoingPolarMetric4 false M a) z =
      kerrIngoingPolarMetric4 true M a z :=
  pullback_stereoTransition4_eq (kerrIngoingPolarData4 M a) hz

/-- At `M = 0, a = 0`, `kerrIngoingPolarMetric4` reduces on `{r > 0}` to the exact flat 4D
Minkowski metric `-dv² + 2 dv dr + 4 r² / (1 + X² + Y²)² (dX² + dY²)` in ingoing Eddington–Finkelstein
stereographic coordinates across both poles. -/
lemma kerrIngoingPolarMetric4_minkowski (isNorth : Bool) {z : Vec4} (hr : 0 < z 1) :
    let r := z 1
    let p := 1 + ((z 2) ^ 2 + (z 3) ^ 2)
    kerrIngoingPolarMetric4 isNorth 0 0 z =
      !![-1, 1, 0,               0;
          1, 0, 0,               0;
          0, 0, 4 * r ^ 2 / p ^ 2, 0;
          0, 0, 0,               4 * r ^ 2 / p ^ 2] := by
  have hr2 : (z 1) ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hr)
  dsimp only
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [kerrIngoingPolarMetric4, stereoSym2OfPolarData4, kerrIngoingPolarData4,
      kerrSigma, kerrDelta]
  all_goals
    field_simp [hr2]

/-- On the Kerr outer event horizon `r = r_+(M, a)` (`0 < M`, `|a| ≤ M`), the horizon generator
`horizonKillingPolarVec4 M a` is everywhere null (`g(ξ_ℋ, ξ_ℋ) = 0`) across both stereographic
charts, including at the North and South poles `(X, Y) = (0, 0)`. -/
lemma killingNorm4_horizonKillingPolarVec4_on_horizon (isNorth : Bool) {M a : ℝ}
    (hM : 0 < M) (ha : |a| ≤ M) (v X Y : ℝ) :
    let rPlus := kerrOuterHorizonRadius M a
    let z := mkVec4 v rPlus X Y
    killingNorm4 (horizonKillingPolarVec4 M a) (kerrIngoingPolarMetric4 isNorth M a) z = 0 := by
  dsimp only
  set rPlus := kerrOuterHorizonRadius M a
  have hrPlus_pos : 0 < rPlus := kerrOuterHorizonRadius_pos hM
  have hrPlus_ne : rPlus ≠ 0 := ne_of_gt hrPlus_pos
  have hM_ne : M ≠ 0 := ne_of_gt hM
  have hDelta : kerrDelta M a rPlus = 0 := kerrDelta_outerHorizonRadius ha
  have hr2_add_a2 : rPlus ^ 2 + a ^ 2 = 2 * M * rPlus := by
    unfold kerrDelta at hDelta; linarith
  set y := stereoY isNorth X Y
  have hSig_pos : 0 < kerrSigma a rPlus y := by
    unfold kerrSigma; nlinarith [sq_pos_of_pos hrPlus_pos, sq_nonneg (a * y)]
  have hSig_ne : kerrSigma a rPlus y ≠ 0 := ne_of_gt hSig_pos
  have hp_ne : 1 + (X ^ 2 + Y ^ 2) ≠ 0 := one_add_sq_add_sq_ne_zero X Y
  have hs_eq : 1 - y ^ 2 = 4 * (X ^ 2 + Y ^ 2) / (1 + (X ^ 2 + Y ^ 2)) ^ 2 :=
    one_sub_stereoY_sq isNorth X Y
  have hy2_eq : y ^ 2 = 1 - 4 * (X ^ 2 + Y ^ 2) / (1 + (X ^ 2 + Y ^ 2)) ^ 2 := by
    linarith [hs_eq]
  have hSig_eq : kerrSigma a rPlus y =
      2 * M * rPlus - 4 * a ^ 2 * (X ^ 2 + Y ^ 2) / (1 + (X ^ 2 + Y ^ 2)) ^ 2 := by
    unfold kerrSigma
    rw [hy2_eq]
    linear_combination hr2_add_a2
  unfold killingNorm4 quadForm4 bilinForm4 horizonKillingPolarVec4 kerrHorizonAngularVelocity
    kerrIngoingPolarMetric4 stereoSym2OfPolarData4 kerrIngoingPolarData4
  simp only [Fin.sum_univ_four, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
    mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three]
  change (-(1 - 2 * M * rPlus / kerrSigma a rPlus y)) * 1 * 1 +
    1 * 1 * 0 +
    ((-4 * poleSign isNorth * X * 0 - 4 * Y * (-2 * M * a * rPlus / kerrSigma a rPlus y)) /
      (1 + (X ^ 2 + Y ^ 2)) ^ 2) * 1 * (-(a / (2 * M * rPlus)) * Y) +
    ((-4 * poleSign isNorth * Y * 0 + 4 * X * (-2 * M * a * rPlus / kerrSigma a rPlus y)) /
      (1 + (X ^ 2 + Y ^ 2)) ^ 2) * 1 * ((a / (2 * M * rPlus)) * X) +
    (1 * 0 * 1 + 0 * 0 * 0 +
      (-4 * Y * (-a) / (1 + (X ^ 2 + Y ^ 2)) ^ 2) * 0 * (-(a / (2 * M * rPlus)) * Y) +
      (4 * X * (-a) / (1 + (X ^ 2 + Y ^ 2)) ^ 2) * 0 * ((a / (2 * M * rPlus)) * X)) +
    (((-4 * poleSign isNorth * X * 0 - 4 * Y * (-2 * M * a * rPlus / kerrSigma a rPlus y)) /
        (1 + (X ^ 2 + Y ^ 2)) ^ 2) * (-(a / (2 * M * rPlus)) * Y) * 1 +
      (-4 * Y * (-a) / (1 + (X ^ 2 + Y ^ 2)) ^ 2) * (-(a / (2 * M * rPlus)) * Y) * 0 +
      ((4 / (1 + (X ^ 2 + Y ^ 2)) ^ 2) *
          (((rPlus ^ 2 + a ^ 2) ^ 2 - a ^ 2 * kerrDelta M a rPlus * (1 - y ^ 2)) /
              kerrSigma a rPlus y +
            (2 * X ^ 2 / (1 + (X ^ 2 + Y ^ 2))) *
              (if isNorth then
                -((1 + y) * a ^ 2 * (kerrSigma a rPlus y + 2 * M * rPlus)) / kerrSigma a rPlus y
               else
                -((1 - y) * a ^ 2 * (kerrSigma a rPlus y + 2 * M * rPlus)) / kerrSigma a rPlus y)) +
        (32 * poleSign isNorth * X * Y / (1 + (X ^ 2 + Y ^ 2)) ^ 4) * 0) *
        (-(a / (2 * M * rPlus)) * Y) * (-(a / (2 * M * rPlus)) * Y) +
      ((8 * X * Y / (1 + (X ^ 2 + Y ^ 2)) ^ 3) *
          (if isNorth then
            -((1 + y) * a ^ 2 * (kerrSigma a rPlus y + 2 * M * rPlus)) / kerrSigma a rPlus y
           else
            -((1 - y) * a ^ 2 * (kerrSigma a rPlus y + 2 * M * rPlus)) / kerrSigma a rPlus y) -
        (16 * poleSign isNorth * (X ^ 2 - Y ^ 2) / (1 + (X ^ 2 + Y ^ 2)) ^ 4) * 0) *
        (-(a / (2 * M * rPlus)) * Y) * ((a / (2 * M * rPlus)) * X)) +
    (((-4 * poleSign isNorth * Y * 0 + 4 * X * (-2 * M * a * rPlus / kerrSigma a rPlus y)) /
        (1 + (X ^ 2 + Y ^ 2)) ^ 2) * ((a / (2 * M * rPlus)) * X) * 1 +
      (4 * X * (-a) / (1 + (X ^ 2 + Y ^ 2)) ^ 2) * ((a / (2 * M * rPlus)) * X) * 0 +
      ((8 * X * Y / (1 + (X ^ 2 + Y ^ 2)) ^ 3) *
          (if isNorth then
            -((1 + y) * a ^ 2 * (kerrSigma a rPlus y + 2 * M * rPlus)) / kerrSigma a rPlus y
           else
            -((1 - y) * a ^ 2 * (kerrSigma a rPlus y + 2 * M * rPlus)) / kerrSigma a rPlus y) -
        (16 * poleSign isNorth * (X ^ 2 - Y ^ 2) / (1 + (X ^ 2 + Y ^ 2)) ^ 4) * 0) *
        ((a / (2 * M * rPlus)) * X) * (-(a / (2 * M * rPlus)) * Y) +
      ((4 / (1 + (X ^ 2 + Y ^ 2)) ^ 2) *
          (((rPlus ^ 2 + a ^ 2) ^ 2 - a ^ 2 * kerrDelta M a rPlus * (1 - y ^ 2)) /
              kerrSigma a rPlus y +
            (2 * Y ^ 2 / (1 + (X ^ 2 + Y ^ 2))) *
              (if isNorth then
                -((1 + y) * a ^ 2 * (kerrSigma a rPlus y + 2 * M * rPlus)) / kerrSigma a rPlus y
               else
                -((1 - y) * a ^ 2 * (kerrSigma a rPlus y + 2 * M * rPlus)) / kerrSigma a rPlus y)) -
        (32 * poleSign isNorth * X * Y / (1 + (X ^ 2 + Y ^ 2)) ^ 4) * 0) *
        ((a / (2 * M * rPlus)) * X) * ((a / (2 * M * rPlus)) * X)) = 0
  rw [hDelta, hr2_add_a2]
  cases isNorth <;> simp only [↓reduceIte, Bool.false_eq_true]
  · apply sub_eq_zero.mp
    field_simp [hSig_ne, hp_ne, hM_ne, hrPlus_ne]
    rw [hSig_eq]
    field_simp [hp_ne]
    ring
  · apply sub_eq_zero.mp
    field_simp [hSig_ne, hp_ne, hM_ne, hrPlus_ne]
    rw [hSig_eq]
    field_simp [hp_ne]
    ring

export TruthMines.Results.SubextremalKerrHorizonGluing
  (outgoingNullChart4 CharacteristicVacuumBridge4 MatchesMetricTwoJetAlong4
    MapsStartToBoyerLindquistSphere4 MapsEndToSubextremalKerrHorizon4)

/-- Transfer a signature witness without recomputing the determinant or its positive subspace. -/
lemma signature_of_legacy {A : Matrix (Fin 4) (Fin 4) ℝ} (h : IsLorentzianMatrix4 A) :
    TruthMines.Results.SubextremalKerrHorizonGluing.IsLorentzianMatrix4 A :=
  ⟨h.isSymm, h.det_neg, h.timelike_exists, h.spacelike3_exists⟩

end TruthMines.SubextremalKerrHorizonGluing
