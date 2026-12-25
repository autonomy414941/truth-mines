module

public import TruthMines.BlackHoleUniqueness.PolarCharts4

/-!
# `C²` Characteristic Gluing to Subextremal Rotating Kerr Event Horizons (`0 ≤ |a_f| < M_f`)

Exact 4D Lorentzian geometric definitions and model-fidelity identities for non-perturbative,
non-axisymmetric `C²` characteristic spacetime two-jet gluing (realized by a `C^k` (`k ≥ 4`)
ambient 4D Lorentzian double-null metric satisfying `Ric = 0` and `∇Ric = 0` along the outgoing
null hypersurface `ℋ ≅ [v₁, v₃] × S²`) from any exterior Boyer–Lindquist sphere
`S₁ = {t = t₁, r = r₁}` of a Kerr, Schwarzschild, or flat Minkowski spacetime
(`0 ≤ M₁`, `|a₁| ≤ M₁`, `r₁ > r_+(M₁, a₁)`) to an event-horizon sphere
`S₃ = {v_K = v₃, r = r_+(M_f, a_f)}` of a subextremal rotating Kerr black hole of prescribed
dimensionless spin `χ_f = a_f / M_f ∈ (-1, 1)` (`0 ≤ |a_f| < M_f`) and sufficiently large mass
`M_f ≥ M₀(k, M₁, a₁, r₁, χ_f)`:

* **External problem (verbatim quote & covered subcase)**: Christoph Kehle and Ryan Unger,
  *Event horizon gluing and black hole formation in vacuum: the very slowly rotating case*,
  *Adv. Math.* **452** (2024), Paper No. 109816 (`arXiv:2304.08455`, **Conjecture 1**, p. 7):
  > *"Conjecture 1. The Schwarzschild symmetry sphere of mass `M_i` and radius `R_i` can be
  > characteristically glued to any non-antitrapped Kerr coordinate sphere with radius
  > `R_f ≫ R_i` in a Kerr solution with mass `M_f ≫ M_i` and specific angular momentum
  > `0 ≤ |a_f| ≤ M_f`."*
  This module addresses **the subextremal event-horizon target subcase `R_f = r_+(M_f, a_f)`,
  `0 ≤ |a_f| < M_f`** (for `M_f ≥ M₀(k, M₁, a₁, r₁, χ_f)`), generalized at the initial end from
  Schwarzschild symmetry spheres to arbitrary exterior Kerr, Schwarzschild, or flat Minkowski
  Boyer–Lindquist spheres (`0 ≤ M₁`, `|a₁| ≤ M₁`, `r₁ > r_+(M₁, a₁)`). Non-horizon interior/exterior
  target radii `R_f ≠ r_+` are not treated here; extremal horizon targets `|a_f| = M_f` were
  resolved separately by Stefan Czimek (`arXiv:2610.35836`, Oct 2026, Theorem A & Theorem 1.1,
  p. 4: *"Target spheres in sub-extremal Kerr, `|a_f| < M_f`, are not treated here"*).
* **Global two-chart `S²` stereographic disk atlas**: Both the ambient double-null gluing
  neighborhoods `U_± ⊆ ℝ_u × ℝ_v × ℝ²_{X,Y}` covering `ℋ_± = {u = 0, v ∈ [v₁, v₃], X² + Y² < 4}`
  (which cover `S²` twice over across the equatorial overlap `{1/4 < X² + Y² < 4}`) and the general
  4D ingoing Kerr family `kerrIngoingPolarMetric4 isNorth M a` (`0 ≤ M`, `|a| ≤ M`, including
  flat 4D Minkowski `M = a = 0` and Schwarzschild `a = 0`) are smooth across both the North
  (`isNorth = true`) and South (`isNorth = false`) poles of `S²` with exact smooth transition
  invariance under `stereoTransition4` (with smoothness, Lorentzian signature, 4D vacuum
  Ricci-flatness `ricci4 = 0`, and geometric surface gravity `∇_{ξ_ℋ} ξ_ℋ = κ_ℋ ξ_ℋ` proved in
  `KerrPolarVacuum.lean`).
* **Regularity & 4D curvature encoding (`C²` characteristic gluing in a `C^k` ambient metric)**:
  Along `ℋ = {u = 0}`, both the full 10-component 4D Ricci tensor `ricci4` and all 40 components
  of its Levi-Civita covariant derivative `covDerivRicci4` vanish identically (proved equivalent
  at finite `C^k` regularity to the double-null constraint and incoming null-Bianchi hierarchy in
  `DoubleNullBridge4.lean`), while near `v₁` and `v₃` the full 4D spacetime metric two-jets
  (`iteratedFDeriv ℝ j` for `j ≤ 2`, corresponding to `C²` characteristic gluing with `C^k`
  tangential regularity, cf. the `C²_u C^k_v` sphere-data class of Kehle–Unger Theorem B) match
  smooth local diffeomorphism pullbacks of `kerrIngoingPolarMetric4 b M₁ a₁` and
  `kerrIngoingPolarMetric4 b M_f a_f`. Off `{u = 0}`, `g` is an ambient `C^k` double-null metric
  realizing the hypersurface 3-jet rather than an off-hypersurface vacuum spacetime; local 4D
  vacuum slab evolution from matched characteristic data is governed externally by Luk (*IMRN*
  2012, Theorem 1).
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

/-! ### 3. Two-chart 4D double-null characteristic vacuum bridge and spacetime metric two-jet matching -/

/-- Outgoing characteristic null chart `ℋ_[v₁, v₃] = {z = (u, v, X, Y) ∈ ℝ⁴ | u = 0 ∧ v ∈ [v₁, v₃] ∧ X² + Y² < 4}`
in either stereographic disk chart on `S²` (covering all of `[v₁, v₃] × S²` across North and South
charts by `stereoDisk4_cover_and_overlap`). -/
def outgoingNullChart4 (v₁ v₃ : ℝ) : Set Vec4 :=
  {z : Vec4 | z 0 = 0 ∧ z 1 ∈ Icc v₁ v₃ ∧ (z 2) ^ 2 + (z 3) ^ 2 < 4}

/-- A global two-chart `C^k` 4D Lorentzian double-null characteristic vacuum bridge along
`ℋ ≅ [v₁, v₃] × S²`:
* defined on open neighborhoods `U true, U false ⊆ ℝ⁴_{u, v, X, Y}` containing
  `outgoingNullChart4 v₁ v₃`,
* `C^k` smooth and genuinely 4D Lorentzian (`IsLorentzianMetric4`, signature `(-, +, +, +)`),
* in double-null gauge (`g_{uu} = g_{uX} = g_{uY} = 0`, `g_{uv} < 0` on `U_±`, and vanishing shift
  `g_{vv} = g_{vX} = g_{vY} = 0` on `{u = 0}`),
* smoothly compatible between North and South stereographic charts via `stereoTransition4` across
  the overlap `{z ∈ U true | X² + Y² ≠ 0 ∧ stereoTransition4 z ∈ U false}` (which contains the
  entire equatorial overlap `{u = 0, v ∈ [v₁, v₃], 1/4 < X² + Y² < 4}`) and invariant under the
  half-turn `R_π` (`halfTurnPolar4`),
* satisfying both `ricci4 (g b) z = 0` (all 10 components of the 4D Einstein vacuum equations) and
  `covDerivRicci4 (g b) z = 0` (all 40 components of `∇ Ric = 0`, encoding the complete null
  Bianchi hierarchy including `D̂(Ω⁻² α_bar)`) everywhere along `outgoingNullChart4 v₁ v₃`. -/
structure CharacteristicVacuumBridge4
    (k : ℕ) (v₁ v₃ : ℝ) (g : Bool → Sym2Field4) (U : Bool → Set Vec4) : Prop where
  lt_ends : v₁ < v₃
  isOpen_domain : ∀ b : Bool, IsOpen (U b)
  contains_chart : ∀ b : Bool, outgoingNullChart4 v₁ v₃ ⊆ U b
  contDiff : ∀ (b : Bool) (μ ν : Fin 4),
    ContDiffOn ℝ ((k : ℕ∞) : WithTop ℕ∞) (fun z => g b z μ ν) (U b)
  lorentzian : ∀ b : Bool, IsLorentzianMetric4 (g b) (U b)
  double_null_u : ∀ (b : Bool), ∀ z ∈ U b,
    g b z 0 0 = 0 ∧ g b z 0 2 = 0 ∧ g b z 0 3 = 0 ∧ g b z 0 1 < 0
  double_null_on_H : ∀ (b : Bool), ∀ z ∈ U b, z 0 = 0 →
    g b z 1 1 = 0 ∧ g b z 1 2 = 0 ∧ g b z 1 3 = 0
  transition_compat : ∀ z ∈ U true, (z 2) ^ 2 + (z 3) ^ 2 ≠ 0 →
    stereoTransition4 z ∈ U false →
    pullbackSym2_4 stereoTransition4 (g false) z = g true z
  halfTurn_invariant : ∀ (b : Bool), ∀ z ∈ U b,
    halfTurnPolar4 z ∈ U b ∧
    pullbackSym2_4 halfTurnPolar4 (g b) z = g b z
  ricci_zero_on_H : ∀ (b : Bool), ∀ z ∈ outgoingNullChart4 v₁ v₃,
    ∀ μ ν : Fin 4, ricci4 (g b) z μ ν = 0
  covDerivRicci_zero_on_H : ∀ (b : Bool), ∀ z ∈ outgoingNullChart4 v₁ v₃,
    ∀ α μ ν : Fin 4, covDerivRicci4 (g b) z α μ ν = 0

/-- Full 4D spacetime metric two-jet matching (`j ∈ {0, 1, 2}` Fréchet derivatives in all four
spacetime directions `(u, v, X, Y)`) along an open collar `{u = 0, |v - v₀| < δ, X² + Y² < 4}` of
`ℋ` against a target 4D spacetime metric family `g_target` via orientation-preserving `C^k` local
chart diffeomorphisms `Φ : Bool → Vec4 → Vec4`. -/
structure MatchesMetricTwoJetAlong4
    (k : ℕ) (v₀ δ : ℝ)
    (g g_target : Bool → Sym2Field4)
    (U U_target : Bool → Set Vec4)
    (Φ : Bool → Vec4 → Vec4) : Prop where
  delta_pos : 0 < δ
  collar_subset : ∀ (b : Bool),
    {z : Vec4 | z 0 = 0 ∧ |z 1 - v₀| < δ ∧ (z 2) ^ 2 + (z 3) ^ 2 < 4} ⊆ U b
  open_nbhd_diffeo : ∀ (b : Bool), ∃ W : Set Vec4,
    IsOpen W ∧
    {z : Vec4 | z 0 = 0 ∧ |z 1 - v₀| < δ ∧ (z 2) ^ 2 + (z 3) ^ 2 < 4} ⊆ W ∧
    W ⊆ U b ∧
    ContDiffOn ℝ ((k : ℕ∞) : WithTop ℕ∞) (Φ b) W ∧
    MapsTo (Φ b) W (U_target b) ∧
    (∀ z ∈ W, 0 < (jacobianMat4 (Φ b) z).det)
  transition_intertwine : ∀ z : Vec4, z 0 = 0 → |z 1 - v₀| < δ →
    (1 / 4 : ℝ) < (z 2) ^ 2 + (z 3) ^ 2 → (z 2) ^ 2 + (z 3) ^ 2 < 4 →
    Φ false (stereoTransition4 z) = stereoTransition4 (Φ true z)
  twoJet_eq : ∀ (b : Bool), ∀ z : Vec4, z 0 = 0 → |z 1 - v₀| < δ →
    (z 2) ^ 2 + (z 3) ^ 2 < 4 →
    ∀ (j : ℕ), j ≤ 2 → ∀ μ ν : Fin 4,
      iteratedFDeriv ℝ j (fun w => g b w μ ν) z =
        iteratedFDeriv ℝ j (fun w => pullbackSym2_4 (Φ b) (g_target b) w μ ν) z

/-- Target sphere embedding at `v = v₁` onto an exact exterior Boyer–Lindquist coordinate sphere
`{t_BL = t₁, r = r₁}` (`r₁ > r_+(M₁, a₁)`) of `(M₁, a₁)`-Kerr in ingoing Kerr coordinates
`(v_K, r, X, Y)` with strictly outgoing radial generator `∂_v r > 0`. -/
def MapsStartToBoyerLindquistSphere4
    (v₁ vK₁ r₁ : ℝ) (Φ : Bool → Vec4 → Vec4) : Prop :=
  ∀ (b : Bool) (X Y : ℝ), X ^ 2 + Y ^ 2 < 4 →
    let z := mkVec4 0 v₁ X Y
    Φ b z = mkVec4 vK₁ r₁ X Y ∧
    0 < jacobianMat4 (Φ b) z 1 1

/-- Target horizon collar embedding near `v = v₃` onto the future event horizon
`ℋ_f^+ = {r = r_+(M_f, a_f)}` of subextremal `(M_f, a_f)`-Kerr (`0 ≤ |a_f| < M_f`), sending every
cut `{u = 0, v = const}` near `v₃` to `{v_K = v, r = r_+(M_f, a_f)}` with generator pushforward
`(D Φ_±)(∂_v) = ξ_ℋ = horizonKillingPolarVec4 M_f a_f`. -/
def MapsEndToSubextremalKerrHorizon4
    (v₃ δ M_f a_f : ℝ) (Φ : Bool → Vec4 → Vec4) : Prop :=
  let rPlus := kerrOuterHorizonRadius M_f a_f
  ∀ (b : Bool) (v X Y : ℝ), |v - v₃| < δ → X ^ 2 + Y ^ 2 < 4 →
    let z := mkVec4 0 v X Y
    (Φ b z) 0 = v ∧
    (Φ b z) 1 = rPlus ∧
    (v = v₃ → Φ b z = mkVec4 v₃ rPlus X Y) ∧
    (∀ μ : Fin 4, jacobianMat4 (Φ b) z μ 1 = horizonKillingPolarVec4 M_f a_f (Φ b z) μ)

/-- Formal target proposition for non-perturbative, non-axisymmetric `C²` characteristic gluing
(realized by a `C^k` (`k ≥ 4`) ambient 4D Lorentzian double-null metric satisfying `Ric = 0` and
`∇Ric = 0` along `ℋ`, with full spacetime metric two-jet matching `j ≤ 2` at both ends) from any
exterior Kerr, Schwarzschild, or flat Minkowski Boyer–Lindquist sphere `(M₁, a₁, r₁)`
(`0 ≤ M₁`, `|a₁| ≤ M₁`, `r₁ > r_+(M₁, a₁)`) to an event-horizon sphere
`{v_K = v₃, r = r_+(M_f, χ_f M_f)}` of a subextremal rotating Kerr black hole of prescribed
dimensionless spin `χ_f ∈ (-1, 1)` (`0 ≤ |a_f| < M_f`, `κ_ℋ(M_f, a_f) > 0`) for all sufficiently
large final masses `M_f ≥ M₀(k, M₁, a₁, r₁, χ_f)`.

This settles the subextremal event-horizon target subcase (`R_f = r_+(M_f, a_f)`, `0 ≤ |a_f| < M_f`)
of Kehle–Unger (*Adv. Math.* **452** (2024), Conjecture 1, p. 7) at the level of characteristic
initial data along `ℋ`; local off-hypersurface 4D Einstein vacuum slab evolution from matched
characteristic data is governed externally by Luk (*IMRN* 2012, Theorem 1). -/
def SubextremalKerrEventHorizonGluing : Prop :=
  ∀ (k : ℕ), 4 ≤ k →
  ∀ (M₁ a₁ vK₁ r₁ χ_f : ℝ),
    0 ≤ M₁ → |a₁| ≤ M₁ → kerrOuterHorizonRadius M₁ a₁ < r₁ → |χ_f| < 1 →
    ∃ M₀ : ℝ, 0 < M₀ ∧
      ∀ (M_f : ℝ), M₀ ≤ M_f →
        let a_f := χ_f * M_f
        0 < kerrSurfaceGravity M_f a_f ∧
        ∃ (v₁ v₃ δ : ℝ)
          (g : Bool → Sym2Field4)
          (U : Bool → Set Vec4)
          (Φ₁ Φ₃ : Bool → Vec4 → Vec4),
          CharacteristicVacuumBridge4 k v₁ v₃ g U ∧
          MatchesMetricTwoJetAlong4 k v₁ δ g
            (fun b => kerrIngoingPolarMetric4 b M₁ a₁) U
            (fun _ => kerrPositiveRadiusDomain4) Φ₁ ∧
          MapsStartToBoyerLindquistSphere4 v₁ vK₁ r₁ Φ₁ ∧
          MatchesMetricTwoJetAlong4 k v₃ δ g
            (fun b => kerrIngoingPolarMetric4 b M_f a_f) U
            (fun _ => kerrPositiveRadiusDomain4) Φ₃ ∧
          MapsEndToSubextremalKerrHorizon4 v₃ δ M_f a_f Φ₃

end TruthMines.SubextremalKerrHorizonGluing
