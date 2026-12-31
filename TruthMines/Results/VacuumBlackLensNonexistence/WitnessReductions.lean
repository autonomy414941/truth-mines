module

public import TruthMines.Results.VacuumBlackLensNonexistence.Statement
public import TruthMines.Results.VacuumBlackLensNonexistence.LensTopology
public import TruthMines.Results.VacuumBlackLensNonexistence.WitnessBase
public import TruthMines.Results.VacuumBlackLensNonexistence.Witnesses
public import TruthMines.Results.WeylBlackLens.StaticExterior
public import TruthMines.Results.WeylBlackLens.RotationExterior
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit geometrically faithful Weyl reductions for both Myers–Perry witnesses

Constructs explicit `WeylReductionData` witnessing `WeylReduction` for BOTH non-vacuity
witnesses of `SmoothVacuumBlackHoleExterior`:

1. **`a = 0` (`mpWitness_weylReduction_zero`):** 5D Schwarzschild–Tangherlini (`κ = 1 > 0`)
   maps onto `WeylBlackLens.Tangherlini.field` / `Tangherlini.rods` with `timeScale = 1`
   and `basis = I₂`.
2. **`a = 1` (`mpWitness_weylReduction_one`):** 5D extremal equal-spin Myers–Perry (`κ = 0`)
   maps onto `WeylBlackLens.ExtremeMP.field` / `ExtremeMP.rods` with `timeScale = 1`
   and `basis = -I₂ ∈ SL(2, ℤ)`.

Together these discharge `Claim.nonvacuousWitnesses`, demonstrating that both the tightened
`SmoothVacuumBlackHoleExterior` hypotheses and the tightened `WeylReduction` interface are
jointly inhabitable in both the nondegenerate (`κ > 0`) and degenerate (`κ = 0`) regimes.
-/

@[expose] public section

set_option autoImplicit false

open scoped ContDiff Manifold BigOperators Topology Matrix
open Set Filter Matrix
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.MyersPerryRigidity
open TruthMines.Results.WeylBlackLens

namespace TruthMines.Results.VacuumBlackLensNonexistence

noncomputable section

/-! ## Section 1: Bi-polar radii `ρ₁`, `ρ₂` and `S³` angular conjugation -/

/-- Radius in the `(x₁, x₂)` rotation plane. -/
def rho1 (x : Coord5) : ℝ := Real.sqrt (x 1 ^ 2 + x 2 ^ 2)

/-- Radius in the `(x₃, x₄)` rotation plane. -/
def rho2 (x : Coord5) : ℝ := Real.sqrt (x 3 ^ 2 + x 4 ^ 2)

lemma rho1_nonneg (x : Coord5) : 0 ≤ rho1 x := Real.sqrt_nonneg _

lemma rho2_nonneg (x : Coord5) : 0 ≤ rho2 x := Real.sqrt_nonneg _

lemma rho1_sq (x : Coord5) : rho1 x ^ 2 = x 1 ^ 2 + x 2 ^ 2 :=
  Real.sq_sqrt (by positivity)

lemma rho2_sq (x : Coord5) : rho2 x ^ 2 = x 3 ^ 2 + x 4 ^ 2 :=
  Real.sq_sqrt (by positivity)

lemma rho1_sq_add_rho2_sq (x : Coord5) : rho1 x ^ 2 + rho2 x ^ 2 = r x ^ 2 := by
  rw [rho1_sq, rho2_sq, Ref.r_sq]; ring

lemma rho1_sq_eq_z1 {x : Coord5} (hx : 0 < r x) :
    rho1 x ^ 2 = r x ^ 2 * (Ref.n x 1 ^ 2 + Ref.n x 2 ^ 2) := by
  rw [rho1_sq, n_component hx 1 (by decide), n_component hx 2 (by decide)]; ring

lemma rho2_sq_eq_z2 {x : Coord5} (hx : 0 < r x) :
    rho2 x ^ 2 = r x ^ 2 * (Ref.n x 3 ^ 2 + Ref.n x 4 ^ 2) := by
  rw [rho2_sq, n_component hx 3 (by decide), n_component hx 4 (by decide)]; ring

lemma rho1_timeShift5 (s : ℝ) (x : Coord5) : rho1 (timeShift5 s x) = rho1 x := by
  simp [rho1, timeShift5]

lemma rho2_timeShift5 (s : ℝ) (x : Coord5) : rho2 (timeShift5 s x) = rho2 x := by
  simp [rho2, timeShift5]

lemma rho1_axialRot5 (θ₁ θ₂ : ℝ) (x : Coord5) : rho1 (axialRot5 θ₁ θ₂ x) = rho1 x := by
  unfold rho1 axialRot5
  congr 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linear_combination (x 1 ^ 2 + x 2 ^ 2) * Real.sin_sq_add_cos_sq θ₁

lemma rho2_axialRot5 (θ₁ θ₂ : ℝ) (x : Coord5) : rho2 (axialRot5 θ₁ θ₂ x) = rho2 x := by
  unfold rho2 axialRot5
  congr 1
  simp only [Matrix.cons_val]
  linear_combination (x 3 ^ 2 + x 4 ^ 2) * Real.sin_sq_add_cos_sq θ₂

lemma continuous_rho1 : Continuous rho1 := by
  unfold rho1
  exact Real.continuous_sqrt.comp
    (((continuous_apply (1 : Fin 5)).pow 2).add ((continuous_apply (2 : Fin 5)).pow 2))

lemma continuous_rho2 : Continuous rho2 := by
  unfold rho2
  exact Real.continuous_sqrt.comp
    (((continuous_apply (3 : Fin 5)).pow 2).add ((continuous_apply (4 : Fin 5)).pow 2))

lemma contDiffAt_rho1 {x : Coord5} (h : 0 < rho1 x) : ContDiffAt ℝ ∞ rho1 x := by
  have hpos : x 1 ^ 2 + x 2 ^ 2 ≠ 0 := by
    have := rho1_sq x; nlinarith
  have hinner : ContDiffAt ℝ ∞ (fun y : Coord5 => y 1 ^ 2 + y 2 ^ 2) x :=
    (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) (1 : Fin 5)).contDiff.pow 2).add
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) (2 : Fin 5)).contDiff.pow 2)).contDiffAt
  exact hinner.sqrt hpos

lemma contDiffAt_rho2 {x : Coord5} (h : 0 < rho2 x) : ContDiffAt ℝ ∞ rho2 x := by
  have hpos : x 3 ^ 2 + x 4 ^ 2 ≠ 0 := by
    have := rho2_sq x; nlinarith
  have hinner : ContDiffAt ℝ ∞ (fun y : Coord5 => y 3 ^ 2 + y 4 ^ 2) x :=
    (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) (3 : Fin 5)).contDiff.pow 2).add
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) (4 : Fin 5)).contDiff.pow 2)).contDiffAt
  exact hinner.sqrt hpos

/-- Linear independence of the two axial Killing vectors `(mpΦ₁, mpΦ₂)` holds precisely
where both bi-polar radii `rho1` and `rho2` are strictly positive. -/
lemma mp_axial_indep_iff (p : mpOpen) :
    (∀ c : Fin 2 → ℝ, c 0 • mpΦ₁ p + c 1 • mpΦ₂ p = 0 → c = 0) ↔
      0 < rho1 p.1 ∧ 0 < rho2 p.1 := by
  constructor
  · intro hind
    have h1 : 0 < p.1 1 ^ 2 + p.1 2 ^ 2 := by
      by_contra hle
      have hz : p.1 1 = 0 ∧ p.1 2 = 0 := ⟨by nlinarith, by nlinarith⟩
      have h0 : mpΦ₁ p = 0 := by
        change (![0, -p.1 2, p.1 1, 0, 0] : Coord5) = (0 : Coord5)
        ext i; fin_cases i <;> simp [hz.1, hz.2]
      have hc := hind ![1, 0] (by simp [h0])
      exact one_ne_zero (congrFun hc 0)
    have h2 : 0 < p.1 3 ^ 2 + p.1 4 ^ 2 := by
      by_contra hle
      have hz : p.1 3 = 0 ∧ p.1 4 = 0 := ⟨by nlinarith, by nlinarith⟩
      have h0 : mpΦ₂ p = 0 := by
        change (![0, 0, 0, -p.1 4, p.1 3] : Coord5) = (0 : Coord5)
        ext i; fin_cases i <;> simp [hz.1, hz.2]
      have hc := hind ![0, 1] (by simp [h0])
      exact one_ne_zero (congrFun hc 1)
    exact ⟨Real.sqrt_pos.mpr h1, Real.sqrt_pos.mpr h2⟩
  · rintro ⟨h1, h2⟩ c hc
    have hsq1 : 0 < p.1 1 ^ 2 + p.1 2 ^ 2 := by rw [← rho1_sq]; positivity
    have hsq2 : 0 < p.1 3 ^ 2 + p.1 4 ^ 2 := by rw [← rho2_sq]; positivity
    have hc' : (fun i : Fin 5 => c 0 * (mpΦ₁ p : Coord5) i + c 1 * (mpΦ₂ p : Coord5) i) =
        fun _ => (0 : ℝ) := hc
    have hc1 : c 0 * (-p.1 2) + c 1 * 0 = 0 := congrFun hc' 1
    have hc2 : c 0 * p.1 1 + c 1 * 0 = 0 := congrFun hc' 2
    have hc3 : c 0 * 0 + c 1 * (-p.1 4) = 0 := congrFun hc' 3
    have hc4 : c 0 * 0 + c 1 * p.1 3 = 0 := congrFun hc' 4
    have h0 : c 0 = 0 := by
      by_contra hne
      have hp1 : p.1 1 = 0 := (mul_eq_zero.mp (by linarith : c 0 * p.1 1 = 0)).resolve_left hne
      have hp2 : p.1 2 = 0 := (mul_eq_zero.mp (by linarith : c 0 * p.1 2 = 0)).resolve_left hne
      nlinarith
    have h1' : c 1 = 0 := by
      by_contra hne
      have hp3 : p.1 3 = 0 := (mul_eq_zero.mp (by linarith : c 1 * p.1 3 = 0)).resolve_left hne
      have hp4 : p.1 4 = 0 := (mul_eq_zero.mp (by linarith : c 1 * p.1 4 = 0)).resolve_left hne
      nlinarith
    ext i; fin_cases i <;> simp [h0, h1']

/-- Simultaneous orientation-preserving reflection on both rotation planes of `S³`,
conjugating `(ψ₁, ψ₂) ↦ (-ψ₁, -ψ₂)`. -/
def conjS3Fun (y : S3) : S3 :=
  ⟨WithLp.toLp 2 ![y.1 0, -y.1 1, y.1 2, -y.1 3], by
    have hy : ‖y.1‖ = 1 := by simp
    have hsq : ‖WithLp.toLp 2 ![y.1 0, -y.1 1, y.1 2, -y.1 3]‖ ^ 2 = ‖y.1‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_four]
    have hnorm : ‖WithLp.toLp 2 ![y.1 0, -y.1 1, y.1 2, -y.1 3]‖ = 1 := by
      nlinarith [norm_nonneg (WithLp.toLp 2 ![y.1 0, -y.1 1, y.1 2, -y.1 3])]
    rw [Metric.mem_sphere, dist_zero_right]
    exact hnorm⟩

lemma conjS3Fun_invol (y : S3) : conjS3Fun (conjS3Fun y) = y := by
  apply Subtype.ext; ext i; fin_cases i <;> simp [conjS3Fun]

lemma continuous_conjS3Fun : Continuous conjS3Fun := by
  refine Continuous.subtype_mk ?_ _
  have hpi : Continuous (fun y : S3 => (![y.1 0, -y.1 1, y.1 2, -y.1 3] : Fin 4 → ℝ)) := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact (EuclideanSpace.proj (0 : Fin 4)).continuous.comp continuous_subtype_val
    · exact ((EuclideanSpace.proj (1 : Fin 4)).continuous.comp continuous_subtype_val).neg
    · exact (EuclideanSpace.proj (2 : Fin 4)).continuous.comp continuous_subtype_val
    · exact ((EuclideanSpace.proj (3 : Fin 4)).continuous.comp continuous_subtype_val).neg
  exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp hpi

def conjS3 : S3 ≃ₜ S3 where
  toFun := conjS3Fun
  invFun := conjS3Fun
  left_inv := conjS3Fun_invol
  right_inv := conjS3Fun_invol
  continuous_toFun := continuous_conjS3Fun
  continuous_invFun := continuous_conjS3Fun

lemma conjS3_rotS3 (ψ₁ ψ₂ : ℝ) (y : S3) :
    conjS3 (rotS3 ψ₁ ψ₂ y) = rotS3 (-ψ₁) (-ψ₂) (conjS3 y) := by
  apply Subtype.ext; ext i
  fin_cases i <;> simp [conjS3, conjS3Fun, rotS3, rot4, Real.cos_neg, Real.sin_neg] <;> ring

lemma mpHorizonEmb_axial (ψ₁ ψ₂ : ℝ) (q : S3) :
    mpAxialFlow ψ₁ ψ₂ (mpHorizonEmb q) = mpHorizonEmb (rotS3 ψ₁ ψ₂ q) := by
  apply Subtype.ext; ext i
  fin_cases i <;> simp [mpAxialFlow, axialRot5, mpHorizonEmb, rotS3, rot4]

/-- Helper: smoothness of a map `mpOpen → Plane` from coordinate `ContDiffAt`. -/
private lemma contMDiffAt_mpOpen_to_plane {f : Coord5 → Plane} {p : mpOpen}
    (hf : ContDiffAt ℝ ∞ f p.1) :
    ContMDiffAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Plane) ∞ (fun q : mpOpen => f q.1) p := by
  have hval : ContMDiffAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) ∞ (fun q : mpOpen => q.1) p :=
    (contMDiff_subtype_val (U := mpOpen) (n := ∞)).contMDiffAt
  exact hf.contMDiffAt.comp p hval

/-! ## Section 2: `WeylReduction` for `a = 0` (5D Schwarzschild–Tangherlini) -/

/-- Explicit orbit map from `mpOpen` to the Weyl half-plane for 5D Schwarzschild–Tangherlini. -/
def tangherliniOrbitMap (p : mpOpen) : Plane :=
  (2 * Real.sqrt (1 - 1 / r p.1 ^ 2) * rho1 p.1 * rho2 p.1,
    rho2 p.1 ^ 2 - (1 - 1 / r p.1 ^ 2) * rho1 p.1 ^ 2)

lemma tangherliniOrbitMap_rads {p : mpOpen} (hp : 1 < r p.1) :
    let s : ℝ := 1 - 1 / r p.1 ^ 2
    rad 0 (tangherliniOrbitMap p) = rho2 p.1 ^ 2 + s * rho1 p.1 ^ 2 ∧
    rad 1 (tangherliniOrbitMap p) = s * rho2 p.1 ^ 2 + rho1 p.1 ^ 2 := by
  intro s
  have hr_pos : 0 < r p.1 := by linarith
  have hs_pos : 0 < s := by
    dsimp [s]; rw [sub_pos, div_lt_one (by positivity)]; nlinarith
  have hsum : rho1 p.1 ^ 2 + rho2 p.1 ^ 2 = r p.1 ^ 2 := rho1_sq_add_rho2_sq p.1
  have h1 : (1 - s) * r p.1 ^ 2 = 1 := by
    dsimp [s]; field_simp [hr_pos.ne']; ring
  constructor
  · unfold rad tangherliniOrbitMap
    have hsq : (2 * Real.sqrt s * rho1 p.1 * rho2 p.1) ^ 2 +
        (rho2 p.1 ^ 2 - s * rho1 p.1 ^ 2 - 0) ^ 2 =
        (rho2 p.1 ^ 2 + s * rho1 p.1 ^ 2) ^ 2 := by
      have hsr : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs_pos.le
      calc (2 * Real.sqrt s * rho1 p.1 * rho2 p.1) ^ 2 +
              (rho2 p.1 ^ 2 - s * rho1 p.1 ^ 2 - 0) ^ 2
          = 4 * Real.sqrt s ^ 2 * rho1 p.1 ^ 2 * rho2 p.1 ^ 2 +
              (rho2 p.1 ^ 2 - s * rho1 p.1 ^ 2) ^ 2 := by ring
        _ = 4 * s * rho1 p.1 ^ 2 * rho2 p.1 ^ 2 +
              (rho2 p.1 ^ 2 - s * rho1 p.1 ^ 2) ^ 2 := by rw [hsr]
        _ = (rho2 p.1 ^ 2 + s * rho1 p.1 ^ 2) ^ 2 := by ring
    change Real.sqrt ((2 * Real.sqrt s * rho1 p.1 * rho2 p.1) ^ 2 +
      (rho2 p.1 ^ 2 - s * rho1 p.1 ^ 2 - 0) ^ 2) = rho2 p.1 ^ 2 + s * rho1 p.1 ^ 2
    rw [hsq, Real.sqrt_sq (by positivity)]
  · unfold rad tangherliniOrbitMap
    have hdiff : rho2 p.1 ^ 2 - s * rho1 p.1 ^ 2 - 1 = s * rho2 p.1 ^ 2 - rho1 p.1 ^ 2 := by
      linear_combination (1 - s) * hsum + h1
    have hsq : (2 * Real.sqrt s * rho1 p.1 * rho2 p.1) ^ 2 +
        (rho2 p.1 ^ 2 - s * rho1 p.1 ^ 2 - 1) ^ 2 =
        (s * rho2 p.1 ^ 2 + rho1 p.1 ^ 2) ^ 2 := by
      rw [hdiff]
      have hsr : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs_pos.le
      calc (2 * Real.sqrt s * rho1 p.1 * rho2 p.1) ^ 2 +
              (s * rho2 p.1 ^ 2 - rho1 p.1 ^ 2) ^ 2
          = 4 * Real.sqrt s ^ 2 * rho1 p.1 ^ 2 * rho2 p.1 ^ 2 +
              (s * rho2 p.1 ^ 2 - rho1 p.1 ^ 2) ^ 2 := by ring
        _ = 4 * s * rho1 p.1 ^ 2 * rho2 p.1 ^ 2 +
              (s * rho2 p.1 ^ 2 - rho1 p.1 ^ 2) ^ 2 := by rw [hsr]
        _ = (s * rho2 p.1 ^ 2 + rho1 p.1 ^ 2) ^ 2 := by ring
    change Real.sqrt ((2 * Real.sqrt s * rho1 p.1 * rho2 p.1) ^ 2 +
      (rho2 p.1 ^ 2 - s * rho1 p.1 ^ 2 - 1) ^ 2) = s * rho2 p.1 ^ 2 + rho1 p.1 ^ 2
    rw [hsq, Real.sqrt_sq (by positivity)]

/-- Explicit geometrically faithful `WeylReductionData` for `a = 0` (5D Tangherlini). -/
def mpWitness_weylReductionData_zero :
    WeylReductionData (mpWitness 0 (Or.inl rfl)) Tangherlini.field Tangherlini.rods where
  exterior := Tangherlini.exterior
  degenerate_iff := by
    simp [Tangherlini.rods, sphericalPattern, mpWitness]
  timeScale := 1
  timeScale_pos := zero_lt_one
  basis := !![1, 0; 0, 1]
  basis_unimodular := Or.inl (by decide)
  orbitMap := tangherliniOrbitMap
  orbitMap_continuous := by
    have hr_cont : ContinuousOn (fun p : mpOpen => r p.1) (mpWitness 0 (Or.inl rfl)).exterior :=
      (Ref.continuous_r.comp continuous_subtype_val).continuousOn
    have hrad_ne : ∀ p ∈ (mpWitness 0 (Or.inl rfl)).exterior, r p.1 ^ 2 ≠ 0 := by
      intro p hp
      change p ∈ exteriorOf (mpTimeOrient 0) (mpEndChart 0) 2 at hp
      rw [mpExterior_eq 0 (Or.inl rfl)] at hp
      have hgt : 1 < r p.1 := hp
      exact (pow_pos (by linarith : 0 < r p.1) 2).ne'
    have hs_cont : ContinuousOn (fun p : mpOpen => 1 - 1 / r p.1 ^ 2)
        (mpWitness 0 (Or.inl rfl)).exterior :=
      continuousOn_const.sub (continuousOn_const.div (hr_cont.pow 2) hrad_ne)
    have h1_cont : ContinuousOn (fun p : mpOpen => rho1 p.1) (mpWitness 0 (Or.inl rfl)).exterior :=
      (continuous_rho1.comp continuous_subtype_val).continuousOn
    have h2_cont : ContinuousOn (fun p : mpOpen => rho2 p.1) (mpWitness 0 (Or.inl rfl)).exterior :=
      (continuous_rho2.comp continuous_subtype_val).continuousOn
    exact (((continuousOn_const.mul (Real.continuous_sqrt.comp_continuousOn hs_cont)).mul
      h1_cont).mul h2_cont).prodMk ((h2_cont.pow 2).sub (hs_cont.mul (h1_cont.pow 2)))
  orbitMap_smooth_regular := by
    intro p ⟨hp_ext, hp_pos⟩
    change p ∈ exteriorOf (mpTimeOrient 0) (mpEndChart 0) 2 at hp_ext
    rw [mpExterior_eq 0 (Or.inl rfl)] at hp_ext
    have hgt : 1 < r p.1 := hp_ext
    have hrx : 0 < r p.1 := by linarith
    have hs_pos : 0 < 1 - 1 / r p.1 ^ 2 := by
      rw [sub_pos, div_lt_one (by positivity)]; nlinarith
    have h12 : 0 < rho1 p.1 ∧ 0 < rho2 p.1 := by
      have hmul : 0 < 2 * Real.sqrt (1 - 1 / r p.1 ^ 2) * rho1 p.1 * rho2 p.1 := hp_pos
      have hsr : 0 < 2 * Real.sqrt (1 - 1 / r p.1 ^ 2) := by positivity
      constructor
      · by_contra hle
        have h0 : rho1 p.1 = 0 := le_antisymm (not_lt.mp hle) (rho1_nonneg p.1)
        rw [h0] at hmul; linarith
      · by_contra hle
        have h0 : rho2 p.1 = 0 := le_antisymm (not_lt.mp hle) (rho2_nonneg p.1)
        rw [h0] at hmul; linarith
    have hr_sm : ContDiffAt ℝ ∞ r p.1 := Ref.smooth_r.contDiffAt (Ref.open_domain.mem_nhds hrx)
    have hs_sm : ContDiffAt ℝ ∞ (fun x : Coord5 => 1 - 1 / r x ^ 2) p.1 :=
      contDiffAt_const.sub (contDiffAt_const.div (hr_sm.pow 2) (pow_pos hrx 2).ne')
    have hsr_sm : ContDiffAt ℝ ∞ (fun x : Coord5 => Real.sqrt (1 - 1 / r x ^ 2)) p.1 :=
      hs_sm.sqrt hs_pos.ne'
    have h1_sm : ContDiffAt ℝ ∞ rho1 p.1 := contDiffAt_rho1 h12.1
    have h2_sm : ContDiffAt ℝ ∞ rho2 p.1 := contDiffAt_rho2 h12.2
    have hcd : ContDiffAt ℝ ∞ (fun x : Coord5 =>
        (2 * Real.sqrt (1 - 1 / r x ^ 2) * rho1 x * rho2 x,
          rho2 x ^ 2 - (1 - 1 / r x ^ 2) * rho1 x ^ 2)) p.1 :=
      (((contDiffAt_const.mul hsr_sm).mul h1_sm).mul h2_sm).prodMk
        ((h2_sm.pow 2).sub (hs_sm.mul (h1_sm.pow 2)))
    exact (contMDiffAt_mpOpen_to_plane hcd).contMDiffWithinAt
  orbitMap_station := fun s p _ => by
    change tangherliniOrbitMap (mpStationFlow s p) = tangherliniOrbitMap p
    simp [tangherliniOrbitMap, mpStationFlow, r_timeShift5, rho1_timeShift5, rho2_timeShift5]
  orbitMap_axial := fun θ₁ θ₂ p _ => by
    change tangherliniOrbitMap (mpAxialFlow θ₁ θ₂ p) = tangherliniOrbitMap p
    have hr : r (axialRot5 θ₁ θ₂ p.1) = r p.1 := by
      rw [← spatialRadius_eq_r, ← spatialRadius_eq_r, spatialRadius_axialRot5]
    simp [tangherliniOrbitMap, mpAxialFlow, hr, rho1_axialRot5, rho2_axialRot5]
  orbitMap_nonneg := fun p hp => by
    change p ∈ exteriorOf (mpTimeOrient 0) (mpEndChart 0) 2 at hp
    rw [mpExterior_eq 0 (Or.inl rfl)] at hp
    change 0 ≤ 2 * Real.sqrt (1 - 1 / r p.1 ^ 2) * rho1 p.1 * rho2 p.1
    have := rho1_nonneg p.1
    have := rho2_nonneg p.1
    positivity
  orbitMap_pos_iff := fun p hp => by
    let p' : mpOpen := p
    have hp' : p' ∈ exteriorOf (mpTimeOrient 0) (mpEndChart 0) 2 := hp
    rw [mpExterior_eq 0 (Or.inl rfl)] at hp'
    have hgt : 1 < r p'.1 := hp'
    have hrx : 0 < r p'.1 := by linarith
    have hs_pos : 0 < 1 - 1 / r p'.1 ^ 2 := by
      rw [sub_pos, div_lt_one (by positivity)]; nlinarith
    have hsr : 0 < 2 * Real.sqrt (1 - 1 / r p'.1 ^ 2) := by positivity
    change 0 < (tangherliniOrbitMap p').1 ↔
      (∀ c : Fin 2 → ℝ, c 0 • mpΦ₁ p' + c 1 • mpΦ₂ p' = 0 → c = 0)
    rw [mp_axial_indep_iff p']
    change 0 < 2 * Real.sqrt (1 - 1 / r p'.1 ^ 2) * rho1 p'.1 * rho2 p'.1 ↔
      0 < rho1 p'.1 ∧ 0 < rho2 p'.1
    constructor
    · intro hmul
      constructor
      · by_contra hle
        have h0 : rho1 p'.1 = 0 := le_antisymm (not_lt.mp hle) (rho1_nonneg p'.1)
        rw [h0] at hmul; linarith
      · by_contra hle
        have h0 : rho2 p'.1 = 0 := le_antisymm (not_lt.mp hle) (rho2_nonneg p'.1)
        rw [h0] at hmul; linarith
    · rintro ⟨h1, h2⟩; positivity
  orbitMap_surj_open := fun q hq => by
    have hL : 0 < Tangherlini.leftNorm q := Tangherlini.left_pos hq
    have hR : 0 < Tangherlini.rightNorm q := Tangherlini.right_pos hq
    let r1 : ℝ := Real.sqrt (Tangherlini.leftNorm q / 2)
    let r2 : ℝ := Real.sqrt (Tangherlini.rightNorm q / 2)
    let x : Coord5 := ![0, r1, 0, r2, 0]
    have ha0 : |q.2| < rad 0 q := by
      simpa using Tangherlini.rad_strict 0 hq
    have ha1 : |q.2 - 1| < rad 1 q := Tangherlini.rad_strict 1 hq
    have hsum_gt : 1 < rad 0 q + rad 1 q := by
      have h1 : q.2 < rad 0 q := (abs_lt.mp ha0).2
      have h2 : -q.2 < rad 0 q := by linarith [(abs_lt.mp ha0).1]
      have h3 : q.2 - 1 < rad 1 q := (abs_lt.mp ha1).2
      have h4 : -(q.2 - 1) < rad 1 q := by linarith [(abs_lt.mp ha1).1]
      linarith
    have hr1_sq : r1 ^ 2 = Tangherlini.leftNorm q / 2 := Real.sq_sqrt (by positivity)
    have hr2_sq : r2 ^ 2 = Tangherlini.rightNorm q / 2 := Real.sq_sqrt (by positivity)
    have hrx_sq : r x ^ 2 = (rad 0 q + rad 1 q + 1) / 2 := by
      rw [Ref.r_sq]
      change r1 ^ 2 + 0 ^ 2 + r2 ^ 2 + 0 ^ 2 = _
      rw [hr1_sq, hr2_sq, Tangherlini.leftNorm, Tangherlini.rightNorm]; ring
    have hrx_gt1 : 1 < r x := by
      have hnn : 0 ≤ r x := Real.sqrt_nonneg _
      nlinarith
    have hrx_pos : 0 < r x := by linarith
    let p : mpOpen := ⟨x, by change 0 < spatialRadius x; rw [spatialRadius_eq_r]; exact hrx_pos⟩
    refine ⟨p, ?_, ?_⟩
    · change p ∈ exteriorOf (mpTimeOrient 0) (mpEndChart 0) 2
      rw [mpExterior_eq 0 (Or.inl rfl)]
      exact hrx_gt1
    · have hrho1 : rho1 x = r1 := by
        unfold rho1; change Real.sqrt (r1 ^ 2 + 0 ^ 2) = r1
        rw [zero_pow (by decide), add_zero, Real.sqrt_sq (Real.sqrt_nonneg _)]
      have hrho2 : rho2 x = r2 := by
        unfold rho2; change Real.sqrt (r2 ^ 2 + 0 ^ 2) = r2
        rw [zero_pow (by decide), add_zero, Real.sqrt_sq (Real.sqrt_nonneg _)]
      have hH_pos : 0 < rad 0 q + rad 1 q + 1 := by linarith
      have hs_eq : 1 - 1 / r x ^ 2 = (rad 0 q + rad 1 q - 1) / (rad 0 q + rad 1 q + 1) := by
        have hrx2_ne : r x ^ 2 ≠ 0 := (pow_pos hrx_pos 2).ne'
        rw [hrx_sq]; field_simp [hH_pos.ne']; ring
      have hs_nn : 0 ≤ 1 - 1 / r x ^ 2 := by rw [hs_eq]; exact div_nonneg (by linarith) hH_pos.le
      apply Prod.ext
      · change 2 * Real.sqrt (1 - 1 / r x ^ 2) * rho1 x * rho2 x = q.1
        rw [hrho1, hrho2]
        have hst := Tangherlini.stationary_value q
        have hst_def : Tangherlini.stationary q = -q.1 ^ 2 / (Tangherlini.leftNorm q * Tangherlini.rightNorm q) := by
          rw [Tangherlini.stationary, ite_eq_right hq.ne']
        have hq1_sq : q.1 ^ 2 = ((rad 0 q + rad 1 q - 1) / (rad 0 q + rad 1 q + 1)) *
            (Tangherlini.leftNorm q * Tangherlini.rightNorm q) := by
          have hLR : Tangherlini.leftNorm q * Tangherlini.rightNorm q ≠ 0 := (mul_pos hL hR).ne'
          have hEq : -q.1 ^ 2 / (Tangherlini.leftNorm q * Tangherlini.rightNorm q) =
              -(rad 0 q + rad 1 q - 1) / (rad 0 q + rad 1 q + 1) := by
            rw [← hst_def, hst]; unfold Tangherlini.H; ring
          field_simp [hLR, hH_pos.ne'] at hEq ⊢
          linarith
        have hsq : (2 * Real.sqrt (1 - 1 / r x ^ 2) * r1 * r2) ^ 2 = q.1 ^ 2 := by
          calc (2 * Real.sqrt (1 - 1 / r x ^ 2) * r1 * r2) ^ 2
              = 4 * Real.sqrt (1 - 1 / r x ^ 2) ^ 2 * r1 ^ 2 * r2 ^ 2 := by ring
            _ = 4 * (1 - 1 / r x ^ 2) * (Tangherlini.leftNorm q / 2) * (Tangherlini.rightNorm q / 2) := by
                rw [Real.sq_sqrt hs_nn, hr1_sq, hr2_sq]
            _ = ((rad 0 q + rad 1 q - 1) / (rad 0 q + rad 1 q + 1)) *
                (Tangherlini.leftNorm q * Tangherlini.rightNorm q) := by rw [hs_eq]; ring
            _ = q.1 ^ 2 := hq1_sq.symm
        have hlhs_nn : 0 ≤ 2 * Real.sqrt (1 - 1 / r x ^ 2) * r1 * r2 := by positivity
        nlinarith
      · change rho2 x ^ 2 - (1 - 1 / r x ^ 2) * rho1 x ^ 2 = q.2
        rw [hrho1, hrho2, hr1_sq, hr2_sq, hs_eq, Tangherlini.leftNorm, Tangherlini.rightNorm]
        have hd0 := rad_sq 0 q
        have hd1 := rad_sq 1 q
        have hdiff_sq : rad 0 q ^ 2 - rad 1 q ^ 2 = 2 * q.2 - 1 := by linarith
        field_simp [hH_pos.ne']
        linear_combination hdiff_sq
  gram_pullback := fun p hp => by
    let p' : mpOpen := p
    have hp' : p' ∈ exteriorOf (mpTimeOrient 0) (mpEndChart 0) 2 := hp
    rw [mpExterior_eq 0 (Or.inl rfl)] at hp'
    have hgt : 1 < r p'.1 := hp'
    have hrx : 0 < r p'.1 := by linarith
    have hrads := tangherliniOrbitMap_rads hgt
    set s : ℝ := 1 - 1 / r p'.1 ^ 2
    have hsum : rho1 p'.1 ^ 2 + rho2 p'.1 ^ 2 = r p'.1 ^ 2 := rho1_sq_add_rho2_sq p'.1
    have h1s : (1 - s) * r p'.1 ^ 2 = 1 := by dsimp [s]; field_simp [hrx.ne']; ring
    have hleft : Tangherlini.leftNorm (tangherliniOrbitMap p') / 2 = rho1 p'.1 ^ 2 := by
      unfold Tangherlini.leftNorm
      rw [hrads.2]
      change (s * rho2 p'.1 ^ 2 + rho1 p'.1 ^ 2 -
        ((rho2 p'.1 ^ 2 - s * rho1 p'.1 ^ 2) - 1)) / 2 = rho1 p'.1 ^ 2
      linear_combination -((1 - s) * hsum + h1s) / 2
    have hright : Tangherlini.rightNorm (tangherliniOrbitMap p') / 2 = rho2 p'.1 ^ 2 := by
      unfold Tangherlini.rightNorm
      rw [hrads.1]
      change (rho2 p'.1 ^ 2 + s * rho1 p'.1 ^ 2 + ((rho2 p'.1 ^ 2 - s * rho1 p'.1 ^ 2) - 0)) / 2 =
        rho2 p'.1 ^ 2
      ring
    have hrad_sum : rad 0 (tangherliniOrbitMap p') + rad 1 (tangherliniOrbitMap p') =
        2 * r p'.1 ^ 2 - 1 := by
      rw [hrads.1, hrads.2]
      linear_combination (1 + s) * hsum - h1s
    have hstat : Tangherlini.stationary (tangherliniOrbitMap p') = 1 / r p'.1 ^ 2 - 1 := by
      rw [Tangherlini.stationary_value]
      unfold Tangherlini.H
      rw [hrad_sum]
      field_simp [hrx.ne']; ring
    have hgram := mpKillingGram_entries 0 p'
    have hm0 : Ref.mass 0 0 = 1 := by unfold Ref.mass; norm_num
    have hz1 := rho1_sq_eq_z1 hrx
    have hz2 := rho2_sq_eq_z2 hrx
    have hsym (u v : Coord5) : (mpMetric 0).form p' u v = (mpMetric 0).form p' v u :=
      (mpMetric 0).symmetric p' u v
    change Tangherlini.field.g (tangherliniOrbitMap p') =
      (killingBasisMatrix 1 !![1, 0; 0, 1])ᵀ *
        (Matrix.of fun i j : Fin 3 =>
          let K : Fin 3 → Coord5 := ![mpT p', mpΦ₁ p', mpΦ₂ p']
          (mpMetric 0).form p' (K i) (K j)) *
        killingBasisMatrix 1 !![1, 0; 0, 1]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Tangherlini.field, Tangherlini.gram, Tangherlini.tri, killingBasisMatrix,
        Matrix.mul_apply, Fin.sum_univ_three]
    · rw [hstat, hgram.1, hm0]; ring
    · rw [hgram.2.1]; ring
    · rw [hgram.2.2.1]; ring
    · rw [hsym (mpΦ₁ p') (mpT p'), hgram.2.1]; ring
    · rw [hleft, hgram.2.2.2.1, hz1]; ring
    · rw [hgram.2.2.2.2.1]; ring
    · rw [hsym (mpΦ₂ p') (mpT p'), hgram.2.2.1]; ring
    · rw [hsym (mpΦ₂ p') (mpΦ₁ p'), hgram.2.2.2.2.1]; ring
    · rw [hright, hgram.2.2.2.2.2, hz2]; ring
  generator_eq := by
    ext i; fin_cases i <;>
      simp [killingBasisMatrix, Tangherlini.rods, sphericalPattern, time, mpWitness,
        Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  horizonHomeo := torusGlued01_10_equiv_S3.symm
  horizon_equivariant := fun ψ₁ ψ₂ q => by
    let q' : S3 := q
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Int.cast_one, Int.cast_zero, one_mul, zero_mul, add_zero, zero_add]
    change mpHorizonEmb (torusGlued01_10_equiv_S3
      (torusGluedAct (0, 1) (1, 0) ψ₁ ψ₂ (torusGlued01_10_equiv_S3.symm q'))) =
      mpAxialFlow ψ₁ ψ₂ (mpHorizonEmb q')
    rw [torusGlued01_10_equiv_S3_act, Homeomorph.apply_symm_apply]
    exact (mpHorizonEmb_axial ψ₁ ψ₂ q').symm

/-- Nondegenerate `κ = 1 > 0` witness satisfies `WeylReduction` against `Tangherlini`. -/
theorem mpWitness_weylReduction_zero :
    WeylReduction (mpWitness 0 (Or.inl rfl)) Tangherlini.field Tangherlini.rods :=
  ⟨mpWitness_weylReductionData_zero⟩

/-! ## Section 3: `WeylReduction` for `a = 1` (5D extremal equal-spin Myers–Perry) -/

/-- Explicit orbit map from `mpOpen` to the Weyl half-plane for 5D extremal Myers–Perry. -/
def extremeMPOrbitMap (p : mpOpen) : Plane :=
  (2 * (1 - 1 / r p.1 ^ 2) * rho1 p.1 * rho2 p.1,
    (1 - 1 / r p.1 ^ 2) * (rho2 p.1 ^ 2 - rho1 p.1 ^ 2))

lemma extremeMPOrbitMap_rad0_cs0 {p : mpOpen} (hp : 1 < r p.1) :
    rad 0 (extremeMPOrbitMap p) = r p.1 ^ 2 - 1 ∧
    cs 0 (extremeMPOrbitMap p) = (rho2 p.1 ^ 2 - rho1 p.1 ^ 2) / r p.1 ^ 2 := by
  have hrx : 0 < r p.1 := by linarith
  have hsum : rho1 p.1 ^ 2 + rho2 p.1 ^ 2 = r p.1 ^ 2 := rho1_sq_add_rho2_sq p.1
  have hr2m1 : 0 < r p.1 ^ 2 - 1 := by nlinarith
  have hrad : rad 0 (extremeMPOrbitMap p) = r p.1 ^ 2 - 1 := by
    unfold rad extremeMPOrbitMap
    have hsq : (2 * (1 - 1 / r p.1 ^ 2) * rho1 p.1 * rho2 p.1) ^ 2 +
        ((1 - 1 / r p.1 ^ 2) * (rho2 p.1 ^ 2 - rho1 p.1 ^ 2) - 0) ^ 2 =
        (r p.1 ^ 2 - 1) ^ 2 := by
      have h1 : (2 * (1 - 1 / r p.1 ^ 2) * rho1 p.1 * rho2 p.1) ^ 2 +
          ((1 - 1 / r p.1 ^ 2) * (rho2 p.1 ^ 2 - rho1 p.1 ^ 2) - 0) ^ 2 =
          ((1 - 1 / r p.1 ^ 2) * (rho1 p.1 ^ 2 + rho2 p.1 ^ 2)) ^ 2 := by ring
      rw [h1, hsum]
      congr 1
      field_simp [hrx.ne']
    change Real.sqrt ((2 * (1 - 1 / r p.1 ^ 2) * rho1 p.1 * rho2 p.1) ^ 2 +
      ((1 - 1 / r p.1 ^ 2) * (rho2 p.1 ^ 2 - rho1 p.1 ^ 2) - 0) ^ 2) = r p.1 ^ 2 - 1
    rw [hsq, Real.sqrt_sq hr2m1.le]
  refine ⟨hrad, ?_⟩
  unfold cs
  rw [hrad]
  change ((1 - 1 / r p.1 ^ 2) * (rho2 p.1 ^ 2 - rho1 p.1 ^ 2) - 0) / (r p.1 ^ 2 - 1) =
    (rho2 p.1 ^ 2 - rho1 p.1 ^ 2) / r p.1 ^ 2
  field_simp [hrx.ne', hr2m1.ne']
  ring

/-- Explicit geometrically faithful `WeylReductionData` for `a = 1` (5D extremal equal-spin MP). -/
def mpWitness_weylReductionData_one :
    WeylReductionData (mpWitness 1 (Or.inr rfl)) ExtremeMP.field ExtremeMP.rods where
  exterior := ExtremeMP.exterior
  degenerate_iff := by
    simp [ExtremeMP.rods, sphericalPattern, mpWitness]
  timeScale := 1
  timeScale_pos := zero_lt_one
  basis := !![-1, 0; 0, -1]
  basis_unimodular := Or.inl (by decide)
  orbitMap := extremeMPOrbitMap
  orbitMap_continuous := by
    have hr_cont : ContinuousOn (fun p : mpOpen => r p.1) (mpWitness 1 (Or.inr rfl)).exterior :=
      (Ref.continuous_r.comp continuous_subtype_val).continuousOn
    have hrad_ne : ∀ p ∈ (mpWitness 1 (Or.inr rfl)).exterior, r p.1 ^ 2 ≠ 0 := by
      intro p hp
      change p ∈ exteriorOf (mpTimeOrient 1) (mpEndChart 1) 2 at hp
      rw [mpExterior_eq 1 (Or.inr rfl)] at hp
      have hgt : 1 < r p.1 := hp
      exact (pow_pos (by linarith : 0 < r p.1) 2).ne'
    have hs_cont : ContinuousOn (fun p : mpOpen => 1 - 1 / r p.1 ^ 2)
        (mpWitness 1 (Or.inr rfl)).exterior :=
      continuousOn_const.sub (continuousOn_const.div (hr_cont.pow 2) hrad_ne)
    have h1_cont : ContinuousOn (fun p : mpOpen => rho1 p.1) (mpWitness 1 (Or.inr rfl)).exterior :=
      (continuous_rho1.comp continuous_subtype_val).continuousOn
    have h2_cont : ContinuousOn (fun p : mpOpen => rho2 p.1) (mpWitness 1 (Or.inr rfl)).exterior :=
      (continuous_rho2.comp continuous_subtype_val).continuousOn
    exact (((continuousOn_const.mul hs_cont).mul h1_cont).mul h2_cont).prodMk
      (hs_cont.mul ((h2_cont.pow 2).sub (h1_cont.pow 2)))
  orbitMap_smooth_regular := by
    intro p ⟨hp_ext, hp_pos⟩
    change p ∈ exteriorOf (mpTimeOrient 1) (mpEndChart 1) 2 at hp_ext
    rw [mpExterior_eq 1 (Or.inr rfl)] at hp_ext
    have hgt : 1 < r p.1 := hp_ext
    have hrx : 0 < r p.1 := by linarith
    have hs_pos : 0 < 1 - 1 / r p.1 ^ 2 := by
      rw [sub_pos, div_lt_one (by positivity)]; nlinarith
    have h12 : 0 < rho1 p.1 ∧ 0 < rho2 p.1 := by
      have hmul : 0 < 2 * (1 - 1 / r p.1 ^ 2) * rho1 p.1 * rho2 p.1 := hp_pos
      constructor
      · by_contra hle
        have h0 : rho1 p.1 = 0 := le_antisymm (not_lt.mp hle) (rho1_nonneg p.1)
        rw [h0] at hmul; linarith
      · by_contra hle
        have h0 : rho2 p.1 = 0 := le_antisymm (not_lt.mp hle) (rho2_nonneg p.1)
        rw [h0] at hmul; linarith
    have hr_sm : ContDiffAt ℝ ∞ r p.1 := Ref.smooth_r.contDiffAt (Ref.open_domain.mem_nhds hrx)
    have hs_sm : ContDiffAt ℝ ∞ (fun x : Coord5 => 1 - 1 / r x ^ 2) p.1 :=
      contDiffAt_const.sub (contDiffAt_const.div (hr_sm.pow 2) (pow_pos hrx 2).ne')
    have h1_sm : ContDiffAt ℝ ∞ rho1 p.1 := contDiffAt_rho1 h12.1
    have h2_sm : ContDiffAt ℝ ∞ rho2 p.1 := contDiffAt_rho2 h12.2
    have hcd : ContDiffAt ℝ ∞ (fun x : Coord5 =>
        (2 * (1 - 1 / r x ^ 2) * rho1 x * rho2 x,
          (1 - 1 / r x ^ 2) * (rho2 x ^ 2 - rho1 x ^ 2))) p.1 :=
      (((contDiffAt_const.mul hs_sm).mul h1_sm).mul h2_sm).prodMk
        (hs_sm.mul ((h2_sm.pow 2).sub (h1_sm.pow 2)))
    exact (contMDiffAt_mpOpen_to_plane hcd).contMDiffWithinAt
  orbitMap_station := fun s p _ => by
    change extremeMPOrbitMap (mpStationFlow s p) = extremeMPOrbitMap p
    simp [extremeMPOrbitMap, mpStationFlow, r_timeShift5, rho1_timeShift5, rho2_timeShift5]
  orbitMap_axial := fun θ₁ θ₂ p _ => by
    change extremeMPOrbitMap (mpAxialFlow θ₁ θ₂ p) = extremeMPOrbitMap p
    have hr : r (axialRot5 θ₁ θ₂ p.1) = r p.1 := by
      rw [← spatialRadius_eq_r, ← spatialRadius_eq_r, spatialRadius_axialRot5]
    simp [extremeMPOrbitMap, mpAxialFlow, hr, rho1_axialRot5, rho2_axialRot5]
  orbitMap_nonneg := fun p hp => by
    change p ∈ exteriorOf (mpTimeOrient 1) (mpEndChart 1) 2 at hp
    rw [mpExterior_eq 1 (Or.inr rfl)] at hp
    have hgt : 1 < r p.1 := hp
    have hrx : 0 < r p.1 := by linarith
    have hs_pos : 0 < 1 - 1 / r p.1 ^ 2 := by
      rw [sub_pos, div_lt_one (by positivity)]; nlinarith
    change 0 ≤ 2 * (1 - 1 / r p.1 ^ 2) * rho1 p.1 * rho2 p.1
    have := rho1_nonneg p.1
    have := rho2_nonneg p.1
    positivity
  orbitMap_pos_iff := fun p hp => by
    let p' : mpOpen := p
    have hp' : p' ∈ exteriorOf (mpTimeOrient 1) (mpEndChart 1) 2 := hp
    rw [mpExterior_eq 1 (Or.inr rfl)] at hp'
    have hgt : 1 < r p'.1 := hp'
    have hrx : 0 < r p'.1 := by linarith
    have hs_pos : 0 < 1 - 1 / r p'.1 ^ 2 := by
      rw [sub_pos, div_lt_one (by positivity)]; nlinarith
    change 0 < (extremeMPOrbitMap p').1 ↔
      (∀ c : Fin 2 → ℝ, c 0 • mpΦ₁ p' + c 1 • mpΦ₂ p' = 0 → c = 0)
    rw [mp_axial_indep_iff p']
    change 0 < 2 * (1 - 1 / r p'.1 ^ 2) * rho1 p'.1 * rho2 p'.1 ↔
      0 < rho1 p'.1 ∧ 0 < rho2 p'.1
    constructor
    · intro hmul
      constructor
      · by_contra hle
        have h0 : rho1 p'.1 = 0 := le_antisymm (not_lt.mp hle) (rho1_nonneg p'.1)
        rw [h0] at hmul; linarith
      · by_contra hle
        have h0 : rho2 p'.1 = 0 := le_antisymm (not_lt.mp hle) (rho2_nonneg p'.1)
        rw [h0] at hmul; linarith
    · rintro ⟨h1, h2⟩; positivity
  orbitMap_surj_open := fun q hq => by
    let R : ℝ := rad 0 q
    let t : ℝ := cs 0 q
    have hR : 0 < R := rad_open 0 hq
    have ht_lt : |q.2| < R := by simpa [R] using Tangherlini.rad_strict 0 hq
    have ht1 : t < 1 := by
      dsimp [t, cs]; rw [sub_zero, div_lt_one hR]; exact (abs_lt.mp ht_lt).2
    have htm1 : -1 < t := by
      dsimp [t, cs]; rw [sub_zero, lt_div_iff₀ hR]; linarith [(abs_lt.mp ht_lt).1]
    let r1 : ℝ := Real.sqrt ((R + 1) * (1 - t) / 2)
    let r2 : ℝ := Real.sqrt ((R + 1) * (1 + t) / 2)
    let x : Coord5 := ![0, r1, 0, r2, 0]
    have hr1_sq : r1 ^ 2 = (R + 1) * (1 - t) / 2 := Real.sq_sqrt (by nlinarith)
    have hr2_sq : r2 ^ 2 = (R + 1) * (1 + t) / 2 := Real.sq_sqrt (by nlinarith)
    have hrx_sq : r x ^ 2 = R + 1 := by
      rw [Ref.r_sq]
      change r1 ^ 2 + 0 ^ 2 + r2 ^ 2 + 0 ^ 2 = R + 1
      rw [hr1_sq, hr2_sq]; ring
    have hrx_gt1 : 1 < r x := by
      have hnn : 0 ≤ r x := Real.sqrt_nonneg _
      nlinarith
    have hrx_pos : 0 < r x := by linarith
    let p : mpOpen := ⟨x, by change 0 < spatialRadius x; rw [spatialRadius_eq_r]; exact hrx_pos⟩
    refine ⟨p, ?_, ?_⟩
    · change p ∈ exteriorOf (mpTimeOrient 1) (mpEndChart 1) 2
      rw [mpExterior_eq 1 (Or.inr rfl)]
      exact hrx_gt1
    · have hrho1 : rho1 x = r1 := by
        unfold rho1; change Real.sqrt (r1 ^ 2 + 0 ^ 2) = r1
        rw [zero_pow (by decide), add_zero, Real.sqrt_sq (Real.sqrt_nonneg _)]
      have hrho2 : rho2 x = r2 := by
        unfold rho2; change Real.sqrt (r2 ^ 2 + 0 ^ 2) = r2
        rw [zero_pow (by decide), add_zero, Real.sqrt_sq (Real.sqrt_nonneg _)]
      have hs_eq : 1 - 1 / r x ^ 2 = R / (R + 1) := by
        rw [hrx_sq]; field_simp [(by linarith : R + 1 ≠ 0)]; ring
      have hRt : R * t = q.2 := by
        dsimp [t, cs]; rw [sub_zero, mul_div_cancel₀ _ hR.ne']
      apply Prod.ext
      · change 2 * (1 - 1 / r x ^ 2) * rho1 x * rho2 x = q.1
        rw [hrho1, hrho2, hs_eq]
        have hsq : (2 * (R / (R + 1)) * r1 * r2) ^ 2 = q.1 ^ 2 := by
          have hd0 : R ^ 2 = q.1 ^ 2 + q.2 ^ 2 := by simpa [R] using rad_sq 0 q
          have h1 : (2 * (R / (R + 1)) * r1 * r2) ^ 2 =
              4 * (R / (R + 1)) ^ 2 * r1 ^ 2 * r2 ^ 2 := by ring
          rw [h1, hr1_sq, hr2_sq]
          have h2 : 4 * (R / (R + 1)) ^ 2 * ((R + 1) * (1 - t) / 2) * ((R + 1) * (1 + t) / 2) =
              R ^ 2 - (R * t) ^ 2 := by
            field_simp [(by linarith : R + 1 ≠ 0)]; ring
          rw [h2, hRt]; linarith
        have hlhs_nn : 0 ≤ 2 * (R / (R + 1)) * r1 * r2 := by positivity
        nlinarith
      · change (1 - 1 / r x ^ 2) * (rho2 x ^ 2 - rho1 x ^ 2) = q.2
        rw [hrho1, hrho2, hr1_sq, hr2_sq, hs_eq]
        have h1 : R / (R + 1) * ((R + 1) * (1 + t) / 2 - (R + 1) * (1 - t) / 2) = R * t := by
          field_simp [(by linarith : R + 1 ≠ 0)]; ring
        rw [h1, hRt]
  gram_pullback := fun p hp => by
    let p' : mpOpen := p
    have hp' : p' ∈ exteriorOf (mpTimeOrient 1) (mpEndChart 1) 2 := hp
    rw [mpExterior_eq 1 (Or.inr rfl)] at hp'
    have hgt : 1 < r p'.1 := hp'
    have hrx : 0 < r p'.1 := by linarith
    have hrc := extremeMPOrbitMap_rad0_cs0 hgt
    set z₁ : ℝ := Ref.n p'.1 1 ^ 2 + Ref.n p'.1 2 ^ 2
    set z₂ : ℝ := Ref.n p'.1 3 ^ 2 + Ref.n p'.1 4 ^ 2
    have hunit : z₁ + z₂ = 1 := by
      dsimp [z₁, z₂]; linear_combination Ref.unit hrx
    have hz1 := rho1_sq_eq_z1 hrx
    have hz2 := rho2_sq_eq_z2 hrx
    have ht_eq : cs 0 (extremeMPOrbitMap p') = z₂ - z₁ := by
      rw [hrc.2, hz1, hz2]
      field_simp [hrx.ne']
      rfl
    have h1mt : 1 - cs 0 (extremeMPOrbitMap p') = 2 * z₁ := by rw [ht_eq]; linarith
    have h1pt : 1 + cs 0 (extremeMPOrbitMap p') = 2 * z₂ := by rw [ht_eq]; linarith
    have hH : ExtremeMP.H (rad 0 (extremeMPOrbitMap p')) = 1 / (r p'.1 ^ 2 + 1) := by
      unfold ExtremeMP.H; rw [hrc.1]; congr 1; ring
    have hm1 : Ref.mass 1 1 = 4 := by unfold Ref.mass; norm_num
    have hgram := mpKillingGram_entries 1 p'
    have hsym (u v : Coord5) : (mpMetric 1).form p' u v = (mpMetric 1).form p' v u :=
      (mpMetric 1).symmetric p' u v
    change ExtremeMP.G (rad 0 (extremeMPOrbitMap p')) (cs 0 (extremeMPOrbitMap p')) =
      (killingBasisMatrix 1 !![-1, 0; 0, -1])ᵀ *
        (Matrix.of fun i j : Fin 3 =>
          let K : Fin 3 → Coord5 := ![mpT p', mpΦ₁ p', mpΦ₂ p']
          (mpMetric 1).form p' (K i) (K j)) *
        killingBasisMatrix 1 !![-1, 0; 0, -1]
    rw [ExtremeMP.G_form]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [killingBasisMatrix, Matrix.mul_apply, Fin.sum_univ_three]
    · rw [hH, hgram.1, hm1]; ring
    · rw [h1mt, hH, hgram.2.1, hm1]; ring
    · rw [h1pt, hH, hgram.2.2.1, hm1]; ring
    · rw [h1mt, hH, hsym (mpΦ₁ p') (mpT p'), hgram.2.1, hm1]; ring
    · rw [hH, hrc.1, h1mt, hgram.2.2.2.1, hm1]; ring
    · have h1mt2 : 1 - cs 0 (extremeMPOrbitMap p') ^ 2 = 4 * z₁ * z₂ := by
        linear_combination (1 + cs 0 (extremeMPOrbitMap p')) * h1mt + 2 * z₁ * h1pt
      rw [h1mt2, hH, hgram.2.2.2.2.1, hm1]; ring
    · rw [h1pt, hH, hsym (mpΦ₂ p') (mpT p'), hgram.2.2.1, hm1]; ring
    · have h1mt2 : 1 - cs 0 (extremeMPOrbitMap p') ^ 2 = 4 * z₁ * z₂ := by
        linear_combination (1 + cs 0 (extremeMPOrbitMap p')) * h1mt + 2 * z₁ * h1pt
      rw [h1mt2, hH, hsym (mpΦ₂ p') (mpΦ₁ p'), hgram.2.2.2.2.1, hm1]; ring
    · rw [hH, hrc.1, h1pt, hgram.2.2.2.2.2, hm1]; ring
  generator_eq := by
    ext i; fin_cases i <;>
      simp [killingBasisMatrix, ExtremeMP.rods, sphericalPattern, ExtremeMP.generator, mpWitness,
        Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num
  horizonHomeo := conjS3.trans torusGlued01_10_equiv_S3.symm
  horizon_equivariant := fun ψ₁ ψ₂ q => by
    let q' : S3 := q
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Int.cast_neg, Int.cast_one, Int.cast_zero, neg_mul, one_mul, zero_mul, add_zero, zero_add]
    change mpHorizonEmb (conjS3 (torusGlued01_10_equiv_S3
      (torusGluedAct (0, 1) (1, 0) ψ₁ ψ₂ (torusGlued01_10_equiv_S3.symm (conjS3 q'))))) =
      mpAxialFlow (-ψ₁) (-ψ₂) (mpHorizonEmb q')
    rw [torusGlued01_10_equiv_S3_act, Homeomorph.apply_symm_apply, conjS3_rotS3]
    have hinv : conjS3 (conjS3 q') = q' := conjS3Fun_invol q'
    rw [hinv]
    exact (mpHorizonEmb_axial (-ψ₁) (-ψ₂) q').symm

/-- Degenerate `κ = 0` witness satisfies `WeylReduction` against `ExtremeMP`. -/
theorem mpWitness_weylReduction_one :
    WeylReduction (mpWitness 1 (Or.inr rfl)) ExtremeMP.field ExtremeMP.rods :=
  ⟨mpWitness_weylReductionData_one⟩

/-! ## Section 4: `Claim.nonvacuousWitnesses` -/

/-- Joint non-vacuity of `SmoothVacuumBlackHoleExterior` and `WeylReduction` in both
the nondegenerate (`κ > 0`) and degenerate (`κ = 0`) surface-gravity regimes. -/
theorem nonvacuousWitnesses_proof : Claim.nonvacuousWitnesses := by
  refine ⟨?_, ?_⟩
  · refine ⟨mpWitness 0 (Or.inl rfl), Tangherlini.field, Tangherlini.rods, ?_,
      ⟨Homeomorph.refl S3⟩, mpWitness_weylReduction_zero⟩
    simp [mpWitness]
  · refine ⟨mpWitness 1 (Or.inr rfl), ExtremeMP.field, ExtremeMP.rods, ?_,
      ⟨Homeomorph.refl S3⟩, mpWitness_weylReduction_one⟩
    simp [mpWitness]

end

end TruthMines.Results.VacuumBlackLensNonexistence
