/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.ExitPackaging5

/-!
# Global Pole-Free 5D Extremal Myers–Perry Pure-Vacuum Horizon Collar Satisfiability Witness

Establishes machine-verified satisfiability of the entry data and selected
Killing-flow exit predicates for arbitrary nonzero angular-velocity pairs.
The particular irrational pair `(1, sqrt 2)` satisfies the complete premises
of Claim 2, by `claim2_premises_nonempty`. These facts concern the already
symmetric near-horizon geometry, not the full asymptotically flat family or
the complete Claim 2 conclusion for all pairs. The witness uses the
exact 5D equal-spin (`a = b`) extremal Myers–Perry vacuum near-horizon collar geometry
(Kunduri–Lucietti, `arXiv:0806.2051`, §2.2 eq. (4)) in global pole-free Cartesian coordinates on
`ℝ_u × {X ∈ ℝ⁴ | 1/2 < ‖X‖ < 3/2} ⊂ ℝ⁵`.
-/

@[expose] public section

noncomputable section

open Filter Finset Function intervalIntegral Matrix Set
open scoped ContDiff Real Topology

open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity

/-! ### 1. Explicit `SO(2) × SO(2)`-Equivariant `S³` Tubular Horizon Shell `unitSphere3Shell` -/

/-- Squared Euclidean radius `ρ²(X) = X₀² + X₁² + X₂² + X₃²` on `ℝ⁴`. -/
def rhoSq4 (X : Vec4) : ℝ :=
  (X 0) ^ 2 + (X 1) ^ 2 + (X 2) ^ 2 + (X 3) ^ 2

/-- Euclidean radius `ρ(X) = √(X₀² + X₁² + X₂² + X₃²)` on `ℝ⁴`. -/
def rho4 (X : Vec4) : ℝ :=
  Real.sqrt (rhoSq4 X)

/-- Open spherical shell `U_{S³} = {X ∈ ℝ⁴ | 1/4 < ρ²(X) < 9/4}` (`1/2 < ρ(X) < 3/2`). -/
def sphere3ShellSet : Set Vec4 :=
  {X : Vec4 | (1 / 4 : ℝ) < rhoSq4 X} ∩ {X : Vec4 | rhoSq4 X < (9 / 4 : ℝ)}

/-- Signed distance `r_{S³}(X) = ρ(X) - 1` to the unit `3`-sphere `S³ ⊂ ℝ⁴`. -/
def sphere3RadFn (X : Vec4) : ℝ :=
  rho4 X - 1

/-- Homogeneous degree-0 Hopf meridian invariant
`y_{S³}(X) = (X₀² + X₁² - X₂² - X₃²) / ρ²(X) ∈ [-1, 1]` on `ℝ⁴ \ {0}`. -/
def sphere3MeridianFn (X : Vec4) : ℝ :=
  ((X 0) ^ 2 + (X 1) ^ 2 - (X 2) ^ 2 - (X 3) ^ 2) / rhoSq4 X

/-- Hopf parameterization `(y, θ₁, θ₂) ↦ (√((1+y)/2) cos θ₁, √((1+y)/2) sin θ₁,
√((1-y)/2) cos θ₂, √((1-y)/2) sin θ₂)` of `S³ ⊂ ℝ⁴` over `[-1, 1] × [0, 2π]²`. -/
def hopfChart3 (y θ₁ θ₂ : ℝ) : Vec4 :=
  mkVec4 (Real.sqrt ((1 + y) / 2) * Real.cos θ₁)
         (Real.sqrt ((1 + y) / 2) * Real.sin θ₁)
         (Real.sqrt ((1 - y) / 2) * Real.cos θ₂)
         (Real.sqrt ((1 - y) / 2) * Real.sin θ₂)

/-- Smooth great-circle meridian arc `α ↦ (cos(α/2), 0, sin(α/2), 0) ∈ S³`. -/
def hopfMeridianArc (α : ℝ) : Vec4 :=
  mkVec4 (Real.cos (α / 2)) 0 (Real.sin (α / 2)) 0

lemma contDiff_rhoSq4 : ContDiff ℝ (⊤ : ℕ∞) rhoSq4 := by
  have h : ∀ i : Fin 4, ContDiff ℝ (⊤ : ℕ∞) (fun X : Vec4 => (X i) ^ 2) :=
    fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.pow 2
  exact (((h 0).add (h 1)).add (h 2)).add (h 3)

lemma isOpen_sphere3ShellSet : IsOpen sphere3ShellSet :=
  (isOpen_lt continuous_const contDiff_rhoSq4.continuous).inter
    (isOpen_lt contDiff_rhoSq4.continuous continuous_const)

lemma rhoSq4_pos_of_mem {X : Vec4} (hX : X ∈ sphere3ShellSet) : 0 < rhoSq4 X :=
  lt_trans (by norm_num) hX.1

lemma rho4_bounds_of_mem {X : Vec4} (hX : X ∈ sphere3ShellSet) :
    (1 / 2 : ℝ) < rho4 X ∧ rho4 X < (3 / 2 : ℝ) := by
  unfold rho4
  constructor
  · calc
      (1 / 2 : ℝ) = Real.sqrt (1 / 4 : ℝ) := by
        rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      _ < Real.sqrt (rhoSq4 X) := Real.sqrt_lt_sqrt (by norm_num) hX.1
  · calc
      Real.sqrt (rhoSq4 X) < Real.sqrt (9 / 4 : ℝ) :=
        Real.sqrt_lt_sqrt (rhoSq4_pos_of_mem hX).le hX.2
      _ = (3 / 2 : ℝ) := by
        rw [show (9 / 4 : ℝ) = (3 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

lemma rho4_pos_of_mem {X : Vec4} (hX : X ∈ sphere3ShellSet) : 0 < rho4 X :=
  lt_trans (by norm_num) (rho4_bounds_of_mem hX).1

lemma rho4_sq_of_mem {X : Vec4} (hX : X ∈ sphere3ShellSet) : (rho4 X) ^ 2 = rhoSq4 X :=
  Real.sq_sqrt (rhoSq4_pos_of_mem hX).le

lemma contDiffOn_rho4 : ContDiffOn ℝ (⊤ : ℕ∞) rho4 sphere3ShellSet :=
  contDiff_rhoSq4.contDiffOn.sqrt fun _ hX => (rhoSq4_pos_of_mem hX).ne'

lemma contDiffOn_sphere3RadFn : ContDiffOn ℝ (⊤ : ℕ∞) sphere3RadFn sphere3ShellSet :=
  contDiffOn_rho4.sub contDiffOn_const

lemma contDiffOn_sphere3MeridianFn : ContDiffOn ℝ (⊤ : ℕ∞) sphere3MeridianFn sphere3ShellSet := by
  have h : ∀ i : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun X : Vec4 => (X i) ^ 2) sphere3ShellSet :=
    fun i => ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.pow 2).contDiffOn
  exact ((((h 0).add (h 1)).sub (h 2)).sub (h 3)).div contDiff_rhoSq4.contDiffOn
    fun _ hX => (rhoSq4_pos_of_mem hX).ne'

lemma rhoSq4_rotT2_4 (ψ₁ ψ₂ : ℝ) (X : Vec4) : rhoSq4 (rotT2_4 ψ₁ ψ₂ X) = rhoSq4 X := by
  unfold rhoSq4 rotT2_4 mkVec4
  simp only [WithLp.equiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Fin.isValue]
  have h1 := Real.cos_sq_add_sin_sq ψ₁
  have h2 := Real.cos_sq_add_sin_sq ψ₂
  linear_combination ((X 0) ^ 2 + (X 1) ^ 2) * h1 + ((X 2) ^ 2 + (X 3) ^ 2) * h2

lemma sphere3MeridianFn_rotT2_4 (ψ₁ ψ₂ : ℝ) (X : Vec4) :
    sphere3MeridianFn (rotT2_4 ψ₁ ψ₂ X) = sphere3MeridianFn X := by
  unfold sphere3MeridianFn
  rw [rhoSq4_rotT2_4]
  congr 1
  unfold rotT2_4 mkVec4
  simp only [WithLp.equiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Fin.isValue]
  have h1 := Real.cos_sq_add_sin_sq ψ₁
  have h2 := Real.cos_sq_add_sin_sq ψ₂
  linear_combination ((X 0) ^ 2 + (X 1) ^ 2) * h1 - ((X 2) ^ 2 + (X 3) ^ 2) * h2

private lemma hasDerivAt_sq_shift (a c : ℝ) :
    HasDerivAt (fun t : ℝ => (a + t) ^ 2 + c) (2 * a) 0 := by
  have h := (((hasDerivAt_id (0 : ℝ)).const_add a).pow 2).add_const c
  convert h using 1
  · ext t; simp
  · simp

private lemma hasDerivAt_sub_sq_shift (c a : ℝ) :
    HasDerivAt (fun t : ℝ => c - (a + t) ^ 2) (-2 * a) 0 := by
  have h := (((hasDerivAt_id (0 : ℝ)).const_add a).pow 2).const_sub c
  convert h using 1
  · ext t; simp
  · simp

lemma pderiv4_sphere3RadFn {X : Vec4} (hX : X ∈ sphere3ShellSet) (i : Fin 4) :
    pderiv4 i sphere3RadFn X = X i / rho4 X := by
  have hd_at : DifferentiableAt ℝ sphere3RadFn (X + (0 : ℝ) • basisVec4 i) := by
    simpa using (contDiffOn_sphere3RadFn.contDiffAt
      (isOpen_sphere3ShellSet.mem_nhds hX)).differentiableAt (by simp)
  have hγ : HasDerivAt (fun t : ℝ => X + t • basisVec4 i) (basisVec4 i) 0 := by
    have h1 := (hasDerivAt_id (0 : ℝ)).smul_const (basisVec4 i)
    rw [one_smul] at h1
    simpa using h1.const_add X
  have hc1 : HasDerivAt (fun t : ℝ => sphere3RadFn (X + t • basisVec4 i))
      (pderiv4 i sphere3RadFn X) 0 := by
    have hc := hd_at.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hγ
    convert hc using 1
    · ext t; rfl
    · simp [pderiv4, Coordinate.partialAlong]
  have hsq_d : HasDerivAt (fun t : ℝ => rhoSq4 (X + t • basisVec4 i)) (2 * X i) 0 := by
    fin_cases i
    · change HasDerivAt (fun t : ℝ => rhoSq4 (X + t • basisVec4 0)) (2 * X 0) 0
      have hfn : (fun t : ℝ => rhoSq4 (X + t • basisVec4 0)) =
          fun t => (X 0 + t) ^ 2 + ((X 1) ^ 2 + (X 2) ^ 2 + (X 3) ^ 2) := by
        ext t; simp [rhoSq4, basisVec4, EuclideanSpace.single]; ring
      rw [hfn]; exact hasDerivAt_sq_shift (X 0) _
    · change HasDerivAt (fun t : ℝ => rhoSq4 (X + t • basisVec4 1)) (2 * X 1) 0
      have hfn : (fun t : ℝ => rhoSq4 (X + t • basisVec4 1)) =
          fun t => (X 1 + t) ^ 2 + ((X 0) ^ 2 + (X 2) ^ 2 + (X 3) ^ 2) := by
        ext t; simp [rhoSq4, basisVec4, EuclideanSpace.single]; ring
      rw [hfn]; exact hasDerivAt_sq_shift (X 1) _
    · change HasDerivAt (fun t : ℝ => rhoSq4 (X + t • basisVec4 2)) (2 * X 2) 0
      have hfn : (fun t : ℝ => rhoSq4 (X + t • basisVec4 2)) =
          fun t => (X 2 + t) ^ 2 + ((X 0) ^ 2 + (X 1) ^ 2 + (X 3) ^ 2) := by
        ext t; simp [rhoSq4, basisVec4, EuclideanSpace.single]; ring
      rw [hfn]; exact hasDerivAt_sq_shift (X 2) _
    · change HasDerivAt (fun t : ℝ => rhoSq4 (X + t • basisVec4 3)) (2 * X 3) 0
      have hfn : (fun t : ℝ => rhoSq4 (X + t • basisVec4 3)) =
          fun t => (X 3 + t) ^ 2 + ((X 0) ^ 2 + (X 1) ^ 2 + (X 2) ^ 2) := by
        ext t; simp [rhoSq4, basisVec4, EuclideanSpace.single]; ring
      rw [hfn]; exact hasDerivAt_sq_shift (X 3) _
  have hsq0 : rhoSq4 (X + (0 : ℝ) • basisVec4 i) ≠ 0 := by
    simpa using (rhoSq4_pos_of_mem hX).ne'
  have hc2 : HasDerivAt (fun t : ℝ => sphere3RadFn (X + t • basisVec4 i)) (X i / rho4 X) 0 := by
    unfold sphere3RadFn rho4
    convert (hsq_d.sqrt hsq0).sub_const 1 using 1
    simp only [zero_smul, add_zero]
    have hρ_ne : Real.sqrt (rhoSq4 X) ≠ 0 := (rho4_pos_of_mem hX).ne'
    field_simp [hρ_ne]
  exact hc1.unique hc2

lemma pderiv4_sphere3MeridianFn_unit {q : Vec4} (hq : q ∈ sphere3ShellSet)
    (hq1 : rhoSq4 q = 1) :
    pderiv4 0 sphere3MeridianFn q = 2 * q 0 * (1 - sphere3MeridianFn q) ∧
    pderiv4 1 sphere3MeridianFn q = 2 * q 1 * (1 - sphere3MeridianFn q) ∧
    pderiv4 2 sphere3MeridianFn q = -2 * q 2 * (1 + sphere3MeridianFn q) ∧
    pderiv4 3 sphere3MeridianFn q = -2 * q 3 * (1 + sphere3MeridianFn q) := by
  have hd_lhs : ∀ i : Fin 4,
      HasDerivAt (fun t : ℝ => sphere3MeridianFn (q + t • basisVec4 i))
        (pderiv4 i sphere3MeridianFn q) 0 := fun i => by
    have hd_at : DifferentiableAt ℝ sphere3MeridianFn (q + (0 : ℝ) • basisVec4 i) := by
      simpa using (contDiffOn_sphere3MeridianFn.contDiffAt
        (isOpen_sphere3ShellSet.mem_nhds hq)).differentiableAt (by simp)
    have hγ : HasDerivAt (fun t : ℝ => q + t • basisVec4 i) (basisVec4 i) 0 := by
      have h1 := (hasDerivAt_id (0 : ℝ)).smul_const (basisVec4 i)
      rw [one_smul] at h1
      simpa using h1.const_add q
    have hc := hd_at.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hγ
    convert hc using 1
    · ext t; rfl
    · simp [pderiv4, Coordinate.partialAlong]
  let N0 : ℝ := (q 0) ^ 2 + (q 1) ^ 2 - (q 2) ^ 2 - (q 3) ^ 2
  have hy_eq : sphere3MeridianFn q = N0 := by simp [sphere3MeridianFn, hq1, N0]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hfn : (fun t : ℝ => sphere3MeridianFn (q + t • basisVec4 0)) =
        fun t => ((q 0 + t) ^ 2 + ((q 1) ^ 2 - (q 2) ^ 2 - (q 3) ^ 2)) /
          ((q 0 + t) ^ 2 + ((q 1) ^ 2 + (q 2) ^ 2 + (q 3) ^ 2)) := by
      ext t; simp [sphere3MeridianFn, rhoSq4, basisVec4, EuclideanSpace.single]; ring
    have hn := hasDerivAt_sq_shift (q 0) ((q 1) ^ 2 - (q 2) ^ 2 - (q 3) ^ 2)
    have hd := hasDerivAt_sq_shift (q 0) ((q 1) ^ 2 + (q 2) ^ 2 + (q 3) ^ 2)
    have hd0 : (q 0 + 0) ^ 2 + ((q 1) ^ 2 + (q 2) ^ 2 + (q 3) ^ 2) = 1 := by
      simpa [rhoSq4, add_assoc] using hq1
    have hq_d := hn.div hd (by rw [hd0]; exact one_ne_zero)
    have h1 := hd_lhs 0
    rw [hfn] at h1
    rw [h1.unique hq_d, hd0, hy_eq]
    dsimp [N0]; ring
  · have hfn : (fun t : ℝ => sphere3MeridianFn (q + t • basisVec4 1)) =
        fun t => ((q 1 + t) ^ 2 + ((q 0) ^ 2 - (q 2) ^ 2 - (q 3) ^ 2)) /
          ((q 1 + t) ^ 2 + ((q 0) ^ 2 + (q 2) ^ 2 + (q 3) ^ 2)) := by
      ext t; simp [sphere3MeridianFn, rhoSq4, basisVec4, EuclideanSpace.single]; ring
    have hn := hasDerivAt_sq_shift (q 1) ((q 0) ^ 2 - (q 2) ^ 2 - (q 3) ^ 2)
    have hd := hasDerivAt_sq_shift (q 1) ((q 0) ^ 2 + (q 2) ^ 2 + (q 3) ^ 2)
    have hd0 : (q 1 + 0) ^ 2 + ((q 0) ^ 2 + (q 2) ^ 2 + (q 3) ^ 2) = 1 := by
      linarith [show rhoSq4 q = 1 from hq1, show rhoSq4 q = (q 0)^2 + (q 1)^2 + (q 2)^2 + (q 3)^2 from rfl]
    have hq_d := hn.div hd (by rw [hd0]; exact one_ne_zero)
    have h1 := hd_lhs 1
    rw [hfn] at h1
    rw [h1.unique hq_d, hd0, hy_eq]
    dsimp [N0]; ring
  · have hfn : (fun t : ℝ => sphere3MeridianFn (q + t • basisVec4 2)) =
        fun t => (((q 0) ^ 2 + (q 1) ^ 2 - (q 3) ^ 2) - (q 2 + t) ^ 2) /
          ((q 2 + t) ^ 2 + ((q 0) ^ 2 + (q 1) ^ 2 + (q 3) ^ 2)) := by
      ext t; simp [sphere3MeridianFn, rhoSq4, basisVec4, EuclideanSpace.single]; ring
    have hn := hasDerivAt_sub_sq_shift ((q 0) ^ 2 + (q 1) ^ 2 - (q 3) ^ 2) (q 2)
    have hd := hasDerivAt_sq_shift (q 2) ((q 0) ^ 2 + (q 1) ^ 2 + (q 3) ^ 2)
    have hd0 : (q 2 + 0) ^ 2 + ((q 0) ^ 2 + (q 1) ^ 2 + (q 3) ^ 2) = 1 := by
      linarith [show rhoSq4 q = 1 from hq1, show rhoSq4 q = (q 0)^2 + (q 1)^2 + (q 2)^2 + (q 3)^2 from rfl]
    have hq_d := hn.div hd (by rw [hd0]; exact one_ne_zero)
    have h1 := hd_lhs 2
    rw [hfn] at h1
    rw [h1.unique hq_d, hd0, hy_eq]
    dsimp [N0]; ring
  · have hfn : (fun t : ℝ => sphere3MeridianFn (q + t • basisVec4 3)) =
        fun t => (((q 0) ^ 2 + (q 1) ^ 2 - (q 2) ^ 2) - (q 3 + t) ^ 2) /
          ((q 3 + t) ^ 2 + ((q 0) ^ 2 + (q 1) ^ 2 + (q 2) ^ 2)) := by
      ext t; simp [sphere3MeridianFn, rhoSq4, basisVec4, EuclideanSpace.single]; ring
    have hn := hasDerivAt_sub_sq_shift ((q 0) ^ 2 + (q 1) ^ 2 - (q 2) ^ 2) (q 3)
    have hd := hasDerivAt_sq_shift (q 3) ((q 0) ^ 2 + (q 1) ^ 2 + (q 2) ^ 2)
    have hd0 : (q 3 + 0) ^ 2 + ((q 0) ^ 2 + (q 1) ^ 2 + (q 2) ^ 2) = 1 := by
      linarith [show rhoSq4 q = 1 from hq1, show rhoSq4 q = (q 0)^2 + (q 1)^2 + (q 2)^2 + (q 3)^2 from rfl]
    have hq_d := hn.div hd (by rw [hd0]; exact one_ne_zero)
    have h1 := hd_lhs 3
    rw [hfn] at h1
    rw [h1.unique hq_d, hd0, hy_eq]
    dsimp [N0]; ring

private lemma exists_angle_in_two_pi {u v R : ℝ} (hR : 0 ≤ R) (huv : u ^ 2 + v ^ 2 = R ^ 2) :
    ∃ θ ∈ Icc (0 : ℝ) (2 * Real.pi), R * Real.cos θ = u ∧ R * Real.sin θ = v := by
  by_cases hR0 : R = 0
  · subst hR0
    have hu0 : u = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg v]) (sq_nonneg u))
    have hv0 : v = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg u]) (sq_nonneg v))
    exact ⟨0, ⟨le_refl 0, Real.two_pi_pos.le⟩, by simp [hu0], by simp [hv0]⟩
  · have hR_pos : 0 < R := lt_of_le_of_ne hR (Ne.symm hR0)
    have habs_le : |u / R| ≤ 1 := by
      rw [abs_div, abs_of_pos hR_pos, div_le_one hR_pos]
      have hu2 : u ^ 2 ≤ R ^ 2 := by linarith [sq_nonneg v]
      nlinarith [abs_nonneg u, sq_abs u]
    have hbounds : -1 ≤ u / R ∧ u / R ≤ 1 := abs_le.mp habs_le
    let α := Real.arccos (u / R)
    have hα_bounds : 0 ≤ α ∧ α ≤ Real.pi :=
      ⟨Real.arccos_nonneg (u / R), Real.arccos_le_pi (u / R)⟩
    have hcos_α : Real.cos α = u / R := Real.cos_arccos hbounds.1 hbounds.2
    have hsin_α : Real.sin α = |v| / R := by
      rw [Real.sin_arccos]
      have hid : 1 - (u / R) ^ 2 = (v / R) ^ 2 := by
        field_simp [hR_pos.ne']
        linarith
      rw [hid, Real.sqrt_sq_eq_abs, abs_div, abs_of_pos hR_pos]
    by_cases hv : 0 ≤ v
    · refine ⟨α, ⟨hα_bounds.1, le_trans hα_bounds.2 (by linarith [Real.pi_pos])⟩, ?_, ?_⟩
      · rw [hcos_α]; field_simp [hR_pos.ne']
      · rw [hsin_α, abs_of_nonneg hv]; field_simp [hR_pos.ne']
    · push Not at hv
      refine ⟨2 * Real.pi - α, ⟨by linarith [hα_bounds.2], by linarith [hα_bounds.1]⟩, ?_, ?_⟩
      · have hc : Real.cos (2 * Real.pi - α) = Real.cos α := by
          rw [show 2 * Real.pi - α = -α + 2 * Real.pi by ring, Real.cos_add_two_pi, Real.cos_neg]
        rw [hc, hcos_α]; field_simp [hR_pos.ne']
      · have hs : Real.sin (2 * Real.pi - α) = -Real.sin α := by
          rw [show 2 * Real.pi - α = -α + 2 * Real.pi by ring, Real.sin_add_two_pi, Real.sin_neg]
        rw [hs, hsin_α, abs_of_neg hv]; field_simp [hR_pos.ne']

lemma contDiffOn_hopfChart3_belt :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : Vec3 => hopfChart3 (z 0) (z 1) (z 2))
      {z : Vec3 | z 0 ∈ Ioo (-1 : ℝ) 1} := by
  let U3 : Set Vec3 := {z : Vec3 | z 0 ∈ Ioo (-1 : ℝ) 1}
  let e4 := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)
  have hp0 : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Vec3 => z 0) U3 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.contDiffOn
  have hp1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Vec3 => z 1) U3 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.contDiffOn
  have hp2 : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Vec3 => z 2) U3 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.contDiffOn
  have hs_plus : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Vec3 => Real.sqrt ((1 + z 0) / 2)) U3 :=
    ((contDiffOn_const.add hp0).div_const 2).sqrt fun _ hz => by linarith [hz.1]
  have hs_minus : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Vec3 => Real.sqrt ((1 - z 0) / 2)) U3 :=
    ((contDiffOn_const.sub hp0).div_const 2).sqrt fun _ hz => by linarith [hz.2]
  have hpi : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : Vec3 => fun i : Fin 4 => hopfChart3 (z 0) (z 1) (z 2) i) U3 := by
    rw [contDiffOn_pi]
    intro i
    fin_cases i
    · change ContDiffOn ℝ (⊤ : ℕ∞)
        (fun z : Vec3 => Real.sqrt ((1 + z 0) / 2) * Real.cos (z 1)) U3
      exact hs_plus.mul (Real.contDiff_cos.contDiffOn.comp hp1 (mapsTo_univ _ _))
    · change ContDiffOn ℝ (⊤ : ℕ∞)
        (fun z : Vec3 => Real.sqrt ((1 + z 0) / 2) * Real.sin (z 1)) U3
      exact hs_plus.mul (Real.contDiff_sin.contDiffOn.comp hp1 (mapsTo_univ _ _))
    · change ContDiffOn ℝ (⊤ : ℕ∞)
        (fun z : Vec3 => Real.sqrt ((1 - z 0) / 2) * Real.cos (z 2)) U3
      exact hs_minus.mul (Real.contDiff_cos.contDiffOn.comp hp2 (mapsTo_univ _ _))
    · change ContDiffOn ℝ (⊤ : ℕ∞)
        (fun z : Vec3 => Real.sqrt ((1 - z 0) / 2) * Real.sin (z 2)) U3
      exact hs_minus.mul (Real.contDiff_sin.contDiffOn.comp hp2 (mapsTo_univ _ _))
  exact e4.symm.contDiff.comp_contDiffOn hpi

lemma pderiv3_hopfChart3_belt {y : ℝ} (hy : y ∈ Ioo (-1 : ℝ) 1) (θ₁ θ₂ : ℝ) :
    ((WithLp.equiv 2 (Fin 4 → ℝ)).symm fun i =>
      pderiv3 0 (fun z => hopfChart3 (z 0) (z 1) (z 2) i) (mkVec3 y θ₁ θ₂)) =
        mkVec4 (Real.cos θ₁ / (4 * Real.sqrt ((1 + y) / 2)))
               (Real.sin θ₁ / (4 * Real.sqrt ((1 + y) / 2)))
               (-Real.cos θ₂ / (4 * Real.sqrt ((1 - y) / 2)))
               (-Real.sin θ₂ / (4 * Real.sqrt ((1 - y) / 2))) ∧
    ((WithLp.equiv 2 (Fin 4 → ℝ)).symm fun i =>
      pderiv3 1 (fun z => hopfChart3 (z 0) (z 1) (z 2) i) (mkVec3 y θ₁ θ₂)) =
        mkVec4 (-Real.sqrt ((1 + y) / 2) * Real.sin θ₁)
               (Real.sqrt ((1 + y) / 2) * Real.cos θ₁)
               0 0 ∧
    ((WithLp.equiv 2 (Fin 4 → ℝ)).symm fun i =>
      pderiv3 2 (fun z => hopfChart3 (z 0) (z 1) (z 2) i) (mkVec3 y θ₁ θ₂)) =
        mkVec4 0 0
               (-Real.sqrt ((1 - y) / 2) * Real.sin θ₂)
               (Real.sqrt ((1 - y) / 2) * Real.cos θ₂) := by
  let U3 : Set Vec3 := {z : Vec3 | z 0 ∈ Ioo (-1 : ℝ) 1}
  have hOpen3 : IsOpen U3 :=
    isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous
  let z3 := mkVec3 y θ₁ θ₂
  have hz3 : z3 ∈ U3 := hy
  have hd_at : ∀ (a : Fin 3) (i : Fin 4),
      HasDerivAt (fun t : ℝ =>
        hopfChart3 ((z3 + t • basisVec3 a) 0) ((z3 + t • basisVec3 a) 1)
          ((z3 + t • basisVec3 a) 2) i)
        (pderiv3 a (fun z => hopfChart3 (z 0) (z 1) (z 2) i) z3) 0 := by
    intro a i
    have hsm : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Vec3 => hopfChart3 (z 0) (z 1) (z 2) i) U3 :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn contDiffOn_hopfChart3_belt
    have hdiff : DifferentiableAt ℝ (fun z : Vec3 => hopfChart3 (z 0) (z 1) (z 2) i)
        (z3 + (0 : ℝ) • basisVec3 a) := by
      simpa using (hsm.contDiffAt (hOpen3.mem_nhds hz3)).differentiableAt (by simp)
    have hγ : HasDerivAt (fun t : ℝ => z3 + t • basisVec3 a) (basisVec3 a) 0 := by
      have h1 := (hasDerivAt_id (0 : ℝ)).smul_const (basisVec3 a)
      rw [one_smul] at h1
      simpa using h1.const_add z3
    have hc := hdiff.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hγ
    convert hc using 1
    · ext t; rfl
    · simp [pderiv3, Coordinate.partialAlong]
  have hds_plus : HasDerivAt (fun t : ℝ => Real.sqrt ((1 + (y + t)) / 2))
      (1 / (4 * Real.sqrt ((1 + y) / 2))) 0 := by
    have hlin : HasDerivAt (fun t : ℝ => (1 + (y + t)) / 2) (1 / 2) 0 := by
      convert (((hasDerivAt_id (0 : ℝ)).const_add y).const_add 1).div_const 2 using 1
      ext t; simp
    have hne : (1 + (y + 0)) / 2 ≠ 0 := by linarith [hy.1]
    convert hlin.sqrt hne using 1
    rw [add_zero]; ring
  have hds_minus : HasDerivAt (fun t : ℝ => Real.sqrt ((1 - (y + t)) / 2))
      (-1 / (4 * Real.sqrt ((1 - y) / 2))) 0 := by
    have hlin : HasDerivAt (fun t : ℝ => (1 - (y + t)) / 2) (-1 / 2) 0 := by
      convert (((hasDerivAt_id (0 : ℝ)).const_add y).const_sub 1).div_const 2 using 1
      ext t; simp
    have hne : (1 - (y + 0)) / 2 ≠ 0 := by linarith [hy.2]
    convert hlin.sqrt hne using 1
    rw [add_zero]; ring
  refine ⟨?_, ?_, ?_⟩
  · ext i
    fin_cases i <;> dsimp only [WithLp.equiv_symm_apply]
    · change pderiv3 0 (fun z => hopfChart3 (z 0) (z 1) (z 2) 0) z3 = _
      have h1 := hd_at 0 0
      have hfn : (fun t : ℝ => hopfChart3 ((z3 + t • basisVec3 0) 0)
          ((z3 + t • basisVec3 0) 1) ((z3 + t • basisVec3 0) 2) 0) =
          fun t => Real.sqrt ((1 + (y + t)) / 2) * Real.cos θ₁ := by
        ext t; simp [hopfChart3, mkVec4, z3, mkVec3, basisVec3, EuclideanSpace.single]
      rw [hfn] at h1
      have h2 := hds_plus.mul_const (Real.cos θ₁)
      rw [h1.unique h2]; dsimp [mkVec4]; ring
    · change pderiv3 0 (fun z => hopfChart3 (z 0) (z 1) (z 2) 1) z3 = _
      have h1 := hd_at 0 1
      have hfn : (fun t : ℝ => hopfChart3 ((z3 + t • basisVec3 0) 0)
          ((z3 + t • basisVec3 0) 1) ((z3 + t • basisVec3 0) 2) 1) =
          fun t => Real.sqrt ((1 + (y + t)) / 2) * Real.sin θ₁ := by
        ext t; simp [hopfChart3, mkVec4, z3, mkVec3, basisVec3, EuclideanSpace.single]
      rw [hfn] at h1
      have h2 := hds_plus.mul_const (Real.sin θ₁)
      rw [h1.unique h2]; dsimp [mkVec4]; ring
    · change pderiv3 0 (fun z => hopfChart3 (z 0) (z 1) (z 2) 2) z3 = _
      have h1 := hd_at 0 2
      have hfn : (fun t : ℝ => hopfChart3 ((z3 + t • basisVec3 0) 0)
          ((z3 + t • basisVec3 0) 1) ((z3 + t • basisVec3 0) 2) 2) =
          fun t => Real.sqrt ((1 - (y + t)) / 2) * Real.cos θ₂ := by
        ext t; simp [hopfChart3, mkVec4, z3, mkVec3, basisVec3, EuclideanSpace.single]
      rw [hfn] at h1
      have h2 := hds_minus.mul_const (Real.cos θ₂)
      rw [h1.unique h2]; dsimp [mkVec4]; ring
    · change pderiv3 0 (fun z => hopfChart3 (z 0) (z 1) (z 2) 3) z3 = _
      have h1 := hd_at 0 3
      have hfn : (fun t : ℝ => hopfChart3 ((z3 + t • basisVec3 0) 0)
          ((z3 + t • basisVec3 0) 1) ((z3 + t • basisVec3 0) 2) 3) =
          fun t => Real.sqrt ((1 - (y + t)) / 2) * Real.sin θ₂ := by
        ext t; simp [hopfChart3, mkVec4, z3, mkVec3, basisVec3, EuclideanSpace.single]
      rw [hfn] at h1
      have h2 := hds_minus.mul_const (Real.sin θ₂)
      rw [h1.unique h2]; dsimp [mkVec4]; ring
  · ext i
    fin_cases i <;> dsimp only [WithLp.equiv_symm_apply]
    · change pderiv3 1 (fun z => hopfChart3 (z 0) (z 1) (z 2) 0) z3 = _
      have h1 := hd_at 1 0
      have hfn : (fun t : ℝ => hopfChart3 ((z3 + t • basisVec3 1) 0)
          ((z3 + t • basisVec3 1) 1) ((z3 + t • basisVec3 1) 2) 0) =
          fun t => Real.sqrt ((1 + y) / 2) * Real.cos (θ₁ + t) := by
        ext t; simp [hopfChart3, mkVec4, z3, mkVec3, basisVec3, EuclideanSpace.single]
      rw [hfn] at h1
      have h2 : HasDerivAt (fun t : ℝ => Real.sqrt ((1 + y) / 2) * Real.cos (θ₁ + t))
          (-Real.sqrt ((1 + y) / 2) * Real.sin θ₁) 0 := by
        have hc := (Real.hasDerivAt_cos (θ₁ + 0)).comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add θ₁)
        convert hc.const_mul (Real.sqrt ((1 + y) / 2)) using 1
        · ext t; simp
        · simp
      rw [h1.unique h2]; dsimp [mkVec4]
    · change pderiv3 1 (fun z => hopfChart3 (z 0) (z 1) (z 2) 1) z3 = _
      have h1 := hd_at 1 1
      have hfn : (fun t : ℝ => hopfChart3 ((z3 + t • basisVec3 1) 0)
          ((z3 + t • basisVec3 1) 1) ((z3 + t • basisVec3 1) 2) 1) =
          fun t => Real.sqrt ((1 + y) / 2) * Real.sin (θ₁ + t) := by
        ext t; simp [hopfChart3, mkVec4, z3, mkVec3, basisVec3, EuclideanSpace.single]
      rw [hfn] at h1
      have h2 : HasDerivAt (fun t : ℝ => Real.sqrt ((1 + y) / 2) * Real.sin (θ₁ + t))
          (Real.sqrt ((1 + y) / 2) * Real.cos θ₁) 0 := by
        have hs := (Real.hasDerivAt_sin (θ₁ + 0)).comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add θ₁)
        convert hs.const_mul (Real.sqrt ((1 + y) / 2)) using 1
        · ext t; simp
        · simp
      rw [h1.unique h2]; dsimp [mkVec4]
    · change pderiv3 1 (fun z => hopfChart3 (z 0) (z 1) (z 2) 2) z3 = _
      have h1 := hd_at 1 2
      have hfn : (fun t : ℝ => hopfChart3 ((z3 + t • basisVec3 1) 0)
          ((z3 + t • basisVec3 1) 1) ((z3 + t • basisVec3 1) 2) 2) =
          fun _ => Real.sqrt ((1 - y) / 2) * Real.cos θ₂ := by
        ext t; simp [hopfChart3, mkVec4, z3, mkVec3, basisVec3, EuclideanSpace.single]
      rw [hfn] at h1
      rw [h1.unique (hasDerivAt_const 0 _)]; dsimp [mkVec4]
    · change pderiv3 1 (fun z => hopfChart3 (z 0) (z 1) (z 2) 3) z3 = _
      have h1 := hd_at 1 3
      have hfn : (fun t : ℝ => hopfChart3 ((z3 + t • basisVec3 1) 0)
          ((z3 + t • basisVec3 1) 1) ((z3 + t • basisVec3 1) 2) 3) =
          fun _ => Real.sqrt ((1 - y) / 2) * Real.sin θ₂ := by
        ext t; simp [hopfChart3, mkVec4, z3, mkVec3, basisVec3, EuclideanSpace.single]
      rw [hfn] at h1
      rw [h1.unique (hasDerivAt_const 0 _)]; dsimp [mkVec4]
  · ext i
    fin_cases i <;> dsimp only [WithLp.equiv_symm_apply]
    · change pderiv3 2 (fun z => hopfChart3 (z 0) (z 1) (z 2) 0) z3 = _
      have h1 := hd_at 2 0
      have hfn : (fun t : ℝ => hopfChart3 ((z3 + t • basisVec3 2) 0)
          ((z3 + t • basisVec3 2) 1) ((z3 + t • basisVec3 2) 2) 0) =
          fun _ => Real.sqrt ((1 + y) / 2) * Real.cos θ₁ := by
        ext t; simp [hopfChart3, mkVec4, z3, mkVec3, basisVec3, EuclideanSpace.single]
      rw [hfn] at h1
      rw [h1.unique (hasDerivAt_const 0 _)]; dsimp [mkVec4]
    · change pderiv3 2 (fun z => hopfChart3 (z 0) (z 1) (z 2) 1) z3 = _
      have h1 := hd_at 2 1
      have hfn : (fun t : ℝ => hopfChart3 ((z3 + t • basisVec3 2) 0)
          ((z3 + t • basisVec3 2) 1) ((z3 + t • basisVec3 2) 2) 1) =
          fun _ => Real.sqrt ((1 + y) / 2) * Real.sin θ₁ := by
        ext t; simp [hopfChart3, mkVec4, z3, mkVec3, basisVec3, EuclideanSpace.single]
      rw [hfn] at h1
      rw [h1.unique (hasDerivAt_const 0 _)]; dsimp [mkVec4]
    · change pderiv3 2 (fun z => hopfChart3 (z 0) (z 1) (z 2) 2) z3 = _
      have h1 := hd_at 2 2
      have hfn : (fun t : ℝ => hopfChart3 ((z3 + t • basisVec3 2) 0)
          ((z3 + t • basisVec3 2) 1) ((z3 + t • basisVec3 2) 2) 2) =
          fun t => Real.sqrt ((1 - y) / 2) * Real.cos (θ₂ + t) := by
        ext t; simp [hopfChart3, mkVec4, z3, mkVec3, basisVec3, EuclideanSpace.single]
      rw [hfn] at h1
      have h2 : HasDerivAt (fun t : ℝ => Real.sqrt ((1 - y) / 2) * Real.cos (θ₂ + t))
          (-Real.sqrt ((1 - y) / 2) * Real.sin θ₂) 0 := by
        have hc := (Real.hasDerivAt_cos (θ₂ + 0)).comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add θ₂)
        convert hc.const_mul (Real.sqrt ((1 - y) / 2)) using 1
        · ext t; simp
        · simp
      rw [h1.unique h2]; dsimp [mkVec4]
    · change pderiv3 2 (fun z => hopfChart3 (z 0) (z 1) (z 2) 3) z3 = _
      have h1 := hd_at 2 3
      have hfn : (fun t : ℝ => hopfChart3 ((z3 + t • basisVec3 2) 0)
          ((z3 + t • basisVec3 2) 1) ((z3 + t • basisVec3 2) 2) 3) =
          fun t => Real.sqrt ((1 - y) / 2) * Real.sin (θ₂ + t) := by
        ext t; simp [hopfChart3, mkVec4, z3, mkVec3, basisVec3, EuclideanSpace.single]
      rw [hfn] at h1
      have h2 : HasDerivAt (fun t : ℝ => Real.sqrt ((1 - y) / 2) * Real.sin (θ₂ + t))
          (Real.sqrt ((1 - y) / 2) * Real.cos θ₂) 0 := by
        have hs := (Real.hasDerivAt_sin (θ₂ + 0)).comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add θ₂)
        convert hs.const_mul (Real.sqrt ((1 - y) / 2)) using 1
        · ext t; simp
        · simp
      rw [h1.unique h2]; dsimp [mkVec4]

/-- Canonical unit `3`-sphere tubular shell `S³ ⊂ {1/2 < ‖X‖ < 3/2} ⊂ ℝ⁴` realizing
`CompactT2HorizonShell3`. -/
def unitSphere3Shell : CompactT2HorizonShell3 where
  U_shell := sphere3ShellSet
  r₀ := 1 / 2
  c_mer := 4
  r_fn := sphere3RadFn
  y_fn := sphere3MeridianFn
  chart := hopfChart3
  meridianArc := hopfMeridianArc
  surfJac := fun _ => 1 / 4
  isOpen_shell := isOpen_sphere3ShellSet
  hr₀ := by norm_num
  hc_mer := by norm_num
  smooth_r := contDiffOn_sphere3RadFn
  smooth_y := contDiffOn_sphere3MeridianFn
  r_bounds := by
    intro X hX
    obtain ⟨hlo, hhi⟩ := rho4_bounds_of_mem hX
    unfold sphere3RadFn
    rw [abs_lt]
    exact ⟨by linarith, by linarith⟩
  y_bounds := by
    intro X hX
    have hpos := rhoSq4_pos_of_mem hX
    unfold sphere3MeridianFn
    refine ⟨?_, ?_⟩
    · rw [le_div_iff₀ hpos]
      unfold rhoSq4
      nlinarith [sq_nonneg (X 0), sq_nonneg (X 1)]
    · rw [div_le_iff₀ hpos]
      unfold rhoSq4
      nlinarith [sq_nonneg (X 2), sq_nonneg (X 3)]
  rot_invariant_shell := by
    intro ψ₁ ψ₂ X hX
    exact ⟨by change (1 / 4 : ℝ) < rhoSq4 (rotT2_4 ψ₁ ψ₂ X); rw [rhoSq4_rotT2_4]; exact hX.1,
           by change rhoSq4 (rotT2_4 ψ₁ ψ₂ X) < (9 / 4 : ℝ); rw [rhoSq4_rotT2_4]; exact hX.2⟩
  rot_invariant_r := by
    intro ψ₁ ψ₂ X _
    unfold sphere3RadFn rho4
    rw [rhoSq4_rotT2_4]
  rot_invariant_y := fun ψ₁ ψ₂ X _ => sphere3MeridianFn_rotT2_4 ψ₁ ψ₂ X
  eikonal_unit_grad := by
    intro X hX
    simp_rw [pderiv4_sphere3RadFn hX, Fin.sum_univ_four, div_pow, ← add_div]
    rw [show (X 0) ^ 2 + (X 1) ^ 2 + (X 2) ^ 2 + (X 3) ^ 2 = rhoSq4 X from rfl,
        rho4_sq_of_mem hX, div_self (rhoSq4_pos_of_mem hX).ne']
  ray_mem := by
    intro q hq hq0 r hr
    have hρ1 : rho4 q = 1 := by unfold sphere3RadFn at hq0; linarith
    have hρsq1 : rhoSq4 q = 1 := by rw [← rho4_sq_of_mem hq, hρ1, one_pow]
    have hvec : (q + r • ((WithLp.equiv 2 (Fin 4 → ℝ)).symm fun i => pderiv4 i sphere3RadFn q)) =
        (1 + r) • q := by
      ext i
      simp [pderiv4_sphere3RadFn hq i, hρ1]
      ring
    rw [hvec]
    have hr_pos : (1 / 2 : ℝ) < 1 + r := by linarith [hr.1]
    have hr_hi : 1 + r < (3 / 2 : ℝ) := by linarith [hr.2]
    have hsq : rhoSq4 ((1 + r) • q) = (1 + r) ^ 2 := by
      unfold rhoSq4 at hρsq1 ⊢
      simp only [PiLp.smul_apply, smul_eq_mul]
      linear_combination (1 + r) ^ 2 * hρsq1
    exact ⟨by change (1 / 4 : ℝ) < rhoSq4 ((1 + r) • q); rw [hsq]; nlinarith,
           by change rhoSq4 ((1 + r) • q) < (9 / 4 : ℝ); rw [hsq]; nlinarith⟩
  ray_r_fn := by
    intro q hq hq0 r hr
    have hρ1 : rho4 q = 1 := by unfold sphere3RadFn at hq0; linarith
    have hρsq1 : rhoSq4 q = 1 := by rw [← rho4_sq_of_mem hq, hρ1, one_pow]
    have hvec : (q + r • ((WithLp.equiv 2 (Fin 4 → ℝ)).symm fun i => pderiv4 i sphere3RadFn q)) =
        (1 + r) • q := by
      ext i; simp [pderiv4_sphere3RadFn hq i, hρ1]; ring
    rw [hvec]
    have hsq : rhoSq4 ((1 + r) • q) = (1 + r) ^ 2 := by
      unfold rhoSq4 at hρsq1 ⊢
      simp only [PiLp.smul_apply, smul_eq_mul]
      linear_combination (1 + r) ^ 2 * hρsq1
    have h1r_pos : 0 ≤ 1 + r := by linarith [hr.1]
    unfold sphere3RadFn rho4
    rw [hsq, Real.sqrt_sq h1r_pos]
    ring
  ray_y_fn := by
    intro q hq hq0 r hr
    have hρ1 : rho4 q = 1 := by unfold sphere3RadFn at hq0; linarith
    have hvec : (q + r • ((WithLp.equiv 2 (Fin 4 → ℝ)).symm fun i => pderiv4 i sphere3RadFn q)) =
        (1 + r) • q := by
      ext i; simp [pderiv4_sphere3RadFn hq i, hρ1]; ring
    rw [hvec]
    have h1r_ne : (1 + r) ^ 2 ≠ 0 := pow_ne_zero 2 (by linarith [hr.1])
    have hnum : (((1 + r) • q) 0) ^ 2 + (((1 + r) • q) 1) ^ 2 -
        (((1 + r) • q) 2) ^ 2 - (((1 + r) • q) 3) ^ 2 =
        (1 + r) ^ 2 * ((q 0) ^ 2 + (q 1) ^ 2 - (q 2) ^ 2 - (q 3) ^ 2) := by
      simp only [PiLp.smul_apply, smul_eq_mul]; ring
    have hden : rhoSq4 ((1 + r) • q) = (1 + r) ^ 2 * rhoSq4 q := by
      unfold rhoSq4; simp only [PiLp.smul_apply, smul_eq_mul]; ring
    unfold sphere3MeridianFn
    rw [hnum, hden, mul_div_mul_left _ _ h1r_ne]
  retract_mem := by
    intro X hX
    have hρ_pos := rho4_pos_of_mem hX
    have hρ_sq := rho4_sq_of_mem hX
    let c : ℝ := 1 / rho4 X
    have hvec : (X - (sphere3RadFn X) •
        ((WithLp.equiv 2 (Fin 4 → ℝ)).symm fun i => pderiv4 i sphere3RadFn X)) =
        c • X := by
      ext i
      dsimp [c]
      simp [pderiv4_sphere3RadFn hX i, sphere3RadFn]
      field_simp [hρ_pos.ne']
      ring
    rw [hvec]
    have hsq1 : rhoSq4 (c • X) = 1 := by
      unfold rhoSq4
      simp only [PiLp.smul_apply, smul_eq_mul, c]
      have h1 : (1 / rho4 X * X 0) ^ 2 + (1 / rho4 X * X 1) ^ 2 +
          (1 / rho4 X * X 2) ^ 2 + (1 / rho4 X * X 3) ^ 2 = rhoSq4 X / (rho4 X) ^ 2 := by
        unfold rhoSq4; field_simp [hρ_pos.ne']
      rw [h1, hρ_sq, div_self (rhoSq4_pos_of_mem hX).ne']
    refine ⟨⟨by change (1 / 4 : ℝ) < _; rw [hsq1]; norm_num,
             by change _ < (9 / 4 : ℝ); rw [hsq1]; norm_num⟩, ?_⟩
    unfold sphere3RadFn rho4
    rw [hsq1, Real.sqrt_one, sub_self]
  retract_ray_eq := by
    intro X hX
    have hρ_pos := rho4_pos_of_mem hX
    have hρ_sq := rho4_sq_of_mem hX
    let q := X - (sphere3RadFn X) •
      ((WithLp.equiv 2 (Fin 4 → ℝ)).symm fun i => pderiv4 i sphere3RadFn X)
    change q + (sphere3RadFn X) •
      ((WithLp.equiv 2 (Fin 4 → ℝ)).symm fun i => pderiv4 i sphere3RadFn q) = X
    have hq_eq : q = (1 / rho4 X) • X := by
      ext i
      dsimp [q]
      simp [pderiv4_sphere3RadFn hX i, sphere3RadFn]
      field_simp [hρ_pos.ne']
      ring
    have hsq1 : rhoSq4 q = 1 := by
      rw [hq_eq]
      unfold rhoSq4
      simp only [PiLp.smul_apply, smul_eq_mul]
      have h1 : (1 / rho4 X * X 0) ^ 2 + (1 / rho4 X * X 1) ^ 2 +
          (1 / rho4 X * X 2) ^ 2 + (1 / rho4 X * X 3) ^ 2 = rhoSq4 X / (rho4 X) ^ 2 := by
        unfold rhoSq4; field_simp [hρ_pos.ne']
      rw [h1, hρ_sq, div_self (rhoSq4_pos_of_mem hX).ne']
    have hq_mem : q ∈ sphere3ShellSet :=
      ⟨by change (1 / 4 : ℝ) < rhoSq4 q; rw [hsq1]; norm_num,
       by change rhoSq4 q < (9 / 4 : ℝ); rw [hsq1]; norm_num⟩
    have hρq : rho4 q = 1 := by unfold rho4; rw [hsq1, Real.sqrt_one]
    ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, WithLp.equiv_symm_apply,
      pderiv4_sphere3RadFn hq_mem i, hρq, div_one]
    rw [hq_eq]
    simp only [PiLp.smul_apply, smul_eq_mul, sphere3RadFn]
    field_simp [hρ_pos.ne']
    ring
  cont_chart := by
    let e4 := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)
    have hpi : Continuous (fun p : ℝ × ℝ × ℝ => fun i : Fin 4 => hopfChart3 p.1 p.2.1 p.2.2 i) := by
      rw [continuous_pi_iff]
      intro i
      fin_cases i
      · change Continuous fun p : ℝ × ℝ × ℝ => Real.sqrt ((1 + p.1) / 2) * Real.cos p.2.1
        exact (Real.continuous_sqrt.comp ((continuous_const.add continuous_fst).div_const 2)).mul
          (Real.continuous_cos.comp (continuous_fst.comp continuous_snd))
      · change Continuous fun p : ℝ × ℝ × ℝ => Real.sqrt ((1 + p.1) / 2) * Real.sin p.2.1
        exact (Real.continuous_sqrt.comp ((continuous_const.add continuous_fst).div_const 2)).mul
          (Real.continuous_sin.comp (continuous_fst.comp continuous_snd))
      · change Continuous fun p : ℝ × ℝ × ℝ => Real.sqrt ((1 - p.1) / 2) * Real.cos p.2.2
        exact (Real.continuous_sqrt.comp ((continuous_const.sub continuous_fst).div_const 2)).mul
          (Real.continuous_cos.comp (continuous_snd.comp continuous_snd))
      · change Continuous fun p : ℝ × ℝ × ℝ => Real.sqrt ((1 - p.1) / 2) * Real.sin p.2.2
        exact (Real.continuous_sqrt.comp ((continuous_const.sub continuous_fst).div_const 2)).mul
          (Real.continuous_sin.comp (continuous_snd.comp continuous_snd))
    exact e4.symm.continuous.comp hpi
  smooth_chart_belt := contDiffOn_hopfChart3_belt
  chart_mem_section := by
    intro y hy θ₁ θ₂
    have hsq1 : rhoSq4 (hopfChart3 y θ₁ θ₂) = 1 := by
      unfold rhoSq4 hopfChart3 mkVec4
      simp only [WithLp.equiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Fin.isValue, mul_pow]
      have hp : (Real.sqrt ((1 + y) / 2)) ^ 2 = (1 + y) / 2 :=
        Real.sq_sqrt (by linarith [hy.1])
      have hm : (Real.sqrt ((1 - y) / 2)) ^ 2 = (1 - y) / 2 :=
        Real.sq_sqrt (by linarith [hy.2])
      rw [hp, hm]
      linear_combination ((1 + y) / 2) * Real.cos_sq_add_sin_sq θ₁ +
        ((1 - y) / 2) * Real.cos_sq_add_sin_sq θ₂
    refine ⟨⟨by change (1 / 4 : ℝ) < _; rw [hsq1]; norm_num,
             by change _ < (9 / 4 : ℝ); rw [hsq1]; norm_num⟩, ?_⟩
    unfold sphere3RadFn rho4
    rw [hsq1, Real.sqrt_one, sub_self]
  chart_y_fn := by
    intro y hy θ₁ θ₂
    have hp : (Real.sqrt ((1 + y) / 2)) ^ 2 = (1 + y) / 2 :=
      Real.sq_sqrt (by linarith [hy.1])
    have hm : (Real.sqrt ((1 - y) / 2)) ^ 2 = (1 - y) / 2 :=
      Real.sq_sqrt (by linarith [hy.2])
    have h12 : (hopfChart3 y θ₁ θ₂ 0) ^ 2 + (hopfChart3 y θ₁ θ₂ 1) ^ 2 = (1 + y) / 2 := by
      simp only [hopfChart3, mkVec4, WithLp.equiv_symm_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Fin.isValue, mul_pow, hp]
      linear_combination ((1 + y) / 2) * Real.cos_sq_add_sin_sq θ₁
    have h34 : (hopfChart3 y θ₁ θ₂ 2) ^ 2 + (hopfChart3 y θ₁ θ₂ 3) ^ 2 = (1 - y) / 2 := by
      simp only [hopfChart3, mkVec4, WithLp.equiv_symm_apply, Matrix.cons_val,
        Fin.isValue, mul_pow, hm]
      linear_combination ((1 - y) / 2) * Real.cos_sq_add_sin_sq θ₂
    unfold sphere3MeridianFn rhoSq4
    have hnum : (hopfChart3 y θ₁ θ₂ 0) ^ 2 + (hopfChart3 y θ₁ θ₂ 1) ^ 2 -
        (hopfChart3 y θ₁ θ₂ 2) ^ 2 - (hopfChart3 y θ₁ θ₂ 3) ^ 2 = y := by linarith
    have hden : (hopfChart3 y θ₁ θ₂ 0) ^ 2 + (hopfChart3 y θ₁ θ₂ 1) ^ 2 +
        (hopfChart3 y θ₁ θ₂ 2) ^ 2 + (hopfChart3 y θ₁ θ₂ 3) ^ 2 = 1 := by linarith
    rw [hnum, hden, div_one]
  chart_surj_section := by
    intro q hq hq0
    have hρ1 : rho4 q = 1 := by unfold sphere3RadFn at hq0; linarith
    have hsq1 : (q 0) ^ 2 + (q 1) ^ 2 + (q 2) ^ 2 + (q 3) ^ 2 = 1 := by
      change rhoSq4 q = 1
      rw [← rho4_sq_of_mem hq, hρ1, one_pow]
    let y : ℝ := (q 0) ^ 2 + (q 1) ^ 2 - (q 2) ^ 2 - (q 3) ^ 2
    have hy_Icc : y ∈ Icc (-1 : ℝ) 1 :=
      ⟨by dsimp [y]; nlinarith [sq_nonneg (q 0), sq_nonneg (q 1)],
       by dsimp [y]; nlinarith [sq_nonneg (q 2), sq_nonneg (q 3)]⟩
    have hR1_sq : (q 0) ^ 2 + (q 1) ^ 2 = (Real.sqrt ((1 + y) / 2)) ^ 2 := by
      rw [Real.sq_sqrt (by linarith [hy_Icc.1])]
      dsimp [y]; linarith
    have hR2_sq : (q 2) ^ 2 + (q 3) ^ 2 = (Real.sqrt ((1 - y) / 2)) ^ 2 := by
      rw [Real.sq_sqrt (by linarith [hy_Icc.2])]
      dsimp [y]; linarith
    obtain ⟨θ₁, hθ₁, hc1, hs1⟩ := exists_angle_in_two_pi (Real.sqrt_nonneg _) hR1_sq
    obtain ⟨θ₂, hθ₂, hc2, hs2⟩ := exists_angle_in_two_pi (Real.sqrt_nonneg _) hR2_sq
    refine ⟨y, hy_Icc, θ₁, hθ₁, θ₂, hθ₂, ?_⟩
    ext i
    fin_cases i <;>
      · simp only [hopfChart3, mkVec4, WithLp.equiv_symm_apply, hc1, hs1, hc2, hs2]; rfl
  chart_equivariant := by
    intro y θ₁ θ₂ ψ₁ ψ₂
    ext i
    fin_cases i <;>
      simp [rotT2_4, hopfChart3, mkVec4, Real.cos_add, Real.sin_add] <;> ring
  gradY_norm_sq := by
    intro q hq hq0
    have hρ1 : rho4 q = 1 := by unfold sphere3RadFn at hq0; linarith
    have hsq1 : rhoSq4 q = 1 := by rw [← rho4_sq_of_mem hq, hρ1, one_pow]
    obtain ⟨hd0, hd1, hd2, hd3⟩ := pderiv4_sphere3MeridianFn_unit hq hsq1
    rw [Fin.sum_univ_four, hd0, hd1, hd2, hd3]
    have hy_eq : sphere3MeridianFn q = (q 0) ^ 2 + (q 1) ^ 2 - (q 2) ^ 2 - (q 3) ^ 2 := by
      simp [sphere3MeridianFn, hsq1]
    unfold rhoSq4 at hsq1
    have h12 : (q 0) ^ 2 + (q 1) ^ 2 = (1 + sphere3MeridianFn q) / 2 := by linarith
    have h34 : (q 2) ^ 2 + (q 3) ^ 2 = (1 - sphere3MeridianFn q) / 2 := by linarith
    linear_combination
      4 * (1 - sphere3MeridianFn q) ^ 2 * h12 +
      4 * (1 + sphere3MeridianFn q) ^ 2 * h34
  chartDy_eq_gradY := by
    intro y hy θ₁ θ₂
    let q := hopfChart3 y θ₁ θ₂
    change ((WithLp.equiv 2 (Fin 4 → ℝ)).symm fun i =>
        pderiv3 0 (fun z => hopfChart3 (z 0) (z 1) (z 2) i) (mkVec3 y θ₁ θ₂)) =
      (1 / (4 * (1 - y ^ 2))) •
        ((WithLp.equiv 2 (Fin 4 → ℝ)).symm fun i => pderiv4 i sphere3MeridianFn q)
    have hp : (Real.sqrt ((1 + y) / 2)) ^ 2 = (1 + y) / 2 := Real.sq_sqrt (by linarith [hy.1])
    have hm : (Real.sqrt ((1 - y) / 2)) ^ 2 = (1 - y) / 2 := Real.sq_sqrt (by linarith [hy.2])
    have hp_mul : Real.sqrt ((1 + y) / 2) * Real.sqrt ((1 + y) / 2) = (1 + y) / 2 :=
      Real.mul_self_sqrt (by linarith [hy.1])
    have hm_mul : Real.sqrt ((1 - y) / 2) * Real.sqrt ((1 - y) / 2) = (1 - y) / 2 :=
      Real.mul_self_sqrt (by linarith [hy.2])
    have hsq1 : rhoSq4 q = 1 := by
      dsimp [q]; unfold rhoSq4 hopfChart3 mkVec4
      simp only [WithLp.equiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Fin.isValue, mul_pow, hp, hm]
      linear_combination ((1 + y) / 2) * Real.cos_sq_add_sin_sq θ₁ +
        ((1 - y) / 2) * Real.cos_sq_add_sin_sq θ₂
    have hq_mem : q ∈ sphere3ShellSet :=
      ⟨by change (1 / 4 : ℝ) < rhoSq4 q; rw [hsq1]; norm_num,
       by change rhoSq4 q < (9 / 4 : ℝ); rw [hsq1]; norm_num⟩
    have hy_q : sphere3MeridianFn q = y := by
      dsimp [q]; unfold sphere3MeridianFn
      rw [hsq1, div_one]
      unfold hopfChart3 mkVec4
      simp only [WithLp.equiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Fin.isValue, mul_pow, hp, hm]
      linear_combination ((1 + y) / 2) * Real.cos_sq_add_sin_sq θ₁ -
        ((1 - y) / 2) * Real.cos_sq_add_sin_sq θ₂
    obtain ⟨hdy, _, _⟩ := pderiv3_hopfChart3_belt hy θ₁ θ₂
    obtain ⟨hd0, hd1, hd2, hd3⟩ := pderiv4_sphere3MeridianFn_unit hq_mem hsq1
    rw [hdy]
    have hsp_ne : Real.sqrt ((1 + y) / 2) ≠ 0 :=
      (Real.sqrt_pos.mpr (by linarith [hy.1])).ne'
    have hsm_ne : Real.sqrt ((1 - y) / 2) ≠ 0 :=
      (Real.sqrt_pos.mpr (by linarith [hy.2])).ne'
    have h1y2_ne : 1 - y ^ 2 ≠ 0 := by nlinarith [hy.1, hy.2]
    ext i
    fin_cases i
    · change (mkVec4 _ _ _ _ : Vec4) 0 = (1 / (4 * (1 - y ^ 2))) * pderiv4 0 sphere3MeridianFn q
      rw [hd0, hy_q]
      dsimp [q, hopfChart3, mkVec4]
      field_simp [hsp_ne, h1y2_ne]
      rw [hp]
      field_simp [h1y2_ne]
      ring
    · change (mkVec4 _ _ _ _ : Vec4) 1 = (1 / (4 * (1 - y ^ 2))) * pderiv4 1 sphere3MeridianFn q
      rw [hd1, hy_q]
      dsimp [q, hopfChart3, mkVec4]
      field_simp [hsp_ne, h1y2_ne]
      rw [hp]
      field_simp [h1y2_ne]
      ring
    · change (mkVec4 _ _ _ _ : Vec4) 2 = (1 / (4 * (1 - y ^ 2))) * pderiv4 2 sphere3MeridianFn q
      rw [hd2, hy_q]
      dsimp [q, hopfChart3, mkVec4]
      field_simp [hsm_ne, h1y2_ne]
      rw [hm]
      field_simp [h1y2_ne]
      ring
    · change (mkVec4 _ _ _ _ : Vec4) 3 = (1 / (4 * (1 - y ^ 2))) * pderiv4 3 sphere3MeridianFn q
      rw [hd3, hy_q]
      dsimp [q, hopfChart3, mkVec4]
      field_simp [hsm_ne, h1y2_ne]
      rw [hm]
      field_simp [h1y2_ne]
      ring
  smooth_meridianArc := by
    let e4 := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)
    have hpi : ContDiff ℝ (⊤ : ℕ∞) (fun α : ℝ => fun i : Fin 4 => hopfMeridianArc α i) := by
      rw [contDiff_pi]
      intro i
      fin_cases i
      · change ContDiff ℝ (⊤ : ℕ∞) (fun α : ℝ => Real.cos (α / 2))
        exact Real.contDiff_cos.comp (contDiff_id.div_const 2)
      · change ContDiff ℝ (⊤ : ℕ∞) (fun _ : ℝ => (0 : ℝ))
        exact contDiff_const
      · change ContDiff ℝ (⊤ : ℕ∞) (fun α : ℝ => Real.sin (α / 2))
        exact Real.contDiff_sin.comp (contDiff_id.div_const 2)
      · change ContDiff ℝ (⊤ : ℕ∞) (fun _ : ℝ => (0 : ℝ))
        exact contDiff_const
    exact e4.symm.contDiff.comp hpi
  meridianArc_eq_chart := by
    intro α hα
    have hcos_nn : 0 ≤ Real.cos (α / 2) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [hα.1, Real.pi_pos], by linarith [hα.2]⟩
    have hsin_nn : 0 ≤ Real.sin (α / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hα.1]) (by linarith [hα.2, Real.pi_pos])
    have h2α : Real.cos α = 2 * (Real.cos (α / 2)) ^ 2 - 1 := by
      have h := Real.cos_two_mul (α / 2)
      rw [show 2 * (α / 2) = α by ring] at h
      exact h
    have hp : (1 + Real.cos α) / 2 = (Real.cos (α / 2)) ^ 2 := by linarith
    have hm : (1 - Real.cos α) / 2 = (Real.sin (α / 2)) ^ 2 := by
      linarith [Real.cos_sq_add_sin_sq (α / 2)]
    ext i
    fin_cases i <;>
      simp [hopfMeridianArc, hopfChart3, mkVec4, hp, hm,
        Real.sqrt_sq hcos_nn, Real.sqrt_sq hsin_nn]
  meridianArc_even_zero := by
    intro α
    ext i
    fin_cases i <;>
      simp [hopfMeridianArc, rotT2_4, mkVec4, neg_div]
  meridianArc_even_pi := by
    refine ⟨Real.pi, 0, fun α => ?_⟩
    have hc : Real.cos ((2 * Real.pi - α) / 2) = -Real.cos (α / 2) := by
      rw [show (2 * Real.pi - α) / 2 = Real.pi - α / 2 by ring, Real.cos_pi_sub]
    have hs : Real.sin ((2 * Real.pi - α) / 2) = Real.sin (α / 2) := by
      rw [show (2 * Real.pi - α) / 2 = Real.pi - α / 2 by ring, Real.sin_pi_sub]
    ext i
    fin_cases i <;>
      simp [hopfMeridianArc, rotT2_4, mkVec4, hc, hs]
  cont_surfJac := continuous_const
  surfJac_pos := fun _ _ => by norm_num
  surfJac_belt_eq := by
    intro y hy θ₁ θ₂
    obtain ⟨hdy, hd1, hd2⟩ := pderiv3_hopfChart3_belt hy θ₁ θ₂
    have hp : (Real.sqrt ((1 + y) / 2)) ^ 2 = (1 + y) / 2 := Real.sq_sqrt (by linarith [hy.1])
    have hm : (Real.sqrt ((1 - y) / 2)) ^ 2 = (1 - y) / 2 := Real.sq_sqrt (by linarith [hy.2])
    have hsp_ne : Real.sqrt ((1 + y) / 2) ≠ 0 :=
      (Real.sqrt_pos.mpr (by linarith [hy.1])).ne'
    have hsm_ne : Real.sqrt ((1 - y) / 2) ≠ 0 :=
      (Real.sqrt_pos.mpr (by linarith [hy.2])).ne'
    have h1y_ne : 1 + y ≠ 0 := by linarith [hy.1]
    have h2y_ne : 1 - y ≠ 0 := by linarith [hy.2]
    let dy : Vec4 := (WithLp.equiv 2 (Fin 4 → ℝ)).symm fun i =>
      pderiv3 0 (fun z => hopfChart3 (z 0) (z 1) (z 2) i) (mkVec3 y θ₁ θ₂)
    let d1 : Vec4 := (WithLp.equiv 2 (Fin 4 → ℝ)).symm fun i =>
      pderiv3 1 (fun z => hopfChart3 (z 0) (z 1) (z 2) i) (mkVec3 y θ₁ θ₂)
    let d2 : Vec4 := (WithLp.equiv 2 (Fin 4 → ℝ)).symm fun i =>
      pderiv3 2 (fun z => hopfChart3 (z 0) (z 1) (z 2) i) (mkVec3 y θ₁ θ₂)
    change Matrix.det (fun a b : Fin 3 =>
      @inner ℝ Vec4 _ (![dy, d1, d2] a) (![dy, d1, d2] b)) =
      ((1 / 4 : ℝ)) ^ 2
    let D3 : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.diagonal ![1 / (4 * (1 - y ^ 2)), (1 + y) / 2, (1 - y) / 2]
    have hdy' : dy = mkVec4 (Real.cos θ₁ / (4 * Real.sqrt ((1 + y) / 2)))
        (Real.sin θ₁ / (4 * Real.sqrt ((1 + y) / 2)))
        (-Real.cos θ₂ / (4 * Real.sqrt ((1 - y) / 2)))
        (-Real.sin θ₂ / (4 * Real.sqrt ((1 - y) / 2))) := hdy
    have hd1' : d1 = mkVec4 (-Real.sqrt ((1 + y) / 2) * Real.sin θ₁)
        (Real.sqrt ((1 + y) / 2) * Real.cos θ₁) 0 0 := hd1
    have hd2' : d2 = mkVec4 0 0
        (-Real.sqrt ((1 - y) / 2) * Real.sin θ₂)
        (Real.sqrt ((1 - y) / 2) * Real.cos θ₂) := hd2
    have h00 : @inner ℝ Vec4 _ dy dy = 1 / (4 * (1 - y ^ 2)) := by
      rw [hdy']
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_four,
        mkVec4, WithLp.equiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Fin.isValue]
      have ht1 : Real.cos θ₁ / (4 * Real.sqrt ((1 + y) / 2)) *
          (Real.cos θ₁ / (4 * Real.sqrt ((1 + y) / 2))) +
          Real.sin θ₁ / (4 * Real.sqrt ((1 + y) / 2)) *
          (Real.sin θ₁ / (4 * Real.sqrt ((1 + y) / 2))) = 1 / (8 * (1 + y)) := by
        field_simp [hsp_ne, h1y_ne]
        ring_nf
        rw [Real.sq_sqrt (by linarith [hy.1])]
        linear_combination (1 + y) * 8 * Real.cos_sq_add_sin_sq θ₁
      have ht2 : -Real.cos θ₂ / (4 * Real.sqrt ((1 - y) / 2)) *
          (-Real.cos θ₂ / (4 * Real.sqrt ((1 - y) / 2))) +
          -Real.sin θ₂ / (4 * Real.sqrt ((1 - y) / 2)) *
          (-Real.sin θ₂ / (4 * Real.sqrt ((1 - y) / 2))) = 1 / (8 * (1 - y)) := by
        field_simp [hsm_ne, h2y_ne]
        ring_nf
        rw [Real.sq_sqrt (by linarith [hy.2])]
        linear_combination (1 - y) * 8 * Real.cos_sq_add_sin_sq θ₂
      have h1y2_ne : 1 - y ^ 2 ≠ 0 := by nlinarith [hy.1, hy.2]
      rw [add_assoc _ _ (-Real.sin θ₂ / _ * _), ht1, ht2]
      field_simp [h1y_ne, h2y_ne, h1y2_ne]
      ring
    have h11 : @inner ℝ Vec4 _ d1 d1 = (1 + y) / 2 := by
      rw [hd1']
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_four,
        mkVec4, WithLp.equiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Fin.isValue]
      ring_nf
      rw [Real.sq_sqrt (by linarith [hy.1])]
      linear_combination ((1 + y) / 2) * Real.cos_sq_add_sin_sq θ₁
    have h22 : @inner ℝ Vec4 _ d2 d2 = (1 - y) / 2 := by
      rw [hd2']
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_four,
        mkVec4, WithLp.equiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Fin.isValue]
      ring_nf
      rw [Real.sq_sqrt (by linarith [hy.2])]
      linear_combination ((1 - y) / 2) * Real.cos_sq_add_sin_sq θ₂
    have hEMat_eq :
        (fun a b : Fin 3 =>
          @inner ℝ Vec4 _ (![dy, d1, d2] a) (![dy, d1, d2] b)) = D3 := by
      ext a b
      fin_cases a <;> fin_cases b
      · exact h00
      · dsimp [D3]; rw [hdy', hd1']
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_four,
          mkVec4, WithLp.equiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, Fin.isValue, Matrix.diagonal_apply, Fin.reduceEq, ↓reduceIte]; ring
      · dsimp [D3]; rw [hdy', hd2']
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_four,
          mkVec4, WithLp.equiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, Fin.isValue, Matrix.diagonal_apply, Fin.reduceEq, ↓reduceIte]; ring
      · dsimp [D3]; rw [hd1', hdy']
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_four,
          mkVec4, WithLp.equiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, Fin.isValue, Matrix.diagonal_apply, Fin.reduceEq, ↓reduceIte]; ring
      · simpa [D3] using h11
      · dsimp [D3]; rw [hd1', hd2']
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_four,
          mkVec4, WithLp.equiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, Fin.isValue, Matrix.diagonal_apply, Fin.reduceEq, ↓reduceIte]; ring
      · dsimp [D3]; rw [hd2', hdy']
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_four,
          mkVec4, WithLp.equiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, Fin.isValue, Matrix.diagonal_apply, Fin.reduceEq, ↓reduceIte]; ring
      · dsimp [D3]; rw [hd2', hd1']
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_four,
          mkVec4, WithLp.equiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, Fin.isValue, Matrix.diagonal_apply, Fin.reduceEq, ↓reduceIte]; ring
      · simpa [D3] using h22
    rw [hEMat_eq]
    dsimp [D3]
    rw [Matrix.det_diagonal, Fin.prod_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
    have h1y2_ne : 1 - y ^ 2 ≠ 0 := by nlinarith [hy.1, hy.2]
    field_simp [h1y2_ne]
    ring
  principal_orbit_exists := by
    let q := hopfChart3 0 0 0
    have hsq1 : rhoSq4 q = 1 := by
      dsimp [q]; unfold rhoSq4 hopfChart3 mkVec4
      simp
      norm_num
    refine ⟨q, ⟨by change (1 / 4 : ℝ) < rhoSq4 q; rw [hsq1]; norm_num,
                by change rhoSq4 q < (9 / 4 : ℝ); rw [hsq1]; norm_num⟩, ?_, ?_, ?_⟩
    · unfold sphere3RadFn rho4; rw [hsq1, Real.sqrt_one, sub_self]
    · dsimp [q, hopfChart3, mkVec4]; simp
    · dsimp [q, hopfChart3, mkVec4]; simp

/-! ### 2. Global Pole-Free Cartesian Equal-Spin Extremal Myers–Perry Collar Metric `nhempMetric5` -/

/-- Covector `du_μ = δ_{μ, 0}` on `ℝ⁵`. -/
def duCov5 : Fin 5 → ℝ :=
  ![1, 0, 0, 0, 0]

/-- Radial covector `dr_μ(x) = (0, X₀/ρ, X₁/ρ, X₂/ρ, X₃/ρ)` on `ℝ⁵`. -/
def drCov5 (x : Vec5) : Fin 5 → ℝ :=
  let X := proj4 x
  let ρ := rho4 X
  ![0, X 0 / ρ, X 1 / ρ, X 2 / ρ, X 3 / ρ]

/-- Hopf contact `1`-form `σ_μ(x) = (0, -X₁/ρ², X₀/ρ², -X₃/ρ², X₂/ρ²)` on `ℝ⁵`. -/
def hopfCov5 (x : Vec5) : Fin 5 → ℝ :=
  let X := proj4 x
  let ρ2 := rhoSq4 X
  ![0, -X 1 / ρ2, X 0 / ρ2, -X 3 / ρ2, X 2 / ρ2]

/-- Spatial Euclidean Kronecker matrix `diag(0, 1, 1, 1, 1)` on `ℝ⁵`. -/
def spDelta5 : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.diagonal ![0, 1, 1, 1, 1]

/-- Global pole-free Cartesian 5D equal-spin (`a = b`, `Γ = 1`, `C = 2`) extremal Myers–Perry
pure-vacuum near-horizon collar metric (`arXiv:0806.2051` §2.2 eq. (4)):
`ds² = 4 r² du² + 2 du dr + 8 r du σ_Hopf + (δ_sp - dr ⊗ dr) / ρ² + σ_Hopf²`. -/
def nhempMetric5 (x : Vec5) : Matrix (Fin 5) (Fin 5) ℝ :=
  let X := proj4 x
  let r := sphere3RadFn X
  let ρ2 := rhoSq4 X
  let du := duCov5
  let dr := drCov5 x
  let σ := hopfCov5 x
  fun μ ν =>
    4 * r ^ 2 * du μ * du ν +
    (du μ * dr ν + dr μ * du ν) +
    4 * r * (du μ * σ ν + σ μ * du ν) +
    (spDelta5 μ ν - dr μ * dr ν) / ρ2 +
    σ μ * σ ν

/-- Quaternionic orthonormal coframe `Q(x)` on `ℝ_u × (ℝ⁴ \ {0})`. -/
def nhempQuatCoframe5 (x : Vec5) : Matrix (Fin 5) (Fin 5) ℝ :=
  let X := proj4 x
  let ρ := rho4 X
  !![1, 0, 0, 0, 0;
     0, X 0 / ρ, X 1 / ρ, X 2 / ρ, X 3 / ρ;
     0, -X 1 / ρ, X 0 / ρ, -X 3 / ρ, X 2 / ρ;
     0, -X 2 / ρ, X 3 / ρ, X 0 / ρ, -X 1 / ρ;
     0, -X 3 / ρ, -X 2 / ρ, X 1 / ρ, X 0 / ρ]

/-- Sparse block matrix `B(r, ρ)` representing `nhempMetric5 x` in `nhempQuatCoframe5 x`. -/
def nhempCoframeBlock5 (r ρ : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  !![4 * r ^ 2, 1, 4 * r / ρ, 0, 0;
     1, 0, 0, 0, 0;
     4 * r / ρ, 0, 2 / ρ ^ 2, 0, 0;
     0, 0, 0, 1 / ρ ^ 2, 0;
     0, 0, 0, 0, 1 / ρ ^ 2]

lemma isOpen_unitSphere3CollarDomain5 : IsOpen unitSphere3Shell.collarDomain5 :=
  unitSphere3Shell.isOpen_shell.preimage contDiff_proj4.continuous

lemma contDiffOn_nhempMetric5 (μ ν : Fin 5) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => nhempMetric5 x μ ν) unitSphere3Shell.collarDomain5 := by
  let Ω := unitSphere3Shell.collarDomain5
  have hm : MapsTo proj4 Ω sphere3ShellSet := fun _ hx => hx
  have hX : ∀ i : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x : Vec5 => proj4 x i) Ω :=
    fun i => ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_proj4).contDiffOn
  have hρ : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : Vec5 => rho4 (proj4 x)) Ω :=
    contDiffOn_rho4.comp contDiff_proj4.contDiffOn hm
  have hρ2 : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : Vec5 => rhoSq4 (proj4 x)) Ω :=
    (contDiff_rhoSq4.comp contDiff_proj4).contDiffOn
  have hr : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : Vec5 => sphere3RadFn (proj4 x)) Ω :=
    contDiffOn_sphere3RadFn.comp contDiff_proj4.contDiffOn hm
  have hρ_ne : ∀ x ∈ Ω, rho4 (proj4 x) ≠ 0 := fun _ hx => (rho4_pos_of_mem hx).ne'
  have hρ2_ne : ∀ x ∈ Ω, rhoSq4 (proj4 x) ≠ 0 := fun _ hx => (rhoSq4_pos_of_mem hx).ne'
  have hdr : ∀ α : Fin 5, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => drCov5 x α) Ω := by
    intro α; fin_cases α
    · exact contDiffOn_const
    · exact (hX 0).div hρ hρ_ne
    · exact (hX 1).div hρ hρ_ne
    · exact (hX 2).div hρ hρ_ne
    · exact (hX 3).div hρ hρ_ne
  have hσ : ∀ α : Fin 5, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => hopfCov5 x α) Ω := by
    intro α; fin_cases α
    · exact contDiffOn_const
    · exact (hX 1).neg.div hρ2 hρ2_ne
    · exact (hX 0).div hρ2 hρ2_ne
    · exact (hX 3).neg.div hρ2 hρ2_ne
    · exact (hX 2).div hρ2 hρ2_ne
  unfold nhempMetric5
  refine ((((((contDiffOn_const.mul (hr.pow 2)).mul contDiffOn_const).mul contDiffOn_const).add
    ((contDiffOn_const.mul (hdr ν)).add ((hdr μ).mul contDiffOn_const))).add
    ((contDiffOn_const.mul hr).mul
      ((contDiffOn_const.mul (hσ ν)).add ((hσ μ).mul contDiffOn_const)))).add
    ((contDiffOn_const.sub ((hdr μ).mul (hdr ν))).div hρ2 hρ2_ne)).add
    ((hσ μ).mul (hσ ν))

lemma isSymm_nhempMetric5 (x : Vec5) : (nhempMetric5 x).IsSymm := by
  ext μ ν
  change nhempMetric5 x ν μ = nhempMetric5 x μ ν
  dsimp only [nhempMetric5, spDelta5, Matrix.diagonal_apply]
  by_cases h : μ = ν
  · subst h; ring
  · have h' : ν ≠ μ := Ne.symm h
    simp only [h, h', ↓reduceIte]
    ring

private lemma fin5_cases (k : Fin 5) : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by
  fin_cases k <;> simp

lemma nhempQuatCoframe5_mul_transpose {x : Vec5} (hx : x ∈ unitSphere3Shell.collarDomain5) :
    nhempQuatCoframe5 x * (nhempQuatCoframe5 x).transpose = 1 := by
  have hρ_ne : rho4 (proj4 x) ≠ 0 := (rho4_pos_of_mem hx).ne'
  have hρ_sq : (rho4 (proj4 x)) ^ 2 =
      (proj4 x 0) ^ 2 + (proj4 x 1) ^ 2 + (proj4 x 2) ^ 2 + (proj4 x 3) ^ 2 :=
    rho4_sq_of_mem hx
  ext α β
  rw [Matrix.mul_apply, Fin.sum_univ_five]
  rcases fin5_cases α with rfl | rfl | rfl | rfl | rfl <;>
    rcases fin5_cases β with rfl | rfl | rfl | rfl | rfl <;>
    simp only [nhempQuatCoframe5, Matrix.transpose_apply, Matrix.one_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue,
      Fin.reduceEq, ↓reduceIte]
  all_goals
    try ring1
    try (field_simp [hρ_ne]; linear_combination -hρ_sq)

lemma nhempMetric5_eq_quatCoframe {x : Vec5} (hx : x ∈ unitSphere3Shell.collarDomain5) :
    nhempMetric5 x =
      (nhempQuatCoframe5 x).transpose *
        nhempCoframeBlock5 (sphere3RadFn (proj4 x)) (rho4 (proj4 x)) *
        nhempQuatCoframe5 x := by
  have hρ_ne : rho4 (proj4 x) ≠ 0 := (rho4_pos_of_mem hx).ne'
  have hρ2_ne : rhoSq4 (proj4 x) ≠ 0 := (rhoSq4_pos_of_mem hx).ne'
  have hρ_sq : (rho4 (proj4 x)) ^ 2 = rhoSq4 (proj4 x) := rho4_sq_of_mem hx
  have hρ_3 : (rho4 (proj4 x)) ^ 3 = rho4 (proj4 x) * rhoSq4 (proj4 x) := by
    calc (rho4 (proj4 x)) ^ 3 = rho4 (proj4 x) * (rho4 (proj4 x)) ^ 2 := by ring
      _ = rho4 (proj4 x) * rhoSq4 (proj4 x) := by rw [hρ_sq]
  have hρ_4 : (rho4 (proj4 x)) ^ 4 = (rhoSq4 (proj4 x)) ^ 2 := by
    calc (rho4 (proj4 x)) ^ 4 = ((rho4 (proj4 x)) ^ 2) ^ 2 := by ring
      _ = (rhoSq4 (proj4 x)) ^ 2 := by rw [hρ_sq]
  ext μ ν
  rw [Coordinate.pullback_entry]
  simp only [Fin.sum_univ_five]
  rcases fin5_cases μ with rfl | rfl | rfl | rfl | rfl <;>
    rcases fin5_cases ν with rfl | rfl | rfl | rfl | rfl <;>
    simp only [nhempMetric5, nhempQuatCoframe5, nhempCoframeBlock5, duCov5, drCov5, hopfCov5,
      spDelta5, Matrix.diagonal_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.isValue, Fin.reduceEq, ↓reduceIte]
  all_goals
    field_simp [hρ_ne, hρ2_ne]
    ring_nf
    try rw [hρ_4]
    try rw [hρ_3]
    try rw [hρ_sq]
    try (unfold rhoSq4; ring)

lemma nhempCoframeBlock5_det (r ρ : ℝ) (hρ : ρ ≠ 0) :
    (nhempCoframeBlock5 r ρ).det = -2 / ρ ^ 6 := by
  rw [Matrix.det_succ_column_zero]
  simp only [Fin.sum_univ_five]
  rw [Matrix.det_succ_column_zero (A := (nhempCoframeBlock5 r ρ).submatrix (Fin.succAbove 0) Fin.succ),
      Matrix.det_succ_column_zero (A := (nhempCoframeBlock5 r ρ).submatrix (Fin.succAbove 1) Fin.succ),
      Matrix.det_succ_column_zero (A := (nhempCoframeBlock5 r ρ).submatrix (Fin.succAbove 2) Fin.succ),
      Matrix.det_succ_column_zero (A := (nhempCoframeBlock5 r ρ).submatrix (Fin.succAbove 3) Fin.succ),
      Matrix.det_succ_column_zero (A := (nhempCoframeBlock5 r ρ).submatrix (Fin.succAbove 4) Fin.succ)]
  simp only [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply, nhempCoframeBlock5,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Fin.succAbove, Fin.lt_def, Fin.isValue]
  norm_num
  field_simp [hρ]

lemma nhempMetric5_det_eq {x : Vec5} (hx : x ∈ unitSphere3Shell.collarDomain5) :
    (nhempMetric5 x).det = -2 / (rho4 (proj4 x)) ^ 6 := by
  have hQ : (nhempQuatCoframe5 x).det ^ 2 = 1 := by
    have hd := congrArg Matrix.det (nhempQuatCoframe5_mul_transpose hx)
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at hd
    linarith
  rw [nhempMetric5_eq_quatCoframe hx, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  have hρ_ne : rho4 (proj4 x) ≠ 0 := (rho4_pos_of_mem hx).ne'
  rw [nhempCoframeBlock5_det _ _ hρ_ne]
  linear_combination (-2 / (rho4 (proj4 x)) ^ 6) * hQ

lemma bilinForm5_nhempMetric5 (x u v : Vec5) :
    bilinForm5 (nhempMetric5 x) u v =
      let X := proj4 x
      let r := sphere3RadFn X
      let ρ2 := rhoSq4 X
      let dru := ∑ μ : Fin 5, drCov5 x μ * u μ
      let drv := ∑ ν : Fin 5, drCov5 x ν * v ν
      let σu := ∑ μ : Fin 5, hopfCov5 x μ * u μ
      let σv := ∑ ν : Fin 5, hopfCov5 x ν * v ν
      let spuv := u 1 * v 1 + u 2 * v 2 + u 3 * v 3 + u 4 * v 4
      4 * r ^ 2 * u 0 * v 0 + (u 0 * drv + dru * v 0) +
      4 * r * (u 0 * σv + σu * v 0) + (spuv - dru * drv) / ρ2 + σu * σv := by
  unfold bilinForm5 nhempMetric5 duCov5 spDelta5
  simp only [Fin.sum_univ_five, Matrix.diagonal_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Fin.isValue, Fin.reduceEq, ↓reduceIte]
  ring

theorem isLorentzianMetric5_nhempMetric5 :
    IsLorentzianMetric5 nhempMetric5 unitSphere3Shell.collarDomain5 := by
  intro x hx
  let X := proj4 x
  let ρ := rho4 X
  let r := sphere3RadFn X
  have hρ_pos : 0 < ρ := rho4_pos_of_mem hx
  have hρ2_pos : 0 < rhoSq4 X := rhoSq4_pos_of_mem hx
  have hρ_sq : ρ ^ 2 = rhoSq4 X := rho4_sq_of_mem hx
  have hr_bounds : |r| < 1 / 2 := unitSphere3Shell.r_bounds X hx
  have hr2_lt : r ^ 2 < 1 / 4 := by
    rw [abs_lt] at hr_bounds
    nlinarith [hr_bounds.1, hr_bounds.2]
  refine ⟨isSymm_nhempMetric5 x, ?_, ?_, ?_⟩
  · rw [nhempMetric5_det_eq hx]
    have hpow : 0 < ρ ^ 6 := pow_pos hρ_pos 6
    exact div_neg_of_neg_of_pos (by norm_num) hpow
  · let c_t : ℝ := -(2 * r ^ 2 + 1)
    let t : Vec5 := mkVec5 1 (c_t * X 0 / ρ) (c_t * X 1 / ρ) (c_t * X 2 / ρ) (c_t * X 3 / ρ)
    refine ⟨t, ?_⟩
    unfold quadForm5
    rw [bilinForm5_nhempMetric5]
    have hdr_t : (∑ μ : Fin 5, drCov5 x μ * t μ) = c_t := by
      simp only [Fin.sum_univ_five, drCov5, t, mkVec5, WithLp.equiv_symm_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
      have hsum : (X 0) ^ 2 + (X 1) ^ 2 + (X 2) ^ 2 + (X 3) ^ 2 = ρ ^ 2 := hρ_sq.symm
      dsimp only [X, ρ] at *
      field_simp [hρ_pos.ne']
      linear_combination c_t * hsum
    have hσ_t : (∑ μ : Fin 5, hopfCov5 x μ * t μ) = 0 := by
      simp only [Fin.sum_univ_five, hopfCov5, t, mkVec5, WithLp.equiv_symm_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
      ring
    have hsp_t : t 1 * t 1 + t 2 * t 2 + t 3 * t 3 + t 4 * t 4 = c_t ^ 2 := by
      simp only [t, mkVec5, WithLp.equiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Fin.isValue]
      have hsum : (X 0) ^ 2 + (X 1) ^ 2 + (X 2) ^ 2 + (X 3) ^ 2 = ρ ^ 2 := hρ_sq.symm
      dsimp only [X, ρ] at *
      field_simp [hρ_pos.ne']
      linear_combination c_t ^ 2 * hsum
    have ht0 : t 0 = 1 := by simp [t, mkVec5]
    dsimp only
    rw [hdr_t, hσ_t, hsp_t, ht0]
    dsimp only [c_t, r, X]
    norm_num
    ring_nf
    norm_num
  · let E : Fin 4 → Vec5 := fun i =>
      (X i / ρ) • basisVec5 0 + basisVec5 ⟨i.1 + 1, by omega⟩
    refine ⟨E, fun c hc => ?_⟩
    let V : Vec5 := ∑ i : Fin 4, c i • E i
    have hV : V = mkVec5 ((X 0 * c 0 + X 1 * c 1 + X 2 * c 2 + X 3 * c 3) / ρ)
        (c 0) (c 1) (c 2) (c 3) := by
      ext μ
      simp only [V, E, Fin.sum_univ_four, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        basisVec5, EuclideanSpace.single, mkVec5, WithLp.equiv_symm_apply]
      rcases fin5_cases μ with rfl | rfl | rfl | rfl | rfl
      · simp; ring
      all_goals simp
    let drc : ℝ := (X 0 * c 0 + X 1 * c 1 + X 2 * c 2 + X 3 * c 3) / ρ
    let σc : ℝ := (-X 1 * c 0 + X 0 * c 1 - X 3 * c 2 + X 2 * c 3) / rhoSq4 X
    let va : ℝ := (-X 2 * c 0 + X 3 * c 1 + X 0 * c 2 - X 1 * c 3) / ρ
    let vb : ℝ := (-X 3 * c 0 - X 2 * c 1 + X 1 * c 2 + X 0 * c 3) / ρ
    have hquat_norm :
        (c 0) ^ 2 + (c 1) ^ 2 + (c 2) ^ 2 + (c 3) ^ 2 =
          drc ^ 2 + rhoSq4 X * σc ^ 2 + va ^ 2 + vb ^ 2 := by
      dsimp only [drc, σc, va, vb]
      field_simp [hρ_pos.ne', hρ2_pos.ne']
      rw [hρ_sq]
      unfold rhoSq4
      ring
    have hqV : quadForm5 (nhempMetric5 x) V =
        2 * (1 - 2 * r ^ 2) * drc ^ 2 + 2 * (2 * r * drc + σc) ^ 2 +
          (va ^ 2 + vb ^ 2) / rhoSq4 X := by
      unfold quadForm5
      rw [bilinForm5_nhempMetric5, hV]
      have hdrv : (∑ μ : Fin 5, drCov5 x μ *
          (mkVec5 ((X 0 * c 0 + X 1 * c 1 + X 2 * c 2 + X 3 * c 3) / ρ)
            (c 0) (c 1) (c 2) (c 3)) μ) = drc := by
        simp only [Fin.sum_univ_five, drCov5, mkVec5, WithLp.equiv_symm_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, drc, X, ρ]
        ring
      have hσv : (∑ μ : Fin 5, hopfCov5 x μ *
          (mkVec5 ((X 0 * c 0 + X 1 * c 1 + X 2 * c 2 + X 3 * c 3) / ρ)
            (c 0) (c 1) (c 2) (c 3)) μ) = σc := by
        simp only [Fin.sum_univ_five, hopfCov5, mkVec5, WithLp.equiv_symm_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, σc, X]
        ring
      dsimp only
      rw [hdrv, hσv]
      simp only [mkVec5, WithLp.equiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Fin.isValue]
      change 4 * r ^ 2 * drc * drc + (drc * drc + drc * drc) +
          4 * r * (drc * σc + σc * drc) +
          ((c 0 * c 0 + c 1 * c 1 + c 2 * c 2 + c 3 * c 3) - drc * drc) / rhoSq4 X +
          σc * σc = _
      have hc_sq : c 0 * c 0 + c 1 * c 1 + c 2 * c 2 + c 3 * c 3 =
          drc ^ 2 + rhoSq4 X * σc ^ 2 + va ^ 2 + vb ^ 2 := by
        linear_combination hquat_norm
      rw [hc_sq]
      field_simp [hρ2_pos.ne']
      ring
    change 0 < quadForm5 (nhempMetric5 x) V
    rw [hqV]
    have hc_pos : 0 < (c 0) ^ 2 + (c 1) ^ 2 + (c 2) ^ 2 + (c 3) ^ 2 := by
      obtain ⟨i, hi⟩ := hc
      have hsq : 0 < (c i) ^ 2 := sq_pos_of_ne_zero hi
      fin_cases i <;>
        · dsimp at hsq
          linarith [sq_nonneg (c 0), sq_nonneg (c 1), sq_nonneg (c 2), sq_nonneg (c 3)]
    have hcoeff : 1 / 2 < 1 - 2 * r ^ 2 := by linarith
    by_contra hnot
    push Not at hnot
    have h1 : drc = 0 := by
      have hdrc2 : drc ^ 2 ≤ 0 := by
        nlinarith [sq_nonneg (2 * r * drc + σc),
          div_nonneg (add_nonneg (sq_nonneg va) (sq_nonneg vb)) hρ2_pos.le]
      exact sq_eq_zero_iff.mp (le_antisymm hdrc2 (sq_nonneg drc))
    have h2 : σc = 0 := by
      rw [h1] at hnot
      have hσc2 : σc ^ 2 ≤ 0 := by
        nlinarith [div_nonneg (add_nonneg (sq_nonneg va) (sq_nonneg vb)) hρ2_pos.le]
      exact sq_eq_zero_iff.mp (le_antisymm hσc2 (sq_nonneg σc))
    have h3 : va ^ 2 + vb ^ 2 = 0 := by
      rw [h1, h2] at hnot
      have hv_le : (va ^ 2 + vb ^ 2) / rhoSq4 X ≤ 0 := by linarith
      have hv_nn : 0 ≤ va ^ 2 + vb ^ 2 := add_nonneg (sq_nonneg va) (sq_nonneg vb)
      by_contra hne
      have hv_pos : 0 < va ^ 2 + vb ^ 2 := lt_of_le_of_ne hv_nn (Ne.symm hne)
      linarith [div_pos hv_pos hρ2_pos]
    rw [hquat_norm, h1, h2, add_assoc (0 ^ 2 + _), h3] at hc_pos
    norm_num at hc_pos

lemma pullbackSym2_5_rotT2_5_nhempMetric5 (ψ₁ ψ₂ : ℝ) (x : Vec5) :
    pullbackSym2_5 (rotT2_5 ψ₁ ψ₂) nhempMetric5 x = nhempMetric5 x := by
  have hjac : jacobianMat5 (rotT2_5 ψ₁ ψ₂) x =
      !![1, 0, 0, 0, 0;
         0, Real.cos ψ₁, -Real.sin ψ₁, 0, 0;
         0, Real.sin ψ₁, Real.cos ψ₁, 0, 0;
         0, 0, 0, Real.cos ψ₂, -Real.sin ψ₂;
         0, 0, 0, Real.sin ψ₂, Real.cos ψ₂] := by
    have h := jacobianMat5_rotT2_5_eq ψ₁ ψ₂ 1 x
    simpa [mul_one] using h
  have hproj : proj4 (rotT2_5 ψ₁ ψ₂ x) = rotT2_4 ψ₁ ψ₂ (proj4 x) := by
    simp [rotT2_5, proj4_embed4_5]
  have hρ2 : rhoSq4 (proj4 (rotT2_5 ψ₁ ψ₂ x)) = rhoSq4 (proj4 x) := by
    rw [hproj, rhoSq4_rotT2_4]
  have hρ : rho4 (proj4 (rotT2_5 ψ₁ ψ₂ x)) = rho4 (proj4 x) := by
    unfold rho4; rw [hρ2]
  have hr : sphere3RadFn (proj4 (rotT2_5 ψ₁ ψ₂ x)) = sphere3RadFn (proj4 x) := by
    unfold sphere3RadFn; rw [hρ]
  have hdr_pb : ∀ α : Fin 5,
      (∑ σ : Fin 5, drCov5 (rotT2_5 ψ₁ ψ₂ x) σ * jacobianMat5 (rotT2_5 ψ₁ ψ₂) x σ α) =
        drCov5 x α := by
    intro α
    rw [hjac]
    simp only [Fin.sum_univ_five, drCov5, hρ]
    rw [hproj]
    rcases fin5_cases α with rfl | rfl | rfl | rfl | rfl <;>
      simp only [rotT2_4, mkVec4, WithLp.equiv_symm_apply, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
    · ring
    · calc
        0 * 0 + (Real.cos ψ₁ * (proj4 x) 0 - Real.sin ψ₁ * (proj4 x) 1) / rho4 (proj4 x) * Real.cos ψ₁ +
            (Real.sin ψ₁ * (proj4 x) 0 + Real.cos ψ₁ * (proj4 x) 1) / rho4 (proj4 x) * Real.sin ψ₁ +
            (Real.cos ψ₂ * (proj4 x) 2 - Real.sin ψ₂ * (proj4 x) 3) / rho4 (proj4 x) * 0 +
            (Real.sin ψ₂ * (proj4 x) 2 + Real.cos ψ₂ * (proj4 x) 3) / rho4 (proj4 x) * 0 =
          ((Real.cos ψ₁ ^ 2 + Real.sin ψ₁ ^ 2) * (proj4 x) 0) / rho4 (proj4 x) := by ring
        _ = (proj4 x) 0 / rho4 (proj4 x) := by rw [Real.cos_sq_add_sin_sq, one_mul]
    · calc
        0 * 0 + (Real.cos ψ₁ * (proj4 x) 0 - Real.sin ψ₁ * (proj4 x) 1) / rho4 (proj4 x) * (-Real.sin ψ₁) +
            (Real.sin ψ₁ * (proj4 x) 0 + Real.cos ψ₁ * (proj4 x) 1) / rho4 (proj4 x) * Real.cos ψ₁ +
            (Real.cos ψ₂ * (proj4 x) 2 - Real.sin ψ₂ * (proj4 x) 3) / rho4 (proj4 x) * 0 +
            (Real.sin ψ₂ * (proj4 x) 2 + Real.cos ψ₂ * (proj4 x) 3) / rho4 (proj4 x) * 0 =
          ((Real.cos ψ₁ ^ 2 + Real.sin ψ₁ ^ 2) * (proj4 x) 1) / rho4 (proj4 x) := by ring
        _ = (proj4 x) 1 / rho4 (proj4 x) := by rw [Real.cos_sq_add_sin_sq, one_mul]
    · calc
        0 * 0 + (Real.cos ψ₁ * (proj4 x) 0 - Real.sin ψ₁ * (proj4 x) 1) / rho4 (proj4 x) * 0 +
            (Real.sin ψ₁ * (proj4 x) 0 + Real.cos ψ₁ * (proj4 x) 1) / rho4 (proj4 x) * 0 +
            (Real.cos ψ₂ * (proj4 x) 2 - Real.sin ψ₂ * (proj4 x) 3) / rho4 (proj4 x) * Real.cos ψ₂ +
            (Real.sin ψ₂ * (proj4 x) 2 + Real.cos ψ₂ * (proj4 x) 3) / rho4 (proj4 x) * Real.sin ψ₂ =
          ((Real.cos ψ₂ ^ 2 + Real.sin ψ₂ ^ 2) * (proj4 x) 2) / rho4 (proj4 x) := by ring
        _ = (proj4 x) 2 / rho4 (proj4 x) := by rw [Real.cos_sq_add_sin_sq, one_mul]
    · calc
        0 * 0 + (Real.cos ψ₁ * (proj4 x) 0 - Real.sin ψ₁ * (proj4 x) 1) / rho4 (proj4 x) * 0 +
            (Real.sin ψ₁ * (proj4 x) 0 + Real.cos ψ₁ * (proj4 x) 1) / rho4 (proj4 x) * 0 +
            (Real.cos ψ₂ * (proj4 x) 2 - Real.sin ψ₂ * (proj4 x) 3) / rho4 (proj4 x) * (-Real.sin ψ₂) +
            (Real.sin ψ₂ * (proj4 x) 2 + Real.cos ψ₂ * (proj4 x) 3) / rho4 (proj4 x) * Real.cos ψ₂ =
          ((Real.cos ψ₂ ^ 2 + Real.sin ψ₂ ^ 2) * (proj4 x) 3) / rho4 (proj4 x) := by ring
        _ = (proj4 x) 3 / rho4 (proj4 x) := by rw [Real.cos_sq_add_sin_sq, one_mul]
  have hσ_pb : ∀ α : Fin 5,
      (∑ σ : Fin 5, hopfCov5 (rotT2_5 ψ₁ ψ₂ x) σ * jacobianMat5 (rotT2_5 ψ₁ ψ₂) x σ α) =
        hopfCov5 x α := by
    intro α
    rw [hjac]
    simp only [Fin.sum_univ_five, hopfCov5, hρ2]
    rw [hproj]
    rcases fin5_cases α with rfl | rfl | rfl | rfl | rfl <;>
      simp only [rotT2_4, mkVec4, WithLp.equiv_symm_apply, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
    · ring
    · calc
        0 * 0 + -(Real.sin ψ₁ * (proj4 x) 0 + Real.cos ψ₁ * (proj4 x) 1) / rhoSq4 (proj4 x) * Real.cos ψ₁ +
            (Real.cos ψ₁ * (proj4 x) 0 - Real.sin ψ₁ * (proj4 x) 1) / rhoSq4 (proj4 x) * Real.sin ψ₁ +
            -(Real.sin ψ₂ * (proj4 x) 2 + Real.cos ψ₂ * (proj4 x) 3) / rhoSq4 (proj4 x) * 0 +
            (Real.cos ψ₂ * (proj4 x) 2 - Real.sin ψ₂ * (proj4 x) 3) / rhoSq4 (proj4 x) * 0 =
          -((Real.cos ψ₁ ^ 2 + Real.sin ψ₁ ^ 2) * (proj4 x) 1) / rhoSq4 (proj4 x) := by ring
        _ = -(proj4 x) 1 / rhoSq4 (proj4 x) := by rw [Real.cos_sq_add_sin_sq, one_mul]
    · calc
        0 * 0 + -(Real.sin ψ₁ * (proj4 x) 0 + Real.cos ψ₁ * (proj4 x) 1) / rhoSq4 (proj4 x) * (-Real.sin ψ₁) +
            (Real.cos ψ₁ * (proj4 x) 0 - Real.sin ψ₁ * (proj4 x) 1) / rhoSq4 (proj4 x) * Real.cos ψ₁ +
            -(Real.sin ψ₂ * (proj4 x) 2 + Real.cos ψ₂ * (proj4 x) 3) / rhoSq4 (proj4 x) * 0 +
            (Real.cos ψ₂ * (proj4 x) 2 - Real.sin ψ₂ * (proj4 x) 3) / rhoSq4 (proj4 x) * 0 =
          ((Real.cos ψ₁ ^ 2 + Real.sin ψ₁ ^ 2) * (proj4 x) 0) / rhoSq4 (proj4 x) := by ring
        _ = (proj4 x) 0 / rhoSq4 (proj4 x) := by rw [Real.cos_sq_add_sin_sq, one_mul]
    · calc
        0 * 0 + -(Real.sin ψ₁ * (proj4 x) 0 + Real.cos ψ₁ * (proj4 x) 1) / rhoSq4 (proj4 x) * 0 +
            (Real.cos ψ₁ * (proj4 x) 0 - Real.sin ψ₁ * (proj4 x) 1) / rhoSq4 (proj4 x) * 0 +
            -(Real.sin ψ₂ * (proj4 x) 2 + Real.cos ψ₂ * (proj4 x) 3) / rhoSq4 (proj4 x) * Real.cos ψ₂ +
            (Real.cos ψ₂ * (proj4 x) 2 - Real.sin ψ₂ * (proj4 x) 3) / rhoSq4 (proj4 x) * Real.sin ψ₂ =
          -((Real.cos ψ₂ ^ 2 + Real.sin ψ₂ ^ 2) * (proj4 x) 3) / rhoSq4 (proj4 x) := by ring
        _ = -(proj4 x) 3 / rhoSq4 (proj4 x) := by rw [Real.cos_sq_add_sin_sq, one_mul]
    · calc
        0 * 0 + -(Real.sin ψ₁ * (proj4 x) 0 + Real.cos ψ₁ * (proj4 x) 1) / rhoSq4 (proj4 x) * 0 +
            (Real.cos ψ₁ * (proj4 x) 0 - Real.sin ψ₁ * (proj4 x) 1) / rhoSq4 (proj4 x) * 0 +
            -(Real.sin ψ₂ * (proj4 x) 2 + Real.cos ψ₂ * (proj4 x) 3) / rhoSq4 (proj4 x) * (-Real.sin ψ₂) +
            (Real.cos ψ₂ * (proj4 x) 2 - Real.sin ψ₂ * (proj4 x) 3) / rhoSq4 (proj4 x) * Real.cos ψ₂ =
          ((Real.cos ψ₂ ^ 2 + Real.sin ψ₂ ^ 2) * (proj4 x) 2) / rhoSq4 (proj4 x) := by ring
        _ = (proj4 x) 2 / rhoSq4 (proj4 x) := by rw [Real.cos_sq_add_sin_sq, one_mul]
  have hdu_pb : ∀ α : Fin 5,
      (∑ σ : Fin 5, duCov5 σ * jacobianMat5 (rotT2_5 ψ₁ ψ₂) x σ α) = duCov5 α := by
    intro α; rw [hjac]
    rcases fin5_cases α with rfl | rfl | rfl | rfl | rfl <;>
      simp [Fin.sum_univ_five, duCov5]
  have hsp_pb : ∀ α β : Fin 5,
      (∑ σ : Fin 5, ∑ τ : Fin 5,
        spDelta5 σ τ * jacobianMat5 (rotT2_5 ψ₁ ψ₂) x σ α * jacobianMat5 (rotT2_5 ψ₁ ψ₂) x τ β) =
      spDelta5 α β := by
    intro α β; rw [hjac]
    rcases fin5_cases α with rfl | rfl | rfl | rfl | rfl <;>
      rcases fin5_cases β with rfl | rfl | rfl | rfl | rfl <;>
      simp only [Fin.sum_univ_five, spDelta5, Matrix.diagonal_apply, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue,
        Fin.reduceEq, ↓reduceIte] <;>
      try ring1
    · linear_combination Real.cos_sq_add_sin_sq ψ₁
    · linear_combination Real.cos_sq_add_sin_sq ψ₁
    · linear_combination Real.cos_sq_add_sin_sq ψ₂
    · linear_combination Real.cos_sq_add_sin_sq ψ₂
  ext α β
  unfold pullbackSym2_5
  rw [Coordinate.pullback_entry]
  have hexpand :
      (∑ σ : Fin 5, ∑ τ : Fin 5,
        nhempMetric5 (rotT2_5 ψ₁ ψ₂ x) σ τ *
          jacobianMat5 (rotT2_5 ψ₁ ψ₂) x σ α * jacobianMat5 (rotT2_5 ψ₁ ψ₂) x τ β) =
      4 * (sphere3RadFn (proj4 (rotT2_5 ψ₁ ψ₂ x))) ^ 2 *
        (∑ σ : Fin 5, duCov5 σ * jacobianMat5 (rotT2_5 ψ₁ ψ₂) x σ α) *
        (∑ τ : Fin 5, duCov5 τ * jacobianMat5 (rotT2_5 ψ₁ ψ₂) x τ β) +
      ((∑ σ : Fin 5, duCov5 σ * jacobianMat5 (rotT2_5 ψ₁ ψ₂) x σ α) *
        (∑ τ : Fin 5, drCov5 (rotT2_5 ψ₁ ψ₂ x) τ * jacobianMat5 (rotT2_5 ψ₁ ψ₂) x τ β) +
       (∑ σ : Fin 5, drCov5 (rotT2_5 ψ₁ ψ₂ x) σ * jacobianMat5 (rotT2_5 ψ₁ ψ₂) x σ α) *
        (∑ τ : Fin 5, duCov5 τ * jacobianMat5 (rotT2_5 ψ₁ ψ₂) x τ β)) +
      4 * sphere3RadFn (proj4 (rotT2_5 ψ₁ ψ₂ x)) *
        ((∑ σ : Fin 5, duCov5 σ * jacobianMat5 (rotT2_5 ψ₁ ψ₂) x σ α) *
          (∑ τ : Fin 5, hopfCov5 (rotT2_5 ψ₁ ψ₂ x) τ * jacobianMat5 (rotT2_5 ψ₁ ψ₂) x τ β) +
         (∑ σ : Fin 5, hopfCov5 (rotT2_5 ψ₁ ψ₂ x) σ * jacobianMat5 (rotT2_5 ψ₁ ψ₂) x σ α) *
          (∑ τ : Fin 5, duCov5 τ * jacobianMat5 (rotT2_5 ψ₁ ψ₂) x τ β)) +
      ((∑ σ : Fin 5, ∑ τ : Fin 5,
          spDelta5 σ τ * jacobianMat5 (rotT2_5 ψ₁ ψ₂) x σ α * jacobianMat5 (rotT2_5 ψ₁ ψ₂) x τ β) -
        (∑ σ : Fin 5, drCov5 (rotT2_5 ψ₁ ψ₂ x) σ * jacobianMat5 (rotT2_5 ψ₁ ψ₂) x σ α) *
        (∑ τ : Fin 5, drCov5 (rotT2_5 ψ₁ ψ₂ x) τ * jacobianMat5 (rotT2_5 ψ₁ ψ₂) x τ β)) /
        rhoSq4 (proj4 (rotT2_5 ψ₁ ψ₂ x)) +
      (∑ σ : Fin 5, hopfCov5 (rotT2_5 ψ₁ ψ₂ x) σ * jacobianMat5 (rotT2_5 ψ₁ ψ₂) x σ α) *
      (∑ τ : Fin 5, hopfCov5 (rotT2_5 ψ₁ ψ₂ x) τ * jacobianMat5 (rotT2_5 ψ₁ ψ₂) x τ β) := by
    unfold nhempMetric5
    simp only [Fin.sum_univ_five]
    ring
  rw [hexpand, hr, hρ2, hdu_pb α, hdu_pb β, hdr_pb α, hdr_pb β, hσ_pb α, hσ_pb β, hsp_pb α β]
  rfl

theorem isKillingField5_horizonNullGen5_nhempMetric5 :
    IsKillingField5 horizonNullGen5 nhempMetric5 unitSphere3Shell.collarDomain5 := by
  intro x hx μ ν
  rw [lieDerivMetric5_horizonNullGen5_eq]
  have hd1 := hasDerivAt_along_basis5 isOpen_unitSphere3CollarDomain5
    (contDiffOn_nhempMetric5 μ ν) hx 0
  have hfn : (fun t : ℝ => nhempMetric5 (x + t • basisVec5 0) μ ν) =
      fun _ => nhempMetric5 x μ ν := by
    ext t
    have hp : proj4 (x + t • basisVec5 0) = proj4 x := by
      ext i; fin_cases i <;> simp [proj4, mkVec4, basisVec5, EuclideanSpace.single]
    simp only [nhempMetric5, drCov5, hopfCov5, hp]
  rw [hfn] at hd1
  exact hd1.unique (hasDerivAt_const 0 _)

theorem isKillingField5_stationaryGen5_nhempMetric5 (Ω₁ Ω₂ : ℝ) :
    IsKillingField5 (stationaryGen5 Ω₁ Ω₂) nhempMetric5 unitSphere3Shell.collarDomain5 := by
  have hKill_s : IsKillingField5 (torusLinGen5 Ω₁ Ω₂) nhempMetric5
      unitSphere3Shell.collarDomain5 :=
    isKillingField5_torusLinGen5_of_pullback isOpen_unitSphere3CollarDomain5
      contDiffOn_nhempMetric5 Ω₁ Ω₂ fun θ x _ => by
        have hfl : torusLinFlow5 Ω₁ Ω₂ θ = rotT2_5 (Ω₁ * θ) (Ω₂ * θ) := rfl
        rw [hfl]
        exact pullbackSym2_5_rotT2_5_nhempMetric5 (Ω₁ * θ) (Ω₂ * θ) x
  intro x hx μ ν
  rw [lieDerivMetric5_stationaryGen5_split,
      ← lieDerivMetric5_horizonNullGen5_eq,
      isKillingField5_horizonNullGen5_nhempMetric5 x hx μ ν,
      hKill_s x hx μ ν, add_zero]

/-! ### 3. Belt Pullback `nhempBeltMetric5`, Exact `Ric = 0`, and Vacuum Collar Lift -/

/-- Exact Gaussian-null belt pullback metric `nhempBeltMetric5` in `(u, r, y, θ₁, θ₂)` coordinates
(`det = -1 / 8`). -/
def nhempBeltMetric5 (w : Vec5) : Matrix (Fin 5) (Fin 5) ℝ :=
  let r := w 1
  let y := w 2
  let s1 := (1 + y) / 2
  let s2 := (1 - y) / 2
  !![4 * r ^ 2, 1, 0, 4 * r * s1, 4 * r * s2;
     1, 0, 0, 0, 0;
     0, 0, 1 / (4 * (1 - y ^ 2)), 0, 0;
     4 * r * s1, 0, 0, s1 + s1 ^ 2, s1 * s2;
     4 * r * s2, 0, 0, s1 * s2, s2 + s2 ^ 2]

/-- Exact inverse matrix of `nhempBeltMetric5 w` on `y ∈ (-1, 1)`. -/
def nhempBeltInvMat5 (w : Vec5) : Matrix (Fin 5) (Fin 5) ℝ :=
  let r := w 1
  let y := w 2
  !![0, 1, 0, 0, 0;
     1, 4 * r ^ 2, 0, -2 * r, -2 * r;
     0, 0, 4 * (1 - y ^ 2), 0, 0;
     0, -2 * r, 0, (3 - y) / (2 * (1 + y)), -1 / 2;
     0, -2 * r, 0, -1 / 2, (3 + y) / (2 * (1 - y))]

/-- Entrywise matrix form of `nhempBeltInvMat5` for O(1) definitional reduction. -/
def nhempBeltInvEntry5 (r y : ℝ) (α β : Fin 5) : ℝ :=
  (!![0, 1, 0, 0, 0;
      1, 4 * r ^ 2, 0, -2 * r, -2 * r;
      0, 0, 4 * (1 - y ^ 2), 0, 0;
      0, -2 * r, 0, (3 - y) / (2 * (1 + y)), -1 / 2;
      0, -2 * r, 0, -1 / 2, (3 + y) / (2 * (1 - y))] : Matrix (Fin 5) (Fin 5) ℝ) α β

lemma nhempBeltInvMat5_apply (w : Vec5) (α β : Fin 5) :
    nhempBeltInvMat5 w α β = nhempBeltInvEntry5 (w 1) (w 2) α β := rfl

/-- Closed-form partial derivative table `∂_α (nhempBeltMetric5)_{μν}(r, y)`. -/
def nhempBeltMetricDerivTable5 (r y : ℝ) (α μ ν : Fin 5) : ℝ :=
  ((![0,
      !![8 * r, 0, 0, 2 * (1 + y), 2 * (1 - y);
         0, 0, 0, 0, 0;
         0, 0, 0, 0, 0;
         2 * (1 + y), 0, 0, 0, 0;
         2 * (1 - y), 0, 0, 0, 0],
      !![0, 0, 0, 2 * r, -2 * r;
         0, 0, 0, 0, 0;
         0, 0, y / (2 * (1 - y ^ 2) ^ 2), 0, 0;
         2 * r, 0, 0, (y + 2) / 2, -y / 2;
         -2 * r, 0, 0, -y / 2, (y - 2) / 2],
      0,
      0] : Fin 5 → Matrix (Fin 5) (Fin 5) ℝ) α) μ ν

/-- Closed-form Christoffel table `Γ^σ_{μν}(r, y)` of `nhempBeltMetric5`. -/
def nhempBeltChrisTable5 (r y : ℝ) (σ μ ν : Fin 5) : ℝ :=
  ((![!![-4 * r, 0, 0, -(1 + y), -(1 - y);
         0, 0, 0, 0, 0;
         0, 0, 0, 0, 0;
         -(1 + y), 0, 0, 0, 0;
         -(1 - y), 0, 0, 0, 0],
      !![-16 * r ^ 3, 0, 0, -4 * r ^ 2 * (1 + y), -4 * r ^ 2 * (1 - y);
         0, 0, 0, 1 + y, 1 - y;
         0, 0, 0, 0, 0;
         -4 * r ^ 2 * (1 + y), 1 + y, 0, 0, 0;
         -4 * r ^ 2 * (1 - y), 1 - y, 0, 0, 0],
      !![0, 0, 0, -4 * r * (1 - y ^ 2), 4 * r * (1 - y ^ 2);
         0, 0, 0, 0, 0;
         0, 0, y / (1 - y ^ 2), 0, 0;
         -4 * r * (1 - y ^ 2), 0, 0, -(1 - y ^ 2) * (y + 2), y * (1 - y ^ 2);
         4 * r * (1 - y ^ 2), 0, 0, y * (1 - y ^ 2), (1 - y ^ 2) * (2 - y)],
      !![8 * r ^ 2, 1, 2 * r / (1 + y), 2 * r * (1 + y), 2 * r * (1 - y);
         1, 0, 0, 0, 0;
         2 * r / (1 + y), 0, 0, (y + 3) / (4 * (1 + y)), (1 - y) / (4 * (1 + y));
         2 * r * (1 + y), 0, (y + 3) / (4 * (1 + y)), 0, 0;
         2 * r * (1 - y), 0, (1 - y) / (4 * (1 + y)), 0, 0],
      !![8 * r ^ 2, 1, -2 * r / (1 - y), 2 * r * (1 + y), 2 * r * (1 - y);
         1, 0, 0, 0, 0;
         -2 * r / (1 - y), 0, 0, -(1 + y) / (4 * (1 - y)), -(3 - y) / (4 * (1 - y));
         2 * r * (1 + y), 0, -(1 + y) / (4 * (1 - y)), 0, 0;
         2 * r * (1 - y), 0, -(3 - y) / (4 * (1 - y)), 0, 0]] :
    Fin 5 → Matrix (Fin 5) (Fin 5) ℝ) σ) μ ν

lemma contDiffOn_nhempBeltMetric5 (μ ν : Fin 5) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun w => nhempBeltMetric5 w μ ν)
      (collarBeltBox5 unitSphere3Shell) := by
  let U := collarBeltBox5 unitSphere3Shell
  have hr : ContDiffOn ℝ (⊤ : ℕ∞) (fun w : Vec5 => w 1) U := (proj5CLM 1).contDiff.contDiffOn
  have hy : ContDiffOn ℝ (⊤ : ℕ∞) (fun w : Vec5 => w 2) U := (proj5CLM 2).contDiff.contDiffOn
  have h1y2_ne : ∀ w ∈ U, 4 * (1 - (w 2) ^ 2) ≠ 0 := fun w hw => by nlinarith [hw.2.1, hw.2.2]
  rcases fin5_cases μ with rfl | rfl | rfl | rfl | rfl <;>
    rcases fin5_cases ν with rfl | rfl | rfl | rfl | rfl <;>
    dsimp only [nhempBeltMetric5, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.isValue]
  · exact (contDiffOn_const.mul (hr.pow 2))
  · exact contDiffOn_const
  · exact contDiffOn_const
  · exact ((contDiffOn_const.mul hr).mul ((contDiffOn_const.add hy).div_const 2))
  · exact ((contDiffOn_const.mul hr).mul ((contDiffOn_const.sub hy).div_const 2))
  · exact contDiffOn_const
  · exact contDiffOn_const
  · exact contDiffOn_const
  · exact contDiffOn_const
  · exact contDiffOn_const
  · exact contDiffOn_const
  · exact contDiffOn_const
  · exact contDiffOn_const.div (contDiffOn_const.mul (contDiffOn_const.sub (hy.pow 2))) h1y2_ne
  · exact contDiffOn_const
  · exact contDiffOn_const
  · exact ((contDiffOn_const.mul hr).mul ((contDiffOn_const.add hy).div_const 2))
  · exact contDiffOn_const
  · exact contDiffOn_const
  · exact ((contDiffOn_const.add hy).div_const 2).add
      (((contDiffOn_const.add hy).div_const 2).pow 2)
  · exact ((contDiffOn_const.add hy).div_const 2).mul ((contDiffOn_const.sub hy).div_const 2)
  · exact ((contDiffOn_const.mul hr).mul ((contDiffOn_const.sub hy).div_const 2))
  · exact contDiffOn_const
  · exact contDiffOn_const
  · exact ((contDiffOn_const.add hy).div_const 2).mul ((contDiffOn_const.sub hy).div_const 2)
  · exact ((contDiffOn_const.sub hy).div_const 2).add
      (((contDiffOn_const.sub hy).div_const 2).pow 2)

lemma nhempBeltMetric5_det {w : Vec5} (hw : w ∈ collarBeltBox5 unitSphere3Shell) :
    (nhempBeltMetric5 w).det = -1 / 8 := by
  have h1y2_ne : 1 - (w 2) ^ 2 ≠ 0 := by nlinarith [hw.2.1, hw.2.2]
  rw [Matrix.det_succ_column_zero]
  simp only [Fin.sum_univ_five]
  rw [Matrix.det_succ_column_zero (A := (nhempBeltMetric5 w).submatrix (Fin.succAbove 0) Fin.succ),
      Matrix.det_succ_column_zero (A := (nhempBeltMetric5 w).submatrix (Fin.succAbove 1) Fin.succ),
      Matrix.det_succ_column_zero (A := (nhempBeltMetric5 w).submatrix (Fin.succAbove 2) Fin.succ),
      Matrix.det_succ_column_zero (A := (nhempBeltMetric5 w).submatrix (Fin.succAbove 3) Fin.succ),
      Matrix.det_succ_column_zero (A := (nhempBeltMetric5 w).submatrix (Fin.succAbove 4) Fin.succ)]
  simp only [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply, nhempBeltMetric5,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Fin.succAbove, Fin.lt_def, Fin.isValue]
  norm_num
  field_simp [h1y2_ne]
  ring

lemma nhempBeltMetric5_mul_inv {w : Vec5} (hw : w ∈ collarBeltBox5 unitSphere3Shell) :
    nhempBeltMetric5 w * nhempBeltInvMat5 w = 1 := by
  have h1y_ne : 1 + w 2 ≠ 0 := by linarith [hw.2.1]
  have h2y_ne : 1 - w 2 ≠ 0 := by linarith [hw.2.2]
  have h1y2_ne : 1 - (w 2) ^ 2 ≠ 0 := by nlinarith [hw.2.1, hw.2.2]
  ext α β
  rw [Matrix.mul_apply, Fin.sum_univ_five]
  rcases fin5_cases α with rfl | rfl | rfl | rfl | rfl <;>
    rcases fin5_cases β with rfl | rfl | rfl | rfl | rfl <;>
    simp only [nhempBeltMetric5, nhempBeltInvMat5, Matrix.one_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue,
      Fin.reduceEq, ↓reduceIte]
  all_goals
    field_simp [h1y_ne, h2y_ne, h1y2_ne]
    ring

lemma nhempBeltMetric5_inv_eq {w : Vec5} (hw : w ∈ collarBeltBox5 unitSphere3Shell) :
    (nhempBeltMetric5 w)⁻¹ = nhempBeltInvMat5 w := by
  have hdet_unit : IsUnit (nhempBeltMetric5 w).det := by
    rw [nhempBeltMetric5_det hw]; exact isUnit_iff_ne_zero.mpr (by norm_num)
  calc
    (nhempBeltMetric5 w)⁻¹ = (nhempBeltMetric5 w)⁻¹ * 1 := by simp
    _ = (nhempBeltMetric5 w)⁻¹ * (nhempBeltMetric5 w * nhempBeltInvMat5 w) := by
      rw [nhempBeltMetric5_mul_inv hw]
    _ = ((nhempBeltMetric5 w)⁻¹ * nhempBeltMetric5 w) * nhempBeltInvMat5 w := by
      rw [Matrix.mul_assoc]
    _ = nhempBeltInvMat5 w := by rw [Matrix.nonsing_inv_mul _ hdet_unit, Matrix.one_mul]

private lemma pderiv5_belt_ry {f : ℝ → ℝ → ℝ} {w : Vec5}
    (hw : w ∈ collarBeltBox5 unitSphere3Shell)
    (hsm : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Vec5 => f (z 1) (z 2))
      (collarBeltBox5 unitSphere3Shell))
    {dr dy : ℝ}
    (hdr : HasDerivAt (fun t : ℝ => f (w 1 + t) (w 2)) dr 0)
    (hdy : HasDerivAt (fun t : ℝ => f (w 1) (w 2 + t)) dy 0) (α : Fin 5) :
    pderiv5 α (fun z : Vec5 => f (z 1) (z 2)) w = ![0, dr, dy, 0, 0] α := by
  have hd1 := hasDerivAt_along_basis5 (isOpen_collarBeltBox5 unitSphere3Shell) hsm hw α
  rcases fin5_cases α with rfl | rfl | rfl | rfl | rfl
  · have hfn : (fun t : ℝ => f ((w + t • basisVec5 0) 1) ((w + t • basisVec5 0) 2)) =
        fun _ => f (w 1) (w 2) := by
      ext t; simp [basisVec5, EuclideanSpace.single]
    rw [hfn] at hd1; simpa using hd1.unique (hasDerivAt_const 0 _)
  · have hfn : (fun t : ℝ => f ((w + t • basisVec5 1) 1) ((w + t • basisVec5 1) 2)) =
        fun t => f (w 1 + t) (w 2) := by
      ext t; simp [basisVec5, EuclideanSpace.single]
    rw [hfn] at hd1; simpa using hd1.unique hdr
  · have hfn : (fun t : ℝ => f ((w + t • basisVec5 2) 1) ((w + t • basisVec5 2) 2)) =
        fun t => f (w 1) (w 2 + t) := by
      ext t; simp [basisVec5, EuclideanSpace.single]
    rw [hfn] at hd1; simpa using hd1.unique hdy
  · have hfn : (fun t : ℝ => f ((w + t • basisVec5 3) 1) ((w + t • basisVec5 3) 2)) =
        fun _ => f (w 1) (w 2) := by
      ext t; simp [basisVec5, EuclideanSpace.single]
    rw [hfn] at hd1; simpa using hd1.unique (hasDerivAt_const 0 _)
  · have hfn : (fun t : ℝ => f ((w + t • basisVec5 4) 1) ((w + t • basisVec5 4) 2)) =
        fun _ => f (w 1) (w 2) := by
      ext t; simp [basisVec5, EuclideanSpace.single]
    rw [hfn] at hd1; simpa using hd1.unique (hasDerivAt_const 0 _)

lemma pderiv5_nhempBeltMetric5_eq {w : Vec5} (hw : w ∈ collarBeltBox5 unitSphere3Shell)
    (α μ ν : Fin 5) :
    pderiv5 α (fun z => nhempBeltMetric5 z μ ν) w =
      nhempBeltMetricDerivTable5 (w 1) (w 2) α μ ν := by
  let r := w 1
  let y := w 2
  have h1y2_ne : 1 - y ^ 2 ≠ 0 := by dsimp [y]; nlinarith [hw.2.1, hw.2.2]
  have hsm := contDiffOn_nhempBeltMetric5 μ ν
  rcases fin5_cases μ with rfl | rfl | rfl | rfl | rfl <;>
    rcases fin5_cases ν with rfl | rfl | rfl | rfl | rfl
  · -- (0, 0): 4 * r^2
    have hdr : HasDerivAt (fun t : ℝ => 4 * (r + t) ^ 2) (8 * r) 0 := by
      convert (hasDerivAt_sq_shift r 0).const_mul 4 using 1
      · ext t; ring
      · ring
    have h := pderiv5_belt_ry (f := fun r' _ => 4 * r' ^ 2) hw hsm hdr (hasDerivAt_const 0 _) α
    rcases fin5_cases α with rfl | rfl | rfl | rfl | rfl <;>
      simpa [nhempBeltMetric5, nhempBeltMetricDerivTable5, r, y] using h
  · -- (0, 1): 1
    have h := pderiv5_belt_ry (f := fun _ _ => (1 : ℝ)) hw hsm
      (hasDerivAt_const 0 _) (hasDerivAt_const 0 _) α
    rcases fin5_cases α with rfl | rfl | rfl | rfl | rfl <;>
      simpa [nhempBeltMetric5, nhempBeltMetricDerivTable5] using h
  · -- (0, 2): 0
    have h := pderiv5_belt_ry (f := fun _ _ => (0 : ℝ)) hw hsm
      (hasDerivAt_const 0 _) (hasDerivAt_const 0 _) α
    rcases fin5_cases α with rfl | rfl | rfl | rfl | rfl <;>
      simpa [nhempBeltMetric5, nhempBeltMetricDerivTable5] using h
  · -- (0, 3): 4 * r * ((1 + y) / 2)
    have hdr : HasDerivAt (fun t : ℝ => 4 * (r + t) * ((1 + y) / 2)) (2 * (1 + y)) 0 := by
      convert (((hasDerivAt_id (0 : ℝ)).const_add r).const_mul 4).mul_const ((1 + y) / 2) using 1
      · ext t; simp
      · ring
    have hdy : HasDerivAt (fun t : ℝ => 4 * r * ((1 + (y + t)) / 2)) (2 * r) 0 := by
      convert ((((hasDerivAt_id (0 : ℝ)).const_add y).const_add 1).div_const 2).const_mul
        (4 * r) using 1
      · ext t; simp
      · ring
    have h := pderiv5_belt_ry (f := fun r' y' => 4 * r' * ((1 + y') / 2)) hw hsm hdr hdy α
    rcases fin5_cases α with rfl | rfl | rfl | rfl | rfl <;>
      simpa [nhempBeltMetric5, nhempBeltMetricDerivTable5, r, y] using h
  · -- (0, 4): 4 * r * ((1 - y) / 2)
    have hdr : HasDerivAt (fun t : ℝ => 4 * (r + t) * ((1 - y) / 2)) (2 * (1 - y)) 0 := by
      convert (((hasDerivAt_id (0 : ℝ)).const_add r).const_mul 4).mul_const ((1 - y) / 2) using 1
      · ext t; simp
      · ring
    have hdy : HasDerivAt (fun t : ℝ => 4 * r * ((1 - (y + t)) / 2)) (-2 * r) 0 := by
      convert ((((hasDerivAt_id (0 : ℝ)).const_add y).const_sub 1).div_const 2).const_mul
        (4 * r) using 1
      · ext t; simp
      · ring
    have h := pderiv5_belt_ry (f := fun r' y' => 4 * r' * ((1 - y') / 2)) hw hsm hdr hdy α
    rcases fin5_cases α with rfl | rfl | rfl | rfl | rfl <;>
      simpa [nhempBeltMetric5, nhempBeltMetricDerivTable5, r, y] using h
  · have h := pderiv5_belt_ry (f := fun _ _ => (1 : ℝ)) hw hsm
      (hasDerivAt_const 0 _) (hasDerivAt_const 0 _) α
    rcases fin5_cases α with rfl | rfl | rfl | rfl | rfl <;>
      simpa [nhempBeltMetric5, nhempBeltMetricDerivTable5] using h
  · have h := pderiv5_belt_ry (f := fun _ _ => (0 : ℝ)) hw hsm
      (hasDerivAt_const 0 _) (hasDerivAt_const 0 _) α
    rcases fin5_cases α with rfl | rfl | rfl | rfl | rfl <;>
      simpa [nhempBeltMetric5, nhempBeltMetricDerivTable5] using h
  · have h := pderiv5_belt_ry (f := fun _ _ => (0 : ℝ)) hw hsm
      (hasDerivAt_const 0 _) (hasDerivAt_const 0 _) α
    rcases fin5_cases α with rfl | rfl | rfl | rfl | rfl <;>
      simpa [nhempBeltMetric5, nhempBeltMetricDerivTable5] using h
  · have h := pderiv5_belt_ry (f := fun _ _ => (0 : ℝ)) hw hsm
      (hasDerivAt_const 0 _) (hasDerivAt_const 0 _) α
    rcases fin5_cases α with rfl | rfl | rfl | rfl | rfl <;>
      simpa [nhempBeltMetric5, nhempBeltMetricDerivTable5] using h
  · have h := pderiv5_belt_ry (f := fun _ _ => (0 : ℝ)) hw hsm
      (hasDerivAt_const 0 _) (hasDerivAt_const 0 _) α
    rcases fin5_cases α with rfl | rfl | rfl | rfl | rfl <;>
      simpa [nhempBeltMetric5, nhempBeltMetricDerivTable5] using h
  · have h := pderiv5_belt_ry (f := fun _ _ => (0 : ℝ)) hw hsm
      (hasDerivAt_const 0 _) (hasDerivAt_const 0 _) α
    rcases fin5_cases α with rfl | rfl | rfl | rfl | rfl <;>
      simpa [nhempBeltMetric5, nhempBeltMetricDerivTable5] using h
  · have h := pderiv5_belt_ry (f := fun _ _ => (0 : ℝ)) hw hsm
      (hasDerivAt_const 0 _) (hasDerivAt_const 0 _) α
    rcases fin5_cases α with rfl | rfl | rfl | rfl | rfl <;>
      simpa [nhempBeltMetric5, nhempBeltMetricDerivTable5] using h
  · -- (2, 2): 1 / (4 * (1 - y^2))
    have hdy : HasDerivAt (fun t : ℝ => 1 / (4 * (1 - (y + t) ^ 2)))
        (y / (2 * (1 - y ^ 2) ^ 2)) 0 := by
      have hden : HasDerivAt (fun t : ℝ => 4 * (1 - (y + t) ^ 2)) (-8 * y) 0 := by
        convert (hasDerivAt_sub_sq_shift 1 y).const_mul 4 using 1; ring
      have hd0 : 4 * (1 - (y + 0) ^ 2) ≠ 0 := by rw [add_zero]; exact mul_ne_zero (by norm_num) h1y2_ne
      convert (hasDerivAt_const (0 : ℝ) (1 : ℝ)).div hden hd0 using 1
      rw [add_zero]
      field_simp [h1y2_ne]; ring
    have h := pderiv5_belt_ry (f := fun _ y' => 1 / (4 * (1 - y' ^ 2))) hw hsm
      (hasDerivAt_const 0 _) hdy α
    rcases fin5_cases α with rfl | rfl | rfl | rfl | rfl <;>
      simpa [nhempBeltMetric5, nhempBeltMetricDerivTable5, r, y] using h
  · have h := pderiv5_belt_ry (f := fun _ _ => (0 : ℝ)) hw hsm
      (hasDerivAt_const 0 _) (hasDerivAt_const 0 _) α
    rcases fin5_cases α with rfl | rfl | rfl | rfl | rfl <;>
      simpa [nhempBeltMetric5, nhempBeltMetricDerivTable5] using h
  · have h := pderiv5_belt_ry (f := fun _ _ => (0 : ℝ)) hw hsm
      (hasDerivAt_const 0 _) (hasDerivAt_const 0 _) α
    rcases fin5_cases α with rfl | rfl | rfl | rfl | rfl <;>
      simpa [nhempBeltMetric5, nhempBeltMetricDerivTable5] using h
  · -- (3, 0): 4 * r * ((1 + y) / 2)
    have hdr : HasDerivAt (fun t : ℝ => 4 * (r + t) * ((1 + y) / 2)) (2 * (1 + y)) 0 := by
      convert (((hasDerivAt_id (0 : ℝ)).const_add r).const_mul 4).mul_const ((1 + y) / 2) using 1
      · ext t; simp
      · ring
    have hdy : HasDerivAt (fun t : ℝ => 4 * r * ((1 + (y + t)) / 2)) (2 * r) 0 := by
      convert ((((hasDerivAt_id (0 : ℝ)).const_add y).const_add 1).div_const 2).const_mul
        (4 * r) using 1
      · ext t; simp
      · ring
    have h := pderiv5_belt_ry (f := fun r' y' => 4 * r' * ((1 + y') / 2)) hw hsm hdr hdy α
    rcases fin5_cases α with rfl | rfl | rfl | rfl | rfl <;>
      simpa [nhempBeltMetric5, nhempBeltMetricDerivTable5, r, y] using h
  · have h := pderiv5_belt_ry (f := fun _ _ => (0 : ℝ)) hw hsm
      (hasDerivAt_const 0 _) (hasDerivAt_const 0 _) α
    rcases fin5_cases α with rfl | rfl | rfl | rfl | rfl <;>
      simpa [nhempBeltMetric5, nhempBeltMetricDerivTable5] using h
  · have h := pderiv5_belt_ry (f := fun _ _ => (0 : ℝ)) hw hsm
      (hasDerivAt_const 0 _) (hasDerivAt_const 0 _) α
    rcases fin5_cases α with rfl | rfl | rfl | rfl | rfl <;>
      simpa [nhempBeltMetric5, nhempBeltMetricDerivTable5] using h
  · -- (3, 3): (1 + y)/2 + ((1 + y)/2)^2
    have hdy : HasDerivAt (fun t : ℝ => (1 + (y + t)) / 2 + ((1 + (y + t)) / 2) ^ 2)
        ((y + 2) / 2) 0 := by
      have hl : HasDerivAt (fun t : ℝ => (1 + (y + t)) / 2) (1 / 2) 0 := by
        convert (((hasDerivAt_id (0 : ℝ)).const_add y).const_add 1).div_const 2 using 1
        ext t; simp
      convert hl.add (hl.pow 2) using 1
      rw [add_zero]; ring
    have h := pderiv5_belt_ry (f := fun _ y' => (1 + y') / 2 + ((1 + y') / 2) ^ 2) hw hsm
      (hasDerivAt_const 0 _) hdy α
    rcases fin5_cases α with rfl | rfl | rfl | rfl | rfl <;>
      simpa [nhempBeltMetric5, nhempBeltMetricDerivTable5, r, y] using h
  · -- (3, 4): ((1 + y)/2) * ((1 - y)/2)
    have hdy : HasDerivAt (fun t : ℝ => ((1 + (y + t)) / 2) * ((1 - (y + t)) / 2))
        (-y / 2) 0 := by
      have hl1 : HasDerivAt (fun t : ℝ => (1 + (y + t)) / 2) (1 / 2) 0 := by
        convert (((hasDerivAt_id (0 : ℝ)).const_add y).const_add 1).div_const 2 using 1
        ext t; simp
      have hl2 : HasDerivAt (fun t : ℝ => (1 - (y + t)) / 2) (-1 / 2) 0 := by
        convert (((hasDerivAt_id (0 : ℝ)).const_add y).const_sub 1).div_const 2 using 1
        ext t; simp
      convert hl1.mul hl2 using 1
      rw [add_zero]; ring
    have h := pderiv5_belt_ry (f := fun _ y' => ((1 + y') / 2) * ((1 - y') / 2)) hw hsm
      (hasDerivAt_const 0 _) hdy α
    rcases fin5_cases α with rfl | rfl | rfl | rfl | rfl <;>
      simpa [nhempBeltMetric5, nhempBeltMetricDerivTable5, r, y] using h
  · -- (4, 0): 4 * r * ((1 - y) / 2)
    have hdr : HasDerivAt (fun t : ℝ => 4 * (r + t) * ((1 - y) / 2)) (2 * (1 - y)) 0 := by
      convert (((hasDerivAt_id (0 : ℝ)).const_add r).const_mul 4).mul_const ((1 - y) / 2) using 1
      · ext t; simp
      · ring
    have hdy : HasDerivAt (fun t : ℝ => 4 * r * ((1 - (y + t)) / 2)) (-2 * r) 0 := by
      convert ((((hasDerivAt_id (0 : ℝ)).const_add y).const_sub 1).div_const 2).const_mul
        (4 * r) using 1
      · ext t; simp
      · ring
    have h := pderiv5_belt_ry (f := fun r' y' => 4 * r' * ((1 - y') / 2)) hw hsm hdr hdy α
    rcases fin5_cases α with rfl | rfl | rfl | rfl | rfl <;>
      simpa [nhempBeltMetric5, nhempBeltMetricDerivTable5, r, y] using h
  · have h := pderiv5_belt_ry (f := fun _ _ => (0 : ℝ)) hw hsm
      (hasDerivAt_const 0 _) (hasDerivAt_const 0 _) α
    rcases fin5_cases α with rfl | rfl | rfl | rfl | rfl <;>
      simpa [nhempBeltMetric5, nhempBeltMetricDerivTable5] using h
  · have h := pderiv5_belt_ry (f := fun _ _ => (0 : ℝ)) hw hsm
      (hasDerivAt_const 0 _) (hasDerivAt_const 0 _) α
    rcases fin5_cases α with rfl | rfl | rfl | rfl | rfl <;>
      simpa [nhempBeltMetric5, nhempBeltMetricDerivTable5] using h
  · -- (4, 3): ((1 + y)/2) * ((1 - y)/2)
    have hdy : HasDerivAt (fun t : ℝ => ((1 + (y + t)) / 2) * ((1 - (y + t)) / 2))
        (-y / 2) 0 := by
      have hl1 : HasDerivAt (fun t : ℝ => (1 + (y + t)) / 2) (1 / 2) 0 := by
        convert (((hasDerivAt_id (0 : ℝ)).const_add y).const_add 1).div_const 2 using 1
        ext t; simp
      have hl2 : HasDerivAt (fun t : ℝ => (1 - (y + t)) / 2) (-1 / 2) 0 := by
        convert (((hasDerivAt_id (0 : ℝ)).const_add y).const_sub 1).div_const 2 using 1
        ext t; simp
      convert hl1.mul hl2 using 1
      rw [add_zero]; ring
    have h := pderiv5_belt_ry (f := fun _ y' => ((1 + y') / 2) * ((1 - y') / 2)) hw hsm
      (hasDerivAt_const 0 _) hdy α
    rcases fin5_cases α with rfl | rfl | rfl | rfl | rfl <;>
      simpa [nhempBeltMetric5, nhempBeltMetricDerivTable5, r, y] using h
  · -- (4, 4): (1 - y)/2 + ((1 - y)/2)^2
    have hdy : HasDerivAt (fun t : ℝ => (1 - (y + t)) / 2 + ((1 - (y + t)) / 2) ^ 2)
        ((y - 2) / 2) 0 := by
      have hl : HasDerivAt (fun t : ℝ => (1 - (y + t)) / 2) (-1 / 2) 0 := by
        convert (((hasDerivAt_id (0 : ℝ)).const_add y).const_sub 1).div_const 2 using 1
        ext t; simp
      convert hl.add (hl.pow 2) using 1
      rw [add_zero]; ring
    have h := pderiv5_belt_ry (f := fun _ y' => (1 - y') / 2 + ((1 - y') / 2) ^ 2) hw hsm
      (hasDerivAt_const 0 _) hdy α
    rcases fin5_cases α with rfl | rfl | rfl | rfl | rfl <;>
      simpa [nhempBeltMetric5, nhempBeltMetricDerivTable5, r, y] using h

private def nhempBeltChrisRaw5 (r y : ℝ) (σ μ ν : Fin 5) : ℝ :=
  (1 / 2 : ℝ) * ∑ τ : Fin 5, nhempBeltInvEntry5 r y σ τ *
    (nhempBeltMetricDerivTable5 r y μ ν τ +
     nhempBeltMetricDerivTable5 r y ν μ τ -
     nhempBeltMetricDerivTable5 r y τ μ ν)

private lemma nhempBeltChrisRaw5_eq_zero {r y : ℝ} (μ ν : Fin 5) :
    nhempBeltChrisRaw5 r y 0 μ ν = nhempBeltChrisTable5 r y 0 μ ν := by
  unfold nhempBeltChrisRaw5
  rcases fin5_cases μ with rfl | rfl | rfl | rfl | rfl <;>
    rcases fin5_cases ν with rfl | rfl | rfl | rfl | rfl <;>
    simp only [Fin.sum_univ_five, nhempBeltInvEntry5, nhempBeltMetricDerivTable5,
      nhempBeltChrisTable5, Matrix.zero_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Fin.isValue] <;>
    ring1

private lemma nhempBeltChrisRaw5_eq_one {r y : ℝ} (μ ν : Fin 5) :
    nhempBeltChrisRaw5 r y 1 μ ν = nhempBeltChrisTable5 r y 1 μ ν := by
  unfold nhempBeltChrisRaw5
  rcases fin5_cases μ with rfl | rfl | rfl | rfl | rfl <;>
    rcases fin5_cases ν with rfl | rfl | rfl | rfl | rfl <;>
    simp only [Fin.sum_univ_five, nhempBeltInvEntry5, nhempBeltMetricDerivTable5,
      nhempBeltChrisTable5, Matrix.zero_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Fin.isValue] <;>
    ring1

private lemma nhempBeltChrisRaw5_eq_two {r y : ℝ}
    (_h1 : 1 + y ≠ 0) (_h2 : 1 - y ≠ 0) (h12 : 1 - y ^ 2 ≠ 0) (μ ν : Fin 5) :
    nhempBeltChrisRaw5 r y 2 μ ν = nhempBeltChrisTable5 r y 2 μ ν := by
  have h2_12_2 : 2 * (1 - y ^ 2) ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 h12)
  unfold nhempBeltChrisRaw5
  rcases fin5_cases μ with rfl | rfl | rfl | rfl | rfl <;>
    rcases fin5_cases ν with rfl | rfl | rfl | rfl | rfl <;>
    simp only [Fin.sum_univ_five, nhempBeltInvEntry5, nhempBeltMetricDerivTable5,
      nhempBeltChrisTable5, Matrix.zero_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
  all_goals try ring1
  all_goals (field_simp [h12, h2_12_2]; ring1)

private lemma nhempBeltChrisRaw5_eq_three {r y : ℝ}
    (h1 : 1 + y ≠ 0) (_h2 : 1 - y ≠ 0) (_h12 : 1 - y ^ 2 ≠ 0) (μ ν : Fin 5) :
    nhempBeltChrisRaw5 r y 3 μ ν = nhempBeltChrisTable5 r y 3 μ ν := by
  have h2_1 : 2 * (1 + y) ≠ 0 := mul_ne_zero (by norm_num) h1
  have h4_1 : 4 * (1 + y) ≠ 0 := mul_ne_zero (by norm_num) h1
  unfold nhempBeltChrisRaw5
  rcases fin5_cases μ with rfl | rfl | rfl | rfl | rfl <;>
    rcases fin5_cases ν with rfl | rfl | rfl | rfl | rfl <;>
    simp only [Fin.sum_univ_five, nhempBeltInvEntry5, nhempBeltMetricDerivTable5,
      nhempBeltChrisTable5, Matrix.zero_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
  all_goals try ring1
  all_goals (field_simp [h1, h2_1, h4_1]; ring1)

private lemma nhempBeltChrisRaw5_eq_four {r y : ℝ}
    (_h1 : 1 + y ≠ 0) (h2 : 1 - y ≠ 0) (_h12 : 1 - y ^ 2 ≠ 0) (μ ν : Fin 5) :
    nhempBeltChrisRaw5 r y 4 μ ν = nhempBeltChrisTable5 r y 4 μ ν := by
  have h2_2 : 2 * (1 - y) ≠ 0 := mul_ne_zero (by norm_num) h2
  have h4_2 : 4 * (1 - y) ≠ 0 := mul_ne_zero (by norm_num) h2
  unfold nhempBeltChrisRaw5
  rcases fin5_cases μ with rfl | rfl | rfl | rfl | rfl <;>
    rcases fin5_cases ν with rfl | rfl | rfl | rfl | rfl <;>
    simp only [Fin.sum_univ_five, nhempBeltInvEntry5, nhempBeltMetricDerivTable5,
      nhempBeltChrisTable5, Matrix.zero_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
  all_goals try ring1
  all_goals (field_simp [h2, h2_2, h4_2]; ring1)

lemma christoffel5_nhempBeltMetric5_eq {w : Vec5} (hw : w ∈ collarBeltBox5 unitSphere3Shell)
    (σ μ ν : Fin 5) :
    christoffel5 nhempBeltMetric5 w σ μ ν = nhempBeltChrisTable5 (w 1) (w 2) σ μ ν := by
  have h1y_ne : 1 + w 2 ≠ 0 := by linarith [hw.2.1]
  have h2y_ne : 1 - w 2 ≠ 0 := by linarith [hw.2.2]
  have h1y2_ne : 1 - (w 2) ^ 2 ≠ 0 := by nlinarith [hw.2.1, hw.2.2]
  have hraw : christoffel5 nhempBeltMetric5 w σ μ ν =
      nhempBeltChrisRaw5 (w 1) (w 2) σ μ ν := by
    unfold christoffel5 Coordinate.christoffel nhempBeltChrisRaw5
    rw [nhempBeltMetric5_inv_eq hw]
    simp_rw [nhempBeltInvMat5_apply, pderiv5_nhempBeltMetric5_eq hw]
  rw [hraw]
  rcases fin5_cases σ with rfl | rfl | rfl | rfl | rfl
  · exact nhempBeltChrisRaw5_eq_zero μ ν
  · exact nhempBeltChrisRaw5_eq_one μ ν
  · exact nhempBeltChrisRaw5_eq_two h1y_ne h2y_ne h1y2_ne μ ν
  · exact nhempBeltChrisRaw5_eq_three h1y_ne h2y_ne h1y2_ne μ ν
  · exact nhempBeltChrisRaw5_eq_four h1y_ne h2y_ne h1y2_ne μ ν

/-- Closed-form `∂_r Γ^1_{ab} + ∂_y Γ^2_{ab}` divergence table for `nhempBeltMetric5`. -/
def nhempBeltChrisDivTable5 (r y : ℝ) (a b : Fin 5) : ℝ :=
  (!![-48 * r ^ 2, 0, 0, -8 * r * (1 + y) + 8 * r * y, -8 * r * (1 - y) - 8 * r * y;
      0, 0, 0, 0, 0;
      0, 0, (y ^ 2 + 1) / (1 - y ^ 2) ^ 2, 0, 0;
      -8 * r * (1 + y) + 8 * r * y, 0, 0, 3 * y ^ 2 + 4 * y - 1, 1 - 3 * y ^ 2;
      -8 * r * (1 - y) - 8 * r * y, 0, 0, 1 - 3 * y ^ 2, 3 * y ^ 2 - 4 * y - 1] :
    Matrix (Fin 5) (Fin 5) ℝ) a b

private lemma nhempBeltChrisTable5_trace_zero {r y : ℝ}
    (h1 : 1 + y ≠ 0) (h2 : 1 - y ≠ 0) (h12 : 1 - y ^ 2 ≠ 0) (lam : Fin 5) :
    (∑ σ : Fin 5, nhempBeltChrisTable5 r y σ σ lam) = 0 := by
  have h4_1 : 4 * (1 + y) ≠ 0 := mul_ne_zero (by norm_num) h1
  have h4_2 : 4 * (1 - y) ≠ 0 := mul_ne_zero (by norm_num) h2
  rcases fin5_cases lam with rfl | rfl | rfl | rfl | rfl <;>
    simp only [Fin.sum_univ_five, nhempBeltChrisTable5, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
  all_goals (field_simp [h1, h2, h12, h4_1, h4_2]; ring1)

private lemma pderiv5_christoffel5_nhempBelt_trace_zero {w : Vec5}
    (hw : w ∈ collarBeltBox5 unitSphere3Shell) (a b : Fin 5) :
    (∑ σ : Fin 5, pderiv5 b (fun z => christoffel5 nhempBeltMetric5 z σ σ a) w) = 0 := by
  let U := collarBeltBox5 unitSphere3Shell
  have hOpen := isOpen_collarBeltBox5 unitSphere3Shell
  have hnhds : U ∈ 𝓝 w := hOpen.mem_nhds hw
  have hdet_ne : ∀ z ∈ U, (nhempBeltMetric5 z).det ≠ 0 := by
    intro z hz; rw [nhempBeltMetric5_det hz]; norm_num
  have hsm_Γ : ∀ σ μ ν : Fin 5,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z => christoffel5 nhempBeltMetric5 z σ μ ν) U :=
    fun σ μ ν => Coordinate.smooth_christoffel basisVec5 hOpen contDiffOn_nhempBeltMetric5
      hdet_ne σ μ ν
  have htr_zero : ∀ z ∈ U, (∑ σ : Fin 5, christoffel5 nhempBeltMetric5 z σ σ a) = 0 := by
    intro z hz
    have h1y_ne : 1 + z 2 ≠ 0 := by linarith [hz.2.1]
    have h2y_ne : 1 - z 2 ≠ 0 := by linarith [hz.2.2]
    have h1y2_ne : 1 - (z 2) ^ 2 ≠ 0 := by nlinarith [hz.2.1, hz.2.2]
    simp_rw [christoffel5_nhempBeltMetric5_eq hz]
    exact nhempBeltChrisTable5_trace_zero h1y_ne h2y_ne h1y2_ne a
  have hdiff : ∀ σ ∈ (Finset.univ : Finset (Fin 5)),
      DifferentiableAt ℝ (fun z => christoffel5 nhempBeltMetric5 z σ σ a) w :=
    fun σ _ => ((hsm_Γ σ σ a).contDiffAt hnhds).differentiableAt (by simp)
  have hsum_d := partialAlong_sum basisVec5 (Finset.univ : Finset (Fin 5)) hdiff b
  change (∑ σ : Fin 5, Coordinate.partialAlong basisVec5 b
    (fun z => christoffel5 nhempBeltMetric5 z σ σ a) w) = 0
  rw [← hsum_d]
  have hev0 : (fun z => ∑ σ ∈ (Finset.univ : Finset (Fin 5)),
      christoffel5 nhempBeltMetric5 z σ σ a) =ᶠ[𝓝 w] fun _ => (0 : ℝ) := by
    filter_upwards [hnhds] with z hz
    exact htr_zero z hz
  rw [partialAlong_congr_nhds basisVec5 hev0 b, partialAlong_const]

private lemma pderiv5_christoffel5_nhempBelt_one_eq {w : Vec5}
    (hw : w ∈ collarBeltBox5 unitSphere3Shell) (a b : Fin 5) :
    pderiv5 1 (fun z => christoffel5 nhempBeltMetric5 z 1 a b) w =
      match a, b with
      | 0, 0 => -48 * (w 1) ^ 2
      | 0, 3 | 3, 0 => -8 * (w 1) * (1 + w 2)
      | 0, 4 | 4, 0 => -8 * (w 1) * (1 - w 2)
      | _, _ => 0 := by
  let U := collarBeltBox5 unitSphere3Shell
  have hOpen := isOpen_collarBeltBox5 unitSphere3Shell
  have hnhds : U ∈ 𝓝 w := hOpen.mem_nhds hw
  have hdet_ne : ∀ z ∈ U, (nhempBeltMetric5 z).det ≠ 0 := by
    intro z hz; rw [nhempBeltMetric5_det hz]; norm_num
  have hsm_Γ := Coordinate.smooth_christoffel basisVec5 hOpen contDiffOn_nhempBeltMetric5
    hdet_ne 1 a b
  let r := w 1
  let y := w 2
  have hd1 := hasDerivAt_along_basis5 hOpen hsm_Γ hw 1
  have hc_t : Continuous fun t : ℝ => w + t • basisVec5 1 :=
    continuous_const.add (continuous_id.smul continuous_const)
  have ht_mem : {t : ℝ | w + t • basisVec5 1 ∈ U} ∈ 𝓝 (0 : ℝ) :=
    hc_t.continuousAt.preimage_mem_nhds (by simpa using hnhds)
  have hev1 : ∀ {f : ℝ → ℝ}, (∀ t : ℝ, nhempBeltChrisTable5 (r + t) y 1 a b = f t) →
      (fun t : ℝ => christoffel5 nhempBeltMetric5 (w + t • basisVec5 1) 1 a b) =ᶠ[𝓝 0] f := by
    intro f hf
    filter_upwards [ht_mem] with t ht
    rw [christoffel5_nhempBeltMetric5_eq ht, ← hf t]
    simp [r, y, basisVec5, EuclideanSpace.single]
  rcases fin5_cases a with rfl | rfl | rfl | rfl | rfl <;>
    rcases fin5_cases b with rfl | rfl | rfl | rfl | rfl <;>
    simp only [Fin.isValue]
  · have hdr : HasDerivAt (fun t : ℝ => -16 * (r + t) ^ 3) (-48 * r ^ 2) 0 := by
      convert (((hasDerivAt_id (0 : ℝ)).const_add r).pow 3).const_mul (-16) using 1
      · ext t; simp
      · simp; ring
    exact hd1.unique (hdr.congr_of_eventuallyEq (hev1 fun _ => rfl))
  · exact hd1.unique ((hasDerivAt_const 0 0).congr_of_eventuallyEq (hev1 fun _ => rfl))
  · exact hd1.unique ((hasDerivAt_const 0 0).congr_of_eventuallyEq (hev1 fun _ => rfl))
  · have hdr : HasDerivAt (fun t : ℝ => -4 * (r + t) ^ 2 * (1 + y)) (-8 * r * (1 + y)) 0 := by
      convert ((hasDerivAt_sq_shift r 0).const_mul (-4)).mul_const (1 + y) using 1
      · ext t; ring
      · ring
    exact hd1.unique (hdr.congr_of_eventuallyEq (hev1 fun _ => rfl))
  · have hdr : HasDerivAt (fun t : ℝ => -4 * (r + t) ^ 2 * (1 - y)) (-8 * r * (1 - y)) 0 := by
      convert ((hasDerivAt_sq_shift r 0).const_mul (-4)).mul_const (1 - y) using 1
      · ext t; ring
      · ring
    exact hd1.unique (hdr.congr_of_eventuallyEq (hev1 fun _ => rfl))
  · exact hd1.unique ((hasDerivAt_const 0 0).congr_of_eventuallyEq (hev1 fun _ => rfl))
  · exact hd1.unique ((hasDerivAt_const 0 0).congr_of_eventuallyEq (hev1 fun _ => rfl))
  · exact hd1.unique ((hasDerivAt_const 0 0).congr_of_eventuallyEq (hev1 fun _ => rfl))
  · exact hd1.unique ((hasDerivAt_const 0 (1 + y)).congr_of_eventuallyEq (hev1 fun _ => rfl))
  · exact hd1.unique ((hasDerivAt_const 0 (1 - y)).congr_of_eventuallyEq (hev1 fun _ => rfl))
  · exact hd1.unique ((hasDerivAt_const 0 0).congr_of_eventuallyEq (hev1 fun _ => rfl))
  · exact hd1.unique ((hasDerivAt_const 0 0).congr_of_eventuallyEq (hev1 fun _ => rfl))
  · exact hd1.unique ((hasDerivAt_const 0 0).congr_of_eventuallyEq (hev1 fun _ => rfl))
  · exact hd1.unique ((hasDerivAt_const 0 0).congr_of_eventuallyEq (hev1 fun _ => rfl))
  · exact hd1.unique ((hasDerivAt_const 0 0).congr_of_eventuallyEq (hev1 fun _ => rfl))
  · have hdr : HasDerivAt (fun t : ℝ => -4 * (r + t) ^ 2 * (1 + y)) (-8 * r * (1 + y)) 0 := by
      convert ((hasDerivAt_sq_shift r 0).const_mul (-4)).mul_const (1 + y) using 1
      · ext t; ring
      · ring
    exact hd1.unique (hdr.congr_of_eventuallyEq (hev1 fun _ => rfl))
  · exact hd1.unique ((hasDerivAt_const 0 (1 + y)).congr_of_eventuallyEq (hev1 fun _ => rfl))
  · exact hd1.unique ((hasDerivAt_const 0 0).congr_of_eventuallyEq (hev1 fun _ => rfl))
  · exact hd1.unique ((hasDerivAt_const 0 0).congr_of_eventuallyEq (hev1 fun _ => rfl))
  · exact hd1.unique ((hasDerivAt_const 0 0).congr_of_eventuallyEq (hev1 fun _ => rfl))
  · have hdr : HasDerivAt (fun t : ℝ => -4 * (r + t) ^ 2 * (1 - y)) (-8 * r * (1 - y)) 0 := by
      convert ((hasDerivAt_sq_shift r 0).const_mul (-4)).mul_const (1 - y) using 1
      · ext t; ring
      · ring
    exact hd1.unique (hdr.congr_of_eventuallyEq (hev1 fun _ => rfl))
  · exact hd1.unique ((hasDerivAt_const 0 (1 - y)).congr_of_eventuallyEq (hev1 fun _ => rfl))
  · exact hd1.unique ((hasDerivAt_const 0 0).congr_of_eventuallyEq (hev1 fun _ => rfl))
  · exact hd1.unique ((hasDerivAt_const 0 0).congr_of_eventuallyEq (hev1 fun _ => rfl))
  · exact hd1.unique ((hasDerivAt_const 0 0).congr_of_eventuallyEq (hev1 fun _ => rfl))

private lemma pderiv5_christoffel5_nhempBelt_two_eq {w : Vec5}
    (hw : w ∈ collarBeltBox5 unitSphere3Shell) (a b : Fin 5) :
    pderiv5 2 (fun z => christoffel5 nhempBeltMetric5 z 2 a b) w =
      match a, b with
      | 0, 3 | 3, 0 => 8 * (w 1) * (w 2)
      | 0, 4 | 4, 0 => -8 * (w 1) * (w 2)
      | 2, 2 => ((w 2) ^ 2 + 1) / (1 - (w 2) ^ 2) ^ 2
      | 3, 3 => 3 * (w 2) ^ 2 + 4 * (w 2) - 1
      | 3, 4 | 4, 3 => 1 - 3 * (w 2) ^ 2
      | 4, 4 => 3 * (w 2) ^ 2 - 4 * (w 2) - 1
      | _, _ => 0 := by
  let U := collarBeltBox5 unitSphere3Shell
  have hOpen := isOpen_collarBeltBox5 unitSphere3Shell
  have hnhds : U ∈ 𝓝 w := hOpen.mem_nhds hw
  have hdet_ne : ∀ z ∈ U, (nhempBeltMetric5 z).det ≠ 0 := by
    intro z hz; rw [nhempBeltMetric5_det hz]; norm_num
  have hsm_Γ := Coordinate.smooth_christoffel basisVec5 hOpen contDiffOn_nhempBeltMetric5
    hdet_ne 2 a b
  let r := w 1
  let y := w 2
  have h1y2_ne : 1 - y ^ 2 ≠ 0 := by dsimp [y]; nlinarith [hw.2.1, hw.2.2]
  have hd2 := hasDerivAt_along_basis5 hOpen hsm_Γ hw 2
  have hc_t : Continuous fun t : ℝ => w + t • basisVec5 2 :=
    continuous_const.add (continuous_id.smul continuous_const)
  have ht_mem : {t : ℝ | w + t • basisVec5 2 ∈ U} ∈ 𝓝 (0 : ℝ) :=
    hc_t.continuousAt.preimage_mem_nhds (by simpa using hnhds)
  have hev2 : ∀ {f : ℝ → ℝ}, (∀ t : ℝ, nhempBeltChrisTable5 r (y + t) 2 a b = f t) →
      (fun t : ℝ => christoffel5 nhempBeltMetric5 (w + t • basisVec5 2) 2 a b) =ᶠ[𝓝 0] f := by
    intro f hf
    filter_upwards [ht_mem] with t ht
    rw [christoffel5_nhempBeltMetric5_eq ht, ← hf t]
    simp [r, y, basisVec5, EuclideanSpace.single]
  have hsub2 : HasDerivAt (fun t : ℝ => 1 - (y + t) ^ 2) (-2 * y) 0 :=
    hasDerivAt_sub_sq_shift 1 y
  rcases fin5_cases a with rfl | rfl | rfl | rfl | rfl <;>
    rcases fin5_cases b with rfl | rfl | rfl | rfl | rfl <;>
    simp only [Fin.isValue]
  · exact hd2.unique ((hasDerivAt_const 0 0).congr_of_eventuallyEq (hev2 fun _ => rfl))
  · exact hd2.unique ((hasDerivAt_const 0 0).congr_of_eventuallyEq (hev2 fun _ => rfl))
  · exact hd2.unique ((hasDerivAt_const 0 0).congr_of_eventuallyEq (hev2 fun _ => rfl))
  · have hdy : HasDerivAt (fun t : ℝ => -4 * r * (1 - (y + t) ^ 2)) (8 * r * y) 0 := by
      convert hsub2.const_mul (-4 * r) using 1; ring
    exact hd2.unique (hdy.congr_of_eventuallyEq (hev2 fun _ => rfl))
  · have hdy : HasDerivAt (fun t : ℝ => 4 * r * (1 - (y + t) ^ 2)) (-8 * r * y) 0 := by
      convert hsub2.const_mul (4 * r) using 1; ring
    exact hd2.unique (hdy.congr_of_eventuallyEq (hev2 fun _ => rfl))
  · exact hd2.unique ((hasDerivAt_const 0 0).congr_of_eventuallyEq (hev2 fun _ => rfl))
  · exact hd2.unique ((hasDerivAt_const 0 0).congr_of_eventuallyEq (hev2 fun _ => rfl))
  · exact hd2.unique ((hasDerivAt_const 0 0).congr_of_eventuallyEq (hev2 fun _ => rfl))
  · exact hd2.unique ((hasDerivAt_const 0 0).congr_of_eventuallyEq (hev2 fun _ => rfl))
  · exact hd2.unique ((hasDerivAt_const 0 0).congr_of_eventuallyEq (hev2 fun _ => rfl))
  · exact hd2.unique ((hasDerivAt_const 0 0).congr_of_eventuallyEq (hev2 fun _ => rfl))
  · exact hd2.unique ((hasDerivAt_const 0 0).congr_of_eventuallyEq (hev2 fun _ => rfl))
  · have hdy : HasDerivAt (fun t : ℝ => (y + t) / (1 - (y + t) ^ 2))
        ((y ^ 2 + 1) / (1 - y ^ 2) ^ 2) 0 := by
      have hnum : HasDerivAt (fun t : ℝ => y + t) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add y
      have hd0 : 1 - (y + 0) ^ 2 ≠ 0 := by rw [add_zero]; exact h1y2_ne
      convert hnum.div hsub2 hd0 using 1
      rw [add_zero]; ring
    exact hd2.unique (hdy.congr_of_eventuallyEq (hev2 fun _ => rfl))
  · exact hd2.unique ((hasDerivAt_const 0 0).congr_of_eventuallyEq (hev2 fun _ => rfl))
  · exact hd2.unique ((hasDerivAt_const 0 0).congr_of_eventuallyEq (hev2 fun _ => rfl))
  · have hdy : HasDerivAt (fun t : ℝ => -4 * r * (1 - (y + t) ^ 2)) (8 * r * y) 0 := by
      convert hsub2.const_mul (-4 * r) using 1; ring
    exact hd2.unique (hdy.congr_of_eventuallyEq (hev2 fun _ => rfl))
  · exact hd2.unique ((hasDerivAt_const 0 0).congr_of_eventuallyEq (hev2 fun _ => rfl))
  · exact hd2.unique ((hasDerivAt_const 0 0).congr_of_eventuallyEq (hev2 fun _ => rfl))
  · have hdy : HasDerivAt (fun t : ℝ => -(1 - (y + t) ^ 2) * (y + t + 2))
        (3 * y ^ 2 + 4 * y - 1) 0 := by
      have hl : HasDerivAt (fun t : ℝ => y + t + 2) 1 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_add y).add_const 2
      convert hsub2.neg.mul hl using 1
      simp; ring
    exact hd2.unique (hdy.congr_of_eventuallyEq (hev2 fun _ => rfl))
  · have hdy : HasDerivAt (fun t : ℝ => (y + t) * (1 - (y + t) ^ 2)) (1 - 3 * y ^ 2) 0 := by
      have hl : HasDerivAt (fun t : ℝ => y + t) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_add y
      convert hl.mul hsub2 using 1
      simp; ring
    exact hd2.unique (hdy.congr_of_eventuallyEq (hev2 fun _ => rfl))
  · have hdy : HasDerivAt (fun t : ℝ => 4 * r * (1 - (y + t) ^ 2)) (-8 * r * y) 0 := by
      convert hsub2.const_mul (4 * r) using 1; ring
    exact hd2.unique (hdy.congr_of_eventuallyEq (hev2 fun _ => rfl))
  · exact hd2.unique ((hasDerivAt_const 0 0).congr_of_eventuallyEq (hev2 fun _ => rfl))
  · exact hd2.unique ((hasDerivAt_const 0 0).congr_of_eventuallyEq (hev2 fun _ => rfl))
  · have hdy : HasDerivAt (fun t : ℝ => (y + t) * (1 - (y + t) ^ 2)) (1 - 3 * y ^ 2) 0 := by
      have hl : HasDerivAt (fun t : ℝ => y + t) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_add y
      convert hl.mul hsub2 using 1
      simp; ring
    exact hd2.unique (hdy.congr_of_eventuallyEq (hev2 fun _ => rfl))
  · have hdy : HasDerivAt (fun t : ℝ => (1 - (y + t) ^ 2) * (2 - (y + t)))
        (3 * y ^ 2 - 4 * y - 1) 0 := by
      have hl : HasDerivAt (fun t : ℝ => 2 - (y + t)) (-1) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_add y).const_sub 2
      convert hsub2.mul hl using 1
      simp; ring
    exact hd2.unique (hdy.congr_of_eventuallyEq (hev2 fun _ => rfl))

lemma pderiv5_christoffel5_nhempBelt_diag_and_trace {w : Vec5}
    (hw : w ∈ collarBeltBox5 unitSphere3Shell) (a b : Fin 5) :
    (∑ σ : Fin 5, pderiv5 σ (fun z => christoffel5 nhempBeltMetric5 z σ a b) w) =
      nhempBeltChrisDivTable5 (w 1) (w 2) a b ∧
    (∑ σ : Fin 5, pderiv5 b (fun z => christoffel5 nhempBeltMetric5 z σ σ a) w) = 0 := by
  let U := collarBeltBox5 unitSphere3Shell
  have hOpen := isOpen_collarBeltBox5 unitSphere3Shell
  have hnhds : U ∈ 𝓝 w := hOpen.mem_nhds hw
  have hdet_ne : ∀ z ∈ U, (nhempBeltMetric5 z).det ≠ 0 := by
    intro z hz; rw [nhempBeltMetric5_det hz]; norm_num
  have hsm_Γ : ∀ σ μ ν : Fin 5,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z => christoffel5 nhempBeltMetric5 z σ μ ν) U :=
    fun σ μ ν => Coordinate.smooth_christoffel basisVec5 hOpen contDiffOn_nhempBeltMetric5
      hdet_ne σ μ ν
  have hzero_034 : ∀ (σ : Fin 5), (σ = 0 ∨ σ = 3 ∨ σ = 4) →
      pderiv5 σ (fun z => christoffel5 nhempBeltMetric5 z σ a b) w = 0 := by
    intro σ hσ
    have hd1 := hasDerivAt_along_basis5 hOpen (hsm_Γ σ a b) hw σ
    have hev_t : (fun t : ℝ => christoffel5 nhempBeltMetric5 (w + t • basisVec5 σ) σ a b) =ᶠ[𝓝 0]
        fun _ => nhempBeltChrisTable5 (w 1) (w 2) σ a b := by
      have hc_t : Continuous fun t : ℝ => w + t • basisVec5 σ :=
        continuous_const.add (continuous_id.smul continuous_const)
      have ht_mem : {t : ℝ | w + t • basisVec5 σ ∈ U} ∈ 𝓝 (0 : ℝ) :=
        hc_t.continuousAt.preimage_mem_nhds (by simpa using hnhds)
      filter_upwards [ht_mem] with t ht
      rw [christoffel5_nhempBeltMetric5_eq ht]
      rcases hσ with rfl | rfl | rfl <;> simp [basisVec5, EuclideanSpace.single]
    exact hd1.unique ((hasDerivAt_const 0 _).congr_of_eventuallyEq hev_t)
  refine ⟨?_, pderiv5_christoffel5_nhempBelt_trace_zero hw a b⟩
  rw [Fin.sum_univ_five,
      hzero_034 0 (Or.inl rfl),
      hzero_034 3 (Or.inr (Or.inl rfl)),
      hzero_034 4 (Or.inr (Or.inr rfl)),
      pderiv5_christoffel5_nhempBelt_one_eq hw a b,
      pderiv5_christoffel5_nhempBelt_two_eq hw a b]
  rcases fin5_cases a with rfl | rfl | rfl | rfl | rfl <;>
    rcases fin5_cases b with rfl | rfl | rfl | rfl | rfl <;>
    simp only [Fin.isValue, nhempBeltChrisDivTable5, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> ring1

private def nhempBeltRicciRaw5 (r y : ℝ) (b a : Fin 5) : ℝ :=
  nhempBeltChrisDivTable5 r y a b - 0 +
  (∑ σ : Fin 5, ∑ lam : Fin 5,
    nhempBeltChrisTable5 r y σ σ lam * nhempBeltChrisTable5 r y lam a b) -
  (∑ σ : Fin 5, ∑ lam : Fin 5,
    nhempBeltChrisTable5 r y σ a lam * nhempBeltChrisTable5 r y lam σ b)

private lemma nhempBeltRicciRaw5_eq_zero {r y : ℝ}
    (h1 : 1 + y ≠ 0) (h2 : 1 - y ≠ 0) (h12 : 1 - y ^ 2 ≠ 0) (b a : Fin 5) :
    nhempBeltRicciRaw5 r y b a = 0 := by
  have h4_1 : 4 * (1 + y) ≠ 0 := mul_ne_zero (by norm_num) h1
  have h4_2 : 4 * (1 - y) ≠ 0 := mul_ne_zero (by norm_num) h2
  have h12_2 : (1 - y ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 h12
  unfold nhempBeltRicciRaw5
  have htr : (∑ σ : Fin 5, ∑ lam : Fin 5,
      nhempBeltChrisTable5 r y σ σ lam * nhempBeltChrisTable5 r y lam a b) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun lam _ => ?_
    rw [← Finset.sum_mul, nhempBeltChrisTable5_trace_zero h1 h2 h12 lam, zero_mul]
  rw [htr]
  rcases fin5_cases b with rfl | rfl | rfl | rfl | rfl <;>
    rcases fin5_cases a with rfl | rfl | rfl | rfl | rfl <;>
    simp only [Fin.sum_univ_five, nhempBeltChrisDivTable5, nhempBeltChrisTable5,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
  all_goals try ring1
  all_goals (field_simp [h1, h2, h12, h4_1, h4_2, h12_2]; ring1)

theorem ricci5_nhempBeltMetric5_eq_zero {w : Vec5}
    (hw : w ∈ collarBeltBox5 unitSphere3Shell) (b a : Fin 5) :
    ricci5 nhempBeltMetric5 w b a = 0 := by
  have h1y_ne : 1 + w 2 ≠ 0 := by linarith [hw.2.1]
  have h2y_ne : 1 - w 2 ≠ 0 := by linarith [hw.2.2]
  have h1y2_ne : 1 - (w 2) ^ 2 ≠ 0 := by nlinarith [hw.2.1, hw.2.2]
  obtain ⟨hdiv, _⟩ := pderiv5_christoffel5_nhempBelt_diag_and_trace hw a b
  obtain ⟨_, htr_ba⟩ := pderiv5_christoffel5_nhempBelt_diag_and_trace hw b a
  have hexpand :
      ricci5 nhempBeltMetric5 w b a =
        (∑ σ : Fin 5, pderiv5 σ (fun z => christoffel5 nhempBeltMetric5 z σ a b) w) -
        (∑ σ : Fin 5, pderiv5 a (fun z => christoffel5 nhempBeltMetric5 z σ σ b) w) +
        (∑ σ : Fin 5, ∑ lam : Fin 5,
          christoffel5 nhempBeltMetric5 w σ σ lam * christoffel5 nhempBeltMetric5 w lam a b) -
        (∑ σ : Fin 5, ∑ lam : Fin 5,
          christoffel5 nhempBeltMetric5 w σ a lam * christoffel5 nhempBeltMetric5 w lam σ b) := by
    unfold ricci5 Coordinate.ricci riemann5 Coordinate.riemann
    simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    ring
  rw [hexpand, hdiv, htr_ba]
  simp_rw [christoffel5_nhempBeltMetric5_eq hw]
  exact nhempBeltRicciRaw5_eq_zero h1y_ne h2y_ne h1y2_ne b a

lemma collarBeltChart5_unitSphere3_eq {w : Vec5} (hw : w ∈ collarBeltBox5 unitSphere3Shell) :
    collarBeltChart5 unitSphere3Shell w =
      embed4_5 (w 0) ((1 + w 1) • hopfChart3 (w 2) (w 3) (w 4)) := by
  let q := hopfChart3 (w 2) (w 3) (w 4)
  have hsec := unitSphere3Shell.chart_mem_section (w 2) ⟨hw.2.1.le, hw.2.2.le⟩ (w 3) (w 4)
  have hq_mem : q ∈ sphere3ShellSet := hsec.1
  have hρ1 : rho4 q = 1 := by
    have h0 : sphere3RadFn q = 0 := hsec.2
    unfold sphere3RadFn at h0; linarith
  have hgrad : unitSphere3Shell.gradR4 q = q := by
    ext i
    change pderiv4 i sphere3RadFn q = q i
    rw [pderiv4_sphere3RadFn hq_mem i, hρ1, div_one]
  unfold collarBeltChart5
  change embed4_5 (w 0) (q + (w 1) • unitSphere3Shell.gradR4 q) = embed4_5 (w 0) ((1 + w 1) • q)
  rw [hgrad, add_smul, one_smul]

lemma colJ5_collarBeltChart5_unitSphere3_spatial {w : Vec5}
    (hw : w ∈ collarBeltBox5 unitSphere3Shell) (a : Fin 3) :
    colJ5 (collarBeltChart5 unitSphere3Shell) w (spatialIdx5 a) =
      (1 + w 1) • embed4_5 0 ((WithLp.equiv 2 (Fin 4 → ℝ)).symm fun i =>
        pderiv3 a (fun u => hopfChart3 (u 0) (u 1) (u 2) i) (mkVec3 (w 2) (w 3) (w 4))) := by
  let U := collarBeltBox5 unitSphere3Shell
  have hOpen := isOpen_collarBeltBox5 unitSphere3Shell
  let z3 := mkVec3 (w 2) (w 3) (w 4)
  have hz3 : z3 ∈ {u : Vec3 | u 0 ∈ Ioo (-1 : ℝ) 1} := hw.2
  have hOpen3 : IsOpen {u : Vec3 | u 0 ∈ Ioo (-1 : ℝ) 1} :=
    isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous
  have hrow : ∀ idx4 : Fin 4,
      colJ5 (collarBeltChart5 unitSphere3Shell) w (spatialIdx5 a) ⟨idx4.1 + 1, by omega⟩ =
        (1 + w 1) * pderiv3 a (fun u => hopfChart3 (u 0) (u 1) (u 2) idx4) z3 := by
    intro idx4
    let σ : Fin 5 := ⟨idx4.1 + 1, by omega⟩
    have hsm5 : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun u => proj5CLM σ (collarBeltChart5 unitSphere3Shell u)) U :=
      (proj5CLM σ).contDiff.comp_contDiffOn (contDiffOn_collarBeltChart5 unitSphere3Shell)
    have hd1 := hasDerivAt_along_basis5 hOpen hsm5 hw (spatialIdx5 a)
    have hc_t : Continuous fun t : ℝ => w + t • basisVec5 (spatialIdx5 a) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have ht_mem : {t : ℝ | w + t • basisVec5 (spatialIdx5 a) ∈ U} ∈ 𝓝 (0 : ℝ) :=
      hc_t.continuousAt.preimage_mem_nhds (by simpa using hOpen.mem_nhds hw)
    have hev : (fun t : ℝ =>
        proj5CLM σ (collarBeltChart5 unitSphere3Shell (w + t • basisVec5 (spatialIdx5 a)))) =ᶠ[𝓝 0]
        fun t => (1 + w 1) * hopfChart3 ((z3 + t • basisVec3 a) 0) ((z3 + t • basisVec3 a) 1)
          ((z3 + t • basisVec3 a) 2) idx4 := by
      filter_upwards [ht_mem] with t ht
      rw [collarBeltChart5_unitSphere3_eq ht]
      fin_cases idx4 <;> fin_cases a <;>
        simp [σ, spatialIdx5, z3, mkVec3, embed4_5, proj5CLM,
          basisVec5, basisVec3, EuclideanSpace.single]
    have hsm3 : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun u : Vec3 => hopfChart3 (u 0) (u 1) (u 2) idx4) {u : Vec3 | u 0 ∈ Ioo (-1 : ℝ) 1} :=
      (EuclideanSpace.proj (𝕜 := ℝ) idx4).contDiff.comp_contDiffOn contDiffOn_hopfChart3_belt
    have hd3_diff : DifferentiableAt ℝ (fun u : Vec3 => hopfChart3 (u 0) (u 1) (u 2) idx4)
        (z3 + (0 : ℝ) • basisVec3 a) := by
      simpa using (hsm3.contDiffAt (hOpen3.mem_nhds hz3)).differentiableAt (by simp)
    have hγ3 : HasDerivAt (fun t : ℝ => z3 + t • basisVec3 a) (basisVec3 a) 0 := by
      have h1 := (hasDerivAt_id (0 : ℝ)).smul_const (basisVec3 a)
      rw [one_smul] at h1
      simpa using h1.const_add z3
    have hc3 := hd3_diff.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hγ3
    have hd2 : HasDerivAt
        (fun t : ℝ => hopfChart3 ((z3 + t • basisVec3 a) 0) ((z3 + t • basisVec3 a) 1)
          ((z3 + t • basisVec3 a) 2) idx4)
        (pderiv3 a (fun u => hopfChart3 (u 0) (u 1) (u 2) idx4) z3) 0 := by
      convert hc3 using 1
      · ext t; rfl
      · simp [pderiv3, Coordinate.partialAlong]
    exact hd1.unique ((hd2.const_mul (1 + w 1)).congr_of_eventuallyEq hev)
  ext σ
  rcases fin5_cases σ with rfl | rfl | rfl | rfl | rfl
  · simpa [embed4_5] using colJ5_collarBeltChart5_spatial_zero_coord unitSphere3Shell hw a
  · exact hrow 0
  · exact hrow 1
  · exact hrow 2
  · exact hrow 3

theorem pullbackSym2_5_collarBeltChart5_nhempMetric5 {w : Vec5}
    (hw : w ∈ collarBeltBox5 unitSphere3Shell) :
    pullbackSym2_5 (collarBeltChart5 unitSphere3Shell) nhempMetric5 w = nhempBeltMetric5 w := by
  let F := collarBeltChart5 unitSphere3Shell
  let r := w 1
  let y := w 2
  let θ₁ := w 3
  let θ₂ := w 4
  have hy : y ∈ Ioo (-1 : ℝ) 1 := hw.2
  have hr : -1 / 2 < r ∧ r < 1 / 2 := by
    have h := hw.1
    dsimp [collarBeltBox5, unitSphere3Shell, r] at h ⊢
    constructor <;> linarith [h.1, h.2]
  have h1r_pos : 0 < 1 + r := by linarith [hr.1]
  have h1w_ne : 1 + w 1 ≠ 0 := h1r_pos.ne'
  have h1w2_ne : 1 + w 1 * 2 + w 1 ^ 2 ≠ 0 := by
    have h : 1 + w 1 * 2 + w 1 ^ 2 = (1 + r) ^ 2 := by dsimp [r]; ring
    rw [h]; exact pow_ne_zero 2 h1r_pos.ne'
  let q := hopfChart3 y θ₁ θ₂
  have hsec := unitSphere3Shell.chart_mem_section y ⟨hy.1.le, hy.2.le⟩ θ₁ θ₂
  have hq_mem : q ∈ sphere3ShellSet := hsec.1
  have hρq : rho4 q = 1 := by
    have h0 : sphere3RadFn q = 0 := hsec.2
    unfold sphere3RadFn at h0; linarith
  have hsqq : rhoSq4 q = 1 := by rw [← rho4_sq_of_mem hq_mem, hρq, one_pow]
  have hq3 : q 3 ^ 2 = 1 - q 0 ^ 2 - q 1 ^ 2 - q 2 ^ 2 := by unfold rhoSq4 at hsqq; linarith
  have hsin1 : Real.sin θ₁ ^ 2 = 1 - Real.cos θ₁ ^ 2 := by linarith [Real.cos_sq_add_sin_sq θ₁]
  have hsin2 : Real.sin θ₂ ^ 2 = 1 - Real.cos θ₂ ^ 2 := by linarith [Real.cos_sq_add_sin_sq θ₂]
  have hFw : F w = embed4_5 (w 0) ((1 + r) • q) := collarBeltChart5_unitSphere3_eq hw
  have hproj : proj4 (F w) = (1 + r) • q := by rw [hFw, proj4_embed4_5]
  have hρ2_Fw : rhoSq4 (proj4 (F w)) = (1 + r) ^ 2 := by
    rw [hproj]; unfold rhoSq4 at hsqq ⊢
    simp only [PiLp.smul_apply, smul_eq_mul]
    linear_combination (1 + r) ^ 2 * hsqq
  have hρ_Fw : rho4 (proj4 (F w)) = 1 + r := by
    unfold rho4; rw [hρ2_Fw, Real.sqrt_sq h1r_pos.le]
  have hr_Fw : sphere3RadFn (proj4 (F w)) = r := by
    unfold sphere3RadFn; rw [hρ_Fw]; ring
  obtain ⟨hdy, hd1, hd2⟩ := pderiv3_hopfChart3_belt hy θ₁ θ₂
  let d0 : Vec4 := mkVec4 (Real.cos θ₁ / (4 * Real.sqrt ((1 + y) / 2)))
    (Real.sin θ₁ / (4 * Real.sqrt ((1 + y) / 2)))
    (-Real.cos θ₂ / (4 * Real.sqrt ((1 - y) / 2)))
    (-Real.sin θ₂ / (4 * Real.sqrt ((1 - y) / 2)))
  let d1 : Vec4 := mkVec4 (-Real.sqrt ((1 + y) / 2) * Real.sin θ₁)
    (Real.sqrt ((1 + y) / 2) * Real.cos θ₁) 0 0
  let d2 : Vec4 := mkVec4 0 0
    (-Real.sqrt ((1 - y) / 2) * Real.sin θ₂)
    (Real.sqrt ((1 - y) / 2) * Real.cos θ₂)
  have hc0 : colJ5 F w 0 = basisVec5 0 := colJ5_collarBeltChart5_zero unitSphere3Shell hw
  have hc1 : colJ5 F w 1 = embed4_5 0 q := by
    rw [colJ5_collarBeltChart5_one unitSphere3Shell hw]
    unfold CompactT2HorizonShell3.radialDir5 CompactT2HorizonShell3.gradR4
    ext σ
    rcases fin5_cases σ with rfl | rfl | rfl | rfl | rfl
    · simp [embed4_5]
    all_goals
      simp only [embed4_5, mkVec5, WithLp.equiv_symm_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
      change pderiv4 _ sphere3RadFn (proj4 (F w)) = _
      rw [pderiv4_sphere3RadFn (mapsTo_collarBeltChart5 unitSphere3Shell hw), hρ_Fw, hproj]
      simp only [PiLp.smul_apply, smul_eq_mul]
      field_simp [h1r_pos.ne']
  have hc2 : colJ5 F w 2 = (1 + r) • embed4_5 0 d0 := by
    have h := colJ5_collarBeltChart5_unitSphere3_spatial hw 0
    simpa [F, spatialIdx5, r, y, θ₁, θ₂, d0, hdy] using h
  have hc3 : colJ5 F w 3 = (1 + r) • embed4_5 0 d1 := by
    have h := colJ5_collarBeltChart5_unitSphere3_spatial hw 1
    simpa [F, spatialIdx5, r, y, θ₁, θ₂, d1, hd1] using h
  have hc4 : colJ5 F w 4 = (1 + r) • embed4_5 0 d2 := by
    have h := colJ5_collarBeltChart5_unitSphere3_spatial hw 2
    simpa [F, spatialIdx5, r, y, θ₁, θ₂, d2, hd2] using h
  have hsp_ne : Real.sqrt ((1 + y) / 2) ≠ 0 := (Real.sqrt_pos.mpr (by linarith [hy.1])).ne'
  have hsm_ne : Real.sqrt ((1 - y) / 2) ≠ 0 := (Real.sqrt_pos.mpr (by linarith [hy.2])).ne'
  have h1y_ne : 1 + y ≠ 0 := by linarith [hy.1]
  have h2y_ne : 1 - y ≠ 0 := by linarith [hy.2]
  have h1y2_ne : 1 - y ^ 2 ≠ 0 := by nlinarith [hy.1, hy.2]
  have h1w2y_ne : 1 - (w 2) ^ 2 ≠ 0 := h1y2_ne
  have hspw_ne : Real.sqrt ((1 + w 2) / 2) ≠ 0 := hsp_ne
  have hsmw_ne : Real.sqrt ((1 - w 2) / 2) ≠ 0 := hsm_ne
  have hdr_col : ∀ α : Fin 5,
      (∑ μ : Fin 5, drCov5 (F w) μ * colJ5 F w α μ) = ![0, 1, 0, 0, 0] α := by
    intro α
    rcases fin5_cases α with rfl | rfl | rfl | rfl | rfl
    · rw [hc0]; simp [drCov5, basisVec5, EuclideanSpace.single]
    · rw [hc1, Fin.sum_univ_five]; dsimp only [drCov5]
      rw [hρ_Fw, hproj]
      simp only [embed4_5, mkVec5, WithLp.equiv_symm_apply, PiLp.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
      field_simp [h1r_pos.ne']
      ring_nf; rw [hq3]; ring
    · rw [hc2, Fin.sum_univ_five]; dsimp only [drCov5]
      rw [hρ_Fw, hproj]
      simp only [embed4_5, mkVec5, WithLp.equiv_symm_apply, PiLp.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, q, hopfChart3,
        d0, mkVec4]
      field_simp [h1r_pos.ne', hsp_ne, hsm_ne]
      ring_nf
      rw [hsin1, hsin2]; ring
    · rw [hc3, Fin.sum_univ_five]; dsimp only [drCov5]
      rw [hρ_Fw, hproj]
      simp only [embed4_5, mkVec5, WithLp.equiv_symm_apply, PiLp.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, q, hopfChart3,
        d1, mkVec4]
      ring
    · rw [hc4, Fin.sum_univ_five]; dsimp only [drCov5]
      rw [hρ_Fw, hproj]
      simp only [embed4_5, mkVec5, WithLp.equiv_symm_apply, PiLp.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, q, hopfChart3,
        d2, mkVec4]
      ring
  have hσ_col : ∀ α : Fin 5,
      (∑ μ : Fin 5, hopfCov5 (F w) μ * colJ5 F w α μ) =
        ![0, 0, 0, (1 + y) / 2, (1 - y) / 2] α := by
    intro α
    rcases fin5_cases α with rfl | rfl | rfl | rfl | rfl
    · rw [hc0]; simp [hopfCov5, basisVec5, EuclideanSpace.single]
    · rw [hc1, Fin.sum_univ_five]; dsimp only [hopfCov5]
      rw [hρ2_Fw, hproj]
      simp only [embed4_5, mkVec5, WithLp.equiv_symm_apply, PiLp.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
      ring
    · rw [hc2, Fin.sum_univ_five]; dsimp only [hopfCov5]
      rw [hρ2_Fw, hproj]
      simp only [embed4_5, mkVec5, WithLp.equiv_symm_apply, PiLp.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, q, hopfChart3,
        d0, mkVec4]
      ring
    · rw [hc3, Fin.sum_univ_five]; dsimp only [hopfCov5]
      rw [hρ2_Fw, hproj]
      simp only [embed4_5, mkVec5, WithLp.equiv_symm_apply, PiLp.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, q, hopfChart3,
        d1, mkVec4]
      field_simp [h1r_pos.ne']
      ring_nf
      rw [Real.sq_sqrt (by linarith [hy.1]), hsin1]; ring
    · rw [hc4, Fin.sum_univ_five]; dsimp only [hopfCov5]
      rw [hρ2_Fw, hproj]
      simp only [embed4_5, mkVec5, WithLp.equiv_symm_apply, PiLp.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, q, hopfChart3,
        d2, mkVec4]
      field_simp [h1r_pos.ne']
      ring_nf
      rw [Real.sq_sqrt (by linarith [hy.2]), hsin2]; ring
  have hu0_col : ∀ α : Fin 5, colJ5 F w α 0 = ![1, 0, 0, 0, 0] α := by
    intro α
    rcases fin5_cases α with rfl | rfl | rfl | rfl | rfl
    · rw [hc0]; simp [basisVec5, EuclideanSpace.single]
    · rw [hc1]; simp [embed4_5, mkVec5]
    · rw [hc2]; simp [embed4_5, mkVec5]
    · rw [hc3]; simp [embed4_5, mkVec5]
    · rw [hc4]; simp [embed4_5, mkVec5]
  have hd0_norm : (d0 0) ^ 2 + (d0 1) ^ 2 + (d0 2) ^ 2 + (d0 3) ^ 2 = 1 / (4 * (1 - y ^ 2)) := by
    dsimp only [d0, mkVec4, WithLp.equiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.isValue]
    have ht1 : (Real.cos θ₁ / (4 * Real.sqrt ((1 + y) / 2))) ^ 2 +
        (Real.sin θ₁ / (4 * Real.sqrt ((1 + y) / 2))) ^ 2 = 1 / (8 * (1 + y)) := by
      field_simp [hsp_ne, h1y_ne]; ring_nf
      rw [Real.sq_sqrt (by linarith [hy.1]), hsin1]; ring
    have ht2 : (-Real.cos θ₂ / (4 * Real.sqrt ((1 - y) / 2))) ^ 2 +
        (-Real.sin θ₂ / (4 * Real.sqrt ((1 - y) / 2))) ^ 2 = 1 / (8 * (1 - y)) := by
      field_simp [hsm_ne, h2y_ne]; ring_nf
      rw [Real.sq_sqrt (by linarith [hy.2]), hsin2]; ring
    rw [add_assoc (_ ^ 2 + _ ^ 2), ht1, ht2]
    field_simp [h1y_ne, h2y_ne, h1y2_ne]; ring
  ext α β
  have hpb_bilin : pullbackSym2_5 F nhempMetric5 w α β =
      bilinForm5 (nhempMetric5 (F w)) (colJ5 F w α) (colJ5 F w β) := by
    unfold pullbackSym2_5 bilinForm5 colJ5
    rw [Coordinate.pullback_entry]
    simp [WithLp.equiv_symm_apply]
  rw [hpb_bilin, bilinForm5_nhempMetric5]
  dsimp only
  rw [hr_Fw, hρ2_Fw, hu0_col α, hu0_col β, hdr_col α, hdr_col β, hσ_col α, hσ_col β]
  rcases fin5_cases α with rfl | rfl | rfl | rfl | rfl <;>
    rcases fin5_cases β with rfl | rfl | rfl | rfl | rfl
  all_goals
    try rw [hc0]
    try rw [hc1]
    try rw [hc2]
    try rw [hc3]
    try rw [hc4]
    simp only [nhempBeltMetric5, basisVec5, EuclideanSpace.single, PiLp.single_apply,
      embed4_5, mkVec5, WithLp.equiv_symm_apply, PiLp.smul_apply, smul_eq_mul,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue,
      Fin.reduceEq, ↓reduceIte, r, y]
    try ring1
  -- Remaining goals where inner products of q, d0, d1, d2 appear:
  · -- (1, 1): q ⋅ q = 1
    field_simp [h1w_ne, h1w2_ne]; ring_nf; rw [hq3]; ring
  · -- (1, 2): q ⋅ d0 = 0
    dsimp [q, hopfChart3, d0, mkVec4, r, y]
    field_simp [h1w_ne, h1w2_ne, hspw_ne, hsmw_ne]
    ring_nf; rw [hsin1, hsin2]; ring
  · -- (1, 3): q ⋅ d1 = 0
    dsimp [q, hopfChart3, d1, mkVec4, r, y]; field_simp [h1w_ne, h1w2_ne]; ring
  · -- (1, 4): q ⋅ d2 = 0
    dsimp [q, hopfChart3, d2, mkVec4, r, y]; field_simp [h1w_ne, h1w2_ne]; ring
  · -- (2, 1): d0 ⋅ q = 0
    dsimp [q, hopfChart3, d0, mkVec4, r, y]
    field_simp [h1w_ne, h1w2_ne, hspw_ne, hsmw_ne]
    ring_nf; rw [hsin1, hsin2]; ring
  · -- (2, 2): (1+r)^2 (d0 ⋅ d0) / (1+r)^2 = 1 / (4(1-y^2))
    have hd0_3 : d0 3 ^ 2 = 1 / (4 * (1 - (w 2) ^ 2)) - d0 0 ^ 2 - d0 1 ^ 2 - d0 2 ^ 2 := by
      dsimp [y] at hd0_norm; linarith
    field_simp [h1w_ne, h1w2_ne, h1w2y_ne]
    ring_nf; rw [hd0_3]; field_simp [h1w2y_ne]; ring
  · -- (2, 3): d0 ⋅ d1 = 0
    dsimp [d0, d1, mkVec4, r, y]; field_simp [h1w_ne, h1w2_ne, hspw_ne]; ring
  · -- (2, 4): d0 ⋅ d2 = 0
    dsimp [d0, d2, mkVec4, r, y]; field_simp [h1w_ne, h1w2_ne, hsmw_ne]; ring
  · -- (3, 1): d1 ⋅ q = 0
    dsimp [q, hopfChart3, d1, mkVec4, r, y]; field_simp [h1w_ne, h1w2_ne]; ring
  · -- (3, 2): d1 ⋅ d0 = 0
    dsimp [d0, d1, mkVec4, r, y]; field_simp [h1w_ne, h1w2_ne, hspw_ne]; ring
  · -- (3, 3): (1+r)^2 (d1 ⋅ d1) / (1+r)^2 + ((1+y)/2)^2
    dsimp [d1, mkVec4, r, y]
    field_simp [h1w_ne, h1w2_ne]
    ring_nf
    rw [Real.sq_sqrt (by dsimp [y] at hy; linarith [hy.1]), hsin1]; ring
  · -- (3, 4): d1 ⋅ d2 = 0
    dsimp [d1, d2, mkVec4, r, y]; field_simp [h1w_ne, h1w2_ne]; ring
  · -- (4, 1): d2 ⋅ q = 0
    dsimp [q, hopfChart3, d2, mkVec4, r, y]; field_simp [h1w_ne, h1w2_ne]; ring
  · -- (4, 2): d2 ⋅ d0 = 0
    dsimp [d0, d2, mkVec4, r, y]; field_simp [h1w_ne, h1w2_ne, hsmw_ne]; ring
  · -- (4, 3): d2 ⋅ d1 = 0
    dsimp [d1, d2, mkVec4, r, y]; field_simp [h1w_ne, h1w2_ne]; ring
  · -- (4, 4): (1+r)^2 (d2 ⋅ d2) / (1+r)^2 + ((1-y)/2)^2
    dsimp [d2, mkVec4, r, y]
    field_simp [h1w_ne, h1w2_ne]
    ring_nf
    rw [Real.sq_sqrt (by dsimp [y] at hy; linarith [hy.2]), hsin2]; ring

theorem satisfiesEinsteinVacuum5_nhempMetric5 :
    SatisfiesEinsteinVacuum5 nhempMetric5 unitSphere3Shell.collarDomain5 where
  isOpen_domain := isOpen_unitSphere3CollarDomain5
  smooth := contDiffOn_nhempMetric5
  lorentzian := isLorentzianMetric5_nhempMetric5
  ricci_zero := by
    have hdense : unitSphere3Shell.collarDomain5 ⊆
        closure ((collarBeltChart5 unitSphere3Shell) ''
          (collarBeltBox5 unitSphere3Shell)) := by
      have hsub := subcollar_subset_closure_collarBeltChart5 unitSphere3Shell
        (le_refl unitSphere3Shell.r₀)
      have hdom_eq : {x ∈ unitSphere3Shell.collarDomain5 |
          |unitSphere3Shell.r_fn (proj4 x)| < unitSphere3Shell.r₀} =
          unitSphere3Shell.collarDomain5 := by
        ext x
        exact ⟨fun h => h.1, fun hx => ⟨hx, unitSphere3Shell.r_bounds (proj4 x) hx⟩⟩
      have hbox_sub : {w ∈ collarBeltBox5 unitSphere3Shell | |w 1| < unitSphere3Shell.r₀} ⊆
          collarBeltBox5 unitSphere3Shell := fun _ h => h.1
      rw [hdom_eq] at hsub
      exact hsub.trans (closure_mono (image_mono hbox_sub))
    exact ricci5_eq_zero_of_dense_chart_pullback
      (isOpen_collarBeltBox5 unitSphere3Shell)
      isOpen_unitSphere3CollarDomain5
      (contDiffOn_collarBeltChart5 unitSphere3Shell)
      (mapsTo_collarBeltChart5 unitSphere3Shell)
      hdense
      contDiffOn_nhempMetric5
      (fun y _ => isSymm_nhempMetric5 y)
      contDiffOn_nhempBeltMetric5
      (fun z hz => (pullbackSym2_5_collarBeltChart5_nhempMetric5 hz).symm)
      (fun z hz => by rw [nhempBeltMetric5_det hz]; norm_num)
      (fun y hy => (isLorentzianMetric5_nhempMetric5 y hy).det_neg.ne)
      (fun z hz b a => ricci5_nhempBeltMetric5_eq_zero hz b a)

/-! ### 4. Complete Entry & Exit Non-Vacuity Witnesses Across All `(Ω₁, Ω₂) ∈ ℝ² \ {(0, 0)}` -/

private lemma fin3_cases (k : Fin 3) : k = 0 ∨ k = 1 ∨ k = 2 := by
  fin_cases k <;> simp

lemma sectionChartMetric3_nhemp_eq {z : Vec3} (hz : z 0 ∈ Ioo (-1 : ℝ) 1) (a b : Fin 3) :
    unitSphere3Shell.sectionChartMetric3 nhempMetric5 z a b =
      nhempBeltMetric5 (mkVec5 0 0 (z 0) (z 1) (z 2)) (spatialIdx5 a) (spatialIdx5 b) := by
  let w5 : Vec5 := mkVec5 0 0 (z 0) (z 1) (z 2)
  have hw5 : w5 ∈ collarBeltBox5 unitSphere3Shell :=
    ⟨by change (0 : ℝ) ∈ Ioo (-(1 / 2 : ℝ)) (1 / 2); norm_num, hz⟩
  have hw5_1 : w5 1 = 0 := rfl
  have hcol : ∀ c : Fin 3,
      colJ5 (collarBeltChart5 unitSphere3Shell) w5 (spatialIdx5 c) =
        embed4_5 0 ((WithLp.equiv 2 (Fin 4 → ℝ)).symm fun i =>
          pderiv3 c (fun w => unitSphere3Shell.chart (w 0) (w 1) (w 2) i) z) := by
    intro c
    have h := colJ5_collarBeltChart5_horizon_spatial unitSphere3Shell hw5 hw5_1 c
    have hz_eq : mkVec3 (w5 2) (w5 3) (w5 4) = z := by
      ext k; rcases fin3_cases k with rfl | rfl | rfl <;> rfl
    simpa [hz_eq] using h
  have hFw5 : collarBeltChart5 unitSphere3Shell w5 =
      embed4_5 0 (unitSphere3Shell.chart (z 0) (z 1) (z 2)) := by
    simp [collarBeltChart5, w5, mkVec5]
  rw [← pullbackSym2_5_collarBeltChart5_nhempMetric5 hw5]
  unfold CompactT2HorizonShell3.sectionChartMetric3 pullbackSym2_5 bilinForm5
  rw [Coordinate.pullback_entry, hFw5]
  have hca_at : ∀ σ : Fin 5,
      jacobianMat5 (collarBeltChart5 unitSphere3Shell) w5 σ (spatialIdx5 a) =
        (embed4_5 0 ((WithLp.equiv 2 (Fin 4 → ℝ)).symm fun i =>
          pderiv3 a (fun w => unitSphere3Shell.chart (w 0) (w 1) (w 2) i) z)).ofLp σ :=
    fun σ => congrArg (fun v : Vec5 => v σ) (hcol a)
  have hcb_at : ∀ σ : Fin 5,
      jacobianMat5 (collarBeltChart5 unitSphere3Shell) w5 σ (spatialIdx5 b) =
        (embed4_5 0 ((WithLp.equiv 2 (Fin 4 → ℝ)).symm fun i =>
          pderiv3 b (fun w => unitSphere3Shell.chart (w 0) (w 1) (w 2) i) z)).ofLp σ :=
    fun σ => congrArg (fun v : Vec5 => v σ) (hcol b)
  simp_rw [hca_at, hcb_at]

private lemma sectionChartMetric3_nhemp_christoffel3 :
    let U3 : Set Vec3 := {z : Vec3 | z 0 ∈ Ioo (-1 : ℝ) 1}
    let γ := unitSphere3Shell.sectionChartMetric3 nhempMetric5
    (∀ c a b : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => christoffel3 γ z c a b) U3) ∧
    (∀ z ∈ U3, ∀ c a b : Fin 3,
      christoffel3 γ z c a b =
        nhempBeltChrisTable5 0 (z 0) (spatialIdx5 c) (spatialIdx5 a) (spatialIdx5 b)) := by
  let U3 : Set Vec3 := {z : Vec3 | z 0 ∈ Ioo (-1 : ℝ) 1}
  have hOpen3 : IsOpen U3 :=
    isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous
  let γ := unitSphere3Shell.sectionChartMetric3 nhempMetric5
  let γInv : Vec3 → Matrix (Fin 3) (Fin 3) ℝ := fun z =>
    let y := z 0
    !![4 * (1 - y ^ 2), 0, 0;
       0, (3 - y) / (2 * (1 + y)), -1 / 2;
       0, -1 / 2, (3 + y) / (2 * (1 - y))]
  let G3Table : ℝ → Fin 3 → Fin 3 → Fin 3 → ℝ := fun y c a b =>
    nhempBeltChrisTable5 0 y (spatialIdx5 c) (spatialIdx5 a) (spatialIdx5 b)
  have hγ_eq : ∀ z ∈ U3, ∀ a b : Fin 3,
      γ z a b = nhempBeltMetric5 (mkVec5 0 0 (z 0) (z 1) (z 2)) (spatialIdx5 a) (spatialIdx5 b) :=
    fun z hz a b => sectionChartMetric3_nhemp_eq hz a b
  have hsm_γ : ∀ a b : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => γ z a b) U3 := by
    intro a b
    let emb35 : Vec3 → Vec5 := fun z => mkVec5 0 0 (z 0) (z 1) (z 2)
    have hemb : ContDiff ℝ (⊤ : ℕ∞) emb35 := by
      let e5 := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 5 => ℝ)
      have hpi : ContDiff ℝ (⊤ : ℕ∞) (fun z : Vec3 => fun μ : Fin 5 => emb35 z μ) := by
        rw [contDiff_pi]; intro μ
        rcases fin5_cases μ with rfl | rfl | rfl | rfl | rfl
        · exact contDiff_const
        · exact contDiff_const
        · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff
        · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff
        · exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff
      exact e5.symm.contDiff.comp hpi
    have hm : MapsTo emb35 U3 (collarBeltBox5 unitSphere3Shell) :=
      fun _ hz => ⟨by change (0 : ℝ) ∈ Ioo (-(1 / 2 : ℝ)) (1 / 2); norm_num, hz⟩
    exact ((contDiffOn_nhempBeltMetric5 (spatialIdx5 a) (spatialIdx5 b)).comp
      hemb.contDiffOn hm).congr fun z hz => hγ_eq z hz a b
  have hs0 : spatialIdx5 0 = 2 := rfl
  have hs1 : spatialIdx5 1 = 3 := rfl
  have hs2 : spatialIdx5 2 = 4 := rfl
  have hγ_mul_inv : ∀ z ∈ U3, γ z * γInv z = 1 := by
    intro z hz
    have h1y_ne : 1 + z 0 ≠ 0 := by linarith [hz.1]
    have h2y_ne : 1 - z 0 ≠ 0 := by linarith [hz.2]
    have h1y2_ne : 1 - (z 0) ^ 2 ≠ 0 := by nlinarith [hz.1, hz.2]
    ext a b
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    simp_rw [hγ_eq z hz]
    rcases fin3_cases a with rfl | rfl | rfl <;>
      rcases fin3_cases b with rfl | rfl | rfl <;>
      simp only [hs0, hs1, hs2, γInv, nhempBeltMetric5, mkVec5, WithLp.equiv_symm_apply,
        Matrix.one_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    all_goals
      try ring1
      try (field_simp [h1y_ne, h2y_ne, h1y2_ne]; ring)
  have hγ_det : ∀ z ∈ U3, (γ z).det = 1 / 8 := by
    intro z hz
    have h1y2_ne : 1 - (z 0) ^ 2 ≠ 0 := by nlinarith [hz.1, hz.2]
    rw [Matrix.det_fin_three]
    simp_rw [hγ_eq z hz]
    simp only [hs0, hs1, hs2, nhempBeltMetric5, mkVec5, WithLp.equiv_symm_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
    field_simp [h1y2_ne]; ring
  have hγ_inv : ∀ z ∈ U3, (γ z)⁻¹ = γInv z := by
    intro z hz
    have hu : IsUnit (γ z).det := by rw [hγ_det z hz]; exact isUnit_iff_ne_zero.mpr (by norm_num)
    calc
      (γ z)⁻¹ = (γ z)⁻¹ * 1 := by simp
      _ = (γ z)⁻¹ * (γ z * γInv z) := by rw [hγ_mul_inv z hz]
      _ = ((γ z)⁻¹ * γ z) * γInv z := by rw [Matrix.mul_assoc]
      _ = γInv z := by rw [Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]
  have hpderiv3_γ : ∀ z ∈ U3, ∀ c a b : Fin 3,
      pderiv3 c (fun w => γ w a b) z =
        nhempBeltMetricDerivTable5 0 (z 0) (spatialIdx5 c) (spatialIdx5 a) (spatialIdx5 b) := by
    intro z hz c a b
    have hd_at : DifferentiableAt ℝ (fun w => γ w a b) (z + (0 : ℝ) • basisVec3 c) := by
      simpa using ((hsm_γ a b).contDiffAt (hOpen3.mem_nhds hz)).differentiableAt (by simp)
    have hγ3 : HasDerivAt (fun t : ℝ => z + t • basisVec3 c) (basisVec3 c) 0 := by
      have h1 := (hasDerivAt_id (0 : ℝ)).smul_const (basisVec3 c)
      rw [one_smul] at h1; simpa using h1.const_add z
    have hc1 : HasDerivAt (fun t : ℝ => γ (z + t • basisVec3 c) a b)
        (pderiv3 c (fun w => γ w a b) z) 0 := by
      convert hd_at.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hγ3 using 1
      · ext t; rfl
      · simp [pderiv3, Coordinate.partialAlong]
    let w5 := mkVec5 0 0 (z 0) (z 1) (z 2)
    have hw5 : w5 ∈ collarBeltBox5 unitSphere3Shell :=
      ⟨by change (0 : ℝ) ∈ Ioo (-(1 / 2 : ℝ)) (1 / 2); norm_num, hz⟩
    have hc5 := hasDerivAt_along_basis5 (isOpen_collarBeltBox5 unitSphere3Shell)
      (contDiffOn_nhempBeltMetric5 (spatialIdx5 a) (spatialIdx5 b)) hw5 (spatialIdx5 c)
    rw [pderiv5_nhempBeltMetric5_eq hw5] at hc5
    have hcont3 : Continuous fun t : ℝ => z + t • basisVec3 c :=
      continuous_const.add (continuous_id.smul continuous_const)
    have ht_mem : {t : ℝ | z + t • basisVec3 c ∈ U3} ∈ 𝓝 (0 : ℝ) :=
      hcont3.continuousAt.preimage_mem_nhds (by simpa using hOpen3.mem_nhds hz)
    have hev : (fun t : ℝ =>
        nhempBeltMetric5 (w5 + t • basisVec5 (spatialIdx5 c)) (spatialIdx5 a) (spatialIdx5 b)) =ᶠ[𝓝 0]
        fun t => γ (z + t • basisVec3 c) a b := by
      filter_upwards [ht_mem] with t ht
      rw [hγ_eq _ ht]
      congr 1
      ext μ
      rcases fin5_cases μ with rfl | rfl | rfl | rfl | rfl <;>
        rcases fin3_cases c with rfl | rfl | rfl <;>
        simp [w5, hs0, hs1, hs2, mkVec5, basisVec5, basisVec3, EuclideanSpace.single]
    simpa [w5, mkVec5] using hc1.unique (hc5.congr_of_eventuallyEq hev.symm)
  have hγInv_entry : ∀ z : Vec3, ∀ c d : Fin 3,
      γInv z c d = nhempBeltInvEntry5 0 (z 0) (spatialIdx5 c) (spatialIdx5 d) := by
    intro z c d
    rcases fin3_cases c with rfl | rfl | rfl <;>
      rcases fin3_cases d with rfl | rfl | rfl <;>
      simp [γInv, hs0, hs1, hs2, nhempBeltInvEntry5]
  have hchris3 : ∀ z ∈ U3, ∀ c a b : Fin 3,
      christoffel3 γ z c a b = G3Table (z 0) c a b := by
    intro z hz c a b
    have h1y_ne : 1 + z 0 ≠ 0 := by linarith [hz.1]
    have h2y_ne : 1 - z 0 ≠ 0 := by linarith [hz.2]
    have h1y2_ne : 1 - (z 0) ^ 2 ≠ 0 := by nlinarith [hz.1, hz.2]
    have hraw3 : christoffel3 γ z c a b =
        nhempBeltChrisRaw5 0 (z 0) (spatialIdx5 c) (spatialIdx5 a) (spatialIdx5 b) := by
      unfold christoffel3 Coordinate.christoffel nhempBeltChrisRaw5
      rw [hγ_inv z hz]
      simp_rw [hγInv_entry, hpderiv3_γ z hz]
      rw [Fin.sum_univ_three, Fin.sum_univ_five]
      have h0 : ∀ k : Fin 3,
          nhempBeltInvEntry5 0 (z 0) (spatialIdx5 k) 0 = 0 ∧
          nhempBeltInvEntry5 0 (z 0) (spatialIdx5 k) 1 = 0 := by
        intro k; rcases fin3_cases k with rfl | rfl | rfl <;>
          simp [hs0, hs1, hs2, nhempBeltInvEntry5]
      rw [(h0 c).1, (h0 c).2, hs0, hs1, hs2]
      ring
    rw [hraw3]
    dsimp only [G3Table]
    rcases fin3_cases c with rfl | rfl | rfl
    · rw [hs0]; exact nhempBeltChrisRaw5_eq_two h1y_ne h2y_ne h1y2_ne _ _
    · rw [hs1]; exact nhempBeltChrisRaw5_eq_three h1y_ne h2y_ne h1y2_ne _ _
    · rw [hs2]; exact nhempBeltChrisRaw5_eq_four h1y_ne h2y_ne h1y2_ne _ _
  have hdet_ne3 : ∀ z ∈ U3, (γ z).det ≠ 0 := fun z hz => by rw [hγ_det z hz]; norm_num
  exact ⟨fun c a b => Coordinate.smooth_christoffel basisVec3 hOpen3 hsm_γ hdet_ne3 c a b,
    hchris3⟩

lemma section_non_ricci_flat_nhemp :
    ∃ z : Vec3, z 0 ∈ Ioo (-1 : ℝ) 1 ∧
      ∃ a b : Fin 3, ricci3 (unitSphere3Shell.sectionChartMetric3 nhempMetric5) z a b ≠ 0 := by
  let U3 : Set Vec3 := {z : Vec3 | z 0 ∈ Ioo (-1 : ℝ) 1}
  have hOpen3 : IsOpen U3 :=
    isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous
  let γ := unitSphere3Shell.sectionChartMetric3 nhempMetric5
  let G3Table : ℝ → Fin 3 → Fin 3 → Fin 3 → ℝ := fun y c a b =>
    nhempBeltChrisTable5 0 y (spatialIdx5 c) (spatialIdx5 a) (spatialIdx5 b)
  have hs0 : spatialIdx5 0 = 2 := rfl
  have hs1 : spatialIdx5 1 = 3 := rfl
  have hs2 : spatialIdx5 2 = 4 := rfl
  obtain ⟨hsm_Γ3, hchris3⟩ := sectionChartMetric3_nhemp_christoffel3
  let z0 : Vec3 := mkVec3 0 0 0
  have hz0 : z0 ∈ U3 := by change (0 : ℝ) ∈ Ioo (-1 : ℝ) 1; norm_num
  refine ⟨z0, hz0, 1, 1, ?_⟩
  have hd3_at : ∀ (d c a b : Fin 3),
      HasDerivAt (fun t : ℝ => christoffel3 γ (z0 + t • basisVec3 d) c a b)
        (pderiv3 d (fun z => christoffel3 γ z c a b) z0) 0 := by
    intro d c a b
    have hdf : DifferentiableAt ℝ (fun z => christoffel3 γ z c a b) (z0 + (0 : ℝ) • basisVec3 d) := by
      simpa using ((hsm_Γ3 c a b).contDiffAt (hOpen3.mem_nhds hz0)).differentiableAt (by simp)
    have hγ3 : HasDerivAt (fun t : ℝ => z0 + t • basisVec3 d) (basisVec3 d) 0 := by
      have h1 := (hasDerivAt_id (0 : ℝ)).smul_const (basisVec3 d)
      rw [one_smul] at h1; simpa using h1.const_add z0
    convert hdf.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hγ3 using 1
    · ext t; rfl
    · simp [pderiv3, Coordinate.partialAlong]
  have hd_0_011 : pderiv3 0 (fun z => christoffel3 γ z 0 1 1) z0 = -1 := by
    have hd1 := hd3_at 0 0 1 1
    have hcont3 : Continuous fun t : ℝ => z0 + t • basisVec3 0 :=
      continuous_const.add (continuous_id.smul continuous_const)
    have ht_mem : {t : ℝ | z0 + t • basisVec3 0 ∈ U3} ∈ 𝓝 (0 : ℝ) :=
      hcont3.continuousAt.preimage_mem_nhds (by simpa using hOpen3.mem_nhds hz0)
    have hev : (fun t : ℝ => christoffel3 γ (z0 + t • basisVec3 0) 0 1 1) =ᶠ[𝓝 0]
        fun t => -(1 - t ^ 2) * (t + 2) := by
      filter_upwards [ht_mem] with t ht
      rw [hchris3 _ ht]
      simp [hs0, hs1, nhempBeltChrisTable5, z0, mkVec3, basisVec3, EuclideanSpace.single]
    have hpoly : HasDerivAt (fun t : ℝ => -(1 - t ^ 2) * (t + 2)) (-1) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => 1 - t ^ 2) 0 0 := by
        simpa using hasDerivAt_sub_sq_shift 1 0
      have h2 : HasDerivAt (fun t : ℝ => t + 2) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).add_const 2
      convert h1.neg.mul h2 using 1
      norm_num
    exact hd1.unique (hpoly.congr_of_eventuallyEq hev)
  have hd_const : ∀ (d : Fin 3), (d = 1 ∨ d = 2) → ∀ (c a b : Fin 3),
      pderiv3 d (fun z => christoffel3 γ z c a b) z0 = 0 := by
    intro d hd c a b
    have hd1 := hd3_at d c a b
    have hcont3 : Continuous fun t : ℝ => z0 + t • basisVec3 d :=
      continuous_const.add (continuous_id.smul continuous_const)
    have ht_mem : {t : ℝ | z0 + t • basisVec3 d ∈ U3} ∈ 𝓝 (0 : ℝ) :=
      hcont3.continuousAt.preimage_mem_nhds (by simpa using hOpen3.mem_nhds hz0)
    have hev : (fun t : ℝ => christoffel3 γ (z0 + t • basisVec3 d) c a b) =ᶠ[𝓝 0]
        fun _ => G3Table 0 c a b := by
      filter_upwards [ht_mem] with t ht
      rw [hchris3 _ ht]
      congr 1
      rcases hd with rfl | rfl <;>
        simp [z0, mkVec3, WithLp.equiv_symm_apply, basisVec3, EuclideanSpace.single]
    exact hd1.unique ((hasDerivAt_const 0 _).congr_of_eventuallyEq hev)
  have hchris3_z0 : ∀ c a b : Fin 3, christoffel3 γ z0 c a b = G3Table 0 c a b :=
    hchris3 z0 hz0
  have hric : ricci3 γ z0 1 1 =
      (∑ c : Fin 3, pderiv3 c (fun z => christoffel3 γ z c 1 1) z0) -
      (∑ c : Fin 3, pderiv3 1 (fun z => christoffel3 γ z c c 1) z0) +
      (∑ c : Fin 3, ∑ lam : Fin 3, christoffel3 γ z0 c c lam * christoffel3 γ z0 lam 1 1) -
      (∑ c : Fin 3, ∑ lam : Fin 3, christoffel3 γ z0 c 1 lam * christoffel3 γ z0 lam c 1) := by
    unfold ricci3 Coordinate.ricci riemann3 Coordinate.riemann
    simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    ring
  have hs_div : (∑ c : Fin 3, pderiv3 c (fun z => christoffel3 γ z c 1 1) z0) = -1 := by
    rw [Fin.sum_univ_three, hd_0_011,
      hd_const 1 (Or.inl rfl) 1 1 1, hd_const 2 (Or.inr rfl) 2 1 1]
    norm_num
  have hs_tr : (∑ c : Fin 3, pderiv3 1 (fun z => christoffel3 γ z c c 1) z0) = 0 := by
    rw [Fin.sum_univ_three, hd_const 1 (Or.inl rfl) 0 0 1,
      hd_const 1 (Or.inl rfl) 1 1 1, hd_const 1 (Or.inl rfl) 2 2 1]
    norm_num
  change ricci3 γ z0 1 1 ≠ 0
  rw [hric, hs_div, hs_tr]
  simp only [Fin.sum_univ_three, hchris3_z0]
  dsimp only [G3Table]
  rw [hs0, hs1, hs2]
  simp only [nhempBeltChrisTable5, Matrix.of_apply, Matrix.cons_val, Fin.isValue]
  norm_num

lemma bilinForm5_rotT2_5_nhempMetric5 (ψ₁ ψ₂ : ℝ) (z u v : Vec5) :
    bilinForm5 (nhempMetric5 (rotT2_5 ψ₁ ψ₂ z)) (rotT2_5 ψ₁ ψ₂ u) (rotT2_5 ψ₁ ψ₂ v) =
      bilinForm5 (nhempMetric5 z) u v := by
  have hjac : jacobianMat5 (rotT2_5 ψ₁ ψ₂) z =
      !![1, 0, 0, 0, 0;
         0, Real.cos ψ₁, -Real.sin ψ₁, 0, 0;
         0, Real.sin ψ₁, Real.cos ψ₁, 0, 0;
         0, 0, 0, Real.cos ψ₂, -Real.sin ψ₂;
         0, 0, 0, Real.sin ψ₂, Real.cos ψ₂] := by
    have h := jacobianMat5_rotT2_5_eq ψ₁ ψ₂ 1 z
    simpa [mul_one] using h
  have hmul : ∀ w : Vec5, ∀ σ : Fin 5,
      rotT2_5 ψ₁ ψ₂ w σ = ∑ α : Fin 5, jacobianMat5 (rotT2_5 ψ₁ ψ₂) z σ α * w α := by
    intro w σ
    rw [hjac, Fin.sum_univ_five]
    rcases fin5_cases σ with rfl | rfl | rfl | rfl | rfl <;>
      simp [rotT2_5, rotT2_4, embed4_5, proj4, mkVec5, mkVec4] <;> ring
  calc
    bilinForm5 (nhempMetric5 (rotT2_5 ψ₁ ψ₂ z)) (rotT2_5 ψ₁ ψ₂ u) (rotT2_5 ψ₁ ψ₂ v) =
        bilinForm5 (pullbackSym2_5 (rotT2_5 ψ₁ ψ₂) nhempMetric5 z) u v := by
      unfold bilinForm5 pullbackSym2_5
      simp_rw [Coordinate.pullback_entry, hmul u, hmul v, Fin.sum_univ_five]
      ring
    _ = bilinForm5 (nhempMetric5 z) u v := by rw [pullbackSym2_5_rotT2_5_nhempMetric5]

/-- **Full `FiveDimDegenerateHorizonCollarData` Satisfiability Witness**:
for every nonzero angular-velocity pair `(Ω₁, Ω₂) ∈ ℝ² \ {(0, 0)}` (both rational resonances and
arbitrary irrational ratios), `(unitSphere3Shell, nhempMetric5, Ω₁, Ω₂)` satisfies all 14 fields of
`FiveDimDegenerateHorizonCollarData`. -/
theorem extremalMyersPerryCollar_horizonData {Ω₁ Ω₂ : ℝ} (hΩ : Ω₁ ≠ 0 ∨ Ω₂ ≠ 0) :
    FiveDimDegenerateHorizonCollarData unitSphere3Shell nhempMetric5 Ω₁ Ω₂ where
  vacuum := satisfiesEinsteinVacuum5_nhempMetric5
  nonzero_angular_velocity := hΩ
  killing_T := isKillingField5_stationaryGen5_nhempMetric5 Ω₁ Ω₂
  gaussian_null_gauge := by
    intro x hx V
    have hρ_pos : 0 < rho4 (proj4 x) := rho4_pos_of_mem hx
    have hρ2_pos : 0 < rhoSq4 (proj4 x) := rhoSq4_pos_of_mem hx
    have hρ_sq : (rho4 (proj4 x)) ^ 2 = rhoSq4 (proj4 x) := rho4_sq_of_mem hx
    have hrad : unitSphere3Shell.radialDir5 x =
        mkVec5 0 ((proj4 x) 0 / rho4 (proj4 x)) ((proj4 x) 1 / rho4 (proj4 x))
          ((proj4 x) 2 / rho4 (proj4 x)) ((proj4 x) 3 / rho4 (proj4 x)) := by
      unfold CompactT2HorizonShell3.radialDir5 CompactT2HorizonShell3.gradR4
      ext μ
      rcases fin5_cases μ with rfl | rfl | rfl | rfl | rfl
      · simp [embed4_5, mkVec5]
      all_goals
        simp only [embed4_5, mkVec5, WithLp.equiv_symm_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
        exact pderiv4_sphere3RadFn hx _
    rw [bilinForm5_nhempMetric5, hrad]
    have hdru : (∑ μ : Fin 5, drCov5 x μ *
        (mkVec5 0 ((proj4 x) 0 / rho4 (proj4 x)) ((proj4 x) 1 / rho4 (proj4 x))
          ((proj4 x) 2 / rho4 (proj4 x)) ((proj4 x) 3 / rho4 (proj4 x))) μ) = 1 := by
      simp only [Fin.sum_univ_five, drCov5, mkVec5, WithLp.equiv_symm_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
      unfold rhoSq4 at hρ_sq
      field_simp [hρ_pos.ne']
      linear_combination -hρ_sq
    have hσu : (∑ μ : Fin 5, hopfCov5 x μ *
        (mkVec5 0 ((proj4 x) 0 / rho4 (proj4 x)) ((proj4 x) 1 / rho4 (proj4 x))
          ((proj4 x) 2 / rho4 (proj4 x)) ((proj4 x) 3 / rho4 (proj4 x))) μ) = 0 := by
      simp only [Fin.sum_univ_five, hopfCov5, mkVec5, WithLp.equiv_symm_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
      ring
    dsimp only
    rw [hdru, hσu]
    simp only [Fin.sum_univ_five, drCov5, mkVec5, WithLp.equiv_symm_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
    field_simp [hρ2_pos.ne']
    ring
  horizon_generator_null := by
    intro x hx
    unfold quadForm5
    rw [bilinForm5_nhempMetric5]
    have hr0 : sphere3RadFn (proj4 x) = 0 := hx.2
    dsimp only
    rw [hr0]
    simp [horizonNullGen5, basisVec5, EuclideanSpace.single, drCov5, hopfCov5]
  horizon_null_normal := by
    intro x hx V hV0 htan
    have hρ_pos : 0 < rho4 (proj4 x) := rho4_pos_of_mem hx.1
    have hr0 : sphere3RadFn (proj4 x) = 0 := hx.2
    have hdrv : (∑ ν : Fin 5, drCov5 x ν * V ν) = 0 := by
      dsimp only [CompactT2HorizonShell3.gradR4, unitSphere3Shell] at htan
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_four,
        WithLp.equiv_symm_apply] at htan
      rw [pderiv4_sphere3RadFn hx.1 0, pderiv4_sphere3RadFn hx.1 1,
          pderiv4_sphere3RadFn hx.1 2, pderiv4_sphere3RadFn hx.1 3] at htan
      simp only [proj4, mkVec4, WithLp.equiv_symm_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Fin.isValue] at htan
      simp only [Fin.sum_univ_five, drCov5, proj4, mkVec4, WithLp.equiv_symm_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
      linarith
    rw [bilinForm5_nhempMetric5]
    dsimp only
    rw [hr0, hdrv, hV0]
    simp [horizonNullGen5, basisVec5, EuclideanSpace.single, drCov5, hopfCov5]
  section_spacelike := by
    intro q hq w htan hw_ne
    have hρ1 : rho4 q = 1 := by
      have h0 : sphere3RadFn q = 0 := hq.2; unfold sphere3RadFn at h0; linarith
    have hρ2_1 : rhoSq4 q = 1 := by rw [← rho4_sq_of_mem hq.1, hρ1, one_pow]
    have hproj : proj4 (embed4_5 0 q) = q := proj4_embed4_5 0 q
    have hdru : (∑ μ : Fin 5, drCov5 (embed4_5 0 q) μ * (embed4_5 0 w) μ) = 0 := by
      dsimp only [CompactT2HorizonShell3.gradR4, unitSphere3Shell] at htan
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_four,
        WithLp.equiv_symm_apply] at htan
      rw [pderiv4_sphere3RadFn hq.1 0, pderiv4_sphere3RadFn hq.1 1,
          pderiv4_sphere3RadFn hq.1 2, pderiv4_sphere3RadFn hq.1 3, hρ1] at htan
      rw [Fin.sum_univ_five]; dsimp only [drCov5]
      rw [hproj, hρ1]
      simp only [embed4_5, mkVec5, WithLp.equiv_symm_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
      linarith
    unfold quadForm5
    rw [bilinForm5_nhempMetric5]
    dsimp only
    rw [hproj, hρ2_1, hdru]
    have hu0 : (embed4_5 0 w) 0 = 0 := rfl
    rw [hu0]
    have hw_pos : 0 < w 0 * w 0 + w 1 * w 1 + w 2 * w 2 + w 3 * w 3 := by
      by_contra hle
      push Not at hle
      have hw0 : w 0 = 0 := sq_eq_zero_iff.mp (le_antisymm (by nlinarith [sq_nonneg (w 1), sq_nonneg (w 2), sq_nonneg (w 3)]) (sq_nonneg (w 0)))
      have hw1 : w 1 = 0 := sq_eq_zero_iff.mp (le_antisymm (by nlinarith [sq_nonneg (w 0), sq_nonneg (w 2), sq_nonneg (w 3)]) (sq_nonneg (w 1)))
      have hw2 : w 2 = 0 := sq_eq_zero_iff.mp (le_antisymm (by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 3)]) (sq_nonneg (w 2)))
      have hw3 : w 3 = 0 := sq_eq_zero_iff.mp (le_antisymm (by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2)]) (sq_nonneg (w 3)))
      apply hw_ne
      ext i; fin_cases i <;> simp [hw0, hw1, hw2, hw3]
    have hsp : (embed4_5 0 w) 1 * (embed4_5 0 w) 1 + (embed4_5 0 w) 2 * (embed4_5 0 w) 2 +
        (embed4_5 0 w) 3 * (embed4_5 0 w) 3 + (embed4_5 0 w) 4 * (embed4_5 0 w) 4 =
        w 0 * w 0 + w 1 * w 1 + w 2 * w 2 + w 3 * w 3 := by
      simp [embed4_5, mkVec5]
    rw [hsp]
    set σw := ∑ μ : Fin 5, hopfCov5 (embed4_5 0 q) μ * (embed4_5 0 w) μ
    nlinarith [sq_nonneg σw]
  non_expanding := by
    intro x hx w₁ w₂ _ _
    let f : Vec5 → ℝ := fun z => bilinForm5 (nhempMetric5 z) (embed4_5 0 w₁) (embed4_5 0 w₂)
    have hsm : ContDiffOn ℝ (⊤ : ℕ∞) f unitSphere3Shell.collarDomain5 := by
      unfold f bilinForm5
      exact ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ =>
        ((contDiffOn_nhempMetric5 μ ν).mul contDiffOn_const).mul contDiffOn_const
    have hd1 := hasDerivAt_along_basis5 isOpen_unitSphere3CollarDomain5 hsm hx.1 0
    have hfn : (fun t : ℝ => f (x + t • basisVec5 0)) = fun _ => f x := by
      ext t
      have hp : proj4 (x + t • basisVec5 0) = proj4 x := by
        ext i; fin_cases i <;> simp [proj4, mkVec4, basisVec5, EuclideanSpace.single]
      dsimp [f]; unfold bilinForm5
      simp only [nhempMetric5, drCov5, hopfCov5, hp]
    rw [hfn] at hd1
    exact hd1.unique (hasDerivAt_const 0 _)
  section_metric_torus_invariant := by
    intro q _ ψ₁ ψ₂ w₁ w₂ _ _
    have hz : embed4_5 0 (rotT2_4 ψ₁ ψ₂ q) = rotT2_5 ψ₁ ψ₂ (embed4_5 0 q) := by
      simp [rotT2_5, proj4_embed4_5]
    have hw1 : embed4_5 0 (rotT2_4 ψ₁ ψ₂ w₁) = rotT2_5 ψ₁ ψ₂ (embed4_5 0 w₁) := by
      simp [rotT2_5, proj4_embed4_5]
    have hw2 : embed4_5 0 (rotT2_4 ψ₁ ψ₂ w₂) = rotT2_5 ψ₁ ψ₂ (embed4_5 0 w₂) := by
      simp [rotT2_5, proj4_embed4_5]
    rw [hz, hw1, hw2, bilinForm5_rotT2_5_nhempMetric5]
  section_meridian_orth := by
    intro y hy θ₁ θ₂
    let w5 : Vec5 := mkVec5 0 0 y θ₁ θ₂
    have hw5 : w5 ∈ collarBeltBox5 unitSphere3Shell :=
      ⟨by change (0 : ℝ) ∈ Ioo (-(1 / 2 : ℝ)) (1 / 2); norm_num, hy⟩
    have hw5_1 : w5 1 = 0 := rfl
    have hFw5 : collarBeltChart5 unitSphere3Shell w5 =
        embed4_5 0 (unitSphere3Shell.chart y θ₁ θ₂) := by
      simp [collarBeltChart5, w5, mkVec5]
    obtain ⟨hZ1, hZ2⟩ := chart_pderiv3_one_two_eq_torusGen unitSphere3Shell hy θ₁ θ₂ 0
    have hc2 := colJ5_collarBeltChart5_horizon_spatial unitSphere3Shell hw5 hw5_1 0
    have hc3 := colJ5_collarBeltChart5_horizon_spatial unitSphere3Shell hw5 hw5_1 1
    have hc4 := colJ5_collarBeltChart5_horizon_spatial unitSphere3Shell hw5 hw5_1 2
    simp only [w5, mkVec5_apply_two, mkVec5_apply_three, mkVec5_apply_four] at hc2 hc3 hc4
    rw [hZ1] at hc3
    rw [hZ2] at hc4
    have hdy5 : embed4_5 0 (unitSphere3Shell.chartDy y θ₁ θ₂) =
        colJ5 (collarBeltChart5 unitSphere3Shell) w5 (spatialIdx5 0) := hc2.symm
    have hpb := pullbackSym2_5_collarBeltChart5_nhempMetric5 hw5
    have hbilin : ∀ a b : Fin 3,
        bilinForm5 (nhempMetric5 (embed4_5 0 (unitSphere3Shell.chart y θ₁ θ₂)))
          (colJ5 (collarBeltChart5 unitSphere3Shell) w5 (spatialIdx5 a))
          (colJ5 (collarBeltChart5 unitSphere3Shell) w5 (spatialIdx5 b)) =
        nhempBeltMetric5 w5 (spatialIdx5 a) (spatialIdx5 b) := by
      intro a b
      rw [← hFw5, ← hpb]
      unfold pullbackSym2_5 bilinForm5 colJ5
      rw [Coordinate.pullback_entry]
      simp [WithLp.equiv_symm_apply]
    dsimp only
    rw [hdy5, ← hc3, ← hc4, hbilin 0 1, hbilin 0 2]
    simp [nhempBeltMetric5, spatialIdx5]
  horizon_twist_torus_invariant := by
    intro q hq ψ₁ ψ₂ w _
    let x := embed4_5 0 q
    let x' := embed4_5 0 (rotT2_4 ψ₁ ψ₂ q)
    have hx : x ∈ unitSphere3Shell.collarDomain5 := by simpa [x, CompactT2HorizonShell3.collarDomain5, proj4_embed4_5] using hq.1
    have hx' : x' ∈ unitSphere3Shell.collarDomain5 := by
      simpa [x', CompactT2HorizonShell3.collarDomain5, proj4_embed4_5] using
        unitSphere3Shell.rot_invariant_shell ψ₁ ψ₂ hq.1
    let f : Vec5 → ℝ := fun z => bilinForm5 (nhempMetric5 z) (horizonNullGen5 z) (embed4_5 0 w)
    let f' : Vec5 → ℝ := fun z =>
      bilinForm5 (nhempMetric5 z) (horizonNullGen5 z) (embed4_5 0 (rotT2_4 ψ₁ ψ₂ w))
    have hsm_f : ContDiffOn ℝ (⊤ : ℕ∞) f unitSphere3Shell.collarDomain5 := by
      unfold f bilinForm5 horizonNullGen5
      exact ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ =>
        ((contDiffOn_nhempMetric5 μ ν).mul contDiffOn_const).mul contDiffOn_const
    have hsm_f' : ContDiffOn ℝ (⊤ : ℕ∞) f' unitSphere3Shell.collarDomain5 := by
      unfold f' bilinForm5 horizonNullGen5
      exact ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ =>
        ((contDiffOn_nhempMetric5 μ ν).mul contDiffOn_const).mul contDiffOn_const
    have hdf : HasDerivAt (fun t : ℝ => f (x + t • unitSphere3Shell.radialDir5 x))
        (∑ μ : Fin 5, unitSphere3Shell.radialDir5 x μ * pderiv5 μ f x) 0 := by
      have hd_at : DifferentiableAt ℝ f (x + (0 : ℝ) • unitSphere3Shell.radialDir5 x) := by
        simpa using (hsm_f.contDiffAt (isOpen_unitSphere3CollarDomain5.mem_nhds hx)).differentiableAt (by simp)
      have hγ : HasDerivAt (fun t : ℝ => x + t • unitSphere3Shell.radialDir5 x)
          (unitSphere3Shell.radialDir5 x) 0 := by
        have h1 := (hasDerivAt_id (0 : ℝ)).smul_const (unitSphere3Shell.radialDir5 x)
        rw [one_smul] at h1; simpa using h1.const_add x
      simpa [zero_smul, add_zero] using hasDerivAt_comp_vec5 hd_at hγ
    have hdf' : HasDerivAt (fun t : ℝ => f' (x' + t • unitSphere3Shell.radialDir5 x'))
        (∑ μ : Fin 5, unitSphere3Shell.radialDir5 x' μ * pderiv5 μ f' x') 0 := by
      have hd_at : DifferentiableAt ℝ f' (x' + (0 : ℝ) • unitSphere3Shell.radialDir5 x') := by
        simpa using (hsm_f'.contDiffAt (isOpen_unitSphere3CollarDomain5.mem_nhds hx')).differentiableAt (by simp)
      have hγ : HasDerivAt (fun t : ℝ => x' + t • unitSphere3Shell.radialDir5 x')
          (unitSphere3Shell.radialDir5 x') 0 := by
        have h1 := (hasDerivAt_id (0 : ℝ)).smul_const (unitSphere3Shell.radialDir5 x')
        rw [one_smul] at h1; simpa using h1.const_add x'
      simpa [zero_smul, add_zero] using hasDerivAt_comp_vec5 hd_at hγ
    have hray_eq : (fun t : ℝ => f' (x' + t • unitSphere3Shell.radialDir5 x')) =
        (fun t : ℝ => f (x + t • unitSphere3Shell.radialDir5 x)) := by
      ext t
      have hrad_rot : unitSphere3Shell.radialDir5 x' =
          rotT2_5 ψ₁ ψ₂ (unitSphere3Shell.radialDir5 x) := by
        unfold CompactT2HorizonShell3.radialDir5
        dsimp only [x, x', rotT2_5]
        rw [proj4_embed4_5, proj4_embed4_5, proj4_embed4_5,
          unitSphere3Shell.gradR4_rotT2_4 ψ₁ ψ₂ hq.1]
        simp [embed4_5, mkVec5]
      have hpt_rot : x' + t • unitSphere3Shell.radialDir5 x' =
          rotT2_5 ψ₁ ψ₂ (x + t • unitSphere3Shell.radialDir5 x) := by
        rw [hrad_rot]
        ext μ; rcases fin5_cases μ with rfl | rfl | rfl | rfl | rfl <;>
          simp [x, x', rotT2_5, rotT2_4, embed4_5, proj4, mkVec5, mkVec4,
            CompactT2HorizonShell3.radialDir5] <;> ring
      have hK_rot : horizonNullGen5 (x' + t • unitSphere3Shell.radialDir5 x') =
          rotT2_5 ψ₁ ψ₂ (horizonNullGen5 (x + t • unitSphere3Shell.radialDir5 x)) := by
        ext μ; rcases fin5_cases μ with rfl | rfl | rfl | rfl | rfl <;>
          simp [horizonNullGen5, rotT2_5, rotT2_4, embed4_5, proj4, mkVec5, mkVec4,
            basisVec5, EuclideanSpace.single]
      have hw_rot : embed4_5 0 (rotT2_4 ψ₁ ψ₂ w) = rotT2_5 ψ₁ ψ₂ (embed4_5 0 w) := by
        simp [rotT2_5, proj4_embed4_5]
      dsimp [f, f']
      rw [hK_rot, hpt_rot, hw_rot, bilinForm5_rotT2_5_nhempMetric5]
    rw [hray_eq] at hdf'
    unfold CompactT2HorizonShell3.horizonTwistForm5
    change -(∑ μ : Fin 5, unitSphere3Shell.radialDir5 x' μ * pderiv5 μ f' x') =
      -(∑ μ : Fin 5, unitSphere3Shell.radialDir5 x μ * pderiv5 μ f x)
    rw [hdf'.unique hdf]
  section_non_ricci_flat := section_non_ricci_flat_nhemp
  zero_mean_surface_gravity := by
    have hα0 : ∀ y ∈ Icc (-1 : ℝ) 1, ∀ θ₁ θ₂ : ℝ,
        unitSphere3Shell.horizonSurfaceGravity5 nhempMetric5
          (embed4_5 0 (unitSphere3Shell.chart y θ₁ θ₂)) = 0 := by
      intro y hy θ₁ θ₂
      let x := embed4_5 0 (unitSphere3Shell.chart y θ₁ θ₂)
      have hsec := unitSphere3Shell.chart_mem_section y hy θ₁ θ₂
      have hx_dom : x ∈ unitSphere3Shell.collarDomain5 := by
        simpa [x, CompactT2HorizonShell3.collarDomain5, proj4_embed4_5] using hsec.1
      have hr0 : sphere3RadFn (proj4 x) = 0 := by
        simpa [x, proj4_embed4_5, unitSphere3Shell] using hsec.2
      have hg00 : ∀ z : Vec5, nhempMetric5 z 0 0 = 4 * (sphere3RadFn (proj4 z)) ^ 2 := by
        intro z; simp [nhempMetric5, duCov5, drCov5, hopfCov5, spDelta5]
      have hsm_r : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Vec5 => sphere3RadFn (proj4 z))
          unitSphere3Shell.collarDomain5 :=
        contDiffOn_sphere3RadFn.comp contDiff_proj4.contDiffOn fun _ h => h
      have hp0 : ∀ μ : Fin 5, pderiv5 μ (fun z => nhempMetric5 z 0 0) x = 0 := by
        intro μ
        simp_rw [hg00]
        have hd_r := hasDerivAt_along_basis5 isOpen_unitSphere3CollarDomain5 hsm_r hx_dom μ
        have hd_g := hasDerivAt_along_basis5 isOpen_unitSphere3CollarDomain5
          ((contDiffOn_const (c := (4 : ℝ))).mul (hsm_r.pow 2)) hx_dom μ
        have hd_g2 := (hd_r.pow 2).const_mul 4
        have heq := hd_g.unique hd_g2
        rw [heq]; simp [hr0]
      unfold CompactT2HorizonShell3.horizonSurfaceGravity5
      dsimp only [x] at hp0
      simp [hp0]
    unfold CompactT2HorizonShell3.totalSurfaceGravityIntegral5
    have hint : ∀ y ∈ Set.uIcc (-1 : ℝ) 1,
        (∫ θ₁ in (0 : ℝ)..(2 * Real.pi),
          ∫ θ₂ in (0 : ℝ)..(2 * Real.pi),
            unitSphere3Shell.horizonSurfaceGravity5 nhempMetric5
              (embed4_5 0 (unitSphere3Shell.chart y θ₁ θ₂)) *
            unitSphere3Shell.sectionVolDensity4 nhempMetric5
              (embed4_5 0 (unitSphere3Shell.chart y θ₁ θ₂)) *
            unitSphere3Shell.surfJac y) = 0 := by
      intro y hy
      rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hy
      simp_rw [hα0 y hy, zero_mul, intervalIntegral.integral_zero]
    rw [intervalIntegral.integral_congr hint, intervalIntegral.integral_zero]

/-- Explicit irrational-ratio (`(Ω₁, Ω₂) = (1, √2)`) non-vacuity witness for
`FiveDimDegenerateHorizonCollarData`. -/
theorem fiveDimDegenerateHorizonCollarData_nonempty :
    ∃ (S : CompactT2HorizonShell3) (g : Sym2Field5) (Ω₁ Ω₂ : ℝ),
      Ω₁ ≠ 0 ∧ Irrational (Ω₂ / Ω₁) ∧
      FiveDimDegenerateHorizonCollarData S g Ω₁ Ω₂ :=
  ⟨unitSphere3Shell, nhempMetric5, 1, Real.sqrt 2, one_ne_zero,
   by simpa using irrational_sqrt_two,
   extremalMyersPerryCollar_horizonData (Or.inl one_ne_zero)⟩

/-- Selected exit predicates for arbitrary nonzero angular-velocity pairs via
`hawking_rigidity_conclusion_of_killing_K`: a rational one-circle alternative
and conditional irrational two-circle conclusions. This theorem does not
state all the joint faithfulness, commutation, or other clauses of Claim 2.
The separate joint-premise witness and the complete Claim 2 theorem have
their own exact types. -/
theorem extremalMyersPerryCollar_hawking_rigidity_conclusion
    {Ω₁ Ω₂ : ℝ} (hΩ : Ω₁ ≠ 0 ∨ Ω₂ ≠ 0) :
    ∃ U : Set Vec5,
      U ⊆ unitSphere3Shell.collarDomain5 ∧
      unitSphere3Shell.horizonSet5 ⊆ U ∧
      (∀ ψ₁ ψ₂ : ℝ, MapsTo (rotT2_5 ψ₁ ψ₂) U U) ∧
      IsDegenerateKillingHorizon5 nhempMetric5 horizonNullGen5 U unitSphere3Shell.horizonSet5 ∧
      (∃ (Z : VecField5) (ΦZ : ℝ → Vec5 → Vec5),
        IsEffectivePeriodicKillingFlow5 nhempMetric5
          (stationaryGen5 Ω₁ Ω₂) (stationaryFlow5 Ω₁ Ω₂) Z ΦZ U unitSphere3Shell.horizonSet5 ∧
        ∀ x ∈ U, lieBracket5 horizonNullGen5 Z x = 0) ∧
      (¬ (Ω₁ ≠ 0 ∧ Irrational (Ω₂ / Ω₁)) →
        ∃ (Z : VecField5) (ΦZ : ℝ → Vec5 → Vec5) (ω₀ : ℝ),
          ω₀ ≠ 0 ∧
          IsEffectivePeriodicKillingFlow5 nhempMetric5
            (stationaryGen5 Ω₁ Ω₂) (stationaryFlow5 Ω₁ Ω₂) Z ΦZ U unitSphere3Shell.horizonSet5 ∧
          ∀ x ∈ U, horizonNullGen5 x = stationaryGen5 Ω₁ Ω₂ x - ω₀ • Z x) ∧
      (Ω₁ ≠ 0 → Irrational (Ω₂ / Ω₁) →
        IsEffectivePeriodicKillingFlow5 nhempMetric5
          (stationaryGen5 Ω₁ Ω₂) (stationaryFlow5 Ω₁ Ω₂)
          torusGen1_5 (fun θ => rotT2_5 θ 0) U unitSphere3Shell.horizonSet5 ∧
        IsEffectivePeriodicKillingFlow5 nhempMetric5
          (stationaryGen5 Ω₁ Ω₂) (stationaryFlow5 Ω₁ Ω₂)
          torusGen2_5 (fun θ => rotT2_5 0 θ) U unitSphere3Shell.horizonSet5 ∧
        ∀ x ∈ U,
          horizonNullGen5 x =
            stationaryGen5 Ω₁ Ω₂ x - Ω₁ • torusGen1_5 x - Ω₂ • torusGen2_5 x) := by
  refine hawking_rigidity_conclusion_of_killing_K
    (extremalMyersPerryCollar_horizonData hΩ)
    unitSphere3Shell.hr₀ (le_refl unitSphere3Shell.r₀) ?_
  intro x hx μ ν
  exact isKillingField5_horizonNullGen5_nhempMetric5 x hx.1 μ ν

/-! ### 8. Entry-Data and Joint Claim 2 Satisfiability Witnesses -/

/-- Unadapted entry-data witness `FiveDimUnadaptedDegenerateHorizonData` on
`(unitSphere3Shell, nhempMetric5, Ω₁, Ω₂)` for every `(Ω₁, Ω₂) ≠ (0, 0)`. -/
theorem extremalMyersPerryCollar_unadaptedData
    {Ω₁ Ω₂ : ℝ} (hΩ : Ω₁ ≠ 0 ∨ Ω₂ ≠ 0) :
    FiveDimUnadaptedDegenerateHorizonData unitSphere3Shell nhempMetric5 Ω₁ Ω₂ := by
  have D := extremalMyersPerryCollar_horizonData hΩ
  exact
    { vacuum := D.vacuum
      nonzero_angular_velocity := D.nonzero_angular_velocity
      killing_T := D.killing_T
      gaussian_null_gauge := D.gaussian_null_gauge
      horizon_generator_null := D.horizon_generator_null
      horizon_null_normal := D.horizon_null_normal
      section_spacelike := D.section_spacelike
      non_expanding := D.non_expanding
      zero_mean_surface_gravity := D.zero_mean_surface_gravity }

lemma jacobianMat5_id_eq_one (x : Vec5) :
    jacobianMat5 (id : Vec5 → Vec5) x = 1 := by
  ext μ ν
  unfold jacobianMat5 Coordinate.jacobian Coordinate.partialAlong
  have hfn : (fun z : Vec5 => proj5CLM μ (id z)) = fun z => proj5CLM μ z := rfl
  rw [hfn, (proj5CLM μ).fderiv]
  simp [proj5CLM, basisVec5, EuclideanSpace.single, Matrix.one_apply]

lemma pullbackSym2_5_id_eq (g : Sym2Field5) :
    pullbackSym2_5 (id : Vec5 → Vec5) g = g := by
  funext x
  unfold pullbackSym2_5
  rw [jacobianMat5_id_eq_one x, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
  rfl

lemma unitSphere3Shell_subcollarSet5_r0 :
    unitSphere3Shell.subcollarSet5 unitSphere3Shell.r₀ = unitSphere3Shell.collarDomain5 := by
  ext x
  exact ⟨fun h => h.1, fun hx => ⟨hx, unitSphere3Shell.r_bounds (proj4 x) hx⟩⟩

/-- Identity-reslicing witness certifying `IsAdaptedGaussianNullReslicing5` on
`(unitSphere3Shell, nhempMetric5, Ω₁, Ω₂)` for every `(Ω₁, Ω₂) ≠ (0, 0)`. -/
theorem extremalMyersPerryCollar_adaptedReslicing
    {Ω₁ Ω₂ : ℝ} (hΩ : Ω₁ ≠ 0 ∨ Ω₂ ≠ 0) :
    IsAdaptedGaussianNullReslicing5 unitSphere3Shell nhempMetric5 Ω₁ Ω₂
      unitSphere3Shell.r₀ unitSphere3Shell.collarDomain5 id id := by
  have D := extremalMyersPerryCollar_horizonData hΩ
  have hsub := unitSphere3Shell_subcollarSet5_r0
  have hpb : pullbackSym2_5 (id : Vec5 → Vec5) nhempMetric5 = nhempMetric5 :=
    pullbackSym2_5_id_eq nhempMetric5
  refine
    { hr₁_pos := unitSphere3Shell.hr₀
      hr₁_le := le_refl _
      isOpen_target := isOpen_unitSphere3CollarDomain5
      target_subset := Subset.rfl
      horizon_subset_target := fun _ hx => hx.1
      smooth_Φ := contDiff_id.contDiffOn
      smooth_Ψ := contDiff_id.contDiffOn
      mapsTo_Φ := by rw [hsub]; exact fun _ hx => hx
      mapsTo_Ψ := by rw [hsub]; exact fun _ hx => hx
      left_inv := fun _ _ => rfl
      right_inv := fun _ _ => rfl
      horizon_mapsTo_Φ := fun _ hx => hx
      horizon_mapsTo_Ψ := fun _ hx => hx
      horizon_generator_fixing := fun _ _ => rfl
      horizon_generator_pos_scale := by
        intro x _
        unfold pderiv5 Coordinate.partialAlong
        have hfn : (fun z : Vec5 => (id z : Vec5) 0) = fun z => proj5CLM 0 z := rfl
        rw [hfn, (proj5CLM 0).fderiv]
        simp [proj5CLM, basisVec5, EuclideanSpace.single]
      stationary_equivariant := fun _ _ _ => rfl
      adapted_vacuum := by rw [hpb, hsub]; exact D.vacuum
      adapted_killing_T := by rw [hpb, hsub]; exact D.killing_T
      adapted_gaussian_null_gauge := by rw [hpb, hsub]; exact D.gaussian_null_gauge
      adapted_generator_null := by rw [hpb]; exact D.horizon_generator_null
      adapted_null_normal := by rw [hpb]; exact D.horizon_null_normal
      adapted_section_spacelike := by rw [hpb]; exact D.section_spacelike
      adapted_non_expanding := by rw [hpb]; exact D.non_expanding
      zero_horizon_surface_gravity := by
        rw [hpb]
        intro x hx
        have hrad : sphere3RadFn (proj4 x) = 0 := hx.2
        have hg00 : (fun z : Vec5 => nhempMetric5 z 0 0) =
            fun z => 4 * (sphere3RadFn (proj4 z)) ^ 2 := by
          ext z; simp [nhempMetric5, duCov5, drCov5, hopfCov5, spDelta5]
        have hsm_r : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Vec5 => sphere3RadFn (proj4 z))
            unitSphere3Shell.collarDomain5 :=
          contDiffOn_sphere3RadFn.comp contDiff_proj4.contDiffOn fun _ h => h
        have hp0 : ∀ μ : Fin 5, pderiv5 μ (fun z => nhempMetric5 z 0 0) x = 0 := by
          intro μ
          rw [hg00]
          have hd_r := hasDerivAt_along_basis5 isOpen_unitSphere3CollarDomain5 hsm_r hx.1 μ
          have hd_g := hasDerivAt_along_basis5 isOpen_unitSphere3CollarDomain5
            ((contDiffOn_const (c := (4 : ℝ))).mul (hsm_r.pow 2)) hx.1 μ
          have hd_g2 := (hd_r.pow 2).const_mul 4
          rw [hd_g.unique hd_g2]
          simp [hrad]
        unfold CompactT2HorizonShell3.horizonSurfaceGravity5
        simp [hp0] }

lemma proj4_add_smul_radialDir5 (S : CompactT2HorizonShell3) (x : Vec5) (t : ℝ) :
    proj4 (x + t • S.radialDir5 x) = proj4 x + t • S.gradR4 (proj4 x) := by
  ext i
  fin_cases i <;> simp [proj4, mkVec4, CompactT2HorizonShell3.radialDir5, embed4_5, mkVec5]

lemma radialDeriv5_sphere3RadFn_eq_one {x : Vec5} (hx : x ∈ unitSphere3Shell.collarDomain5) :
    unitSphere3Shell.radialDeriv5 (fun z => sphere3RadFn (proj4 z)) x = 1 := by
  let f : Vec5 → ℝ := fun z => sphere3RadFn (proj4 z)
  have hsm_f : ContDiffOn ℝ (⊤ : ℕ∞) f unitSphere3Shell.collarDomain5 :=
    contDiffOn_sphere3RadFn.comp contDiff_proj4.contDiffOn fun _ h => h
  have hdf : HasDerivAt (fun t : ℝ => f (x + t • unitSphere3Shell.radialDir5 x))
      (unitSphere3Shell.radialDeriv5 f x) 0 := by
    have hd_at : DifferentiableAt ℝ f (x + (0 : ℝ) • unitSphere3Shell.radialDir5 x) := by
      simpa using (hsm_f.contDiffAt (isOpen_unitSphere3CollarDomain5.mem_nhds hx)).differentiableAt (by simp)
    have hγ : HasDerivAt (fun t : ℝ => x + t • unitSphere3Shell.radialDir5 x)
        (unitSphere3Shell.radialDir5 x) 0 := by
      have h1 := (hasDerivAt_id (0 : ℝ)).smul_const (unitSphere3Shell.radialDir5 x)
      rw [one_smul] at h1; simpa using h1.const_add x
    simpa [CompactT2HorizonShell3.radialDeriv5, zero_smul, add_zero] using hasDerivAt_comp_vec5 hd_at hγ
  have hρ_pos := rho4_pos_of_mem hx
  have hρ_sq := rho4_sq_of_mem hx
  have hev : (fun t : ℝ => f (x + t • unitSphere3Shell.radialDir5 x)) =ᶠ[nhds 0]
      fun t : ℝ => sphere3RadFn (proj4 x) + t := by
    have hioo : Ioo (-rho4 (proj4 x)) (rho4 (proj4 x)) ∈ nhds (0 : ℝ) :=
      Ioo_mem_nhds (by linarith) hρ_pos
    filter_upwards [hioo] with t ht
    have hproj_t : proj4 (x + t • unitSphere3Shell.radialDir5 x) =
        ((rho4 (proj4 x) + t) / rho4 (proj4 x)) • proj4 x := by
      rw [proj4_add_smul_radialDir5]
      ext i
      simp only [CompactT2HorizonShell3.gradR4, unitSphere3Shell, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul, WithLp.equiv_symm_apply, pderiv4_sphere3RadFn hx i]
      field_simp [hρ_pos.ne']
    dsimp [f]
    rw [hproj_t]
    have hsq_t : rhoSq4 (((rho4 (proj4 x) + t) / rho4 (proj4 x)) • proj4 x) =
        (rho4 (proj4 x) + t) ^ 2 := by
      have h1 : rhoSq4 (((rho4 (proj4 x) + t) / rho4 (proj4 x)) • proj4 x) =
          ((rho4 (proj4 x) + t) / rho4 (proj4 x)) ^ 2 * rhoSq4 (proj4 x) := by
        unfold rhoSq4
        simp only [PiLp.smul_apply, smul_eq_mul]
        ring
      rw [h1, ← hρ_sq]
      field_simp [hρ_pos.ne']
    change Real.sqrt (rhoSq4 (((rho4 (proj4 x) + t) / rho4 (proj4 x)) • proj4 x)) - 1 =
      rho4 (proj4 x) - 1 + t
    rw [hsq_t, Real.sqrt_sq (by linarith [ht.1])]
    ring
  have hdf2 : HasDerivAt (fun t : ℝ => sphere3RadFn (proj4 x) + t) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add (sphere3RadFn (proj4 x))
  exact hdf.unique (hdf2.congr_of_eventuallyEq hev)

lemma horizonLapseQuad5_nhempMetric5 {q : Vec4} (hq : q ∈ unitSphere3Shell.crossSectionSet3) :
    unitSphere3Shell.horizonLapseQuad5 nhempMetric5 (embed4_5 0 q) = 4 := by
  let x := embed4_5 0 q
  have hx : x ∈ unitSphere3Shell.collarDomain5 := by
    simpa [x, CompactT2HorizonShell3.collarDomain5, proj4_embed4_5] using hq.1
  let rfn : Vec5 → ℝ := fun z => sphere3RadFn (proj4 z)
  have hsm_r : ContDiffOn ℝ (⊤ : ℕ∞) rfn unitSphere3Shell.collarDomain5 :=
    contDiffOn_sphere3RadFn.comp contDiff_proj4.contDiffOn fun _ h => h
  have hL1_eq : ∀ y ∈ unitSphere3Shell.collarDomain5,
      unitSphere3Shell.radialDeriv5 (fun z => nhempMetric5 z 0 0) y = 8 * rfn y := by
    intro y hy
    have hd_r : HasDerivAt (fun t : ℝ => rfn (y + t • unitSphere3Shell.radialDir5 y))
        (unitSphere3Shell.radialDeriv5 rfn y) 0 := by
      have hd_at : DifferentiableAt ℝ rfn (y + (0 : ℝ) • unitSphere3Shell.radialDir5 y) := by
        simpa using (hsm_r.contDiffAt (isOpen_unitSphere3CollarDomain5.mem_nhds hy)).differentiableAt (by simp)
      have hγ : HasDerivAt (fun t : ℝ => y + t • unitSphere3Shell.radialDir5 y)
          (unitSphere3Shell.radialDir5 y) 0 := by
        have h1 := (hasDerivAt_id (0 : ℝ)).smul_const (unitSphere3Shell.radialDir5 y)
        rw [one_smul] at h1; simpa using h1.const_add y
      simpa [CompactT2HorizonShell3.radialDeriv5, zero_smul, add_zero] using hasDerivAt_comp_vec5 hd_at hγ
    rw [radialDeriv5_sphere3RadFn_eq_one hy] at hd_r
    have hd_g : HasDerivAt (fun t : ℝ => nhempMetric5 (y + t • unitSphere3Shell.radialDir5 y) 0 0)
        (unitSphere3Shell.radialDeriv5 (fun z => nhempMetric5 z 0 0) y) 0 := by
      have hsm_g := contDiffOn_nhempMetric5 0 0
      have hd_at : DifferentiableAt ℝ (fun z => nhempMetric5 z 0 0)
          (y + (0 : ℝ) • unitSphere3Shell.radialDir5 y) := by
        simpa using (hsm_g.contDiffAt (isOpen_unitSphere3CollarDomain5.mem_nhds hy)).differentiableAt (by simp)
      have hγ : HasDerivAt (fun t : ℝ => y + t • unitSphere3Shell.radialDir5 y)
          (unitSphere3Shell.radialDir5 y) 0 := by
        have h1 := (hasDerivAt_id (0 : ℝ)).smul_const (unitSphere3Shell.radialDir5 y)
        rw [one_smul] at h1; simpa using h1.const_add y
      simpa [CompactT2HorizonShell3.radialDeriv5, zero_smul, add_zero] using hasDerivAt_comp_vec5 hd_at hγ
    have hd_g2 : HasDerivAt (fun t : ℝ => 4 * (rfn (y + t • unitSphere3Shell.radialDir5 y)) ^ 2)
        (4 * (2 * rfn (y + (0 : ℝ) • unitSphere3Shell.radialDir5 y) * 1)) 0 := by
      have hp := hd_r.pow 2
      simpa [pow_one] using hp.const_mul 4
    have hg00_comp : (fun t : ℝ => nhempMetric5 (y + t • unitSphere3Shell.radialDir5 y) 0 0) =
        fun t => 4 * (rfn (y + t • unitSphere3Shell.radialDir5 y)) ^ 2 := by
      ext t; simp [nhempMetric5, rfn, duCov5, drCov5, hopfCov5, spDelta5]
    rw [hg00_comp] at hd_g
    rw [hd_g.unique hd_g2]
    simp [zero_smul, add_zero]
    ring
  have hev_L1 : (fun y => unitSphere3Shell.radialDeriv5 (fun z => nhempMetric5 z 0 0) y) =ᶠ[nhds x]
      fun z => 8 * rfn z := by
    filter_upwards [isOpen_unitSphere3CollarDomain5.mem_nhds hx] with y hy using hL1_eq y hy
  have hL2 : unitSphere3Shell.radialDeriv5
      (unitSphere3Shell.radialDeriv5 (fun z => nhempMetric5 z 0 0)) x = 8 := by
    have hd_8r : HasDerivAt (fun t : ℝ => 8 * rfn (x + t • unitSphere3Shell.radialDir5 x))
        (unitSphere3Shell.radialDeriv5 (fun z => 8 * rfn z) x) 0 := by
      have hd_at : DifferentiableAt ℝ (fun z => 8 * rfn z) (x + (0 : ℝ) • unitSphere3Shell.radialDir5 x) := by
        simpa using (((contDiffOn_const (c := (8 : ℝ))).mul hsm_r).contDiffAt
          (isOpen_unitSphere3CollarDomain5.mem_nhds hx)).differentiableAt (by simp)
      have hγ : HasDerivAt (fun t : ℝ => x + t • unitSphere3Shell.radialDir5 x)
          (unitSphere3Shell.radialDir5 x) 0 := by
        have h1 := (hasDerivAt_id (0 : ℝ)).smul_const (unitSphere3Shell.radialDir5 x)
        rw [one_smul] at h1; simpa using h1.const_add x
      simpa [CompactT2HorizonShell3.radialDeriv5, zero_smul, add_zero] using hasDerivAt_comp_vec5 hd_at hγ
    have hd_r : HasDerivAt (fun t : ℝ => rfn (x + t • unitSphere3Shell.radialDir5 x)) 1 0 := by
      have hd_at : DifferentiableAt ℝ rfn (x + (0 : ℝ) • unitSphere3Shell.radialDir5 x) := by
        simpa using (hsm_r.contDiffAt (isOpen_unitSphere3CollarDomain5.mem_nhds hx)).differentiableAt (by simp)
      have hγ : HasDerivAt (fun t : ℝ => x + t • unitSphere3Shell.radialDir5 x)
          (unitSphere3Shell.radialDir5 x) 0 := by
        have h1 := (hasDerivAt_id (0 : ℝ)).smul_const (unitSphere3Shell.radialDir5 x)
        rw [one_smul] at h1; simpa using h1.const_add x
      have h1 := hasDerivAt_comp_vec5 hd_at hγ
      have h2 : HasDerivAt (fun t : ℝ => rfn (x + t • unitSphere3Shell.radialDir5 x))
          (unitSphere3Shell.radialDeriv5 rfn x) 0 := by
        simpa [CompactT2HorizonShell3.radialDeriv5, zero_smul, add_zero] using h1
      rwa [radialDeriv5_sphere3RadFn_eq_one hx] at h2
    have h8 : unitSphere3Shell.radialDeriv5 (fun z => 8 * rfn z) x = 8 := by
      have h2 := hd_r.const_mul 8
      rw [mul_one] at h2
      exact hd_8r.unique h2
    have hcongr : unitSphere3Shell.radialDeriv5
        (unitSphere3Shell.radialDeriv5 (fun z => nhempMetric5 z 0 0)) x =
        unitSphere3Shell.radialDeriv5 (fun z => 8 * rfn z) x := by
      have hp : ∀ μ : Fin 5,
          pderiv5 μ (unitSphere3Shell.radialDeriv5 (fun z => nhempMetric5 z 0 0)) x =
            pderiv5 μ (fun z => 8 * rfn z) x :=
        fun μ => pderiv5_congr_nhds hev_L1 μ
      unfold CompactT2HorizonShell3.radialDeriv5
      exact Finset.sum_congr rfl fun μ _ => congrArg (unitSphere3Shell.radialDir5 x μ * ·) (hp μ)
    rw [hcongr, h8]
  unfold CompactT2HorizonShell3.horizonLapseQuad5
  change (1 / 2 : ℝ) * unitSphere3Shell.radialDeriv5
    (unitSphere3Shell.radialDeriv5 (fun z => nhempMetric5 z 0 0)) x = 4
  rw [hL2]
  norm_num

lemma horizonTwistForm5_nhempMetric5_stationaryTorusGen4
    {q : Vec4} (hq : q ∈ unitSphere3Shell.crossSectionSet3) (Ω₁ Ω₂ : ℝ) :
    unitSphere3Shell.horizonTwistForm5 nhempMetric5
      (embed4_5 0 q) (embed4_5 0 (stationaryTorusGen4 Ω₁ Ω₂ q)) =
      -4 * (Ω₁ * ((q 0) ^ 2 + (q 1) ^ 2) + Ω₂ * ((q 2) ^ 2 + (q 3) ^ 2)) := by
  let x := embed4_5 0 q
  let V := embed4_5 0 (stationaryTorusGen4 Ω₁ Ω₂ q)
  have hx : x ∈ unitSphere3Shell.collarDomain5 := by
    simpa [x, CompactT2HorizonShell3.collarDomain5, proj4_embed4_5] using hq.1
  have hρ1 : rho4 q = 1 := by
    have h0 : sphere3RadFn q = 0 := hq.2
    unfold sphere3RadFn at h0; linarith
  have hsq1 : rhoSq4 q = 1 := by rw [← rho4_sq_of_mem hq.1, hρ1, one_pow]
  let f : Vec5 → ℝ := fun z => bilinForm5 (nhempMetric5 z) (horizonNullGen5 z) V
  have hsm_f : ContDiffOn ℝ (⊤ : ℕ∞) f unitSphere3Shell.collarDomain5 := by
    unfold f bilinForm5 horizonNullGen5
    exact ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ =>
      ((contDiffOn_nhempMetric5 μ ν).mul contDiffOn_const).mul contDiffOn_const
  have hdf : HasDerivAt (fun t : ℝ => f (x + t • unitSphere3Shell.radialDir5 x))
      (∑ μ : Fin 5, unitSphere3Shell.radialDir5 x μ * pderiv5 μ f x) 0 := by
    have hd_at : DifferentiableAt ℝ f (x + (0 : ℝ) • unitSphere3Shell.radialDir5 x) := by
      simpa using (hsm_f.contDiffAt (isOpen_unitSphere3CollarDomain5.mem_nhds hx)).differentiableAt (by simp)
    have hγ : HasDerivAt (fun t : ℝ => x + t • unitSphere3Shell.radialDir5 x)
        (unitSphere3Shell.radialDir5 x) 0 := by
      have h1 := (hasDerivAt_id (0 : ℝ)).smul_const (unitSphere3Shell.radialDir5 x)
      rw [one_smul] at h1; simpa using h1.const_add x
    simpa [zero_smul, add_zero] using hasDerivAt_comp_vec5 hd_at hγ
  let S₀ : ℝ := Ω₁ * ((q 0) ^ 2 + (q 1) ^ 2) + Ω₂ * ((q 2) ^ 2 + (q 3) ^ 2)
  have hev : (fun t : ℝ => f (x + t • unitSphere3Shell.radialDir5 x)) =ᶠ[nhds 0]
      fun t : ℝ => 4 * t / (1 + t) * S₀ := by
    have hioo : Ioo (-(1 / 2 : ℝ)) (1 / 2) ∈ nhds (0 : ℝ) :=
      Ioo_mem_nhds (by norm_num) (by norm_num)
    filter_upwards [hioo] with t ht
    have h1t_pos : 0 < 1 + t := by linarith [ht.1]
    have hproj_t : proj4 (x + t • unitSphere3Shell.radialDir5 x) = (1 + t) • q := by
      rw [proj4_add_smul_radialDir5]
      dsimp only [x]
      rw [proj4_embed4_5]
      ext i
      simp only [CompactT2HorizonShell3.gradR4, unitSphere3Shell, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul, WithLp.equiv_symm_apply, pderiv4_sphere3RadFn hq.1 i,
        hρ1, div_one]
      ring
    have hr_t : sphere3RadFn ((1 + t) • q) = t := by
      unfold sphere3RadFn rho4
      have hsq_t : rhoSq4 ((1 + t) • q) = (1 + t) ^ 2 := by
        unfold rhoSq4 at hsq1 ⊢
        simp only [PiLp.smul_apply, smul_eq_mul]
        linear_combination (1 + t) ^ 2 * hsq1
      rw [hsq_t, Real.sqrt_sq h1t_pos.le]; ring
    have hρ_t : rho4 ((1 + t) • q) = 1 + t := by
      have h0 := hr_t; unfold sphere3RadFn at h0; linarith
    have hρ2_t : rhoSq4 ((1 + t) • q) = (1 + t) ^ 2 := by
      unfold rhoSq4 at hsq1 ⊢
      simp only [PiLp.smul_apply, smul_eq_mul]
      linear_combination (1 + t) ^ 2 * hsq1
    dsimp [f]
    rw [bilinForm5_nhempMetric5]
    dsimp only
    rw [hproj_t, hr_t, hρ2_t]
    have hdru : (∑ μ : Fin 5, drCov5 (x + t • unitSphere3Shell.radialDir5 x) μ *
        (horizonNullGen5 (x + t • unitSphere3Shell.radialDir5 x)) μ) = 0 := by
      rw [Fin.sum_univ_five]
      simp [drCov5, horizonNullGen5, basisVec5, EuclideanSpace.single]
    have hdrv : (∑ ν : Fin 5, drCov5 (x + t • unitSphere3Shell.radialDir5 x) ν * V ν) = 0 := by
      simp only [Fin.sum_univ_five, drCov5, hproj_t, hρ_t, V, embed4_5, stationaryTorusGen4,
        mkVec5, mkVec4, WithLp.equiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Fin.isValue, PiLp.smul_apply, smul_eq_mul]
      field_simp [h1t_pos.ne']
      ring
    have hσu : (∑ μ : Fin 5, hopfCov5 (x + t • unitSphere3Shell.radialDir5 x) μ *
        (horizonNullGen5 (x + t • unitSphere3Shell.radialDir5 x)) μ) = 0 := by
      rw [Fin.sum_univ_five]
      simp [hopfCov5, horizonNullGen5, basisVec5, EuclideanSpace.single]
    have hσv : (∑ ν : Fin 5, hopfCov5 (x + t • unitSphere3Shell.radialDir5 x) ν * V ν) =
        S₀ / (1 + t) := by
      simp only [Fin.sum_univ_five, hopfCov5, hproj_t, hρ2_t, V, embed4_5, stationaryTorusGen4,
        mkVec5, mkVec4, WithLp.equiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Fin.isValue, PiLp.smul_apply, smul_eq_mul, S₀]
      field_simp [h1t_pos.ne']
      ring
    rw [hdru, hdrv, hσu, hσv]
    have hV0 : V 0 = 0 := rfl
    rw [hV0]
    simp only [horizonNullGen5, basisVec5, EuclideanSpace.single, PiLp.single_apply,
      Fin.isValue, Fin.reduceEq, ↓reduceIte]
    ring
  have hdf2 : HasDerivAt (fun t : ℝ => 4 * t / (1 + t) * S₀) (4 * S₀) 0 := by
    have hnum : HasDerivAt (fun t : ℝ => 4 * t) 4 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul 4
    have hden : HasDerivAt (fun t : ℝ => 1 + t) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add 1
    have hdiv := hnum.div hden (by norm_num : (1 : ℝ) + 0 ≠ 0)
    have hmul := hdiv.mul_const S₀
    convert hmul using 1
    ring
  unfold CompactT2HorizonShell3.horizonTwistForm5
  change -(∑ μ : Fin 5, unitSphere3Shell.radialDir5 x μ * pderiv5 μ f x) = -4 * S₀
  rw [hdf.unique (hdf2.congr_of_eventuallyEq hev)]
  ring

lemma quadForm5_nhempMetric5_stationaryTorusGen4
    {q : Vec4} (hq : q ∈ unitSphere3Shell.crossSectionSet3) (Ω₁ Ω₂ : ℝ) :
    quadForm5 (nhempMetric5 (embed4_5 0 q)) (embed4_5 0 (stationaryTorusGen4 Ω₁ Ω₂ q)) =
      (Ω₁ ^ 2 * ((q 0) ^ 2 + (q 1) ^ 2) + Ω₂ ^ 2 * ((q 2) ^ 2 + (q 3) ^ 2)) +
      (Ω₁ * ((q 0) ^ 2 + (q 1) ^ 2) + Ω₂ * ((q 2) ^ 2 + (q 3) ^ 2)) ^ 2 := by
  have hr0 : sphere3RadFn q = 0 := hq.2
  have hρ1 : rho4 q = 1 := by unfold sphere3RadFn at hr0; linarith
  have hsq1 : rhoSq4 q = 1 := by rw [← rho4_sq_of_mem hq.1, hρ1, one_pow]
  let V := embed4_5 0 (stationaryTorusGen4 Ω₁ Ω₂ q)
  unfold quadForm5
  rw [bilinForm5_nhempMetric5]
  dsimp only
  rw [proj4_embed4_5, hr0, hsq1]
  have hdrv : (∑ ν : Fin 5, drCov5 (embed4_5 0 q) ν * V ν) = 0 := by
    unfold drCov5
    rw [proj4_embed4_5, hρ1]
    simp only [Fin.sum_univ_five, V, embed4_5, stationaryTorusGen4,
      mkVec5, mkVec4, WithLp.equiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.isValue, div_one]
    ring
  have hσv : (∑ ν : Fin 5, hopfCov5 (embed4_5 0 q) ν * V ν) =
      Ω₁ * ((q 0) ^ 2 + (q 1) ^ 2) + Ω₂ * ((q 2) ^ 2 + (q 3) ^ 2) := by
    unfold hopfCov5
    rw [proj4_embed4_5, hsq1]
    simp only [Fin.sum_univ_five, V, embed4_5, stationaryTorusGen4,
      mkVec5, mkVec4, WithLp.equiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.isValue, div_one]
    ring
  rw [hdrv, hσv]
  simp only [embed4_5, stationaryTorusGen4, mkVec5, mkVec4, WithLp.equiv_symm_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
  ring

/-- **Irrational Twist-Misaligned Subcritical Witness (`REVIEW.md` Item 3)**:
at the irrational velocity pair `(Ω₁, Ω₂) = (1, √2)` (where `Δ_tw ≠ 0` and `0 < sup_{S³} ℬ < 1`),
`nhempMetric5` satisfies `IsSubcriticalTwistHorizon5` globally across all of `S³` with uniform
margin `≥ 8 > 0`. -/
theorem extremalMyersPerryCollar_subcriticalTwist_one_sqrt_two :
    IsSubcriticalTwistHorizon5 unitSphere3Shell nhempMetric5 1 (Real.sqrt 2) := by
  intro q hq
  rw [horizonLapseQuad5_nhempMetric5 hq,
      quadForm5_nhempMetric5_stationaryTorusGen4 hq 1 (Real.sqrt 2),
      horizonTwistForm5_nhempMetric5_stationaryTorusGen4 hq 1 (Real.sqrt 2)]
  have hρ1 : rho4 q = 1 := by
    have h0 : sphere3RadFn q = 0 := hq.2
    unfold sphere3RadFn at h0; linarith
  have hsq1 : (q 0) ^ 2 + (q 1) ^ 2 + (q 2) ^ 2 + (q 3) ^ 2 = 1 := by
    change rhoSq4 q = 1
    rw [← rho4_sq_of_mem hq.1, hρ1, one_pow]
  set u₁ : ℝ := (q 0) ^ 2 + (q 1) ^ 2
  set u₂ : ℝ := (q 2) ^ 2 + (q 3) ^ 2
  have hu₁ : 0 ≤ u₁ := by positivity
  have hu₂ : 0 ≤ u₂ := by positivity
  have hu_sum : u₁ + u₂ = 1 := by dsimp [u₁, u₂]; linarith
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hrt2_gt : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  nlinarith [sq_nonneg u₁, sq_nonneg u₂, mul_nonneg hu₁ hu₂]

/-- **Non-Redundancy Witness for `IsSubcriticalTwistHorizon5`**:
at the irrational velocity pair `(Ω₁, Ω₂) = (1, 10 + √2)` (above the critical ratio `5 + 2√6`),
`(unitSphere3Shell, nhempMetric5, 1, 10 + √2)` still satisfies
`FiveDimUnadaptedDegenerateHorizonData`, yet violates `IsSubcriticalTwistHorizon5` at `y = 2/3`. -/
theorem extremalMyersPerryCollar_not_subcriticalTwist_supercritical :
    FiveDimUnadaptedDegenerateHorizonData unitSphere3Shell nhempMetric5 1 (10 + Real.sqrt 2) ∧
    ¬ IsSubcriticalTwistHorizon5 unitSphere3Shell nhempMetric5 1 (10 + Real.sqrt 2) := by
  refine ⟨extremalMyersPerryCollar_unadaptedData (Or.inl one_ne_zero), ?_⟩
  intro hsub
  let q := unitSphere3Shell.chart (2 / 3 : ℝ) 0 0
  have hq_mem := unitSphere3Shell.chart_mem_section (2 / 3 : ℝ) (by norm_num) 0 0
  have hq : q ∈ unitSphere3Shell.crossSectionSet3 := hq_mem
  have hineq := hsub q hq
  rw [horizonLapseQuad5_nhempMetric5 hq,
      quadForm5_nhempMetric5_stationaryTorusGen4 hq 1 (10 + Real.sqrt 2),
      horizonTwistForm5_nhempMetric5_stationaryTorusGen4 hq 1 (10 + Real.sqrt 2)] at hineq
  have hu₁ : (q 0) ^ 2 + (q 1) ^ 2 = 5 / 6 := by
    dsimp [q, unitSphere3Shell, hopfChart3, mkVec4]
    simp only [Real.cos_zero, Real.sin_zero, mul_one, mul_zero]
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  have hu₂ : (q 2) ^ 2 + (q 3) ^ 2 = 1 / 6 := by
    dsimp [q, unitSphere3Shell, hopfChart3, mkVec4]
    simp only [Real.cos_zero, Real.sin_zero, mul_one, mul_zero]
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  rw [hu₁, hu₂] at hineq
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hrt2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  nlinarith

/-- **Joint Non-Vacuity Witness for All Hypotheses of `Claim 2`**:
there exists a smooth 5D pure-vacuum (`Ric(g) = 0`), non-Ricci-flat (`Ric^{(3)} ≠ 0`),
irrational-velocity, twist-misaligned horizon collar satisfying every premise of
`Claim.smooth_five_dim_subcritical_twist_degenerate_hawking_rigidity`. -/
theorem claim2_premises_nonempty :
    ∃ (S : CompactT2HorizonShell3) (g : Sym2Field5) (Ω₁ Ω₂ : ℝ),
      FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂ ∧
      Ω₁ ≠ 0 ∧
      Irrational (Ω₂ / Ω₁) ∧
      (∃ z : Vec3, z 0 ∈ Ioo (-1 : ℝ) 1 ∧
        ∃ a b : Fin 3, ricci3 (S.sectionChartMetric3 g) z a b ≠ 0) ∧
      (∃ (r₁ : ℝ) (U : Set Vec5) (Φ Ψ : Vec5 → Vec5),
        IsAdaptedGaussianNullReslicing5 S g Ω₁ Ω₂ r₁ U Φ Ψ ∧
        IsSubcriticalTwistHorizon5 S (pullbackSym2_5 Φ g) Ω₁ Ω₂) := by
  refine ⟨unitSphere3Shell, nhempMetric5, 1, Real.sqrt 2,
    extremalMyersPerryCollar_unadaptedData (Or.inl one_ne_zero),
    one_ne_zero, by simpa using irrational_sqrt_two, section_non_ricci_flat_nhemp,
    unitSphere3Shell.r₀, unitSphere3Shell.collarDomain5, id, id,
    extremalMyersPerryCollar_adaptedReslicing (Or.inl one_ne_zero), ?_⟩
  rw [pullbackSym2_5_id_eq]
  exact extremalMyersPerryCollar_subcriticalTwist_one_sqrt_two

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
