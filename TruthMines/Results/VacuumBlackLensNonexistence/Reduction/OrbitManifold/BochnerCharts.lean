module

public import TruthMines.Results.VacuumBlackLensNonexistence.Reduction.OrbitManifold.BochnerSliceBase
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Interior Bochner Slice Charts on `S.SliceInt` (Seam C1)

Constructs equivariant normal-exponential slice charts at every point of the 4D interior slice
`S.SliceInt`:

1. **`RegularSliceChart S q₀`** (regular orbits, `dim V_orb = 2`):
   finite cyclic stabilizer `ℤ/mℤ` (`m ≥ 1`) acting by `rot2 (2π/m)` on the 2D normal plane,
   trivial stabilizer on all punctured nearby orbits `0 < w₁² + w₂² < δ²`, and open `U(1)²`-tube
   injectivity modulo `Stab(q₀)`.
2. **`OpenAxisSliceChart S q₀ v`** (open axis points, `dim V_orb = 1`):
   exact stabilizer `S¹_v + (2πℤ)²` (via `so3_oneParam_normal_form` + `so3_centralizer_rot2`),
   3D normal slice `(u₁, u₂, z) ↦ sliceMap (u₁, u₂, z)` with `S¹_v` rotating `(u₁, u₂)` and fixing
   `z`, open `U(1)²`-tube injectivity, and direct constructor `toOpenAxisBochnerChart` fulfilling
   `Interfaces.OpenAxisBochnerChart`.
3. **`RawAxisCornerChart S q₀ vL vR`** (axis-axis corners, `Φ₁ = Φ₂ = 0`):
   unimodular primitive rod pair `(vL, vR)` (`index vL vR = 1`) via `so4_torus_rep_normal_form`,
   smooth `U(1)²`-equivariant diffeomorphism on an invariant Euclidean ball `∑ wᵢ² < r_euc²`
   enclosing `{w : Coord4 | ‖w‖ < δ}`, orthonormal at `0`, with exact stabilizer stratification
   into corner (`0`), left axis (`S¹_{vL}`), right axis (`S¹_{vR}`), and free regular interior.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace TruthMines.Results.VacuumBlackLensNonexistence.Reduction.OrbitManifold

open Bundle Filter Matrix Set Topology
open scoped Classical ContDiff Manifold

open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.GeodesicExponential
open TruthMines.Core.Geometry.Lorentzian.GeodesicFlow
open TruthMines.Results.VacuumBlackLensNonexistence
open TruthMines.Results.VacuumBlackLensNonexistence.Reduction
open TruthMines.Results.WeylBlackLens

noncomputable section

local instance (S : SmoothVacuumBlackHoleExterior) : T2Space S.SliceInt := sliceInt_t2 S

/-! ## Shared Periodicity & Exponential Helpers on `S.SliceInt` -/

section SliceHelpers

theorem axialSlice_period_z (S : SmoothVacuumBlackHoleExterior) (m n : ℤ)
    (θ₁ θ₂ : ℝ) (q : S.SliceInt) :
    axialSlice S (θ₁ + m * (2 * Real.pi)) (θ₂ + n * (2 * Real.pi)) q =
      axialSlice S θ₁ θ₂ q :=
  periodic_z_action (axialSlice S) (axialSlice_period₁ S) (axialSlice_period₂ S) m n θ₁ θ₂ q

/-- Local smooth normal exponential ball on `S.SliceInt` around `q₀`. -/
theorem slice_exp_ball (S : SmoothVacuumBlackHoleExterior) (q₀ : S.SliceInt) :
    ∃ r_exp : ℝ, 0 < r_exp ∧
      ContMDiffOn 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) ∞
        (fun v : Coord4 => exponential (DSlice S) (DSlice_smooth S) (TotalSpace.mk' Coord4 q₀ v))
        (Metric.ball 0 r_exp) ∧
      Set.InjOn
        (fun v : Coord4 => exponential (DSlice S) (DSlice_smooth S) (TotalSpace.mk' Coord4 q₀ v))
        (Metric.ball 0 r_exp) ∧
      (∀ v ∈ Metric.ball (0 : Coord4) r_exp,
        TotalSpace.mk' Coord4 q₀ v ∈ exponentialDomain (DSlice S) (DSlice_smooth S)) ∧
      (∀ v ∈ Metric.ball (0 : Coord4) r_exp,
        Function.Bijective (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4)
          (fun x : Coord4 => exponential (DSlice S) (DSlice_smooth S) (TotalSpace.mk' Coord4 q₀ x)) v)) := by
  obtain ⟨e, r, hr_pos, hsrc, _, hsm, _, _, hagree⟩ :=
    exponential_local_normal (DSlice S) (DSlice_smooth S) q₀
  have hf_eq : ∀ v ∈ Metric.ball (0 : Coord4) r,
      exponential (DSlice S) (DSlice_smooth S) (TotalSpace.mk' Coord4 q₀ v) = e v := fun v hv =>
    (hagree v (hsrc.symm ▸ hv)).2
  have hf_sm_r : ContMDiffOn 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) ∞
      (fun v : Coord4 => exponential (DSlice S) (DSlice_smooth S) (TotalSpace.mk' Coord4 q₀ v))
      (Metric.ball 0 r) :=
    (hsrc ▸ hsm).congr hf_eq
  have hbij0 : Function.Bijective (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4)
      (fun v : Coord4 => exponential (DSlice S) (DSlice_smooth S) (TotalSpace.mk' Coord4 q₀ v)) 0) := by
    rw [(exponential_zero_and_derivative (DSlice S) (DSlice_smooth S) q₀).2]
    exact ⟨fun _ _ h => h, fun y => ⟨y, rfl⟩⟩
  obtain ⟨η, _, _, hη_pos, hη_sub, _, _, _, hinj, _, _, hf_on, _, hbij⟩ :=
    local_diffeo_of_bijective_mfderiv rfl Metric.isOpen_ball (Metric.mem_ball_self hr_pos) hf_sm_r hbij0
  refine ⟨η, hη_pos, hf_on, hinj,
    fun v hv => (hagree v (hsrc.symm ▸ hη_sub hv)).1, hbij⟩

/-- Helper: given a `gSlice`-orthonormal basis `e` of `T_{q₀} SliceInt`, any `g ∈ Stab(q₀)` acts
by an `SO(4)` matrix in basis `e`. -/
private theorem axialSlice_isotropy_matrix_so4 (S : SmoothVacuumBlackHoleExterior)
    {q₀ : S.SliceInt} (e : Fin 4 → TangentSpace 𝓘(ℝ, Coord4) q₀)
    (he_on : ∀ i j : Fin 4, (gSlice S).form q₀ (e i) (e j) = if i = j then 1 else 0)
    {θ₁ θ₂ : ℝ} (hfix : axialSlice S θ₁ θ₂ q₀ = q₀) :
    let M : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j =>
      (gSlice S).form q₀ (e i) (axialSliceIsoCLM S θ₁ θ₂ q₀ (e j))
    Mᵀ * M = 1 ∧ M.det = 1 ∧
    (∀ v, v = ∑ i : Fin 4, (gSlice S).form q₀ (e i) v • e i) ∧
    (∀ j : Fin 4, axialSliceIsoCLM S θ₁ θ₂ q₀ (e j) = ∑ i : Fin 4, M i j • e i) := by
  have hdim4 : Module.finrank ℝ (TangentSpace 𝓘(ℝ, Coord4) q₀) = 4 := by
    change Module.finrank ℝ (Fin 4 → ℝ) = 4; simp
  obtain ⟨hexp, hsum, hdet, horth⟩ :=
    orthonormal_matrix_properties hdim4 ((gSlice S).form q₀) ((gSlice S).symmetric q₀)
      e he_on (axialSliceIsoCLM S θ₁ θ₂ q₀).toLinearMap
  exact ⟨horth (axialSliceIsoCLM_isom S hfix), hdet.trans (axialSliceIsoCLM_det S hfix), hexp, hsum⟩

end SliceHelpers

/-! ## Section 1: Regular Slice Charts on `S.SliceInt` (Finite Cyclic Stabilizer `ℤ/mℤ`) -/

section RegularSliceCharts

/-- Smooth `U(1)²`-equivariant normal-exponential slice chart around a regular interior point
`q₀ ∈ S.SliceInt` (`S.sliceMarking.map q₀ ∈ regularExterior S`), exhibiting the finite cyclic
stabilizer `Stab(q₀)/(2πℤ)² ≅ ℤ/mℤ` (`m ≥ 1`) acting by `rot2 (2π/m)` on the 2D normal plane. -/
structure RegularSliceChart (S : SmoothVacuumBlackHoleExterior) (q₀ : S.SliceInt) where
  e₁ : TangentSpace 𝓘(ℝ, Coord4) q₀
  e₂ : TangentSpace 𝓘(ℝ, Coord4) q₀
  e₁_unit : (gSlice S).form q₀ e₁ e₁ = 1
  e₂_unit : (gSlice S).form q₀ e₂ e₂ = 1
  e₁₂_orth : (gSlice S).form q₀ e₁ e₂ = 0
  e₁_orth₁ : (gSlice S).form q₀ e₁ (ΦSlice₁ S q₀) = 0
  e₁_orth₂ : (gSlice S).form q₀ e₁ (ΦSlice₂ S q₀) = 0
  e₂_orth₁ : (gSlice S).form q₀ e₂ (ΦSlice₁ S q₀) = 0
  e₂_orth₂ : (gSlice S).form q₀ e₂ (ΦSlice₂ S q₀) = 0
  m : ℕ
  m_pos : 0 < m
  α₁ : ℝ
  α₂ : ℝ
  gen_fix : axialSlice S α₁ α₂ q₀ = q₀
  gen_rot_e₁ : mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) (axialSlice S α₁ α₂) q₀ e₁ =
    Real.cos (2 * Real.pi / m) • e₁ + Real.sin (2 * Real.pi / m) • e₂
  gen_rot_e₂ : mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) (axialSlice S α₁ α₂) q₀ e₂ =
    (-Real.sin (2 * Real.pi / m)) • e₁ + Real.cos (2 * Real.pi / m) • e₂
  stab_iff : ∀ θ₁ θ₂ : ℝ, axialSlice S θ₁ θ₂ q₀ = q₀ ↔
    ∃ (k : Fin m) (p q : ℤ),
      θ₁ = (k.1 : ℝ) * α₁ + p * (2 * Real.pi) ∧ θ₂ = (k.1 : ℝ) * α₂ + q * (2 * Real.pi)
  δ : ℝ
  δ_pos : 0 < δ
  sliceMap : Plane → S.SliceInt
  sliceMap_eq : ∀ w : Plane, w.1 ^ 2 + w.2 ^ 2 < δ ^ 2 →
    sliceMap w = exponential (DSlice S) (DSlice_smooth S) (TotalSpace.mk' Coord4 q₀ (w.1 • e₁ + w.2 • e₂))
  sliceMap_zero : sliceMap (0, 0) = q₀
  sliceMap_smooth : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ, Coord4) ∞ sliceMap {w : Plane | w.1 ^ 2 + w.2 ^ 2 < δ ^ 2}
  sliceMap_regular : ∀ w : Plane, w.1 ^ 2 + w.2 ^ 2 < δ ^ 2 →
    S.sliceMarking.map (sliceMap w) ∈ regularExterior S
  sliceMap_gen_equiv : ∀ w : Plane, w.1 ^ 2 + w.2 ^ 2 < δ ^ 2 →
    axialSlice S α₁ α₂ (sliceMap w) = sliceMap (rotPlane (2 * Real.pi / m) w)
  F4_diffeo : ∀ w : Plane, w.1 ^ 2 + w.2 ^ 2 < δ ^ 2 →
    let F4 : Coord4 → S.SliceInt := fun x => axialSlice S (x 0) (x 1) (sliceMap (x 2, x 3))
    Function.Bijective (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) F4 ![0, 0, w.1, w.2])
  tube_open : IsOpen {q : S.SliceInt | ∃ θ₁ θ₂ : ℝ, ∃ w : Plane,
    w.1 ^ 2 + w.2 ^ 2 < δ ^ 2 ∧ axialSlice S θ₁ θ₂ (sliceMap w) = q}
  tube_inj : ∀ (θ₁ θ₂ : ℝ) (w w' : Plane),
    w.1 ^ 2 + w.2 ^ 2 < δ ^ 2 → w'.1 ^ 2 + w'.2 ^ 2 < δ ^ 2 →
    (axialSlice S θ₁ θ₂ (sliceMap w) = sliceMap w' ↔
      ∃ (k : Fin m) (p q : ℤ),
        θ₁ = (k.1 : ℝ) * α₁ + p * (2 * Real.pi) ∧ θ₂ = (k.1 : ℝ) * α₂ + q * (2 * Real.pi) ∧
        rotPlane ((k.1 : ℝ) * (2 * Real.pi / m)) w = w')
  punctured_free : ∀ w : Plane, w ≠ (0, 0) → w.1 ^ 2 + w.2 ^ 2 < δ ^ 2 →
    ∀ θ₁ θ₂ : ℝ, axialSlice S θ₁ θ₂ (sliceMap w) = sliceMap w →
      ∃ p q : ℤ, θ₁ = p * (2 * Real.pi) ∧ θ₂ = q * (2 * Real.pi)

/-- Cyclic isotropy decomposition for a regular point `q₀ ∈ S.SliceInt` given a `gSlice`-orthonormal
frame `(f₀, f₁, e₁, e₂)` whose first two vectors are fixed by `Stab(q₀)` and a discreteness radius
`η > 0` for `Stab(q₀)`. Split out of `regularSliceChart_exists` for fast elaboration. -/
private theorem regular_slice_cyclic_isotropy (S : SmoothVacuumBlackHoleExterior) {q₀ : S.SliceInt}
    (f₀ f₁ e₁ e₂ : TangentSpace 𝓘(ℝ, Coord4) q₀)
    (heb_on : ∀ i j : Fin 4,
      (gSlice S).form q₀ (![f₀, f₁, e₁, e₂] i) (![f₀, f₁, e₁, e₂] j) = if i = j then 1 else 0)
    (hL_f0 : ∀ {θ₁ θ₂ : ℝ}, axialSlice S θ₁ θ₂ q₀ = q₀ → axialSliceIsoCLM S θ₁ θ₂ q₀ f₀ = f₀)
    (hL_f1 : ∀ {θ₁ θ₂ : ℝ}, axialSlice S θ₁ θ₂ q₀ = q₀ → axialSliceIsoCLM S θ₁ θ₂ q₀ f₁ = f₁)
    {η : ℝ} (hη_pos : 0 < η)
    (hstab_discrete : ∀ θ₁ θ₂ : ℝ, axialSlice S θ₁ θ₂ q₀ = q₀ →
      |θ₁| < η → |θ₂| < η → θ₁ = 0 ∧ θ₂ = 0) :
    ∃ (m : ℕ) (α₁ α₂ : ℝ), 0 < m ∧ axialSlice S α₁ α₂ q₀ = q₀ ∧
      axialSliceIsoCLM S α₁ α₂ q₀ e₁ =
        Real.cos (2 * Real.pi / m) • e₁ + Real.sin (2 * Real.pi / m) • e₂ ∧
      axialSliceIsoCLM S α₁ α₂ q₀ e₂ =
        (-Real.sin (2 * Real.pi / m)) • e₁ + Real.cos (2 * Real.pi / m) • e₂ ∧
      (∀ θ₁ θ₂ : ℝ, axialSlice S θ₁ θ₂ q₀ = q₀ ↔
        ∃ (k : Fin m) (p q : ℤ),
          θ₁ = (k.1 : ℝ) * α₁ + p * (2 * Real.pi) ∧ θ₂ = (k.1 : ℝ) * α₂ + q * (2 * Real.pi)) := by
  let B := (gSlice S).form q₀
  have hB_symm : ∀ x y, B x y = B y x := (gSlice S).symmetric q₀
  let eb : Fin 4 → TangentSpace 𝓘(ℝ, Coord4) q₀ := ![f₀, f₁, e₁, e₂]
  have he1_unit : B e₁ e₁ = 1 := by simpa [eb, B] using heb_on 2 2
  have he2_unit : B e₂ e₂ = 1 := by simpa [eb, B] using heb_on 3 3
  have he12_orth : B e₁ e₂ = 0 := by simpa [eb, B] using heb_on 2 3
  let Rmat : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun θ₁ θ₂ =>
    Matrix.of fun i j =>
      B (eb ⟨i.1 + 2, by omega⟩) (axialSliceIsoCLM S θ₁ θ₂ q₀ (eb ⟨j.1 + 2, by omega⟩))
  have hstab_block : ∀ {θ₁ θ₂ : ℝ} (hfix : axialSlice S θ₁ θ₂ q₀ = q₀),
      (Rmat θ₁ θ₂)ᵀ * Rmat θ₁ θ₂ = 1 ∧ (Rmat θ₁ θ₂).det = 1 ∧
      (∀ v, v = ∑ i : Fin 4, B (eb i) v • eb i) ∧
      (∀ w : Plane, axialSliceIsoCLM S θ₁ θ₂ q₀ (w.1 • e₁ + w.2 • e₂) =
        (Rmat θ₁ θ₂ 0 0 * w.1 + Rmat θ₁ θ₂ 0 1 * w.2) • e₁ +
        (Rmat θ₁ θ₂ 1 0 * w.1 + Rmat θ₁ θ₂ 1 1 * w.2) • e₂) := by
    intro θ₁ θ₂ hfix
    obtain ⟨hM_orth, hM_det, hexp, hM_sum⟩ := axialSlice_isotropy_matrix_so4 S eb heb_on hfix
    let L := axialSliceIsoCLM S θ₁ θ₂ q₀
    let M : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j => B (eb i) (L (eb j))
    have hL_isom : ∀ x y, B (L x) (L y) = B x y := axialSliceIsoCLM_isom S hfix
    have hcol0 : ∀ a : Fin 4, M a 0 = if a = 0 then 1 else 0 := fun a => by
      change B (eb a) (L f₀) = _; rw [hL_f0 hfix]; exact heb_on a 0
    have hcol1 : ∀ a : Fin 4, M a 1 = if a = 1 then 1 else 0 := fun a => by
      change B (eb a) (L f₁) = _; rw [hL_f1 hfix]; exact heb_on a 1
    have hrow0 : ∀ b : Fin 4, M 0 b = if b = 0 then 1 else 0 := fun b => by
      change B (eb 0) (L (eb b)) = _
      have hf : eb 0 = f₀ := rfl
      have h0b : B (eb 0) (eb b) = if 0 = b then 1 else 0 := heb_on 0 b
      rw [hf, ← hL_f0 hfix, hL_isom, ← hf, h0b]; simp only [eq_comm]
    have hrow1 : ∀ b : Fin 4, M 1 b = if b = 1 then 1 else 0 := fun b => by
      change B (eb 1) (L (eb b)) = _
      have hf : eb 1 = f₁ := rfl
      have h1b : B (eb 1) (eb b) = if 1 = b then 1 else 0 := heb_on 1 b
      rw [hf, ← hL_f1 hfix, hL_isom, ← hf, h1b]; simp only [eq_comm]
    have hM_block : M = blockDiag2 1 (Rmat θ₁ θ₂) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [blockDiag2, Rmat, M, L, hcol0, hcol1, hrow0, hrow1]
    have hR_orth : (Rmat θ₁ θ₂)ᵀ * Rmat θ₁ θ₂ = 1 := by
      ext i j
      have h1 := congrFun (congrFun hM_orth ⟨i.1 + 2, by omega⟩) ⟨j.1 + 2, by omega⟩
      change (Mᵀ * M) ⟨i.1 + 2, by omega⟩ ⟨j.1 + 2, by omega⟩ = _ at h1
      rw [hM_block] at h1
      fin_cases i <;> fin_cases j <;>
        simpa [blockDiag2, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two] using h1
    have hR_det : (Rmat θ₁ θ₂).det = 1 := by
      have hd : M.det = 1 := hM_det
      rw [hM_block] at hd
      have hdb : (blockDiag2 (1 : Matrix (Fin 2) (Fin 2) ℝ) (Rmat θ₁ θ₂)).det = (Rmat θ₁ θ₂).det := by
        let D4 := blockDiag2 (1 : Matrix (Fin 2) (Fin 2) ℝ) (Rmat θ₁ θ₂)
        have hD4_0 : ∀ j : Fin 4, D4 0 j = if j = 0 then 1 else 0 := fun j => by
          fin_cases j <;> simp [D4, blockDiag2]
        have hstep1 : D4.det = (D4.submatrix Fin.succ Fin.succ).det := by
          rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
          have hrest : ∀ j : Fin 3, (-1 : ℝ) ^ (j.succ : ℕ) * D4 0 j.succ *
              (D4.submatrix Fin.succ j.succ.succAbove).det = 0 := fun j => by
            rw [hD4_0 j.succ]; simp
          rw [Finset.sum_eq_zero (fun j _ => hrest j), add_zero, hD4_0 0]
          simp [Fin.succAbove_zero]
        let D3 := D4.submatrix Fin.succ Fin.succ
        have hD3_0 : ∀ j : Fin 3, D3 0 j = if j = 0 then 1 else 0 := fun j => by
          fin_cases j <;> simp [D3, D4, blockDiag2]
        have hstep2 : D3.det = (D3.submatrix Fin.succ Fin.succ).det := by
          rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
          have hrest : ∀ j : Fin 2, (-1 : ℝ) ^ (j.succ : ℕ) * D3 0 j.succ *
              (D3.submatrix Fin.succ j.succ.succAbove).det = 0 := fun j => by
            rw [hD3_0 j.succ]; simp
          rw [Finset.sum_eq_zero (fun j _ => hrest j), add_zero, hD3_0 0]
          simp [Fin.succAbove_zero]
        have hsub2 : D3.submatrix Fin.succ Fin.succ = Rmat θ₁ θ₂ := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [D3, D4, blockDiag2]
        exact hstep1.trans (hstep2.trans (congrArg Matrix.det hsub2))
      linarith
    refine ⟨hR_orth, hR_det, hexp, fun w => ?_⟩
    have he1_eq : L e₁ = Rmat θ₁ θ₂ 0 0 • e₁ + Rmat θ₁ θ₂ 1 0 • e₂ := by
      have h := hM_sum 2
      change L e₁ = ∑ i : Fin 4, M i 2 • eb i at h
      rw [h, hM_block, Fin.sum_univ_four]; simp [blockDiag2, eb]
    have he2_eq : L e₂ = Rmat θ₁ θ₂ 0 1 • e₁ + Rmat θ₁ θ₂ 1 1 • e₂ := by
      have h := hM_sum 3
      change L e₂ = ∑ i : Fin 4, M i 3 • eb i at h
      rw [h, hM_block, Fin.sum_univ_four]; simp [blockDiag2, eb]
    rw [map_add, map_smul, map_smul, he1_eq, he2_eq]; module
  have hRmat_zero : Rmat 0 0 = 1 := by
    ext i j
    change B (eb ⟨i.1 + 2, by omega⟩) (axialSliceIsoCLM S 0 0 q₀ (eb ⟨j.1 + 2, by omega⟩)) = _
    rw [axialSliceIsoCLM_zero, ContinuousLinearMap.id_apply, heb_on, Matrix.one_apply]
    fin_cases i <;> fin_cases j <;> simp
  have hstab_faith : ∀ θ₁ θ₂ : ℝ, axialSlice S θ₁ θ₂ q₀ = q₀ → Rmat θ₁ θ₂ = 1 →
      ∃ p q : ℤ, θ₁ = p * (2 * Real.pi) ∧ θ₂ = q * (2 * Real.pi) := by
    intro θ₁ θ₂ hfix hR1
    apply axialSlice_fix_tangent_imp_period' S hfix
    obtain ⟨_, _, hexp, hact_w⟩ := hstab_block hfix
    have hL_e1 : axialSliceIsoCLM S θ₁ θ₂ q₀ e₁ = e₁ := by
      have h := hact_w (1, 0); simp [hR1] at h; exact h
    have hL_e2 : axialSliceIsoCLM S θ₁ θ₂ q₀ e₂ = e₂ := by
      have h := hact_w (0, 1); simp [hR1] at h; exact h
    intro v
    conv_lhs => rw [hexp v]
    rw [map_sum]
    conv_rhs => rw [hexp v]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul]; congr 1
    fin_cases i
    · exact hL_f0 hfix
    · exact hL_f1 hfix
    · exact hL_e1
    · exact hL_e2
  have hRmat_add : ∀ {a₁ a₂ b₁ b₂ : ℝ}, axialSlice S a₁ a₂ q₀ = q₀ → axialSlice S b₁ b₂ q₀ = q₀ →
      Rmat (a₁ + b₁) (a₂ + b₂) = Rmat a₁ a₂ * Rmat b₁ b₂ := by
    intro a₁ a₂ b₁ b₂ ha hb
    have hab : axialSlice S (a₁ + b₁) (a₂ + b₂) q₀ = q₀ := by rw [axialSlice_add, hb, ha]
    obtain ⟨_, _, _, hA⟩ := hstab_block ha
    obtain ⟨_, _, _, hB⟩ := hstab_block hb
    obtain ⟨_, _, _, hAB⟩ := hstab_block hab
    have heval : ∀ w : Plane,
        ((Rmat (a₁ + b₁) (a₂ + b₂) 0 0 * w.1 + Rmat (a₁ + b₁) (a₂ + b₂) 0 1 * w.2) • e₁ +
         (Rmat (a₁ + b₁) (a₂ + b₂) 1 0 * w.1 + Rmat (a₁ + b₁) (a₂ + b₂) 1 1 * w.2) • e₂) =
        (((Rmat a₁ a₂ * Rmat b₁ b₂) 0 0 * w.1 + (Rmat a₁ a₂ * Rmat b₁ b₂) 0 1 * w.2) • e₁ +
         ((Rmat a₁ a₂ * Rmat b₁ b₂) 1 0 * w.1 + (Rmat a₁ a₂ * Rmat b₁ b₂) 1 1 * w.2) • e₂) := by
      intro w
      have hAw := hA (Rmat b₁ b₂ 0 0 * w.1 + Rmat b₁ b₂ 0 1 * w.2,
        Rmat b₁ b₂ 1 0 * w.1 + Rmat b₁ b₂ 1 1 * w.2)
      dsimp only at hAw
      rw [← hAB w, axialSliceIsoCLM_comp S hb, ContinuousLinearMap.comp_apply, hB w, hAw]
      simp only [Matrix.mul_apply, Fin.sum_univ_two]; module
    have hcoeff : ∀ (a b c d : ℝ), a • e₁ + b • e₂ = c • e₁ + d • e₂ → a = c ∧ b = d := by
      intro a b c d heq
      have h1 := congrArg (B e₁) heq
      have h2 := congrArg (B e₂) heq
      have he21 : B e₂ e₁ = 0 := by rw [hB_symm e₂ e₁]; exact he12_orth
      simp only [B, map_add, map_smul, smul_eq_mul, he1_unit, he2_unit, he12_orth, he21,
        mul_one, mul_zero, add_zero, zero_add] at h1 h2
      exact ⟨h1, h2⟩
    have hc1 := hcoeff _ _ _ _ (heval (1, 0))
    have hc2 := hcoeff _ _ _ _ (heval (0, 1))
    ext i j; fin_cases i <;> fin_cases j <;> simp at hc1 hc2 ⊢ <;> [exact hc1.1; exact hc2.1; exact hc1.2; exact hc2.2]
  have hstab_fin_sq : ({g : ℝ × ℝ | g ∈ Set.Icc 0 (2 * Real.pi) ×ˢ Set.Icc 0 (2 * Real.pi) ∧
      axialSlice S g.1 g.2 q₀ = q₀}).Finite := by
    let Ssq : Set (ℝ × ℝ) := {g : ℝ × ℝ | g ∈ Set.Icc 0 (2 * Real.pi) ×ˢ Set.Icc 0 (2 * Real.pi) ∧
      axialSlice S g.1 g.2 q₀ = q₀}
    have hSsq_comp : IsCompact Ssq :=
      (isCompact_Icc.prod isCompact_Icc).inter_right
        (isClosed_eq ((axialSlice_smooth S).continuous.comp (continuous_id.prodMk continuous_const)) continuous_const)
    have hisol : ∀ g ∈ Ssq, Metric.ball g η ∩ Ssq ⊆ {g} := by
      intro g hg x ⟨hxb, hxS⟩
      have hfix : axialSlice S (x.1 - g.1) (x.2 - g.2) q₀ = q₀ := by
        have hneg : axialSlice S (-g.1) (-g.2) q₀ = q₀ := by
          have h1 := axialSlice_add S (-g.1) (-g.2) g.1 g.2 q₀
          rw [neg_add_cancel, neg_add_cancel, axialSlice_zero, hg.2] at h1; exact h1.symm
        rw [sub_eq_add_neg, sub_eq_add_neg, axialSlice_add, hneg, hxS.2]
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hxb
      obtain ⟨h1, h2⟩ := hstab_discrete (x.1 - g.1) (x.2 - g.2) hfix hxb.1 hxb.2
      exact Set.mem_singleton_iff.mpr (Prod.ext (sub_eq_zero.mp h1) (sub_eq_zero.mp h2))
    obtain ⟨t', ht'_sub, ht'_fin, ht'_cov⟩ := hSsq_comp.elim_finite_subcover_image
      (fun g _ => Metric.isOpen_ball (x := g) (ε := η))
      (fun g hg => Set.mem_biUnion hg (Metric.mem_ball_self hη_pos))
    refine ht'_fin.subset fun x hx => ?_
    obtain ⟨g, hg_t, hxg⟩ := Set.mem_iUnion₂.mp (ht'_cov hx)
    have hxeq : x = g := Set.mem_singleton_iff.mp (hisol g (ht'_sub hg_t) ⟨hxg, hx⟩)
    rwa [hxeq]
  have h2pi_pos : 0 < 2 * Real.pi := by linarith [Real.pi_pos]
  have hshift_sq : ∀ θ₁ θ₂ : ℝ, ∃ (p q : ℤ) (g₁ g₂ : ℝ),
      g₁ ∈ Set.Icc 0 (2 * Real.pi) ∧ g₂ ∈ Set.Icc 0 (2 * Real.pi) ∧
      θ₁ = g₁ + p * (2 * Real.pi) ∧ θ₂ = g₂ + q * (2 * Real.pi) := by
    intro θ₁ θ₂
    let p : ℤ := ⌊θ₁ / (2 * Real.pi)⌋
    let q : ℤ := ⌊θ₂ / (2 * Real.pi)⌋
    refine ⟨p, q, θ₁ - p * (2 * Real.pi), θ₂ - q * (2 * Real.pi), ⟨?_, ?_⟩, ⟨?_, ?_⟩, by ring, by ring⟩
    · have := (le_div_iff₀ h2pi_pos).mp (Int.floor_le (θ₁ / (2 * Real.pi))); dsimp only [p]; linarith
    · have := (div_lt_iff₀ h2pi_pos).mp (Int.lt_floor_add_one (θ₁ / (2 * Real.pi))); dsimp only [p]; linarith
    · have := (le_div_iff₀ h2pi_pos).mp (Int.floor_le (θ₂ / (2 * Real.pi))); dsimp only [q]; linarith
    · have := (div_lt_iff₀ h2pi_pos).mp (Int.lt_floor_add_one (θ₂ / (2 * Real.pi))); dsimp only [q]; linarith
  let Ang : Set ℝ := {α ∈ Set.Ico 0 (2 * Real.pi) |
    ∃ θ₁ θ₂ : ℝ, axialSlice S θ₁ θ₂ q₀ = q₀ ∧ Rmat θ₁ θ₂ = rot2 α}
  have hAng_fin : Ang.Finite := by
    let Ssq : Set (ℝ × ℝ) := {g : ℝ × ℝ | g ∈ Set.Icc 0 (2 * Real.pi) ×ˢ Set.Icc 0 (2 * Real.pi) ∧
      axialSlice S g.1 g.2 q₀ = q₀}
    have himg_fin : ((fun g : ℝ × ℝ => Rmat g.1 g.2) '' Ssq).Finite := hstab_fin_sq.image _
    refine Set.Finite.of_finite_image (f := rot2) ?_ ?_
    · refine himg_fin.subset ?_
      rintro M ⟨α, ⟨_, θ₁, θ₂, hfix, hR⟩, rfl⟩
      obtain ⟨p, q, g₁, g₂, hg1, hg2, rfl, rfl⟩ := hshift_sq θ₁ θ₂
      refine ⟨(g₁, g₂), ⟨⟨hg1, hg2⟩, by rwa [axialSlice_period_z] at hfix⟩, ?_⟩
      have hper : Rmat (g₁ + p * (2 * Real.pi)) (g₂ + q * (2 * Real.pi)) = Rmat g₁ g₂ := by
        ext i j; simp only [Rmat, Matrix.of_apply, axialSliceIsoCLM_period_z]
      dsimp only; rw [← hper]; exact hR
    · intro a ha b hb heq
      have hsub : rot2 (a - b) = 1 := by
        rw [sub_eq_add_neg, rot2_add, ← rot2_transpose, heq, rot2_transpose, ← rot2_add,
          add_neg_cancel, rot2_zero]
      obtain ⟨k, hk⟩ := (rot2_eq_one_iff (a - b)).mp hsub
      have hlt : |a - b| < 2 * Real.pi := by
        rw [abs_lt]; constructor <;> linarith [ha.1.1, ha.1.2, hb.1.1, hb.1.2]
      have hk0 : k = 0 := by
        by_contra h
        have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs h
        rw [hk, abs_mul, abs_of_pos h2pi_pos] at hlt; nlinarith
      rw [hk0] at hk; simp at hk; linarith
  have hRmat_nat : ∀ {a₁ a₂ : ℝ}, axialSlice S a₁ a₂ q₀ = q₀ → ∀ k : ℕ,
      axialSlice S ((k : ℝ) * a₁) ((k : ℝ) * a₂) q₀ = q₀ ∧
      Rmat ((k : ℝ) * a₁) ((k : ℝ) * a₂) = (Rmat a₁ a₂) ^ k := by
    intro a₁ a₂ ha k
    induction k with
    | zero => refine ⟨by simp [axialSlice_zero], by simpa using hRmat_zero⟩
    | succ k ih =>
      have h1 : ((k + 1 : ℕ) : ℝ) * a₁ = (k : ℝ) * a₁ + a₁ := by push_cast; ring
      have h2 : ((k + 1 : ℕ) : ℝ) * a₂ = (k : ℝ) * a₂ + a₂ := by push_cast; ring
      rw [h1, h2]
      refine ⟨by rw [axialSlice_add, ha, ih.1], ?_⟩
      rw [hRmat_add ih.1 ha, ih.2, pow_succ]
  have hrot2_pow : ∀ (θ : ℝ) (k : ℕ), rot2 θ ^ k = rot2 ((k : ℝ) * θ) := by
    intro θ k; induction k with
    | zero => simp [rot2_zero]
    | succ k ih => rw [pow_succ, ih, ← rot2_add]; congr 1; push_cast; ring
  have hcyclic : ∃ (m : ℕ) (α₁ α₂ : ℝ), 0 < m ∧ axialSlice S α₁ α₂ q₀ = q₀ ∧
      Rmat α₁ α₂ = rot2 (2 * Real.pi / m) ∧
      (∀ θ₁ θ₂ : ℝ, axialSlice S θ₁ θ₂ q₀ = q₀ ↔
        ∃ (k : Fin m) (p q : ℤ),
          θ₁ = (k.1 : ℝ) * α₁ + p * (2 * Real.pi) ∧ θ₂ = (k.1 : ℝ) * α₂ + q * (2 * Real.pi)) := by
    by_cases hpos_ang : (Ang \ {0}).Nonempty
    · have hfin_pos : (Ang \ {0}).Finite := hAng_fin.sdiff
      let fs := hfin_pos.toFinset
      have hfs_ne : fs.Nonempty := by simpa [fs] using hpos_ang
      let α_min : ℝ := fs.min' hfs_ne
      have hα_mem : α_min ∈ Ang \ {0} := hfin_pos.mem_toFinset.mp (Finset.min'_mem fs hfs_ne)
      have hα_pos : 0 < α_min := lt_of_le_of_ne hα_mem.1.1.1 (Ne.symm hα_mem.2)
      have hα_le : ∀ β ∈ Ang, 0 < β → α_min ≤ β := fun β hβ hβp =>
        Finset.min'_le fs β (hfin_pos.mem_toFinset.mpr ⟨hβ, hβp.ne'⟩)
      obtain ⟨α₁, α₂, hα_fix, hα_R⟩ := hα_mem.1.2
      have hdiv : ∀ (θ₁ θ₂ : ℝ) (β : ℝ), axialSlice S θ₁ θ₂ q₀ = q₀ → Rmat θ₁ θ₂ = rot2 β →
          0 ≤ β → β ≤ 2 * Real.pi →
          ∃ k : ℕ, β = (k : ℝ) * α_min := by
        intro θ₁ θ₂ β hfix hR hβ0 hβ2pi
        let k : ℕ := Nat.floor (β / α_min)
        let rem : ℝ := β - (k : ℝ) * α_min
        have hrem_nn : 0 ≤ rem := by
          have := (le_div_iff₀ hα_pos).mp (Nat.floor_le (div_nonneg hβ0 hα_pos.le))
          dsimp only [rem, k]; linarith
        have hrem_lt : rem < α_min := by
          have := (div_lt_iff₀ hα_pos).mp (Nat.lt_floor_add_one (β / α_min))
          dsimp only [rem, k]; linarith
        by_cases hrem0 : rem = 0
        · exact ⟨k, sub_eq_zero.mp hrem0⟩
        · exfalso
          have hrem_pos : 0 < rem := lt_of_le_of_ne hrem_nn (Ne.symm hrem0)
          have hrem_mem : rem ∈ Ang := by
            refine ⟨⟨hrem_nn, hrem_lt.trans hα_mem.1.1.2⟩,
              θ₁ - (k : ℝ) * α₁, θ₂ - (k : ℝ) * α₂, ?_, ?_⟩
            · have hk_fix := (hRmat_nat hα_fix k).1
              have hneg : axialSlice S (-((k : ℝ) * α₁)) (-((k : ℝ) * α₂)) q₀ = q₀ := by
                have h1 := axialSlice_add S (-((k : ℝ) * α₁)) (-((k : ℝ) * α₂)) ((k : ℝ) * α₁) ((k : ℝ) * α₂) q₀
                rw [neg_add_cancel, neg_add_cancel, axialSlice_zero, hk_fix] at h1; exact h1.symm
              rw [sub_eq_add_neg, sub_eq_add_neg, axialSlice_add, hneg, hfix]
            · have hk_fix := (hRmat_nat hα_fix k).1
              have hneg : axialSlice S (-((k : ℝ) * α₁)) (-((k : ℝ) * α₂)) q₀ = q₀ := by
                have h1 := axialSlice_add S (-((k : ℝ) * α₁)) (-((k : ℝ) * α₂)) ((k : ℝ) * α₁) ((k : ℝ) * α₂) q₀
                rw [neg_add_cancel, neg_add_cancel, axialSlice_zero, hk_fix] at h1; exact h1.symm
              have hRneg : Rmat (-((k : ℝ) * α₁)) (-((k : ℝ) * α₂)) = rot2 (-((k : ℝ) * α_min)) := by
                have hprod := hRmat_add hneg hk_fix
                rw [neg_add_cancel, neg_add_cancel, (hRmat_nat hα_fix k).2, hα_R, hrot2_pow, hRmat_zero] at hprod
                calc Rmat (-((k : ℝ) * α₁)) (-((k : ℝ) * α₂))
                    = Rmat (-((k : ℝ) * α₁)) (-((k : ℝ) * α₂)) * (rot2 ((k : ℝ) * α_min) * rot2 (-((k : ℝ) * α_min))) := by
                      rw [← rot2_add, add_neg_cancel, rot2_zero, Matrix.mul_one]
                  _ = (Rmat (-((k : ℝ) * α₁)) (-((k : ℝ) * α₂)) * rot2 ((k : ℝ) * α_min)) * rot2 (-((k : ℝ) * α_min)) := by
                      rw [Matrix.mul_assoc]
                  _ = rot2 (-((k : ℝ) * α_min)) := by rw [← hprod, Matrix.one_mul]
              rw [sub_eq_add_neg, sub_eq_add_neg, hRmat_add hfix hneg, hR, hRneg, ← rot2_add]; rfl
          linarith [hα_le rem hrem_mem hrem_pos]
      obtain ⟨m, hm_eq⟩ := hdiv 0 0 (2 * Real.pi) (axialSlice_zero S q₀)
        (by rw [hRmat_zero, (rot2_eq_one_iff (2 * Real.pi)).mpr ⟨1, by simp⟩]) h2pi_pos.le le_rfl
      have hm_pos : 0 < m := by
        by_contra h0; push Not at h0
        have hm0 : m = 0 := Nat.eq_zero_of_le_zero h0
        rw [hm0] at hm_eq; simp only [Nat.cast_zero, zero_mul] at hm_eq; linarith
      have hα_val : α_min = 2 * Real.pi / m := by
        have hmr : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
        rw [eq_div_iff hmr]; linarith
      refine ⟨m, α₁, α₂, hm_pos, hα_fix, by rwa [← hα_val], fun θ₁ θ₂ => ?_⟩
      constructor
      · intro hfix
        obtain ⟨hO, hD, _, _⟩ := hstab_block hfix
        obtain ⟨β₀, hβ₀⟩ := so2_eq_rot2 hO hD
        let q_fl : ℤ := ⌊β₀ / (2 * Real.pi)⌋
        let β : ℝ := β₀ - (q_fl : ℝ) * (2 * Real.pi)
        have hβ_lo : 0 ≤ β := by
          have := (le_div_iff₀ h2pi_pos).mp (Int.floor_le (β₀ / (2 * Real.pi))); dsimp only [β, q_fl]; linarith
        have hβ_hi : β < 2 * Real.pi := by
          have := (div_lt_iff₀ h2pi_pos).mp (Int.lt_floor_add_one (β₀ / (2 * Real.pi))); dsimp only [β, q_fl]; linarith
        have hRβ : Rmat θ₁ θ₂ = rot2 β := by
          rw [hβ₀, show β₀ = β + (q_fl : ℝ) * (2 * Real.pi) by dsimp only [β]; ring,
            rot2_add, (rot2_eq_one_iff _).mpr ⟨q_fl, rfl⟩, Matrix.mul_one]
        obtain ⟨k, hk_eq⟩ := hdiv θ₁ θ₂ β hfix hRβ hβ_lo hβ_hi.le
        have hk_lt : k < m := by
          by_contra hge; push Not at hge
          have hge_r : (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast hge
          nlinarith
        let ψ₁ := θ₁ - (k : ℝ) * α₁
        let ψ₂ := θ₂ - (k : ℝ) * α₂
        have hk_fix := (hRmat_nat hα_fix k).1
        have hneg : axialSlice S (-((k : ℝ) * α₁)) (-((k : ℝ) * α₂)) q₀ = q₀ := by
          have h1 := axialSlice_add S (-((k : ℝ) * α₁)) (-((k : ℝ) * α₂)) ((k : ℝ) * α₁) ((k : ℝ) * α₂) q₀
          rw [neg_add_cancel, neg_add_cancel, axialSlice_zero, hk_fix] at h1; exact h1.symm
        have hψ_fix : axialSlice S ψ₁ ψ₂ q₀ = q₀ := by
          rw [show ψ₁ = θ₁ + -((k : ℝ) * α₁) by ring, show ψ₂ = θ₂ + -((k : ℝ) * α₂) by ring,
            axialSlice_add, hneg, hfix]
        have hRψ : Rmat ψ₁ ψ₂ = 1 := by
          have h1 := hRmat_add hψ_fix hk_fix
          have hadd1 : ψ₁ + (k : ℝ) * α₁ = θ₁ := sub_add_cancel _ _
          have hadd2 : ψ₂ + (k : ℝ) * α₂ = θ₂ := sub_add_cancel _ _
          rw [hadd1, hadd2, hRβ, hk_eq, (hRmat_nat hα_fix k).2, hα_R, hrot2_pow] at h1
          calc Rmat ψ₁ ψ₂ = Rmat ψ₁ ψ₂ * (rot2 ((k : ℝ) * α_min) * rot2 (-((k : ℝ) * α_min))) := by
                rw [← rot2_add, add_neg_cancel, rot2_zero, Matrix.mul_one]
            _ = (Rmat ψ₁ ψ₂ * rot2 ((k : ℝ) * α_min)) * rot2 (-((k : ℝ) * α_min)) := by rw [Matrix.mul_assoc]
            _ = rot2 ((k : ℝ) * α_min) * rot2 (-((k : ℝ) * α_min)) := by rw [← h1]
            _ = 1 := by rw [← rot2_add, add_neg_cancel, rot2_zero]
        obtain ⟨p, q, hp, hq⟩ := hstab_faith ψ₁ ψ₂ hψ_fix hRψ
        exact ⟨⟨k, hk_lt⟩, p, q, by dsimp only [ψ₁] at hp; linarith, by dsimp only [ψ₂] at hq; linarith⟩
      · rintro ⟨k, p, q, rfl, rfl⟩
        rw [axialSlice_period_z, (hRmat_nat hα_fix k.1).1]
    · rw [Set.not_nonempty_iff_eq_empty] at hpos_ang
      refine ⟨1, 0, 0, Nat.one_pos, axialSlice_zero S q₀, ?_, fun θ₁ θ₂ => ?_⟩
      · rw [hRmat_zero]; simp [(rot2_eq_one_iff (2 * Real.pi)).mpr ⟨1, by simp⟩]
      · constructor
        · intro hfix
          obtain ⟨hO, hD, _, _⟩ := hstab_block hfix
          obtain ⟨β₀, hβ₀⟩ := so2_eq_rot2 hO hD
          let q_fl : ℤ := ⌊β₀ / (2 * Real.pi)⌋
          let β : ℝ := β₀ - (q_fl : ℝ) * (2 * Real.pi)
          have hβ_lo : 0 ≤ β := by
            have := (le_div_iff₀ h2pi_pos).mp (Int.floor_le (β₀ / (2 * Real.pi))); dsimp only [β, q_fl]; linarith
          have hβ_hi : β < 2 * Real.pi := by
            have := (div_lt_iff₀ h2pi_pos).mp (Int.lt_floor_add_one (β₀ / (2 * Real.pi))); dsimp only [β, q_fl]; linarith
          have hRβ : Rmat θ₁ θ₂ = rot2 β := by
            rw [hβ₀, show β₀ = β + (q_fl : ℝ) * (2 * Real.pi) by dsimp only [β]; ring,
              rot2_add, (rot2_eq_one_iff _).mpr ⟨q_fl, rfl⟩, Matrix.mul_one]
          have hβ0 : β = 0 := by
            by_contra hne
            have hmem : β ∈ Ang \ {0} := ⟨⟨⟨hβ_lo, hβ_hi⟩, θ₁, θ₂, hfix, hRβ⟩, hne⟩
            rw [hpos_ang] at hmem; exact hmem
          rw [hβ0, rot2_zero] at hRβ
          obtain ⟨p, q, hp, hq⟩ := hstab_faith θ₁ θ₂ hfix hRβ
          exact ⟨⟨0, Nat.one_pos⟩, p, q, by simpa using hp, by simpa using hq⟩
        · rintro ⟨_, p, q, rfl, rfl⟩
          simpa using (axialSlice_period_z S p q 0 0 q₀).trans (axialSlice_zero S q₀)
  obtain ⟨m, α₁, α₂, hm_pos, hα_fix, hα_R, hstab_iff⟩ := hcyclic
  obtain ⟨_, _, _, hact⟩ := hstab_block hα_fix
  refine ⟨m, α₁, α₂, hm_pos, hα_fix, ?_, ?_, hstab_iff⟩
  · have h := hact (1, 0); simpa [hα_R, rot2] using h
  · have h := hact (0, 1); simpa [hα_R, rot2] using h

/-- Orthonormal frame `(f₀, f₁, e₁, e₂)` at a regular interior slice point `q₀`, with `(f₀, f₁)`
spanning `(ΦSlice₁, ΦSlice₂)` and fixed by isotropy. Split out of `regularSliceChart_exists`
for fast elaboration. -/
private theorem regular_slice_normal_frame (S : SmoothVacuumBlackHoleExterior) {q₀ : S.SliceInt}
    (hreg : S.sliceMarking.map q₀ ∈ regularExterior S) :
    ∃ (f₀ f₁ e₁ e₂ : TangentSpace 𝓘(ℝ, Coord4) q₀),
      (∀ i j : Fin 4, (gSlice S).form q₀ (![f₀, f₁, e₁, e₂] i) (![f₀, f₁, e₁, e₂] j) =
        if i = j then 1 else 0) ∧
      ((gSlice S).form q₀ e₁ (ΦSlice₁ S q₀) = 0 ∧ (gSlice S).form q₀ e₁ (ΦSlice₂ S q₀) = 0) ∧
      ((gSlice S).form q₀ e₂ (ΦSlice₁ S q₀) = 0 ∧ (gSlice S).form q₀ e₂ (ΦSlice₂ S q₀) = 0) ∧
      (gSlice S).form q₀ e₁ e₁ = 1 ∧ (gSlice S).form q₀ e₂ e₂ = 1 ∧ (gSlice S).form q₀ e₁ e₂ = 0 ∧
      (∀ {θ₁ θ₂ : ℝ}, axialSlice S θ₁ θ₂ q₀ = q₀ → axialSliceIsoCLM S θ₁ θ₂ q₀ f₀ = f₀) ∧
      (∀ {θ₁ θ₂ : ℝ}, axialSlice S θ₁ θ₂ q₀ = q₀ → axialSliceIsoCLM S θ₁ θ₂ q₀ f₁ = f₁) := by
  have hlin : ∀ c : Fin 2 → ℝ, c 0 • ΦSlice₁ S q₀ + c 1 • ΦSlice₂ S q₀ = 0 → c = 0 :=
    (sliceMarking_mem_regularExterior_iff S q₀).mp hreg
  let B := (gSlice S).form q₀
  have hB_symm : ∀ x y, B x y = B y x := (gSlice S).symmetric q₀
  have hB_pos : ∀ v, v ≠ 0 → 0 < B v v := fun v hv => gSlice_pos S q₀ hv
  have hΦ1_ne : ΦSlice₁ S q₀ ≠ 0 := fun h0 => by
    have := congrFun (hlin ![1, 0] (by simp [h0])) 0; norm_num at this
  let n0 := Real.sqrt (B (ΦSlice₁ S q₀) (ΦSlice₁ S q₀))
  have hn0_pos : 0 < n0 := Real.sqrt_pos.mpr (hB_pos _ hΦ1_ne)
  let f₀ : TangentSpace 𝓘(ℝ, Coord4) q₀ := n0⁻¹ • ΦSlice₁ S q₀
  have hf0_unit : B f₀ f₀ = 1 := by
    simp only [f₀, B, map_smul, _root_.smul_apply, smul_eq_mul]
    have hsq : n0 ^ 2 = B (ΦSlice₁ S q₀) (ΦSlice₁ S q₀) := Real.sq_sqrt (hB_pos _ hΦ1_ne).le
    rw [← hsq]; field_simp [hn0_pos.ne']
  let w₁ := ΦSlice₂ S q₀ - B (ΦSlice₂ S q₀) f₀ • f₀
  have hw1_ne : w₁ ≠ 0 := fun h0 => by
    have hcomb : (-(B (ΦSlice₂ S q₀) f₀ * n0⁻¹)) • ΦSlice₁ S q₀ + (1 : ℝ) • ΦSlice₂ S q₀ = 0 := by
      have : ΦSlice₂ S q₀ - (B (ΦSlice₂ S q₀) f₀ * n0⁻¹) • ΦSlice₁ S q₀ = 0 := by
        simpa only [w₁, f₀, smul_smul] using h0
      rw [one_smul, neg_smul]; abel_nf at this ⊢; exact this
    have := congrFun (hlin ![-(B (ΦSlice₂ S q₀) f₀ * n0⁻¹), 1] (by simpa using hcomb)) 1
    norm_num at this
  let n1 := Real.sqrt (B w₁ w₁)
  have hn1_pos : 0 < n1 := Real.sqrt_pos.mpr (hB_pos _ hw1_ne)
  let f₁ : TangentSpace 𝓘(ℝ, Coord4) q₀ := n1⁻¹ • w₁
  have hf1_unit : B f₁ f₁ = 1 := by
    simp only [f₁, B, map_smul, _root_.smul_apply, smul_eq_mul]
    have hsq : n1 ^ 2 = B w₁ w₁ := Real.sq_sqrt (hB_pos _ hw1_ne).le
    rw [← hsq]; field_simp [hn1_pos.ne']
  have hf01 : B f₀ f₁ = 0 := by
    have hw : B f₀ w₁ = 0 := by
      simp only [w₁, B, map_sub, map_smul, smul_eq_mul]
      rw [(gSlice S).symmetric q₀ (ΦSlice₂ S q₀) f₀, hf0_unit]; ring
    simp [f₁, B, hw]
  let P2 : TangentSpace 𝓘(ℝ, Coord4) q₀ →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun v => ![B f₀ v, B f₁ v]
      map_add' := fun a b => by ext i; fin_cases i <;> simp [B]
      map_smul' := fun r a => by ext i; fin_cases i <;> simp [B] }
  have hex_e1 : ∃ v : TangentSpace 𝓘(ℝ, Coord4) q₀, v ≠ 0 ∧ B f₀ v = 0 ∧ B f₁ v = 0 := by
    by_contra hno; push Not at hno
    have hinj : Function.Injective P2 := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro v hv; by_contra hvn; exact hno v hvn (congrFun hv 0) (congrFun hv 1)
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    have hd1 : Module.finrank ℝ (TangentSpace 𝓘(ℝ, Coord4) q₀) = 4 := by
      change Module.finrank ℝ (Fin 4 → ℝ) = 4; simp
    have hd2 : Module.finrank ℝ (Fin 2 → ℝ) = 2 := by simp
    omega
  obtain ⟨u₁, hu1_ne, hu1_0, hu1_1⟩ := hex_e1
  let m1 := Real.sqrt (B u₁ u₁)
  have hm1_pos : 0 < m1 := Real.sqrt_pos.mpr (hB_pos _ hu1_ne)
  let e₁ : TangentSpace 𝓘(ℝ, Coord4) q₀ := m1⁻¹ • u₁
  have he1_unit : B e₁ e₁ = 1 := by
    simp only [e₁, B, map_smul, _root_.smul_apply, smul_eq_mul]
    have hsq : m1 ^ 2 = B u₁ u₁ := Real.sq_sqrt (hB_pos _ hu1_ne).le
    rw [← hsq]; field_simp [hm1_pos.ne']
  have he1_f0 : B f₀ e₁ = 0 := by simp [e₁, B, hu1_0]
  have he1_f1 : B f₁ e₁ = 0 := by simp [e₁, B, hu1_1]
  let P3 : TangentSpace 𝓘(ℝ, Coord4) q₀ →ₗ[ℝ] (Fin 3 → ℝ) :=
    { toFun := fun v => ![B f₀ v, B f₁ v, B e₁ v]
      map_add' := fun a b => by ext i; fin_cases i <;> simp [B]
      map_smul' := fun r a => by ext i; fin_cases i <;> simp [B] }
  have hex_e2 : ∃ v : TangentSpace 𝓘(ℝ, Coord4) q₀, v ≠ 0 ∧ B f₀ v = 0 ∧ B f₁ v = 0 ∧ B e₁ v = 0 := by
    by_contra hno; push Not at hno
    have hinj : Function.Injective P3 := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro v hv; by_contra hvn
      exact hno v hvn (congrFun hv 0) (congrFun hv 1) (congrFun hv 2)
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    have hd1 : Module.finrank ℝ (TangentSpace 𝓘(ℝ, Coord4) q₀) = 4 := by
      change Module.finrank ℝ (Fin 4 → ℝ) = 4; simp
    have hd2 : Module.finrank ℝ (Fin 3 → ℝ) = 3 := by simp
    omega
  obtain ⟨u₂, hu2_ne, hu2_0, hu2_1, hu2_e⟩ := hex_e2
  let m2 := Real.sqrt (B u₂ u₂)
  have hm2_pos : 0 < m2 := Real.sqrt_pos.mpr (hB_pos _ hu2_ne)
  let e₂ : TangentSpace 𝓘(ℝ, Coord4) q₀ := m2⁻¹ • u₂
  have he2_unit : B e₂ e₂ = 1 := by
    simp only [e₂, B, map_smul, _root_.smul_apply, smul_eq_mul]
    have hsq : m2 ^ 2 = B u₂ u₂ := Real.sq_sqrt (hB_pos _ hu2_ne).le
    rw [← hsq]; field_simp [hm2_pos.ne']
  have he2_f0 : B f₀ e₂ = 0 := by simp [e₂, B, hu2_0]
  have he2_f1 : B f₁ e₂ = 0 := by simp [e₂, B, hu2_1]
  have he12_orth : B e₁ e₂ = 0 := by simp [e₂, B, hu2_e]
  have horth_Φ : ∀ v, B f₀ v = 0 → B f₁ v = 0 → B v (ΦSlice₁ S q₀) = 0 ∧ B v (ΦSlice₂ S q₀) = 0 := by
    intro v hv0 hv1
    have h1 : B (ΦSlice₁ S q₀) v = 0 := by
      have : n0⁻¹ * B (ΦSlice₁ S q₀) v = 0 := by
        simpa only [f₀, B, map_smul, _root_.smul_apply, smul_eq_mul] using hv0
      exact (mul_eq_zero.mp this).resolve_left (inv_ne_zero hn0_pos.ne')
    have h2 : B (ΦSlice₂ S q₀) v = 0 := by
      have hw : n1⁻¹ * B w₁ v = 0 := by
        simpa only [f₁, B, map_smul, _root_.smul_apply, smul_eq_mul] using hv1
      have hw0 : B w₁ v = 0 := (mul_eq_zero.mp hw).resolve_left (inv_ne_zero hn1_pos.ne')
      simp only [w₁, B, map_sub, map_smul, _root_.sub_apply, _root_.smul_apply, smul_eq_mul,
        hv0, mul_zero, sub_zero] at hw0
      exact hw0
    exact ⟨by rw [hB_symm v]; exact h1, by rw [hB_symm v]; exact h2⟩
  have he1_orth := horth_Φ e₁ he1_f0 he1_f1
  have he2_orth := horth_Φ e₂ he2_f0 he2_f1
  let eb : Fin 4 → TangentSpace 𝓘(ℝ, Coord4) q₀ := ![f₀, f₁, e₁, e₂]
  have heb_on : ∀ i j : Fin 4, B (eb i) (eb j) = if i = j then 1 else 0 := by
    intro i j; fin_cases i <;> fin_cases j <;>
      simp [eb, hf0_unit, hf1_unit, he1_unit, he2_unit, hf01, he1_f0, he1_f1, he2_f0, he2_f1,
        he12_orth, hB_symm f₁ f₀, hB_symm e₁ f₀, hB_symm e₁ f₁,
        hB_symm e₂ f₀, hB_symm e₂ f₁, hB_symm e₂ e₁]
  have hL_f0 : ∀ {θ₁ θ₂ : ℝ}, axialSlice S θ₁ θ₂ q₀ = q₀ → axialSliceIsoCLM S θ₁ θ₂ q₀ f₀ = f₀ := by
    intro θ₁ θ₂ hfix; dsimp only [f₀]; rw [map_smul, axialSliceIsoCLM_ΦSlice₁ S hfix]
  have hL_f1 : ∀ {θ₁ θ₂ : ℝ}, axialSlice S θ₁ θ₂ q₀ = q₀ → axialSliceIsoCLM S θ₁ θ₂ q₀ f₁ = f₁ := by
    intro θ₁ θ₂ hfix
    have hLw : axialSliceIsoCLM S θ₁ θ₂ q₀ w₁ = w₁ := by
      dsimp only [w₁]; rw [map_sub, map_smul, axialSliceIsoCLM_ΦSlice₂ S hfix, hL_f0 hfix]
    dsimp only [f₁]; rw [map_smul, hLw]
  exact ⟨f₀, f₁, e₁, e₂, heb_on, he1_orth, he2_orth, he1_unit, he2_unit, he12_orth, hL_f0, hL_f1⟩

/-- Every regular point `q₀ ∈ S.SliceInt` admits a `RegularSliceChart S q₀`. -/
theorem regularSliceChart_exists (S : SmoothVacuumBlackHoleExterior) {q₀ : S.SliceInt}
    (hreg : S.sliceMarking.map q₀ ∈ regularExterior S) :
    Nonempty (RegularSliceChart S q₀) := by
  have hlin : ∀ c : Fin 2 → ℝ, c 0 • ΦSlice₁ S q₀ + c 1 • ΦSlice₂ S q₀ = 0 → c = 0 :=
    (sliceMarking_mem_regularExterior_iff S q₀).mp hreg
  let B := (gSlice S).form q₀
  have hB_symm : ∀ x y, B x y = B y x := (gSlice S).symmetric q₀
  obtain ⟨f₀, f₁, e₁, e₂, heb_on, he1_orth, he2_orth, he1_unit, he2_unit, he12_orth, hL_f0, hL_f1⟩ :=
    regular_slice_normal_frame S hreg
  let eb : Fin 4 → TangentSpace 𝓘(ℝ, Coord4) q₀ := ![f₀, f₁, e₁, e₂]
  -- Step 2: Local normal exponential slice `sliceMap : Plane → S.SliceInt` and `F4` local diffeomorphism
  obtain ⟨r_exp, hr_exp_pos, hexp_sm, _, hexp_dom, _⟩ := slice_exp_ball S q₀
  let e₁V : Coord4 := e₁
  let e₂V : Coord4 := e₂
  let C_e : ℝ := ‖e₁V‖ + ‖e₂V‖ + 1
  have hCe_pos : 0 < C_e := by positivity
  let r₀ : ℝ := r_exp / C_e
  have hr₀_pos : 0 < r₀ := div_pos hr_exp_pos hCe_pos
  have hlin_in : ∀ w : Plane, w.1 ^ 2 + w.2 ^ 2 < r₀ ^ 2 →
      (w.1 • e₁V + w.2 • e₂V) ∈ Metric.ball (0 : Coord4) r_exp := fun w hw => by
    have hw1 : |w.1| < r₀ :=
      abs_lt_of_sq_lt_sq (lt_of_le_of_lt (le_add_of_nonneg_right (sq_nonneg w.2)) hw) hr₀_pos.le
    have hw2 : |w.2| < r₀ :=
      abs_lt_of_sq_lt_sq (lt_of_le_of_lt (le_add_of_nonneg_left (sq_nonneg w.1)) hw) hr₀_pos.le
    rw [Metric.mem_ball, dist_zero_right]
    calc ‖w.1 • e₁V + w.2 • e₂V‖
        ≤ ‖w.1 • e₁V‖ + ‖w.2 • e₂V‖ := norm_add_le _ _
      _ = |w.1| * ‖e₁V‖ + |w.2| * ‖e₂V‖ := by rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ r₀ * (‖e₁V‖ + ‖e₂V‖) := by
          rw [mul_add]
          exact add_le_add (mul_le_mul_of_nonneg_right hw1.le (norm_nonneg _))
            (mul_le_mul_of_nonneg_right hw2.le (norm_nonneg _))
      _ < r₀ * C_e := mul_lt_mul_of_pos_left (by dsimp only [C_e]; exact lt_add_one _) hr₀_pos
      _ = r_exp := div_mul_cancel₀ r_exp hCe_pos.ne'
  let sliceMap : Plane → S.SliceInt := fun w =>
    exponential (DSlice S) (DSlice_smooth S) (TotalSpace.mk' Coord4 q₀ (w.1 • e₁V + w.2 • e₂V))
  have hslice_zero : sliceMap (0, 0) = q₀ := by
    simpa [sliceMap] using (exponential_zero_and_derivative (DSlice S) (DSlice_smooth S) q₀).1
  have hslice_sm : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ, Coord4) ∞ sliceMap {w : Plane | w.1 ^ 2 + w.2 ^ 2 < r₀ ^ 2} := by
    change ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ, Coord4) ∞
      ((fun x : Coord4 => exponential (DSlice S) (DSlice_smooth S) (TotalSpace.mk' Coord4 q₀ x)) ∘
        fun w : Plane => w.1 • e₁V + w.2 • e₂V) {w : Plane | w.1 ^ 2 + w.2 ^ 2 < r₀ ^ 2}
    exact hexp_sm.comp ((contDiff_fst.smul contDiff_const).add
      (contDiff_snd.smul contDiff_const)).contMDiff.contMDiffOn
      (fun w hw => hlin_in w hw)
  have hslice_d0 : ∀ w : Plane, mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord4) sliceMap (0, 0) w = w.1 • e₁ + w.2 • e₂ := by
    intro w
    let Llin : Plane →L[ℝ] Coord4 :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight e₁V + (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight e₂V
    have hLlin_sm : ContMDiff 𝓘(ℝ, Plane) 𝓘(ℝ, Coord4) ∞ Llin := Llin.contDiff.contMDiff
    have hL0 : Llin ((0 : ℝ), (0 : ℝ)) = 0 := map_zero Llin
    have hcomp := mfderiv_comp_apply (I := 𝓘(ℝ, Plane)) (I' := 𝓘(ℝ, Coord4)) (I'' := 𝓘(ℝ, Coord4)) ((0 : ℝ), (0 : ℝ))
      (by
        rw [hL0]
        exact (hexp_sm.contMDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_exp_pos))).mdifferentiableAt (by simp))
      (hLlin_sm.mdifferentiable (by simp) ((0 : ℝ), (0 : ℝ))) w
    rw [hL0] at hcomp
    have hlin : mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord4) Llin ((0 : ℝ), (0 : ℝ)) w = w.1 • e₁V + w.2 • e₂V := by
      rw [mfderiv_eq_fderiv, Llin.hasFDerivAt.fderiv]; rfl
    have hstep : mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord4) sliceMap (0, 0) w =
        mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4)
          (fun x : Coord4 => exponential (DSlice S) (DSlice_smooth S) (TotalSpace.mk' Coord4 q₀ x))
          0 (w.1 • e₁V + w.2 • e₂V) :=
      hcomp.trans (congrArg (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4)
        (fun x : Coord4 => exponential (DSlice S) (DSlice_smooth S) (TotalSpace.mk' Coord4 q₀ x)) 0) hlin)
    exact hstep.trans (congrArg (fun T => T (w.1 • e₁V + w.2 • e₂V))
      (exponential_zero_and_derivative (DSlice S) (DSlice_smooth S) q₀).2)
  let F4 : Coord4 → S.SliceInt := fun x => axialSlice S (x 0) (x 1) (sliceMap (x 2, x 3))
  have hD_open : IsOpen {x : Coord4 | x 2 ^ 2 + x 3 ^ 2 < r₀ ^ 2} :=
    isOpen_lt (((continuous_apply (2 : Fin 4)).pow 2).add ((continuous_apply (3 : Fin 4)).pow 2))
      continuous_const
  have hF4_sm : ContMDiffOn 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) ∞ F4 {x : Coord4 | x 2 ^ 2 + x 3 ^ 2 < r₀ ^ 2} := by
    change ContMDiffOn 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) ∞
      ((fun p : (ℝ × ℝ) × S.SliceInt => axialSlice S p.1.1 p.1.2 p.2) ∘
        fun x : Coord4 => ((x 0, x 1), sliceMap (x 2, x 3)))
      {x : Coord4 | x 2 ^ 2 + x 3 ^ 2 < r₀ ^ 2}
    exact (axialSlice_smooth S).comp_contMDiffOn
      ((((contDiff_apply ℝ (fun _ : Fin 4 => ℝ) (0 : Fin 4)).contMDiff.contMDiffOn).prodMk
        ((contDiff_apply ℝ (fun _ : Fin 4 => ℝ) (1 : Fin 4)).contMDiff.contMDiffOn)).prodMk
        (hslice_sm.comp
          ((contDiff_apply ℝ (fun _ : Fin 4 => ℝ) (2 : Fin 4)).prodMk
            (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) (3 : Fin 4))).contMDiff.contMDiffOn
          (fun _ hx => hx)))
  have hF4_at0 : ContMDiffAt 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) ∞ F4 0 :=
    hF4_sm.contMDiffAt (hD_open.mem_nhds (by simp [hr₀_pos]))
  have hcomp_ray : ∀ (v : Coord4),
      mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) F4 0 v =
        mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord4) (fun t : ℝ => F4 (t • v)) 0 (1 : ℝ) := fun v => by
    let Lr : ℝ →L[ℝ] Coord4 := (ContinuousLinearMap.id ℝ ℝ).smulRight v
    have hF4_at : MDifferentiableAt 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) F4 (Lr 0) := by
      rw [map_zero]; exact hF4_at0.mdifferentiableAt (by simp)
    have hcomp := (hF4_at.hasMFDerivAt.comp (0 : ℝ) Lr.hasFDerivAt.hasMFDerivAt).mfderiv
    have heq := congrArg (fun T => T (1 : ℝ)) hcomp
    have hR : ((mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) F4 (Lr 0)).comp Lr) (1 : ℝ) =
        mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) F4 (Lr 0) v := by
      change mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) F4 (Lr 0) ((1 : ℝ) • v) = _
      rw [one_smul]
    have haux : ∀ {x : Coord4} (_ : x = 0),
        mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) F4 x v =
          mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) F4 0 v := by
      rintro _ rfl; rfl
    exact ((haux (map_zero Lr)).symm.trans hR.symm).trans heq.symm
  have hmd_sl : MDifferentiableAt 𝓘(ℝ, Plane) 𝓘(ℝ, Coord4) sliceMap (0, 0) :=
    (hslice_sm.contMDiffAt ((isOpen_lt (((continuous_fst).pow 2).add ((continuous_snd).pow 2))
      continuous_const).mem_nhds (by simp [hr₀_pos]))).mdifferentiableAt (by simp)
  have hF4_d0_0 : (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) F4 0 (Pi.single 0 1) : Coord4) = ΦSlice₁ S q₀ := by
    have hfun : (fun t : ℝ => F4 (t • (Pi.single 0 1 : Coord4))) = fun t => axialSlice S t 0 q₀ := by
      funext t; simp [F4, hslice_zero]
    exact (hcomp_ray (Pi.single 0 1)).trans
      (congrArg (fun g => mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord4) g 0 (1 : ℝ)) hfun)
  have hF4_d0_1 : (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) F4 0 (Pi.single 1 1) : Coord4) = ΦSlice₂ S q₀ := by
    have hfun : (fun t : ℝ => F4 (t • (Pi.single 1 1 : Coord4))) = fun t => axialSlice S 0 t q₀ := by
      funext t; simp [F4, hslice_zero]
    exact (hcomp_ray (Pi.single 1 1)).trans
      (congrArg (fun g => mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord4) g 0 (1 : ℝ)) hfun)
  have hF4_d0_2 : (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) F4 0 (Pi.single 2 1) : Coord4) = e₁ := by
    let L1 : ℝ →L[ℝ] Plane := (ContinuousLinearMap.id ℝ ℝ).prod 0
    have hfun : (fun t : ℝ => F4 (t • (Pi.single 2 1 : Coord4))) = sliceMap ∘ L1 := by
      funext t; simp [F4, L1, axialSlice_zero]
    have hmd_sl' : MDifferentiableAt 𝓘(ℝ, Plane) 𝓘(ℝ, Coord4) sliceMap (L1 0) := by
      rw [show L1 0 = (0, 0) from map_zero L1]; exact hmd_sl
    have hcomp1 := (hmd_sl'.hasMFDerivAt.comp (0 : ℝ) L1.hasFDerivAt.hasMFDerivAt).mfderiv
    have heq1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord4) (sliceMap ∘ L1) 0 (1 : ℝ) =
        mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord4) sliceMap (0, 0) (1, 0) := by
      have h := congrArg (fun T => T (1 : ℝ)) hcomp1
      rw [show L1 0 = (0, 0) from map_zero L1] at h; exact h
    exact (hcomp_ray (Pi.single 2 1)).trans
      ((congrArg (fun g => mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord4) g 0 (1 : ℝ)) hfun).trans
        (heq1.trans (by rw [hslice_d0]; simp)))
  have hF4_d0_3 : (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) F4 0 (Pi.single 3 1) : Coord4) = e₂ := by
    let L2 : ℝ →L[ℝ] Plane := (0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ)
    have hfun : (fun t : ℝ => F4 (t • (Pi.single 3 1 : Coord4))) = sliceMap ∘ L2 := by
      funext t; simp [F4, L2, axialSlice_zero]
    have hmd_sl' : MDifferentiableAt 𝓘(ℝ, Plane) 𝓘(ℝ, Coord4) sliceMap (L2 0) := by
      rw [show L2 0 = (0, 0) from map_zero L2]; exact hmd_sl
    have hcomp2 := (hmd_sl'.hasMFDerivAt.comp (0 : ℝ) L2.hasFDerivAt.hasMFDerivAt).mfderiv
    have heq2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord4) (sliceMap ∘ L2) 0 (1 : ℝ) =
        mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord4) sliceMap (0, 0) (0, 1) := by
      have h := congrArg (fun T => T (1 : ℝ)) hcomp2
      rw [show L2 0 = (0, 0) from map_zero L2] at h; exact h
    exact (hcomp_ray (Pi.single 3 1)).trans
      ((congrArg (fun g => mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord4) g 0 (1 : ℝ)) hfun).trans
        (heq2.trans (by rw [hslice_d0]; simp)))
  have hF4_bij0 : Function.Bijective (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) F4 0) := by
    have hinj : Function.Injective (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) F4 0) := by
      intro (x : Coord4) (y : Coord4) hxy
      suffices h : x - y = 0 from sub_eq_zero.mp h
      set d : Coord4 := x - y
      have hd0 : (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) F4 0 d : Coord4) = 0 := by rw [map_sub, hxy, sub_self]
      have hexp : d = d 0 • Pi.single 0 1 + d 1 • Pi.single 1 1 +
          d 2 • Pi.single 2 1 + d 3 • Pi.single 3 1 := by ext i; fin_cases i <;> simp
      rw [hexp, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
        hF4_d0_0, hF4_d0_1, hF4_d0_2, hF4_d0_3] at hd0
      change d 0 • ΦSlice₁ S q₀ + d 1 • ΦSlice₂ S q₀ + d 2 • e₁ + d 3 • e₂ = 0 at hd0
      have hd2 : d 2 = 0 := by
        have h1 := congrArg (B e₁) hd0
        simp only [B, map_add, map_smul, map_zero, smul_eq_mul, he1_orth.1, he1_orth.2,
          he1_unit, he12_orth, mul_zero, mul_one, add_zero, zero_add] at h1; exact h1
      have hd3 : d 3 = 0 := by
        have h1 := congrArg (B e₂) hd0
        have he21 : B e₂ e₁ = 0 := by rw [hB_symm e₂ e₁]; exact he12_orth
        simp only [B, map_add, map_smul, map_zero, smul_eq_mul, he2_orth.1, he2_orth.2,
          he21, he2_unit, mul_zero, mul_one, add_zero, zero_add] at h1; exact h1
      rw [hd2, hd3, zero_smul, zero_smul, add_zero, add_zero] at hd0
      have hc0 := hlin ![d 0, d 1] (by simpa using hd0)
      ext i; fin_cases i
      · exact by simpa using congrFun hc0 0
      · exact by simpa using congrFun hc0 1
      · exact hd2
      · exact hd3
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  obtain ⟨η, _, _, hη_pos, _, _, _, _, hF4_inj, _, _, _, _, hF4_bij⟩ :=
    local_diffeo_of_bijective_mfderiv rfl hD_open (by simp [hr₀_pos]) hF4_sm hF4_bij0
  -- Step 3: Discreteness + compactness of `[0, 2π]²` gives finite cyclic stabilizer `ℤ/mℤ`!
  have hstab_discrete : ∀ θ₁ θ₂ : ℝ, axialSlice S θ₁ θ₂ q₀ = q₀ →
      |θ₁| < η → |θ₂| < η → θ₁ = 0 ∧ θ₂ = 0 := by
    intro θ₁ θ₂ hfix h1 h2
    have hp1 : ![θ₁, θ₂, 0, 0] ∈ Metric.ball (0 : Coord4) η := by
      rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hη_pos]
      intro i; fin_cases i <;> simp [h1, h2, hη_pos]
    have hp2 : (0 : Coord4) ∈ Metric.ball 0 η := Metric.mem_ball_self hη_pos
    have hEq := hF4_inj hp1 hp2 (by simpa [F4, hslice_zero, axialSlice_zero] using hfix)
    exact ⟨by simpa using congrFun hEq 0, by simpa using congrFun hEq 1⟩
  obtain ⟨m, α₁, α₂, hm_pos, hα_fix, hgen_rot_e1, hgen_rot_e2, hstab_iff⟩ :=
    regular_slice_cyclic_isotropy S f₀ f₁ e₁ e₂ heb_on hL_f0 hL_f1 hη_pos hstab_discrete
  have h2pi_pos : 0 < 2 * Real.pi := by linarith [Real.pi_pos]
  -- Step 4: Equivariance of `sliceMap` under `Stab(q₀)` and tube injectivity!
  have hgen_rot : mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) (axialSlice S α₁ α₂) q₀ e₁ =
      Real.cos (2 * Real.pi / m) • e₁ + Real.sin (2 * Real.pi / m) • e₂ ∧
      mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) (axialSlice S α₁ α₂) q₀ e₂ =
      (-Real.sin (2 * Real.pi / m)) • e₁ + Real.cos (2 * Real.pi / m) • e₂ :=
    ⟨hgen_rot_e1, hgen_rot_e2⟩
  have hgen_equiv : ∀ w : Plane, w.1 ^ 2 + w.2 ^ 2 < r₀ ^ 2 →
      axialSlice S α₁ α₂ (sliceMap w) = sliceMap (rotPlane (2 * Real.pi / m) w) := by
    intro w hw
    have hdom := hexp_dom _ (hlin_in w hw)
    have hnat := (axialSlice_geodesic_naturality S α₁ α₂).2.2.2 _ hdom
    rw [← hnat]; congr 1
    apply TotalSpace.ext
    · exact hα_fix
    · have hcast : ∀ (p : S.SliceInt) (hp : p = q₀) (x : TangentSpace 𝓘(ℝ, Coord4) p)
          (y : TangentSpace 𝓘(ℝ, Coord4) q₀), (x : Coord4) = (y : Coord4) → HEq x y := by
        rintro _ rfl x y hxy; exact heq_of_eq hxy
      apply hcast _ hα_fix
      change mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) (axialSlice S α₁ α₂) q₀ (w.1 • e₁ + w.2 • e₂) = _
      rw [map_add, map_smul, map_smul, hgen_rot.1, hgen_rot.2]
      dsimp only [rotPlane]; module
  have hgen_iter : ∀ (k : ℕ) (w : Plane), w.1 ^ 2 + w.2 ^ 2 < r₀ ^ 2 →
      axialSlice S ((k : ℝ) * α₁) ((k : ℝ) * α₂) (sliceMap w) =
      sliceMap (rotPlane ((k : ℝ) * (2 * Real.pi / m)) w) := by
    intro k; induction k with
    | zero => intro w _; simp [axialSlice_zero, rotPlane_zero]
    | succ k ih =>
      intro w hw
      rw [show ((k + 1 : ℕ) : ℝ) * α₁ = α₁ + (k : ℝ) * α₁ by push_cast; ring,
        show ((k + 1 : ℕ) : ℝ) * α₂ = α₂ + (k : ℝ) * α₂ by push_cast; ring,
        axialSlice_add, ih w hw, hgen_equiv _ (by rwa [rotPlane_sq_norm]), ← rotPlane_add]
      congr 2; push_cast; ring
  -- Apply `equivariant_tube_injectivity` on `EuclideanSpace ℝ (Fin 2)`!
  let toPlane : EuclideanSpace ℝ (Fin 2) → Plane := fun w => (w 0, w 1)
  let ofPlane : Plane → EuclideanSpace ℝ (Fin 2) := fun w => WithLp.toLp 2 ![w.1, w.2]
  have hnorm_euc : ∀ w : EuclideanSpace ℝ (Fin 2), ‖w‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 := fun w => by
    rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]
  let slEuc : EuclideanSpace ℝ (Fin 2) → S.SliceInt := fun w => sliceMap (toPlane w)
  let r₁ := min r₀ η
  have hr₁_pos : 0 < r₁ := lt_min hr₀_pos hη_pos
  have hsl_cont : ContinuousOn slEuc (Metric.ball 0 r₁) :=
    hslice_sm.continuousOn.comp
      ((EuclideanSpace.proj 0).continuous.prodMk (EuclideanSpace.proj 1).continuous).continuousOn
      fun w hw => by
        have hlt : ‖w‖ < r₀ := lt_of_lt_of_le (mem_ball_zero_iff.mp hw) (min_le_left _ _)
        have hsq : ‖w‖ ^ 2 < r₀ ^ 2 := sq_lt_sq' (by linarith [norm_nonneg w, hr₀_pos]) hlt
        show (w 0) ^ 2 + (w 1) ^ 2 < r₀ ^ 2
        rwa [← hnorm_euc w]
  have hsl_inj : Set.InjOn slEuc (Metric.ball 0 r₁) := fun w₁ hw₁ w₂ hw₂ heq => by
    have hmem : ∀ w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r₁,
        (![0, 0, w 0, w 1] : Coord4) ∈ Metric.ball 0 η := fun w hw => by
      have hlt : ‖w‖ < η := lt_of_lt_of_le (mem_ball_zero_iff.mp hw) (min_le_right _ _)
      have hsq : w 0 ^ 2 + w 1 ^ 2 < η ^ 2 := by
        rw [← hnorm_euc w]; exact sq_lt_sq' (by linarith [norm_nonneg w, hη_pos]) hlt
      rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hη_pos]
      intro i; fin_cases i
      · simpa using hη_pos
      · simpa using hη_pos
      · change |w 0| < η; exact abs_lt_of_sq_lt_sq (by linarith [sq_nonneg (w 1)]) hη_pos.le
      · change |w 1| < η; exact abs_lt_of_sq_lt_sq (by linarith [sq_nonneg (w 0)]) hη_pos.le
    have hEq := hF4_inj (hmem w₁ hw₁) (hmem w₂ hw₂) (by simpa [F4, slEuc, toPlane, axialSlice_zero] using heq)
    ext i; fin_cases i
    · exact congrFun hEq 2
    · exact congrFun hEq 3
  let R_euc : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun θ₁ θ₂ w =>
    if h : axialSlice S θ₁ θ₂ q₀ = q₀ then
      let k := ((hstab_iff θ₁ θ₂).mp h).choose
      ofPlane (rotPlane ((k.1 : ℝ) * (2 * Real.pi / m)) (toPlane w))
    else w
  have hR_norm : ∀ θ₁ θ₂ w, axialSlice S θ₁ θ₂ q₀ = q₀ → ‖R_euc θ₁ θ₂ w‖ = ‖w‖ := fun θ₁ θ₂ w hfix => by
    simp only [R_euc, hfix, ↓reduceDIte]
    set k := ((hstab_iff θ₁ θ₂).mp hfix).choose
    have hsq : ‖ofPlane (rotPlane ((k.1 : ℝ) * (2 * Real.pi / m)) (toPlane w))‖ ^ 2 = ‖w‖ ^ 2 := by
      rw [hnorm_euc, hnorm_euc]; simpa [ofPlane, toPlane] using rotPlane_sq_norm _ (toPlane w)
    have h1 := congrArg Real.sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at h1
  have hR_equiv : ∀ θ₁ θ₂ w, axialSlice S θ₁ θ₂ q₀ = q₀ → w ∈ Metric.ball 0 r₁ →
      axialSlice S θ₁ θ₂ (slEuc w) = slEuc (R_euc θ₁ θ₂ w) := fun θ₁ θ₂ w hfix hw => by
    simp only [R_euc, hfix, ↓reduceDIte]
    set k := ((hstab_iff θ₁ θ₂).mp hfix).choose
    obtain ⟨p, q, h1, h2⟩ := ((hstab_iff θ₁ θ₂).mp hfix).choose_spec
    have hw_sq : (toPlane w).1 ^ 2 + (toPlane w).2 ^ 2 < r₀ ^ 2 := by
      have hlt : ‖w‖ < r₀ := lt_of_lt_of_le (mem_ball_zero_iff.mp hw) (min_le_left _ _)
      have hsq : ‖w‖ ^ 2 < r₀ ^ 2 := sq_lt_sq' (by linarith [norm_nonneg w, hr₀_pos]) hlt
      simpa only [toPlane, ← hnorm_euc w] using hsq
    have hstep : ∀ (a b : ℝ) (j : Fin m) (p q : ℤ),
        a = (j.1 : ℝ) * α₁ + p * (2 * Real.pi) → b = (j.1 : ℝ) * α₂ + q * (2 * Real.pi) →
        axialSlice S a b (slEuc w) = axialSlice S ((j.1 : ℝ) * α₁) ((j.1 : ℝ) * α₂) (slEuc w) := by
      rintro _ _ j p q rfl rfl; exact axialSlice_period_z S p q _ _ _
    rw [hstep θ₁ θ₂ k p q h1 h2]
    simpa [slEuc, toPlane, ofPlane] using hgen_iter k.1 (toPlane w) hw_sq
  have hlocal : ∀ x₁ x₂ : ℝ, |x₁| < r₁ → |x₂| < r₁ → ∀ w w' : EuclideanSpace ℝ (Fin 2),
      w ∈ Metric.ball 0 r₁ → w' ∈ Metric.ball 0 r₁ →
      axialSlice S x₁ x₂ (slEuc w) = slEuc w' → axialSlice S x₁ x₂ q₀ = q₀ := by
    intro x₁ x₂ hx1 hx2 w w' hw hw' heq
    have hmem : ∀ (a b : ℝ) (z : EuclideanSpace ℝ (Fin 2)), |a| < r₁ → |b| < r₁ →
        z ∈ Metric.ball 0 r₁ → (![a, b, z 0, z 1] : Coord4) ∈ Metric.ball 0 η := by
      intro a b z ha hb hz
      have hlt : ‖z‖ < η := lt_of_lt_of_le (mem_ball_zero_iff.mp hz) (min_le_right _ _)
      have hsq : z 0 ^ 2 + z 1 ^ 2 < η ^ 2 := by
        rw [← hnorm_euc z]; exact sq_lt_sq' (by linarith [norm_nonneg z, hη_pos]) hlt
      rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hη_pos]
      intro i; fin_cases i
      · exact lt_of_lt_of_le ha (min_le_right _ _)
      · exact lt_of_lt_of_le hb (min_le_right _ _)
      · change |z 0| < η; exact abs_lt_of_sq_lt_sq (by linarith [sq_nonneg (z 1)]) hη_pos.le
      · change |z 1| < η; exact abs_lt_of_sq_lt_sq (by linarith [sq_nonneg (z 0)]) hη_pos.le
    have hEq := hF4_inj (hmem x₁ x₂ w hx1 hx2 hw)
      (hmem 0 0 w' (by simpa using hr₁_pos) (by simpa using hr₁_pos) hw')
      (by simpa [F4, slEuc, toPlane, axialSlice_zero] using heq)
    rw [show x₁ = 0 from congrFun hEq 0, show x₂ = 0 from congrFun hEq 1, axialSlice_zero]
  obtain ⟨δ, hδ_pos, hδ_le, htube⟩ := equivariant_tube_injectivity (axialSlice S)
    (axialSlice_smooth S).continuous (axialSlice_zero S) (axialSlice_add S) (axialSlice_period₁ S)
    (axialSlice_period₂ S) q₀ slEuc r₁ hr₁_pos hsl_cont
    (by simp [slEuc, toPlane, hslice_zero]) hsl_inj R_euc hR_norm hR_equiv r₁ hr₁_pos le_rfl hlocal
  have hδ_le_r0 : δ ≤ r₀ := hδ_le.trans (min_le_left _ _)
  have hδ_le_η : δ ≤ η := hδ_le.trans (min_le_right _ _)
  -- Step 6: Check `F4_diffeo`, `sliceMap_regular`, `tube_open`, `tube_inj`, and `punctured_free`!
  have hF4_bij_δ : ∀ w : Plane, w.1 ^ 2 + w.2 ^ 2 < δ ^ 2 →
      Function.Bijective (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) F4 ![0, 0, w.1, w.2]) := by
    intro w hw
    apply hF4_bij
    have hsq : w.1 ^ 2 + w.2 ^ 2 < η ^ 2 :=
      lt_of_lt_of_le hw (sq_le_sq' (by linarith [hδ_pos, hη_pos]) hδ_le_η)
    rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hη_pos]
    intro i; fin_cases i
    · simpa using hη_pos
    · simpa using hη_pos
    · change |w.1| < η; exact abs_lt_of_sq_lt_sq (by linarith [sq_nonneg w.2]) hη_pos.le
    · change |w.2| < η; exact abs_lt_of_sq_lt_sq (by linarith [sq_nonneg w.1]) hη_pos.le
  have hreg_δ : ∀ w : Plane, w.1 ^ 2 + w.2 ^ 2 < δ ^ 2 →
      S.sliceMarking.map (sliceMap w) ∈ regularExterior S := by
    intro w hw
    rw [sliceMarking_mem_regularExterior_iff]
    intro c hc
    have hbij := hF4_bij_δ w hw
    let γ : ℝ → Coord4 := fun t => ![c 0 * t, c 1 * t, w.1, w.2]
    have hFγ : F4 ∘ γ = fun t => axialSlice S (c 0 * t) (c 1 * t) (sliceMap w) := funext fun _ => rfl
    have hγ_d : HasDerivAt γ (![c 0, c 1, 0, 0] : Coord4) 0 := by
      rw [hasDerivAt_pi]; intro i; fin_cases i
      · simpa [γ] using (hasDerivAt_id' (0 : ℝ)).const_mul (c 0)
      · simpa [γ] using (hasDerivAt_id' (0 : ℝ)).const_mul (c 1)
      · simpa [γ] using hasDerivAt_const (0 : ℝ) w.1
      · simpa [γ] using hasDerivAt_const (0 : ℝ) w.2
    have hγ0 : γ 0 = ![0, 0, w.1, w.2] := by ext i; fin_cases i <;> simp [γ]
    have hF4_at : MDifferentiableAt 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) F4 ![0, 0, w.1, w.2] :=
      (hF4_sm.contMDiffAt (hD_open.mem_nhds (by
        change w.1 ^ 2 + w.2 ^ 2 < r₀ ^ 2
        exact lt_of_lt_of_le hw (sq_le_sq' (by linarith [hδ_pos, hr₀_pos]) hδ_le_r0)))).mdifferentiableAt (by simp)
    have hcomp := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, Coord4)) (I'' := 𝓘(ℝ, Coord4)) (0 : ℝ)
      (by rwa [hγ0]) hγ_d.differentiableAt.mdifferentiableAt (1 : ℝ)
    have hvel : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord4) γ 0 (1 : ℝ) = ![c 0, c 1, 0, 0] := by
      rw [hγ_d.hasFDerivAt.hasMFDerivAt.mfderiv]
      change (1 : ℝ) • (![c 0, c 1, 0, 0] : Coord4) = ![c 0, c 1, 0, 0]
      exact one_smul ℝ _
    have h_lhs : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord4) (F4 ∘ γ) 0 (1 : ℝ) = 0 :=
      (congrArg (fun g => mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord4) g 0 (1 : ℝ)) hFγ).trans
        ((mfderiv_axialSlice_lincomb S (c 0) (c 1) (sliceMap w)).trans hc)
    have h_rhs : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord4) (F4 ∘ γ) 0 (1 : ℝ) =
        mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) F4 ![0, 0, w.1, w.2] ![c 0, c 1, 0, 0] := by
      refine hcomp.trans ?_
      rw [hγ0]
      exact congrArg (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) F4 ![0, 0, w.1, w.2]) hvel
    have hvec0 : ![c 0, c 1, 0, 0] = (0 : Coord4) :=
      hbij.1 (h_rhs.symm.trans (h_lhs.trans (map_zero _).symm))
    ext i; fin_cases i
    · exact by simpa using congrFun hvec0 0
    · exact by simpa using congrFun hvec0 1
  have htube_open : IsOpen {q : S.SliceInt | ∃ θ₁ θ₂ : ℝ, ∃ w : Plane,
      w.1 ^ 2 + w.2 ^ 2 < δ ^ 2 ∧ axialSlice S θ₁ θ₂ (sliceMap w) = q} := by
    let D : Set Coord4 := {x : Coord4 | |x 0| < δ ∧ |x 1| < δ ∧ x 2 ^ 2 + x 3 ^ 2 < δ ^ 2}
    have hD_o : IsOpen D :=
      (isOpen_lt (continuous_apply (0 : Fin 4)).abs continuous_const).inter
        ((isOpen_lt (continuous_apply (1 : Fin 4)).abs continuous_const).inter
          (isOpen_lt (((continuous_apply (2 : Fin 4)).pow 2).add ((continuous_apply (3 : Fin 4)).pow 2))
            continuous_const))
    have hD_sub : D ⊆ Metric.ball 0 η := fun x hx => by
      rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hη_pos]
      intro i; fin_cases i
      · exact lt_of_lt_of_le hx.1 hδ_le_η
      · exact lt_of_lt_of_le hx.2.1 hδ_le_η
      · change |x 2| < η
        exact lt_of_lt_of_le (abs_lt_of_sq_lt_sq (by linarith [sq_nonneg (x 3), hx.2.2]) hδ_pos.le) hδ_le_η
      · change |x 3| < η
        exact lt_of_lt_of_le (abs_lt_of_sq_lt_sq (by linarith [sq_nonneg (x 2), hx.2.2]) hδ_pos.le) hδ_le_η
    have hFD_open : IsOpen (F4 '' D) := isOpen_image_of_bijective_mfderiv rfl hD_o
      (hF4_sm.mono fun x hx => lt_of_lt_of_le hx.2.2 (sq_le_sq' (by linarith [hδ_pos, hr₀_pos]) hδ_le_r0))
      (fun x hx => hF4_bij x (hD_sub hx))
    have heq_set : {q : S.SliceInt | ∃ θ₁ θ₂ : ℝ, ∃ w : Plane,
        w.1 ^ 2 + w.2 ^ 2 < δ ^ 2 ∧ axialSlice S θ₁ θ₂ (sliceMap w) = q} =
        ⋃ (p : ℝ × ℝ), axialSliceHomeo S p.1 p.2 '' (F4 '' D) := by
      ext q; constructor
      · rintro ⟨θ₁, θ₂, w, hw, rfl⟩
        exact Set.mem_iUnion.mpr ⟨(θ₁, θ₂), ⟨sliceMap w, ⟨![0, 0, w.1, w.2],
          ⟨by simp [hδ_pos], by simp [hδ_pos], by simpa using hw⟩, by simp [F4, axialSlice_zero]⟩, rfl⟩⟩
      · intro hq
        obtain ⟨⟨θ₁, θ₂⟩, _, ⟨x, hxD, rfl⟩, rfl⟩ := Set.mem_iUnion.mp hq
        exact ⟨θ₁ + x 0, θ₂ + x 1, (x 2, x 3), hxD.2.2, by rw [axialSlice_add]; rfl⟩
    rw [heq_set]
    exact isOpen_iUnion fun p => (axialSliceHomeo S p.1 p.2).isOpenMap _ hFD_open
  have htube_inj : ∀ (θ₁ θ₂ : ℝ) (w w' : Plane),
      w.1 ^ 2 + w.2 ^ 2 < δ ^ 2 → w'.1 ^ 2 + w'.2 ^ 2 < δ ^ 2 →
      (axialSlice S θ₁ θ₂ (sliceMap w) = sliceMap w' ↔
        ∃ (k : Fin m) (p q : ℤ),
          θ₁ = (k.1 : ℝ) * α₁ + p * (2 * Real.pi) ∧ θ₂ = (k.1 : ℝ) * α₂ + q * (2 * Real.pi) ∧
          rotPlane ((k.1 : ℝ) * (2 * Real.pi / m)) w = w') := by
    intro θ₁ θ₂ w w' hw hw'
    constructor
    · intro heq
      have hwb : ofPlane w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) δ := by
        rw [Metric.mem_ball, dist_zero_right]
        have hsq : ‖ofPlane w‖ ^ 2 < δ ^ 2 := by rw [hnorm_euc]; simpa [ofPlane] using hw
        exact lt_of_pow_lt_pow_left₀ 2 hδ_pos.le hsq
      have hw'b : ofPlane w' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) δ := by
        rw [Metric.mem_ball, dist_zero_right]
        have hsq : ‖ofPlane w'‖ ^ 2 < δ ^ 2 := by rw [hnorm_euc]; simpa [ofPlane] using hw'
        exact lt_of_pow_lt_pow_left₀ 2 hδ_pos.le hsq
      obtain ⟨hfix, hRw⟩ := htube θ₁ θ₂ (ofPlane w) (ofPlane w') hwb hw'b
        (by simpa [slEuc, toPlane, ofPlane] using heq)
      simp only [R_euc, hfix, ↓reduceDIte] at hRw
      set k := ((hstab_iff θ₁ θ₂).mp hfix).choose
      obtain ⟨p, q, h1, h2⟩ := ((hstab_iff θ₁ θ₂).mp hfix).choose_spec
      refine ⟨k, p, q, h1, h2, ?_⟩
      have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 0) hRw
      have h1' := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 1) hRw
      exact Prod.ext (by simpa [ofPlane, toPlane] using h0) (by simpa [ofPlane, toPlane] using h1')
    · rintro ⟨k, p, q, rfl, rfl, rfl⟩
      rw [axialSlice_period_z]
      exact hgen_iter k.1 w (lt_of_lt_of_le hw (sq_le_sq' (by linarith [hδ_pos, hr₀_pos]) hδ_le_r0))
  have hpunc_free : ∀ w : Plane, w ≠ (0, 0) → w.1 ^ 2 + w.2 ^ 2 < δ ^ 2 →
      ∀ θ₁ θ₂ : ℝ, axialSlice S θ₁ θ₂ (sliceMap w) = sliceMap w →
        ∃ p q : ℤ, θ₁ = p * (2 * Real.pi) ∧ θ₂ = q * (2 * Real.pi) := by
    intro w hw_ne hw θ₁ θ₂ heq
    obtain ⟨k, p, q, h1, h2, hrot⟩ := (htube_inj θ₁ θ₂ w w hw hw).mp heq
    have hk0 : k.1 = 0 := by
      by_contra hkn
      have hpos : 0 < (k.1 : ℝ) * (2 * Real.pi / m) :=
        mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hkn)) (div_pos h2pi_pos (Nat.cast_pos.mpr hm_pos))
      have hlt : (k.1 : ℝ) * (2 * Real.pi / m) < 2 * Real.pi := by
        have hkm : (k.1 : ℝ) < (m : ℝ) := by exact_mod_cast k.2
        have hmr : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
        calc (k.1 : ℝ) * (2 * Real.pi / m) = ((k.1 : ℝ) / m) * (2 * Real.pi) := by ring
          _ < 1 * (2 * Real.pi) := mul_lt_mul_of_pos_right ((div_lt_one hmr).mpr hkm) h2pi_pos
          _ = 2 * Real.pi := one_mul _
      set θ := (k.1 : ℝ) * (2 * Real.pi / m)
      have hcos_lt : Real.cos θ < 1 := by
        by_contra hge; push Not at hge
        have hcos1 : Real.cos θ = 1 := le_antisymm (Real.cos_le_one θ) hge
        have hsin0 : Real.sin θ = 0 := by
          have hsq0 : Real.sin θ ^ 2 = 0 := by linarith [Real.sin_sq_add_cos_sq θ, show Real.cos θ ^ 2 = 1 by rw [hcos1]; norm_num]
          exact sq_eq_zero_iff.mp hsq0
        have hrot1 : rot2 θ = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [rot2, hcos1, hsin0]
        obtain ⟨j, hj⟩ := (rot2_eq_one_iff θ).mp hrot1
        have hj0 : j = 0 := by
          by_contra hjne
          rcases lt_or_gt_of_ne hjne with hneg | hposj
          · have h1 : (j : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hneg
            have h2 : (j : ℝ) * (2 * Real.pi) ≤ (-1) * (2 * Real.pi) := mul_le_mul_of_nonneg_right h1 h2pi_pos.le
            linarith
          · have h1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hposj
            have h2 : 1 * (2 * Real.pi) ≤ (j : ℝ) * (2 * Real.pi) := mul_le_mul_of_nonneg_right h1 h2pi_pos.le
            linarith
        rw [hj0] at hj; simp at hj; linarith
      have hfst : Real.cos θ * w.1 - Real.sin θ * w.2 = w.1 := congrArg Prod.fst hrot
      have hsnd : Real.sin θ * w.1 + Real.cos θ * w.2 = w.2 := congrArg Prod.snd hrot
      have hsq_pos : 0 < w.1 ^ 2 + w.2 ^ 2 := by
        by_contra hle; push Not at hle
        have h1' : w.1 = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg w.1, sq_nonneg w.2])
        have h2' : w.2 = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg w.1, sq_nonneg w.2])
        exact hw_ne (Prod.ext h1' h2')
      have hdot : Real.cos θ * (w.1 ^ 2 + w.2 ^ 2) = w.1 ^ 2 + w.2 ^ 2 := by
        calc Real.cos θ * (w.1 ^ 2 + w.2 ^ 2)
            = w.1 * (Real.cos θ * w.1 - Real.sin θ * w.2) + w.2 * (Real.sin θ * w.1 + Real.cos θ * w.2) := by ring
          _ = w.1 * w.1 + w.2 * w.2 := by rw [hfst, hsnd]
          _ = w.1 ^ 2 + w.2 ^ 2 := by ring
      have hlt_mul := mul_lt_mul_of_pos_right hcos_lt hsq_pos
      linarith
    exact ⟨p, q, by simpa [hk0] using h1, by simpa [hk0] using h2⟩
  exact ⟨⟨e₁, e₂, he1_unit, he2_unit, he12_orth, he1_orth.1, he1_orth.2, he2_orth.1, he2_orth.2,
    m, hm_pos, α₁, α₂, hα_fix, hgen_rot.1, hgen_rot.2, hstab_iff,
    δ, hδ_pos, sliceMap, fun _ _ => rfl, hslice_zero,
    hslice_sm.mono (fun w hw => lt_of_lt_of_le hw (sq_le_sq' (by linarith [hδ_pos, hr₀_pos]) hδ_le_r0)),
    hreg_δ, fun w hw => hgen_equiv w (lt_of_lt_of_le hw (sq_le_sq' (by linarith [hδ_pos, hr₀_pos]) hδ_le_r0)),
    hF4_bij_δ, htube_open, htube_inj, hpunc_free⟩⟩

end RegularSliceCharts

/-! ## Section 2: Open Axis Slice Charts & `OpenAxisBochnerChart` -/

section OpenAxisSliceCharts

/-- Smooth `U(1)²`-equivariant normal-exponential slice chart around an open axis point
`q₀ ∈ S.SliceInt` (`S.sliceMarking.map q₀ ∉ regularExterior S` and `∉ axisCorners S`).
Uses `so3_oneParam_normal_form` and `so3_centralizer_rot2` to prove the exact stabilizer is
`S¹_v + (2πℤ)²` unconditionally. -/
structure OpenAxisSliceChart (S : SmoothVacuumBlackHoleExterior) (q₀ : S.SliceInt) (v : ℤ × ℤ) where
  v_prim : PrimitiveLatticeVec v
  u : ℤ × ℤ
  unimodular : v.1 * u.2 - v.2 * u.1 = 1
  v_vanish : (v.1 : ℝ) • ΦSlice₁ S q₀ + (v.2 : ℝ) • ΦSlice₂ S q₀ = 0
  u_nonzero : (u.1 : ℝ) • ΦSlice₁ S q₀ + (u.2 : ℝ) • ΦSlice₂ S q₀ ≠ 0
  e_z : TangentSpace 𝓘(ℝ, Coord4) q₀
  e₁ : TangentSpace 𝓘(ℝ, Coord4) q₀
  e₂ : TangentSpace 𝓘(ℝ, Coord4) q₀
  stab_iff : ∀ θ₁ θ₂ : ℝ, axialSlice S θ₁ θ₂ q₀ = q₀ ↔
    ∃ (θ : ℝ) (p q : ℤ),
      θ₁ = (v.1 : ℝ) * θ + p * (2 * Real.pi) ∧ θ₂ = (v.2 : ℝ) * θ + q * (2 * Real.pi)
  δ : ℝ
  δ_pos : 0 < δ
  sliceMap : (ℝ × ℝ × ℝ) → S.SliceInt
  sliceMap_zero : sliceMap (0, 0, 0) = q₀
  sliceMap_smooth : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, Coord4) ∞ sliceMap
    {w : ℝ × ℝ × ℝ | w.1 ^ 2 + w.2.1 ^ 2 < δ ^ 2 ∧ |w.2.2| < δ}
  sliceMap_equiv : ∀ (θ : ℝ) (w : ℝ × ℝ × ℝ), w.1 ^ 2 + w.2.1 ^ 2 < δ ^ 2 → |w.2.2| < δ →
    axialSlice S ((v.1 : ℝ) * θ) ((v.2 : ℝ) * θ) (sliceMap w) =
      sliceMap (Real.cos θ * w.1 - Real.sin θ * w.2.1, Real.sin θ * w.1 + Real.cos θ * w.2.1, w.2.2)
  sliceMap_regular_iff : ∀ w : ℝ × ℝ × ℝ, w.1 ^ 2 + w.2.1 ^ 2 < δ ^ 2 → |w.2.2| < δ →
    (S.sliceMarking.map (sliceMap w) ∈ regularExterior S ↔ w.1 ≠ 0 ∨ w.2.1 ≠ 0)
  sliceMap_axis_v : ∀ z : ℝ, |z| < δ →
    (v.1 : ℝ) • ΦSlice₁ S (sliceMap (0, 0, z)) + (v.2 : ℝ) • ΦSlice₂ S (sliceMap (0, 0, z)) = 0 ∧
    (u.1 : ℝ) • ΦSlice₁ S (sliceMap (0, 0, z)) + (u.2 : ℝ) • ΦSlice₂ S (sliceMap (0, 0, z)) ≠ 0
  F4_diffeo : ∀ w : ℝ × ℝ × ℝ, w.1 ^ 2 + w.2.1 ^ 2 < δ ^ 2 → |w.2.2| < δ →
    let F4 : Coord4 → S.SliceInt := fun x =>
      axialSlice S ((u.1 : ℝ) * x 0) ((u.2 : ℝ) * x 0) (sliceMap (x 1, x 2, x 3))
    Function.Bijective (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) F4 ![0, w.1, w.2.1, w.2.2])
  tube_open : IsOpen {q : S.SliceInt | ∃ θ₁ θ₂ : ℝ, ∃ w : ℝ × ℝ × ℝ,
    w.1 ^ 2 + w.2.1 ^ 2 < δ ^ 2 ∧ |w.2.2| < δ ∧ axialSlice S θ₁ θ₂ (sliceMap w) = q}
  tube_inj : ∀ (θ₁ θ₂ : ℝ) (w w' : ℝ × ℝ × ℝ),
    w.1 ^ 2 + w.2.1 ^ 2 < δ ^ 2 → |w.2.2| < δ →
    w'.1 ^ 2 + w'.2.1 ^ 2 < δ ^ 2 → |w'.2.2| < δ →
    (axialSlice S θ₁ θ₂ (sliceMap w) = sliceMap w' ↔
      ∃ (θ : ℝ) (p q : ℤ),
        θ₁ = (v.1 : ℝ) * θ + p * (2 * Real.pi) ∧ θ₂ = (v.2 : ℝ) * θ + q * (2 * Real.pi) ∧
        (Real.cos θ * w.1 - Real.sin θ * w.2.1, Real.sin θ * w.1 + Real.cos θ * w.2.1, w.2.2) = w')

/-- Upgrade an `OpenAxisSliceChart S q₀ v` directly to `OpenAxisBochnerChart S (S.sliceMarking.map q₀) v`. -/
def OpenAxisSliceChart.toOpenAxisBochnerChart {S : SmoothVacuumBlackHoleExterior}
    {q₀ : S.SliceInt} {v : ℤ × ℤ} (C : OpenAxisSliceChart S q₀ v) :
    OpenAxisBochnerChart S (S.sliceMarking.map q₀) v where
  v_prim := C.v_prim
  u := C.u
  unimodular := by rw [C.unimodular]; rfl
  δ := C.δ
  δ_pos := C.δ_pos
  map := fun w => S.sliceMarking.map (C.sliceMap w)
  map_smooth := S.sliceMarking.embedded.contMDiff.comp_contMDiffOn C.sliceMap_smooth
  map_zero := by rw [C.sliceMap_zero]
  map_mem_exterior := fun w _ _ => by
    have h := Set.mem_range_self (f := S.sliceMarking.map) (C.sliceMap w)
    rw [S.sliceMarking_range] at h; exact h.2
  map_regular_iff := C.sliceMap_regular_iff
  map_equivariant := fun θ w hw hz => by
    rw [← sliceMarking_axialSlice, C.sliceMap_equiv θ w hw hz]
  map_diffeo := fun w hw hz => by
    let F4 : Coord4 → S.SliceInt := fun x =>
      axialSlice S ((C.u.1 : ℝ) * x 0) ((C.u.2 : ℝ) * x 0) (C.sliceMap (x 1, x 2, x 3))
    let F5 : Coord5 → S.M := fun x =>
      S.stationFlow (x 0) (S.axialFlow ((C.u.1 : ℝ) * x 1) ((C.u.2 : ℝ) * x 1)
        (S.sliceMarking.map (C.sliceMap (x 2, x 3, x 4))))
    let lift : Coord5 → ℝ × S.SliceInt := fun x => (x 0, F4 ![x 1, x 2, x 3, x 4])
    have hF5_eq : F5 = sliceFlow S ∘ lift := by
      funext x
      simp only [F5, sliceFlow, lift, F4, Function.comp_apply, sliceMarking_axialSlice,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons]
    let x₀ : Coord5 := ![0, 0, w.1, w.2.1, w.2.2]
    have hD_open : IsOpen {z : ℝ × ℝ × ℝ | z.1 ^ 2 + z.2.1 ^ 2 < C.δ ^ 2 ∧ |z.2.2| < C.δ} :=
      (isOpen_lt (((continuous_fst).pow 2).add ((continuous_fst.comp continuous_snd).pow 2)) continuous_const).inter
        (isOpen_lt (continuous_snd.comp continuous_snd).abs continuous_const)
    let proj4 : Coord5 →L[ℝ] Coord4 :=
      ContinuousLinearMap.pi fun i : Fin 4 => ContinuousLinearMap.proj (R := ℝ) i.succ
    have hproj_eq : (fun x : Coord5 => (![x 1, x 2, x 3, x 4] : Coord4)) = proj4 := by
      funext x; ext i; fin_cases i <;> rfl
    have hproj_sm : ContMDiff 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord4) ∞ (fun x : Coord5 => (![x 1, x 2, x 3, x 4] : Coord4)) := by
      rw [hproj_eq]; exact proj4.contDiff.contMDiff
    have hF4_at : ContMDiffAt 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) ∞ F4 ![0, w.1, w.2.1, w.2.2] := by
      have hsl_at : ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, Coord4) ∞ C.sliceMap w :=
        C.sliceMap_smooth.contMDiffAt (hD_open.mem_nhds ⟨hw, hz⟩)
      have harg_sm : ContMDiff 𝓘(ℝ, Coord4) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (fun y : Coord4 => (y 1, y 2, y 3)) :=
        ((contDiff_apply ℝ (fun _ : Fin 4 => ℝ) (1 : Fin 4)).prodMk
          ((contDiff_apply ℝ (fun _ : Fin 4 => ℝ) (2 : Fin 4)).prodMk
            (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) (3 : Fin 4)))).contMDiff
      change ContMDiffAt 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) ∞
        ((fun p : (ℝ × ℝ) × S.SliceInt => axialSlice S p.1.1 p.1.2 p.2) ∘
          fun y : Coord4 => (((C.u.1 : ℝ) * y 0, (C.u.2 : ℝ) * y 0), C.sliceMap (y 1, y 2, y 3)))
        ![0, w.1, w.2.1, w.2.2]
      exact (axialSlice_smooth S).contMDiffAt.comp ![0, w.1, w.2.1, w.2.2]
        (((((contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) (0 : Fin 4))).contMDiff.contMDiffAt).prodMk
          ((contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) (0 : Fin 4))).contMDiff.contMDiffAt))).prodMk
          (hsl_at.comp ![0, w.1, w.2.1, w.2.2] harg_sm.contMDiffAt))
    have hpx₀ : (![x₀ 1, x₀ 2, x₀ 3, x₀ 4] : Coord4) = ![0, w.1, w.2.1, w.2.2] := by
      ext i; fin_cases i <;> rfl
    have hF4_at' : ContMDiffAt 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) ∞ F4 ![x₀ 1, x₀ 2, x₀ 3, x₀ 4] := by
      rwa [hpx₀]
    have hlift_sm : ContMDiffAt 𝓘(ℝ, Coord5) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord4)) ∞ lift x₀ :=
      (contDiff_apply ℝ (fun _ : Fin 5 => ℝ) (0 : Fin 5)).contMDiff.contMDiffAt.prodMk
        (ContMDiffAt.comp (g := F4) (f := fun x : Coord5 => (![x 1, x 2, x 3, x 4] : Coord4))
          x₀ hF4_at' hproj_sm.contMDiffAt)
    have hcomp := mfderiv_comp (I := 𝓘(ℝ, Coord5)) (I' := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord4))
      (I'' := 𝓘(ℝ, Coord5)) x₀ ((sliceFlow_smooth S).mdifferentiable (by simp) _)
      (hlift_sm.mdifferentiableAt (by simp))
    change Function.Bijective (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) F5 x₀)
    rw [hF5_eq, hcomp]
    refine (mfderiv_sliceFlow_bijective S (lift x₀)).comp ?_
    -- Show `mfderiv lift x₀` is bijective from `C.F4_diffeo w hw hz`!
    have hinj : Function.Injective (mfderiv 𝓘(ℝ, Coord5) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord4)) lift x₀) := by
      intro (a : Coord5) (b : Coord5) hab
      suffices h : a - b = 0 from sub_eq_zero.mp h
      set d : Coord5 := a - b
      have hd0 : mfderiv 𝓘(ℝ, Coord5) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord4)) lift x₀ d = 0 := by
        rw [map_sub, hab, sub_self]
      have hfst : mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, ℝ) (fun x : Coord5 => x 0) x₀ d = 0 := by
        have hc := mfderiv_comp_apply (I := 𝓘(ℝ, Coord5)) (I' := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord4))
          (I'' := 𝓘(ℝ, ℝ)) x₀ ((contMDiff_fst (n := ∞)).mdifferentiable (by simp) _)
          (hlift_sm.mdifferentiableAt (by simp)) d
        change mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, ℝ) (Prod.fst ∘ lift) x₀ d = 0
        rw [hc, hd0, map_zero]
      have hd_0 : d 0 = 0 := by
        have hlin : HasFDerivAt (fun x : Coord5 => x 0)
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) 0) x₀ :=
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) 0).hasFDerivAt
        rw [mfderiv_eq_fderiv, hlin.fderiv] at hfst; exact hfst
      have hsnd : mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord4) (fun x : Coord5 => F4 ![x 1, x 2, x 3, x 4]) x₀ d = 0 := by
        have hc := mfderiv_comp_apply (I := 𝓘(ℝ, Coord5)) (I' := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord4))
          (I'' := 𝓘(ℝ, Coord4)) x₀ ((contMDiff_snd (n := ∞)).mdifferentiable (by simp) _)
          (hlift_sm.mdifferentiableAt (by simp)) d
        change mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord4) (Prod.snd ∘ lift) x₀ d = 0
        rw [hc, hd0, map_zero]
      have hcomp2 := mfderiv_comp_apply (I := 𝓘(ℝ, Coord5)) (I' := 𝓘(ℝ, Coord4))
        (I'' := 𝓘(ℝ, Coord4)) x₀ (hF4_at'.mdifferentiableAt (by simp))
        (hproj_sm.mdifferentiable (by simp) x₀) d
      have hproj_d : (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord4) (fun x : Coord5 => (![x 1, x 2, x 3, x 4] : Coord4)) x₀ d : Coord4) =
          ![d 1, d 2, d 3, d 4] := by
        rw [hproj_eq, mfderiv_eq_fderiv, proj4.hasFDerivAt.fderiv]
        change proj4 d = ![d 1, d 2, d 3, d 4]
        ext i; fin_cases i <;> rfl
      change mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord4) (F4 ∘ fun x : Coord5 => ![x 1, x 2, x 3, x 4]) x₀ d = 0 at hsnd
      rw [hcomp2, hproj_d] at hsnd
      have hsnd' : mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) F4 ![0, w.1, w.2.1, w.2.2] ![d 1, d 2, d 3, d 4] = 0 := by
        rw [← hpx₀]; exact hsnd
      have h40 : (![d 1, d 2, d 3, d 4] : Coord4) = 0 :=
        (C.F4_diffeo w hw hz).1 (by rw [hsnd', map_zero])
      ext i; fin_cases i
      · exact hd_0
      · exact congrFun h40 0
      · exact congrFun h40 1
      · exact congrFun h40 2
      · exact congrFun h40 3
    have hdim : Module.finrank ℝ Coord5 = Module.finrank ℝ (ℝ × Coord4) := by
      simp [Module.finrank_prod]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj⟩

/-- Initial stabilizer and orthonormal frame `(e_u, f 0, f 1, f 2)` at an open axis point `q₀`.
Split out of `open_axis_isotropy` for fast elaboration. -/
private theorem open_axis_initial_frame (S : SmoothVacuumBlackHoleExterior) {q₀ : S.SliceInt}
    (hnotreg : S.sliceMarking.map q₀ ∉ regularExterior S)
    (hnotcor : S.sliceMarking.map q₀ ∉ axisCorners S) :
    ∃ (v u : ℤ × ℤ) (e_u : TangentSpace 𝓘(ℝ, Coord4) q₀) (f : Fin 3 → TangentSpace 𝓘(ℝ, Coord4) q₀)
      (nu : ℝ),
      PrimitiveLatticeVec v ∧ v.1 * u.2 - v.2 * u.1 = 1 ∧
      (∀ θ : ℝ, axialSlice S ((v.1 : ℝ) * θ) ((v.2 : ℝ) * θ) q₀ = q₀) ∧
      (v.1 : ℝ) • ΦSlice₁ S q₀ + (v.2 : ℝ) • ΦSlice₂ S q₀ = 0 ∧
      (u.1 : ℝ) • ΦSlice₁ S q₀ + (u.2 : ℝ) • ΦSlice₂ S q₀ ≠ 0 ∧
      0 < nu ∧ (u.1 : ℝ) • ΦSlice₁ S q₀ + (u.2 : ℝ) • ΦSlice₂ S q₀ = nu • e_u ∧
      (gSlice S).form q₀ e_u e_u = 1 ∧
      (∀ i : Fin 3, (gSlice S).form q₀ e_u (f i) = 0) ∧
      (∀ i j : Fin 3, (gSlice S).form q₀ (f i) (f j) = if i = j then 1 else 0) ∧
      (∀ {θ₁ θ₂ : ℝ}, axialSlice S θ₁ θ₂ q₀ = q₀ → axialSliceIsoCLM S θ₁ θ₂ q₀ e_u = e_u) := by
  have hnotlin : ¬ (∀ c : Fin 2 → ℝ, c 0 • ΦSlice₁ S q₀ + c 1 • ΦSlice₂ S q₀ = 0 → c = 0) :=
    fun h => hnotreg ((sliceMarking_mem_regularExterior_iff S q₀).mpr h)
  push Not at hnotlin
  obtain ⟨c, hc_zero, hc_ne⟩ := hnotlin
  have hc_pair_ne : c 0 ≠ 0 ∨ c 1 ≠ 0 := by
    by_contra h; push Not at h; apply hc_ne; ext i; fin_cases i <;> [exact h.1; exact h.2]
  have hΦ_ne : ΦSlice₁ S q₀ ≠ 0 ∨ ΦSlice₂ S q₀ ≠ 0 := by
    by_contra h; push Not at h
    exact hnotcor ((sliceMarking_mem_axisCorners_iff S q₀).mpr h)
  let K : Set (ℝ × ℝ) := {x : ℝ × ℝ | axialSlice S x.1 x.2 q₀ = q₀}
  have hK_closed : IsClosed K :=
    isClosed_eq ((axialSlice_smooth S).continuous.comp (continuous_id.prodMk continuous_const)) continuous_const
  have hK_zero : (0, 0) ∈ K := axialSlice_zero S q₀
  have hK_add : ∀ x y, x ∈ K → y ∈ K → x + y ∈ K := fun x y hx hy => by
    change axialSlice S (x.1 + y.1) (x.2 + y.2) q₀ = q₀; rw [axialSlice_add, hy, hx]
  have hK_neg : ∀ x, x ∈ K → -x ∈ K := fun x hx => by
    change axialSlice S (-x.1) (-x.2) q₀ = q₀
    have h1 := axialSlice_add S (-x.1) (-x.2) x.1 x.2 q₀
    rw [neg_add_cancel, neg_add_cancel, axialSlice_zero, hx] at h1; exact h1.symm
  have hK_per1 : (2 * Real.pi, 0) ∈ K := by
    change axialSlice S (2 * Real.pi) 0 q₀ = q₀
    simpa [axialSlice_zero] using axialSlice_period₁ S 0 0 q₀
  have hK_per2 : (0, 2 * Real.pi) ∈ K := by
    change axialSlice S 0 (2 * Real.pi) q₀ = q₀
    simpa [axialSlice_zero] using axialSlice_period₂ S 0 0 q₀
  have hK_proper : K ≠ Set.univ := by
    intro huniv
    have h1 : (fun θ => axialSlice S θ 0 q₀) = fun _ => q₀ := funext fun θ => Set.eq_univ_iff_forall.mp huniv (θ, 0)
    have h2 : (fun θ => axialSlice S 0 θ q₀) = fun _ => q₀ := funext fun θ => Set.eq_univ_iff_forall.mp huniv (0, θ)
    have hΦ1 : ΦSlice₁ S q₀ = 0 := by unfold ΦSlice₁; rw [h1, mfderiv_const]; rfl
    have hΦ2 : ΦSlice₂ S q₀ = 0 := by unfold ΦSlice₂; rw [h2, mfderiv_const]; rfl
    rcases hΦ_ne with h | h <;> contradiction
  have hK_line : ∀ t : ℝ, (t * c 0, t * c 1) ∈ K := fun t => by
    change axialSlice S (t * c 0) (t * c 1) q₀ = q₀
    simpa only [mul_comm t] using axialSlice_fix_of_lincomb_zero S hc_zero t
  obtain ⟨v, hv_prim, _, hv_K⟩ := exists_primitive_of_closed_subgroup_line K hK_closed hK_zero
    hK_add hK_neg hK_per1 hK_per2 hK_proper hc_pair_ne hK_line
  obtain ⟨u, hunim⟩ := exists_bezout_complement v hv_prim
  have hv_fix : ∀ θ : ℝ, axialSlice S ((v.1 : ℝ) * θ) ((v.2 : ℝ) * θ) q₀ = q₀ := fun θ => by
    have h := hv_K θ
    change axialSlice S (θ * (v.1 : ℝ)) (θ * (v.2 : ℝ)) q₀ = q₀ at h
    simpa only [mul_comm θ] using h
  have hv_van : (v.1 : ℝ) • ΦSlice₁ S q₀ + (v.2 : ℝ) • ΦSlice₂ S q₀ = 0 := by
    have h1 := mfderiv_axialSlice_lincomb S (v.1 : ℝ) (v.2 : ℝ) q₀
    have hconst : (fun t : ℝ => axialSlice S ((v.1 : ℝ) * t) ((v.2 : ℝ) * t) q₀) = fun _ => q₀ :=
      funext hv_fix
    rw [hconst, mfderiv_const] at h1; exact h1.symm
  let Xu : TangentSpace 𝓘(ℝ, Coord4) q₀ := (u.1 : ℝ) • ΦSlice₁ S q₀ + (u.2 : ℝ) • ΦSlice₂ S q₀
  have hXu_ne : Xu ≠ 0 := by
    intro h0
    have hdet_r : (v.1 : ℝ) * (u.2 : ℝ) - (v.2 : ℝ) * (u.1 : ℝ) = 1 := by exact_mod_cast hunim
    have hΦ1 : ΦSlice₁ S q₀ = 0 := by
      have hcoef : (u.2 : ℝ) * (v.1 : ℝ) - (v.2 : ℝ) * (u.1 : ℝ) = 1 := by linarith
      have h1 : (u.2 : ℝ) • ((v.1 : ℝ) • ΦSlice₁ S q₀ + (v.2 : ℝ) • ΦSlice₂ S q₀) -
          (v.2 : ℝ) • Xu = ΦSlice₁ S q₀ := by
        calc (u.2 : ℝ) • ((v.1 : ℝ) • ΦSlice₁ S q₀ + (v.2 : ℝ) • ΦSlice₂ S q₀) - (v.2 : ℝ) • Xu
            = ((u.2 : ℝ) * (v.1 : ℝ) - (v.2 : ℝ) * (u.1 : ℝ)) • ΦSlice₁ S q₀ := by dsimp only [Xu]; module
          _ = ΦSlice₁ S q₀ := by rw [hcoef, one_smul]
      rw [← h1, hv_van, h0]; simp
    have hΦ2 : ΦSlice₂ S q₀ = 0 := by
      have hcoef : (v.1 : ℝ) * (u.2 : ℝ) - (u.1 : ℝ) * (v.2 : ℝ) = 1 := by linarith
      have h2 : (v.1 : ℝ) • Xu - (u.1 : ℝ) • ((v.1 : ℝ) • ΦSlice₁ S q₀ + (v.2 : ℝ) • ΦSlice₂ S q₀) =
          ΦSlice₂ S q₀ := by
        calc (v.1 : ℝ) • Xu - (u.1 : ℝ) • ((v.1 : ℝ) • ΦSlice₁ S q₀ + (v.2 : ℝ) • ΦSlice₂ S q₀)
            = ((v.1 : ℝ) * (u.2 : ℝ) - (u.1 : ℝ) * (v.2 : ℝ)) • ΦSlice₂ S q₀ := by dsimp only [Xu]; module
          _ = ΦSlice₂ S q₀ := by rw [hcoef, one_smul]
      rw [← h2, hv_van, h0]; simp
    rcases hΦ_ne with h | h <;> contradiction
  let B := (gSlice S).form q₀
  have hB_symm : ∀ x y, B x y = B y x := (gSlice S).symmetric q₀
  have hB_pos : ∀ w, w ≠ 0 → 0 < B w w := fun w hw => gSlice_pos S q₀ hw
  let nu := Real.sqrt (B Xu Xu)
  have hnu_pos : 0 < nu := Real.sqrt_pos.mpr (hB_pos _ hXu_ne)
  let e_u : TangentSpace 𝓘(ℝ, Coord4) q₀ := nu⁻¹ • Xu
  have hXu_eu : Xu = nu • e_u := by dsimp only [e_u]; rw [smul_smul, mul_inv_cancel₀ hnu_pos.ne', one_smul]
  have heu_unit : B e_u e_u = 1 := by
    simp only [e_u, B, map_smul, _root_.smul_apply, smul_eq_mul]
    have hsq : nu ^ 2 = B Xu Xu := Real.sq_sqrt (hB_pos _ hXu_ne).le
    rw [← hsq]; field_simp [hnu_pos.ne']
  have hex_orth3 : ∃ f : Fin 3 → TangentSpace 𝓘(ℝ, Coord4) q₀,
      (∀ i, B e_u (f i) = 0) ∧ (∀ i j, B (f i) (f j) = if i = j then 1 else 0) := by
    let P1 : TangentSpace 𝓘(ℝ, Coord4) q₀ →ₗ[ℝ] ℝ :=
      { toFun := fun w => B e_u w, map_add' := fun _ _ => by simp [B], map_smul' := fun _ _ => by simp [B] }
    have h1 : ∃ w₀ : TangentSpace 𝓘(ℝ, Coord4) q₀, w₀ ≠ 0 ∧ B e_u w₀ = 0 := by
      by_contra h; push Not at h
      have hinj : Function.Injective P1 := by
        rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro w hw; by_contra hwn; exact h w hwn hw
      have hle := LinearMap.finrank_le_finrank_of_injective hinj
      have hd1 : Module.finrank ℝ (TangentSpace 𝓘(ℝ, Coord4) q₀) = 4 := by
        change Module.finrank ℝ (Fin 4 → ℝ) = 4; simp
      have hd2 : Module.finrank ℝ ℝ = 1 := by simp
      omega
    obtain ⟨w₀, hw0_ne, hw0_o⟩ := h1
    let nw0 := Real.sqrt (B w₀ w₀)
    have hp0 : 0 < nw0 := Real.sqrt_pos.mpr (hB_pos _ hw0_ne)
    let f₀ := nw0⁻¹ • w₀
    have hf0_u : B f₀ f₀ = 1 := by
      simp only [f₀, B, map_smul, _root_.smul_apply, smul_eq_mul]
      have hsq : nw0 ^ 2 = B w₀ w₀ := Real.sq_sqrt (hB_pos _ hw0_ne).le
      rw [← hsq]; field_simp [hp0.ne']
    have hf0_o : B e_u f₀ = 0 := by simp [f₀, B, hw0_o]
    let P2 : TangentSpace 𝓘(ℝ, Coord4) q₀ →ₗ[ℝ] (Fin 2 → ℝ) :=
      { toFun := fun w => ![B e_u w, B f₀ w]
        map_add' := fun _ _ => by ext i; fin_cases i <;> simp [B]
        map_smul' := fun _ _ => by ext i; fin_cases i <;> simp [B] }
    have h2 : ∃ w₁ : TangentSpace 𝓘(ℝ, Coord4) q₀, w₁ ≠ 0 ∧ B e_u w₁ = 0 ∧ B f₀ w₁ = 0 := by
      by_contra h; push Not at h
      have hinj : Function.Injective P2 := by
        rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro w hw; by_contra hwn
        exact h w hwn (congrFun hw 0) (congrFun hw 1)
      have hle := LinearMap.finrank_le_finrank_of_injective hinj
      have hd1 : Module.finrank ℝ (TangentSpace 𝓘(ℝ, Coord4) q₀) = 4 := by
        change Module.finrank ℝ (Fin 4 → ℝ) = 4; simp
      have hd2 : Module.finrank ℝ (Fin 2 → ℝ) = 2 := by simp
      omega
    obtain ⟨w₁, hw1_ne, hw1_ou, hw1_o0⟩ := h2
    let nw1 := Real.sqrt (B w₁ w₁)
    have hp1 : 0 < nw1 := Real.sqrt_pos.mpr (hB_pos _ hw1_ne)
    let f₁ := nw1⁻¹ • w₁
    have hf1_u : B f₁ f₁ = 1 := by
      simp only [f₁, B, map_smul, _root_.smul_apply, smul_eq_mul]
      have hsq : nw1 ^ 2 = B w₁ w₁ := Real.sq_sqrt (hB_pos _ hw1_ne).le
      rw [← hsq]; field_simp [hp1.ne']
    have hf1_ou : B e_u f₁ = 0 := by simp [f₁, B, hw1_ou]
    have hf1_o0 : B f₀ f₁ = 0 := by simp [f₁, B, hw1_o0]
    let P3 : TangentSpace 𝓘(ℝ, Coord4) q₀ →ₗ[ℝ] (Fin 3 → ℝ) :=
      { toFun := fun w => ![B e_u w, B f₀ w, B f₁ w]
        map_add' := fun _ _ => by ext i; fin_cases i <;> simp [B]
        map_smul' := fun _ _ => by ext i; fin_cases i <;> simp [B] }
    have h3 : ∃ w₂ : TangentSpace 𝓘(ℝ, Coord4) q₀, w₂ ≠ 0 ∧ B e_u w₂ = 0 ∧ B f₀ w₂ = 0 ∧ B f₁ w₂ = 0 := by
      by_contra h; push Not at h
      have hinj : Function.Injective P3 := by
        rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro w hw; by_contra hwn
        exact h w hwn (congrFun hw 0) (congrFun hw 1) (congrFun hw 2)
      have hle := LinearMap.finrank_le_finrank_of_injective hinj
      have hd1 : Module.finrank ℝ (TangentSpace 𝓘(ℝ, Coord4) q₀) = 4 := by
        change Module.finrank ℝ (Fin 4 → ℝ) = 4; simp
      have hd2 : Module.finrank ℝ (Fin 3 → ℝ) = 3 := by simp
      omega
    obtain ⟨w₂, hw2_ne, hw2_ou, hw2_o0, hw2_o1⟩ := h3
    let nw2 := Real.sqrt (B w₂ w₂)
    have hp2 : 0 < nw2 := Real.sqrt_pos.mpr (hB_pos _ hw2_ne)
    let f₂ := nw2⁻¹ • w₂
    have hf2_u : B f₂ f₂ = 1 := by
      simp only [f₂, B, map_smul, _root_.smul_apply, smul_eq_mul]
      have hsq : nw2 ^ 2 = B w₂ w₂ := Real.sq_sqrt (hB_pos _ hw2_ne).le
      rw [← hsq]; field_simp [hp2.ne']
    have hf2_ou : B e_u f₂ = 0 := by simp [f₂, B, hw2_ou]
    have hf2_o0 : B f₀ f₂ = 0 := by simp [f₂, B, hw2_o0]
    have hf2_o1 : B f₁ f₂ = 0 := by simp [f₂, B, hw2_o1]
    refine ⟨![f₀, f₁, f₂], fun i => by fin_cases i <;> simp [hf0_o, hf1_ou, hf2_ou], fun i j => ?_⟩
    fin_cases i <;> fin_cases j <;>
      simp [hf0_u, hf1_u, hf2_u, hf1_o0, hf2_o0, hf2_o1,
        hB_symm f₁ f₀, hB_symm f₂ f₀, hB_symm f₂ f₁]
  obtain ⟨f, hf_ou, hf_on⟩ := hex_orth3
  have hL_eu : ∀ {θ₁ θ₂ : ℝ}, axialSlice S θ₁ θ₂ q₀ = q₀ → axialSliceIsoCLM S θ₁ θ₂ q₀ e_u = e_u := by
    intro θ₁ θ₂ hfix
    dsimp only [e_u, Xu]
    rw [map_smul, map_add, map_smul, map_smul, axialSliceIsoCLM_ΦSlice₁ S hfix, axialSliceIsoCLM_ΦSlice₂ S hfix]
  exact ⟨v, u, e_u, f, nu, hv_prim, hunim, hv_fix, hv_van, hXu_ne, hnu_pos, hXu_eu,
    heu_unit, hf_ou, hf_on, hL_eu⟩

/-- Isotropy classification at an open axis point `q₀ ∈ S.SliceInt`: finds the primitive circle
stabilizer `S¹_v`, Bezout complement `u`, and `gSlice`-orthonormal frame `(e_u, e_z, e₁, e₂)`
normalizing the `SO(3)` isotropy representation. Split out of `openAxisSliceChart_exists` for fast
elaboration. -/
private theorem open_axis_isotropy (S : SmoothVacuumBlackHoleExterior) {q₀ : S.SliceInt}
    (hnotreg : S.sliceMarking.map q₀ ∉ regularExterior S)
    (hnotcor : S.sliceMarking.map q₀ ∉ axisCorners S) :
    ∃ (v u : ℤ × ℤ) (e_u : TangentSpace 𝓘(ℝ, Coord4) q₀) (eN : Fin 3 → TangentSpace 𝓘(ℝ, Coord4) q₀)
      (nu : ℝ),
      PrimitiveLatticeVec v ∧ v.1 * u.2 - v.2 * u.1 = 1 ∧
      (∀ θ : ℝ, axialSlice S ((v.1 : ℝ) * θ) ((v.2 : ℝ) * θ) q₀ = q₀) ∧
      (v.1 : ℝ) • ΦSlice₁ S q₀ + (v.2 : ℝ) • ΦSlice₂ S q₀ = 0 ∧
      (u.1 : ℝ) • ΦSlice₁ S q₀ + (u.2 : ℝ) • ΦSlice₂ S q₀ ≠ 0 ∧
      0 < nu ∧ (u.1 : ℝ) • ΦSlice₁ S q₀ + (u.2 : ℝ) • ΦSlice₂ S q₀ = nu • e_u ∧
      (gSlice S).form q₀ e_u e_u = 1 ∧
      (∀ j : Fin 3, (gSlice S).form q₀ e_u (eN j) = 0) ∧
      (∀ i j : Fin 3, (gSlice S).form q₀ (eN i) (eN j) = if i = j then 1 else 0) ∧
      (∀ θ : ℝ,
        axialSliceIsoCLM S ((v.1 : ℝ) * θ) ((v.2 : ℝ) * θ) q₀ (eN 0) = eN 0 ∧
        axialSliceIsoCLM S ((v.1 : ℝ) * θ) ((v.2 : ℝ) * θ) q₀ (eN 1) =
          Real.cos θ • eN 1 + Real.sin θ • eN 2 ∧
        axialSliceIsoCLM S ((v.1 : ℝ) * θ) ((v.2 : ℝ) * θ) q₀ (eN 2) =
          (-Real.sin θ) • eN 1 + Real.cos θ • eN 2) ∧
      (∀ θ₁ θ₂ : ℝ, axialSlice S θ₁ θ₂ q₀ = q₀ ↔
        ∃ (θ : ℝ) (p q : ℤ),
          θ₁ = (v.1 : ℝ) * θ + p * (2 * Real.pi) ∧ θ₂ = (v.2 : ℝ) * θ + q * (2 * Real.pi)) := by
  obtain ⟨v, u, e_u, f, nu, hv_prim, hunim, hv_fix, hv_van, hXu_ne, hnu_pos, hXu_eu,
    heu_unit, hf_ou, hf_on, hL_eu⟩ := open_axis_initial_frame S hnotreg hnotcor
  let B := (gSlice S).form q₀
  have hB_symm : ∀ x y, B x y = B y x := (gSlice S).symmetric q₀
  let eb0 : Fin 4 → TangentSpace 𝓘(ℝ, Coord4) q₀ := ![e_u, f 0, f 1, f 2]
  have heb0_on : ∀ i j : Fin 4, B (eb0 i) (eb0 j) = if i = j then 1 else 0 := by
    intro i j; fin_cases i <;> fin_cases j <;>
      simp [B, eb0, heu_unit, hf_ou, hf_on, hB_symm (f 0) e_u, hB_symm (f 1) e_u, hB_symm (f 2) e_u]
  let R3_of : ℝ → ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun θ₁ θ₂ =>
    Matrix.of fun i j => B (f i) (axialSliceIsoCLM S θ₁ θ₂ q₀ (f j))
  have hstab_so3 : ∀ {θ₁ θ₂ : ℝ} (hfix : axialSlice S θ₁ θ₂ q₀ = q₀),
      (R3_of θ₁ θ₂)ᵀ * R3_of θ₁ θ₂ = 1 ∧ (R3_of θ₁ θ₂).det = 1 ∧
      (∀ v, v = ∑ i : Fin 4, B (eb0 i) v • eb0 i) ∧
      (∀ j : Fin 3, axialSliceIsoCLM S θ₁ θ₂ q₀ (f j) = ∑ i : Fin 3, R3_of θ₁ θ₂ i j • f i) := by
    intro θ₁ θ₂ hfix
    obtain ⟨hM_orth, hM_det, hexp, hM_sum⟩ := axialSlice_isotropy_matrix_so4 S eb0 heb0_on hfix
    let L := axialSliceIsoCLM S θ₁ θ₂ q₀
    let M : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j => B (eb0 i) (L (eb0 j))
    have hL_isom : ∀ x y, B (L x) (L y) = B x y := axialSliceIsoCLM_isom S hfix
    have hcol0 : ∀ a : Fin 4, M a 0 = if a = 0 then 1 else 0 := fun a => by
      change B (eb0 a) (L e_u) = _; rw [hL_eu hfix]; exact heb0_on a 0
    have hrow0 : ∀ b : Fin 4, M 0 b = if b = 0 then 1 else 0 := fun b => by
      change B (eb0 0) (L (eb0 b)) = _
      have heu : eb0 0 = e_u := rfl
      rw [heu, ← hL_eu hfix, hL_isom, ← heu]; simpa [eq_comm] using heb0_on 0 b
    have hsub_eq : ∀ i j : Fin 3, M i.succ j.succ = R3_of θ₁ θ₂ i j := fun i j => by
      fin_cases i <;> fin_cases j <;> rfl
    have hR_orth : (R3_of θ₁ θ₂)ᵀ * R3_of θ₁ θ₂ = 1 := by
      ext i j
      have h1 := congrFun (congrFun hM_orth i.succ) j.succ
      change (Mᵀ * M) i.succ j.succ = _ at h1
      rw [Matrix.mul_apply, Fin.sum_univ_succ] at h1
      simp only [Matrix.transpose_apply, hrow0, Fin.succ_ne_zero, ↓reduceIte, zero_mul, zero_add,
        hsub_eq, Matrix.one_apply, Fin.succ_inj] at h1
      simpa [Matrix.mul_apply, Matrix.one_apply] using h1
    have hR_det : (R3_of θ₁ θ₂).det = 1 := by
      have hd : M.det = 1 := hM_det
      rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ] at hd
      have hrest : ∀ j : Fin 3, (-1 : ℝ) ^ (j.succ : ℕ) * M 0 j.succ *
          (M.submatrix Fin.succ j.succ.succAbove).det = 0 := fun j => by
        rw [hrow0 j.succ]; simp
      rw [Finset.sum_eq_zero (fun j _ => hrest j), add_zero, hrow0 0] at hd
      simp only [↓reduceIte, Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero] at hd
      have hsub : M.submatrix Fin.succ Fin.succ = R3_of θ₁ θ₂ := by ext i j; exact hsub_eq i j
      rwa [hsub] at hd
    refine ⟨hR_orth, hR_det, hexp, fun j => ?_⟩
    have hfj : eb0 j.succ = f j := by fin_cases j <;> rfl
    have h := hM_sum j.succ
    rw [hfj] at h
    change L (f j) = ∑ i : Fin 4, M i j.succ • eb0 i at h
    rw [h, Fin.sum_univ_succ, hrow0 j.succ]
    simp only [Fin.succ_ne_zero, ↓reduceIte, zero_smul, zero_add, hsub_eq]
    refine Finset.sum_congr rfl fun i _ => by fin_cases i <;> rfl
  have hR3_add : ∀ {a₁ a₂ b₁ b₂ : ℝ}, axialSlice S a₁ a₂ q₀ = q₀ → axialSlice S b₁ b₂ q₀ = q₀ →
      R3_of (a₁ + b₁) (a₂ + b₂) = R3_of a₁ a₂ * R3_of b₁ b₂ := by
    intro a₁ a₂ b₁ b₂ ha hb
    obtain ⟨_, _, _, hA⟩ := hstab_so3 ha
    obtain ⟨_, _, _, hB⟩ := hstab_so3 hb
    ext i j
    change B (f i) (axialSliceIsoCLM S (a₁ + b₁) (a₂ + b₂) q₀ (f j)) = _
    rw [axialSliceIsoCLM_comp S hb, ContinuousLinearMap.comp_apply, hB j, map_sum, map_sum,
      Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, hA k, map_smul, smul_eq_mul, map_sum]
    simp only [B, map_smul, smul_eq_mul, hf_on, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    exact mul_comm _ _
  let R : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun t => R3_of ((v.1 : ℝ) * t) ((v.2 : ℝ) * t)
  have hR_cont : Continuous R := by
    rw [continuous_pi_iff]; intro i; rw [continuous_pi_iff]; intro j
    rw [continuous_iff_continuousAt]; intro t₀
    have hact_sm : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord4)) 𝓘(ℝ, Coord4) ∞
        (fun z : ℝ × S.SliceInt => axialSlice S ((v.1 : ℝ) * z.1) ((v.2 : ℝ) * z.1) z.2) :=
      (axialSlice_smooth S).comp
        ((((contDiff_const.mul contDiff_id).contMDiff.comp contMDiff_fst).prodMk
          ((contDiff_const.mul contDiff_id).contMDiff.comp contMDiff_fst)).prodMk contMDiff_snd)
    have hcm := continuousAt_mfderiv_isotropy (fun t q => axialSlice S ((v.1 : ℝ) * t) ((v.2 : ℝ) * t) q)
      hact_sm hv_fix (f j) (x₀ := t₀)
    exact ((gSlice S).form q₀ (f i)).continuous.continuousAt.comp hcm
  have hR_so3 : ∀ t, (R t)ᵀ * R t = 1 ∧ (R t).det = 1 := fun t =>
    ⟨(hstab_so3 (hv_fix t)).1, (hstab_so3 (hv_fix t)).2.1⟩
  have hR_0 : R 0 = 1 := by
    ext i j
    change B (f i) (axialSliceIsoCLM S ((v.1 : ℝ) * 0) ((v.2 : ℝ) * 0) q₀ (f j)) = _
    rw [mul_zero, mul_zero, axialSliceIsoCLM_zero, ContinuousLinearMap.id_apply, hf_on, Matrix.one_apply]
  have hR_add : ∀ s t, R (s + t) = R s * R t := fun s t => by
    dsimp only [R]; rw [mul_add, mul_add]; exact hR3_add (hv_fix s) (hv_fix t)
  have hR3_faith : ∀ {θ₁ θ₂ : ℝ}, axialSlice S θ₁ θ₂ q₀ = q₀ → R3_of θ₁ θ₂ = 1 →
      ∃ p q : ℤ, θ₁ = p * (2 * Real.pi) ∧ θ₂ = q * (2 * Real.pi) := by
    intro θ₁ θ₂ hfix h1
    apply axialSlice_fix_tangent_imp_period' S hfix
    obtain ⟨_, _, hexp, hsum⟩ := hstab_so3 hfix
    have hL_f : ∀ j : Fin 3, axialSliceIsoCLM S θ₁ θ₂ q₀ (f j) = f j := fun j => by
      rw [hsum j, h1]
      simp only [Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte]
    intro w
    conv_lhs => rw [hexp w]
    rw [map_sum]
    conv_rhs => rw [hexp w]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul]; congr 1
    fin_cases i
    · exact hL_eu hfix
    · exact hL_f 0
    · exact hL_f 1
    · exact hL_f 2
  have hR_nt : ∃ t₀ : ℝ, R t₀ ≠ 1 := by
    let Mv : ℝ := |(v.1 : ℝ)| + |(v.2 : ℝ)| + 1
    have hMv_pos : 0 < Mv := by positivity
    let t₀ : ℝ := Real.pi / Mv
    have ht₀_pos : 0 < t₀ := div_pos Real.pi_pos hMv_pos
    refine ⟨t₀, fun hR1 => ?_⟩
    obtain ⟨p, q, hp, hq⟩ := hR3_faith (hv_fix t₀) hR1
    have hlt1 : |(v.1 : ℝ) * t₀| < 2 * Real.pi := by
      rw [abs_mul, abs_of_pos ht₀_pos]
      have hdiv : |(v.1 : ℝ)| / Mv < 1 := (div_lt_one hMv_pos).mpr (by dsimp only [Mv]; linarith [abs_nonneg (v.2 : ℝ)])
      have heq : |(v.1 : ℝ)| * (Real.pi / Mv) = (|(v.1 : ℝ)| / Mv) * Real.pi := by ring
      dsimp only [t₀]; rw [heq]
      have h1 : (|(v.1 : ℝ)| / Mv) * Real.pi < 1 * Real.pi := mul_lt_mul_of_pos_right hdiv Real.pi_pos
      linarith [Real.pi_pos]
    have hlt2 : |(v.2 : ℝ) * t₀| < 2 * Real.pi := by
      rw [abs_mul, abs_of_pos ht₀_pos]
      have hdiv : |(v.2 : ℝ)| / Mv < 1 := (div_lt_one hMv_pos).mpr (by dsimp only [Mv]; linarith [abs_nonneg (v.1 : ℝ)])
      have heq : |(v.2 : ℝ)| * (Real.pi / Mv) = (|(v.2 : ℝ)| / Mv) * Real.pi := by ring
      dsimp only [t₀]; rw [heq]
      have h1 : (|(v.2 : ℝ)| / Mv) * Real.pi < 1 * Real.pi := mul_lt_mul_of_pos_right hdiv Real.pi_pos
      linarith [Real.pi_pos]
    have hp0 : p = 0 := by
      by_contra h; have h1 : (1 : ℝ) ≤ |(p : ℝ)| := by exact_mod_cast Int.one_le_abs h
      rw [hp, abs_mul, abs_of_pos (by linarith [Real.pi_pos] : 0 < 2 * Real.pi)] at hlt1
      have h2 : 1 * (2 * Real.pi) ≤ |(p : ℝ)| * (2 * Real.pi) :=
        mul_le_mul_of_nonneg_right h1 (by linarith [Real.pi_pos])
      linarith
    have hq0 : q = 0 := by
      by_contra h; have h1 : (1 : ℝ) ≤ |(q : ℝ)| := by exact_mod_cast Int.one_le_abs h
      rw [hq, abs_mul, abs_of_pos (by linarith [Real.pi_pos] : 0 < 2 * Real.pi)] at hlt2
      have h2 : 1 * (2 * Real.pi) ≤ |(q : ℝ)| * (2 * Real.pi) :=
        mul_le_mul_of_nonneg_right h1 (by linarith [Real.pi_pos])
      linarith
    have hv1 : v.1 = 0 := by
      rw [hp0] at hp; simp only [Int.cast_zero, zero_mul, mul_eq_zero, Int.cast_eq_zero] at hp
      exact hp.resolve_right ht₀_pos.ne'
    have hv2 : v.2 = 0 := by
      rw [hq0] at hq; simp only [Int.cast_zero, zero_mul, mul_eq_zero, Int.cast_eq_zero] at hq
      exact hq.resolve_right ht₀_pos.ne'
    have hgp : Int.gcd v.1 v.2 = 1 := hv_prim
    rw [hv1, hv2] at hgp; norm_num at hgp
  obtain ⟨Q, freq, hQ_orth, hQ_det, hfreq_pos, hQ_conj⟩ :=
    so3_oneParam_normal_form R hR_cont hR_so3 hR_0 hR_add hR_nt
  have hQ_mul_T : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQ_orth
  have hfreq_one : freq = 1 := by
    have hR2pi : R (2 * Real.pi) = 1 := by
      ext i j
      change B (f i) (axialSliceIsoCLM S ((v.1 : ℝ) * (2 * Real.pi)) ((v.2 : ℝ) * (2 * Real.pi)) q₀ (f j)) = _
      have hper := axialSliceIsoCLM_period_z S v.1 v.2 0 0 q₀
      simp only [zero_add] at hper
      rw [hper, axialSliceIsoCLM_zero, ContinuousLinearMap.id_apply, hf_on, Matrix.one_apply]
    have hrot_2pi : rot2 (freq * (2 * Real.pi)) = 1 := by
      have h1 := hQ_conj (2 * Real.pi)
      rw [hR2pi, Matrix.mul_one, hQ_orth] at h1
      ext i j
      have hij := congrFun (congrFun h1.symm i.succ) j.succ
      fin_cases i <;> fin_cases j <;> simpa [blockDiag12] using hij
    obtain ⟨k, hk⟩ := (rot2_eq_one_iff _).mp hrot_2pi
    have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
    have hfreq_k : freq = (k : ℝ) := mul_right_cancel₀ h2pi_ne hk
    have hk_pos : 0 < k := by exact_mod_cast (hfreq_k ▸ hfreq_pos : (0 : ℝ) < (k : ℝ))
    have hR_k : R (2 * Real.pi / (k : ℝ)) = 1 := by
      have hkr : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk_pos.ne'
      have h1 := hQ_conj (2 * Real.pi / (k : ℝ))
      rw [hfreq_k, mul_div_cancel₀ _ hkr, (rot2_eq_one_iff (2 * Real.pi)).mpr ⟨1, by simp⟩,
        blockDiag12_one] at h1
      calc R (2 * Real.pi / (k : ℝ)) = (Q * Qᵀ) * R (2 * Real.pi / (k : ℝ)) * (Q * Qᵀ) := by
            rw [hQ_mul_T, Matrix.one_mul, Matrix.mul_one]
        _ = Q * (Qᵀ * R (2 * Real.pi / (k : ℝ)) * Q) * Qᵀ := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [h1, Matrix.mul_one, hQ_mul_T]
    obtain ⟨p, q, hp, hq⟩ := hR3_faith (hv_fix (2 * Real.pi / (k : ℝ))) hR_k
    have hkr : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk_pos.ne'
    have hd1 : k ∣ v.1 := ⟨p, by
      have h1 : (v.1 : ℝ) * (2 * Real.pi) = (p : ℝ) * (2 * Real.pi) * (k : ℝ) := by
        have := congrArg (· * (k : ℝ)) hp
        rwa [mul_assoc, div_mul_cancel₀ _ hkr] at this
      have h2 : (v.1 : ℝ) = (k : ℝ) * (p : ℝ) :=
        mul_right_cancel₀ h2pi_ne (by linarith)
      exact_mod_cast h2⟩
    have hd2 : k ∣ v.2 := ⟨q, by
      have h1 : (v.2 : ℝ) * (2 * Real.pi) = (q : ℝ) * (2 * Real.pi) * (k : ℝ) := by
        have := congrArg (· * (k : ℝ)) hq
        rwa [mul_assoc, div_mul_cancel₀ _ hkr] at this
      have h2 : (v.2 : ℝ) = (k : ℝ) * (q : ℝ) :=
        mul_right_cancel₀ h2pi_ne (by linarith)
      exact_mod_cast h2⟩
    have hnat : k.natAbs ∣ Int.gcd v.1 v.2 := Int.dvd_gcd (Int.natAbs_dvd.mpr hd1) (Int.natAbs_dvd.mpr hd2)
    rw [show Int.gcd v.1 v.2 = 1 from hv_prim] at hnat
    have hk1 : k = 1 := by
      rcases Int.natAbs_eq_iff.mp (Nat.eq_one_of_dvd_one hnat) with h | h
      · exact h
      · omega
    rw [hfreq_k, hk1]; norm_num
  let eN : Fin 3 → TangentSpace 𝓘(ℝ, Coord4) q₀ := fun j => ∑ i : Fin 3, Q i j • f i
  have heN_on : ∀ i j : Fin 3, B (eN i) (eN j) = if i = j then 1 else 0 := fun i j => by
    have hstep : B (eN i) (eN j) = (Qᵀ * Q) i j := by
      have hL : B (eN i) = ∑ a : Fin 3, Q a i • B (f a) := by
        dsimp only [eN]; rw [map_sum]; refine Finset.sum_congr rfl fun a _ => map_smul B _ _
      rw [hL, _root_.sum_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [_root_.smul_apply, smul_eq_mul, Matrix.transpose_apply]
      dsimp only [eN]
      rw [map_sum]
      simp only [B, map_smul, smul_eq_mul, hf_on, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [hstep, hQ_orth, Matrix.one_apply]
  have heN_ou : ∀ j : Fin 3, B e_u (eN j) = 0 := fun j => by
    dsimp only [eN]; rw [map_sum]
    simp only [B, map_smul, smul_eq_mul, hf_ou, mul_zero, Finset.sum_const_zero]
  have hL_eN : ∀ {θ₁ θ₂ : ℝ} (hfix : axialSlice S θ₁ θ₂ q₀ = q₀) (j : Fin 3),
      axialSliceIsoCLM S θ₁ θ₂ q₀ (eN j) = ∑ k : Fin 3, (Qᵀ * R3_of θ₁ θ₂ * Q) k j • eN k := by
    intro θ₁ θ₂ hfix j
    obtain ⟨_, _, _, hsum⟩ := hstab_so3 hfix
    have hlhs : axialSliceIsoCLM S θ₁ θ₂ q₀ (eN j) = ∑ a : Fin 3, (R3_of θ₁ θ₂ * Q) a j • f a := by
      dsimp only [eN]; rw [map_sum]
      have h1 : ∀ b : Fin 3, axialSliceIsoCLM S θ₁ θ₂ q₀ (Q b j • f b) =
          ∑ a : Fin 3, (Q b j * R3_of θ₁ θ₂ a b) • f a := fun b => by
        rw [map_smul, hsum b, Finset.smul_sum]
        refine Finset.sum_congr rfl fun a _ => smul_smul _ _ _
      simp_rw [h1]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Matrix.mul_apply, Finset.sum_smul]
      refine Finset.sum_congr rfl fun b _ => by rw [mul_comm]
    have hrhs : ∑ k : Fin 3, (Qᵀ * R3_of θ₁ θ₂ * Q) k j • eN k =
        ∑ a : Fin 3, (Q * (Qᵀ * R3_of θ₁ θ₂ * Q)) a j • f a := by
      simp_rw [eN, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Matrix.mul_apply, Finset.sum_smul]
      refine Finset.sum_congr rfl fun k _ => by rw [mul_comm]
    have hassoc : Q * (Qᵀ * R3_of θ₁ θ₂ * Q) = R3_of θ₁ θ₂ * Q := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hQ_mul_T, Matrix.one_mul]
    rw [hrhs, hassoc, hlhs]
  have hSv_rot : ∀ θ : ℝ,
      axialSliceIsoCLM S ((v.1 : ℝ) * θ) ((v.2 : ℝ) * θ) q₀ (eN 0) = eN 0 ∧
      axialSliceIsoCLM S ((v.1 : ℝ) * θ) ((v.2 : ℝ) * θ) q₀ (eN 1) =
        Real.cos θ • eN 1 + Real.sin θ • eN 2 ∧
      axialSliceIsoCLM S ((v.1 : ℝ) * θ) ((v.2 : ℝ) * θ) q₀ (eN 2) =
        (-Real.sin θ) • eN 1 + Real.cos θ • eN 2 := fun θ => by
    have hconj : Qᵀ * R3_of ((v.1 : ℝ) * θ) ((v.2 : ℝ) * θ) * Q = blockDiag12 (rot2 θ) := by
      simpa [R, hfreq_one] using hQ_conj θ
    refine ⟨?_, ?_, ?_⟩
    · simpa [hconj, Fin.sum_univ_three, blockDiag12] using hL_eN (hv_fix θ) 0
    · simpa [hconj, Fin.sum_univ_three, blockDiag12, rot2] using hL_eN (hv_fix θ) 1
    · simpa [hconj, Fin.sum_univ_three, blockDiag12, rot2] using hL_eN (hv_fix θ) 2
  have hstab_iff : ∀ θ₁ θ₂ : ℝ, axialSlice S θ₁ θ₂ q₀ = q₀ ↔
      ∃ (θ : ℝ) (p q : ℤ),
        θ₁ = (v.1 : ℝ) * θ + p * (2 * Real.pi) ∧ θ₂ = (v.2 : ℝ) * θ + q * (2 * Real.pi) := by
    intro θ₁ θ₂
    constructor
    · intro hfix
      let M_conj := Qᵀ * R3_of θ₁ θ₂ * Q
      have hM_O : M_conjᵀ * M_conj = 1 := by
        obtain ⟨hO, _, _, _⟩ := hstab_so3 hfix
        calc M_conjᵀ * M_conj
            = Qᵀ * ((R3_of θ₁ θ₂)ᵀ * (Q * Qᵀ) * R3_of θ₁ θ₂) * Q := by
              dsimp only [M_conj]; simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
          _ = Qᵀ * ((R3_of θ₁ θ₂)ᵀ * R3_of θ₁ θ₂) * Q := by rw [hQ_mul_T, Matrix.mul_one]
          _ = 1 := by rw [hO, Matrix.mul_one, hQ_orth]
      have hM_D : M_conj.det = 1 := by
        obtain ⟨_, hD, _, _⟩ := hstab_so3 hfix
        rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hD, hQ_det]; ring
      have hM_comm : M_conj * blockDiag12 (rot2 (Real.pi / 2)) =
          blockDiag12 (rot2 (Real.pi / 2)) * M_conj := by
        have hcomm_R : R3_of θ₁ θ₂ * R (Real.pi / 2) = R (Real.pi / 2) * R3_of θ₁ θ₂ := by
          dsimp only [R]
          rw [← hR3_add hfix (hv_fix (Real.pi / 2)), ← hR3_add (hv_fix (Real.pi / 2)) hfix,
            add_comm θ₁, add_comm θ₂]
        have hconj_pi : Qᵀ * R (Real.pi / 2) * Q = blockDiag12 (rot2 (Real.pi / 2)) := by
          simpa [hfreq_one] using hQ_conj (Real.pi / 2)
        rw [← hconj_pi]
        calc M_conj * (Qᵀ * R (Real.pi / 2) * Q)
            = Qᵀ * (R3_of θ₁ θ₂ * (Q * Qᵀ) * R (Real.pi / 2)) * Q := by
              dsimp only [M_conj]; simp only [Matrix.mul_assoc]
          _ = Qᵀ * (R3_of θ₁ θ₂ * R (Real.pi / 2)) * Q := by rw [hQ_mul_T, Matrix.mul_one]
          _ = Qᵀ * (R (Real.pi / 2) * R3_of θ₁ θ₂) * Q := by rw [hcomm_R]
          _ = Qᵀ * (R (Real.pi / 2) * (Q * Qᵀ) * R3_of θ₁ θ₂) * Q := by rw [hQ_mul_T, Matrix.mul_one]
          _ = (Qᵀ * R (Real.pi / 2) * Q) * M_conj := by
              dsimp only [M_conj]; simp only [Matrix.mul_assoc]
      obtain ⟨θ, hθ⟩ := so3_centralizer_rot2 hM_O hM_D hM_comm
      let ψ₁ := θ₁ - (v.1 : ℝ) * θ
      let ψ₂ := θ₂ - (v.2 : ℝ) * θ
      have hneg_v : axialSlice S (-((v.1 : ℝ) * θ)) (-((v.2 : ℝ) * θ)) q₀ = q₀ := by
        simpa only [mul_neg, neg_mul] using hv_fix (-θ)
      have hψ_fix : axialSlice S ψ₁ ψ₂ q₀ = q₀ := by
        rw [show ψ₁ = θ₁ + -((v.1 : ℝ) * θ) by ring, show ψ₂ = θ₂ + -((v.2 : ℝ) * θ) by ring,
          axialSlice_add, hneg_v, hfix]
      have hR_eq : R3_of θ₁ θ₂ = R θ := by
        have h1 : Qᵀ * R3_of θ₁ θ₂ * Q = Qᵀ * R θ * Q := by
          change M_conj = Qᵀ * R θ * Q
          rw [hθ]; symm; simpa [hfreq_one] using hQ_conj θ
        calc R3_of θ₁ θ₂ = (Q * Qᵀ) * R3_of θ₁ θ₂ * (Q * Qᵀ) := by
              rw [hQ_mul_T, Matrix.one_mul, Matrix.mul_one]
          _ = Q * (Qᵀ * R3_of θ₁ θ₂ * Q) * Qᵀ := by simp only [Matrix.mul_assoc]
          _ = Q * (Qᵀ * R θ * Q) * Qᵀ := by rw [h1]
          _ = (Q * Qᵀ) * R θ * (Q * Qᵀ) := by simp only [Matrix.mul_assoc]
          _ = R θ := by rw [hQ_mul_T, Matrix.one_mul, Matrix.mul_one]
      have hRψ : R3_of ψ₁ ψ₂ = 1 := by
        have h1 := hR3_add hψ_fix (hv_fix θ)
        rw [show ψ₁ + (v.1 : ℝ) * θ = θ₁ by ring, show ψ₂ + (v.2 : ℝ) * θ = θ₂ by ring, hR_eq] at h1
        have hO := (hR_so3 θ).1
        have hOT : R θ * (R θ)ᵀ = 1 := mul_eq_one_comm.mp hO
        calc R3_of ψ₁ ψ₂ = (R3_of ψ₁ ψ₂ * R θ) * (R θ)ᵀ := by rw [Matrix.mul_assoc, hOT, Matrix.mul_one]
          _ = R θ * (R θ)ᵀ := by rw [← h1]
          _ = 1 := hOT
      obtain ⟨p, q, hp, hq⟩ := hR3_faith hψ_fix hRψ
      exact ⟨θ, p, q, by dsimp only [ψ₁] at hp; linarith, by dsimp only [ψ₂] at hq; linarith⟩
    · rintro ⟨θ, p, q, rfl, rfl⟩
      rw [axialSlice_period_z, hv_fix]
  exact ⟨v, u, e_u, eN, nu, hv_prim, hunim, hv_fix, hv_van, hXu_ne, hnu_pos, hXu_eu,
    heu_unit, heN_ou, heN_on, hSv_rot, hstab_iff⟩

/-- Every open axis point `q₀ ∈ S.SliceInt` admits a primitive circle stabilizer `S¹_v` and an
`OpenAxisSliceChart S q₀ v`. -/
theorem openAxisSliceChart_exists (S : SmoothVacuumBlackHoleExterior) {q₀ : S.SliceInt}
    (hnotreg : S.sliceMarking.map q₀ ∉ regularExterior S)
    (hnotcor : S.sliceMarking.map q₀ ∉ axisCorners S) :
    ∃ v : ℤ × ℤ, Nonempty (OpenAxisSliceChart S q₀ v) := by
  obtain ⟨v, u, e_u, eN, nu, hv_prim, hunim, hv_fix, hv_van, hXu_ne, hnu_pos, hXu_eu,
    heu_unit, heN_ou, heN_on, hSv_rot, hstab_iff⟩ := open_axis_isotropy S hnotreg hnotcor
  let B := (gSlice S).form q₀
  let Xu : TangentSpace 𝓘(ℝ, Coord4) q₀ := (u.1 : ℝ) • ΦSlice₁ S q₀ + (u.2 : ℝ) • ΦSlice₂ S q₀
  let e_z := eN 0; let e₁ := eN 1; let e₂ := eN 2
  -- Normal exponential slice `sliceMap (u₁, u₂, z) = exp_{q₀}(u₁ e₁ + u₂ e₂ + z e_z)`!
  obtain ⟨r_exp, hr_exp_pos, hexp_sm, _, hexp_dom, _⟩ := slice_exp_ball S q₀
  let e₁V : Coord4 := e₁
  let e₂V : Coord4 := e₂
  let ezV : Coord4 := e_z
  let C_e : ℝ := ‖e₁V‖ + ‖e₂V‖ + ‖ezV‖ + 1
  have hCe_pos : 0 < C_e := by positivity
  let r₀ : ℝ := r_exp / C_e
  have hr₀_pos : 0 < r₀ := div_pos hr_exp_pos hCe_pos
  have hlin_in : ∀ w : ℝ × ℝ × ℝ, w.1 ^ 2 + w.2.1 ^ 2 + w.2.2 ^ 2 < r₀ ^ 2 →
      (w.1 • e₁V + w.2.1 • e₂V + w.2.2 • ezV) ∈ Metric.ball (0 : Coord4) r_exp := fun w hw => by
    have h1 : |w.1| < r₀ :=
      abs_lt_of_sq_lt_sq (lt_of_le_of_lt (by linarith [sq_nonneg w.2.1, sq_nonneg w.2.2]) hw) hr₀_pos.le
    have h2 : |w.2.1| < r₀ :=
      abs_lt_of_sq_lt_sq (lt_of_le_of_lt (by linarith [sq_nonneg w.1, sq_nonneg w.2.2]) hw) hr₀_pos.le
    have h3 : |w.2.2| < r₀ :=
      abs_lt_of_sq_lt_sq (lt_of_le_of_lt (by linarith [sq_nonneg w.1, sq_nonneg w.2.1]) hw) hr₀_pos.le
    rw [Metric.mem_ball, dist_zero_right]
    calc ‖w.1 • e₁V + w.2.1 • e₂V + w.2.2 • ezV‖
        ≤ ‖w.1 • e₁V + w.2.1 • e₂V‖ + ‖w.2.2 • ezV‖ := norm_add_le _ _
      _ ≤ ‖w.1 • e₁V‖ + ‖w.2.1 • e₂V‖ + ‖w.2.2 • ezV‖ := by linarith [norm_add_le (w.1 • e₁V) (w.2.1 • e₂V)]
      _ = |w.1| * ‖e₁V‖ + |w.2.1| * ‖e₂V‖ + |w.2.2| * ‖ezV‖ := by
          rw [norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ r₀ * (‖e₁V‖ + ‖e₂V‖ + ‖ezV‖) := by
          rw [mul_add, mul_add]
          exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right h1.le (norm_nonneg _))
            (mul_le_mul_of_nonneg_right h2.le (norm_nonneg _)))
            (mul_le_mul_of_nonneg_right h3.le (norm_nonneg _))
      _ < r₀ * C_e := mul_lt_mul_of_pos_left (by dsimp only [C_e]; exact lt_add_one _) hr₀_pos
      _ = r_exp := div_mul_cancel₀ r_exp hCe_pos.ne'
  let sliceMap : (ℝ × ℝ × ℝ) → S.SliceInt := fun w =>
    exponential (DSlice S) (DSlice_smooth S) (TotalSpace.mk' Coord4 q₀ (w.1 • e₁V + w.2.1 • e₂V + w.2.2 • ezV))
  have hslice_zero : sliceMap (0, 0, 0) = q₀ := by
    simpa [sliceMap] using (exponential_zero_and_derivative (DSlice S) (DSlice_smooth S) q₀).1
  have hB3_open : IsOpen {w : ℝ × ℝ × ℝ | w.1 ^ 2 + w.2.1 ^ 2 + w.2.2 ^ 2 < r₀ ^ 2} :=
    isOpen_lt ((((continuous_fst).pow 2).add ((continuous_fst.comp continuous_snd).pow 2)).add
      ((continuous_snd.comp continuous_snd).pow 2)) continuous_const
  have hslice_sm : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, Coord4) ∞ sliceMap
      {w : ℝ × ℝ × ℝ | w.1 ^ 2 + w.2.1 ^ 2 + w.2.2 ^ 2 < r₀ ^ 2} := by
    change ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, Coord4) ∞
      ((fun x : Coord4 => exponential (DSlice S) (DSlice_smooth S) (TotalSpace.mk' Coord4 q₀ x)) ∘
        fun w : ℝ × ℝ × ℝ => w.1 • e₁V + w.2.1 • e₂V + w.2.2 • ezV)
      {w : ℝ × ℝ × ℝ | w.1 ^ 2 + w.2.1 ^ 2 + w.2.2 ^ 2 < r₀ ^ 2}
    exact hexp_sm.comp
      ((((contDiff_fst.smul contDiff_const).add
        ((contDiff_fst.comp contDiff_snd).smul contDiff_const)).add
        ((contDiff_snd.comp contDiff_snd).smul contDiff_const)).contMDiff.contMDiffOn)
      (fun w hw => hlin_in w hw)
  have hslice_equiv : ∀ (θ : ℝ) (w : ℝ × ℝ × ℝ), w.1 ^ 2 + w.2.1 ^ 2 + w.2.2 ^ 2 < r₀ ^ 2 →
      axialSlice S ((v.1 : ℝ) * θ) ((v.2 : ℝ) * θ) (sliceMap w) =
        sliceMap (Real.cos θ * w.1 - Real.sin θ * w.2.1, Real.sin θ * w.1 + Real.cos θ * w.2.1, w.2.2) := by
    intro θ w hw
    have hnat := (axialSlice_geodesic_naturality S ((v.1 : ℝ) * θ) ((v.2 : ℝ) * θ)).2.2.2 _
      (hexp_dom _ (hlin_in w hw))
    rw [← hnat]; congr 1
    apply TotalSpace.ext
    · exact hv_fix θ
    · have hcast : ∀ (p : S.SliceInt) (hp : p = q₀) (x : TangentSpace 𝓘(ℝ, Coord4) p)
          (y : TangentSpace 𝓘(ℝ, Coord4) q₀), (x : Coord4) = (y : Coord4) → HEq x y := by
        rintro _ rfl x y hxy; exact heq_of_eq hxy
      apply hcast _ (hv_fix θ)
      have hact : axialSliceIsoCLM S ((v.1 : ℝ) * θ) ((v.2 : ℝ) * θ) q₀
          (w.1 • eN 1 + w.2.1 • eN 2 + w.2.2 • eN 0) =
          (Real.cos θ * w.1 - Real.sin θ * w.2.1) • eN 1 +
          (Real.sin θ * w.1 + Real.cos θ * w.2.1) • eN 2 + w.2.2 • eN 0 := by
        rw [map_add, map_add, map_smul, map_smul, map_smul, (hSv_rot θ).1, (hSv_rot θ).2.1, (hSv_rot θ).2.2]
        module
      exact hact
  -- Local diffeomorphism `F4 (β, u₁, u₂, z) = axialSlice (u.1 * β) (u.2 * β) (sliceMap (u₁, u₂, z))`
  let F4 : Coord4 → S.SliceInt := fun x =>
    axialSlice S ((u.1 : ℝ) * x 0) ((u.2 : ℝ) * x 0) (sliceMap (x 1, x 2, x 3))
  have hDF4_open : IsOpen {x : Coord4 | x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 < r₀ ^ 2} :=
    isOpen_lt ((((continuous_apply (1 : Fin 4)).pow 2).add ((continuous_apply (2 : Fin 4)).pow 2)).add
      ((continuous_apply (3 : Fin 4)).pow 2)) continuous_const
  have hF4_sm : ContMDiffOn 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) ∞ F4 {x : Coord4 | x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 < r₀ ^ 2} := by
    change ContMDiffOn 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) ∞
      ((fun p : (ℝ × ℝ) × S.SliceInt => axialSlice S p.1.1 p.1.2 p.2) ∘
        fun x : Coord4 => (((u.1 : ℝ) * x 0, (u.2 : ℝ) * x 0), sliceMap (x 1, x 2, x 3)))
      {x : Coord4 | x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 < r₀ ^ 2}
    exact (axialSlice_smooth S).comp_contMDiffOn
      (((((contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) (0 : Fin 4))).contMDiff.contMDiffOn).prodMk
        ((contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) (0 : Fin 4))).contMDiff.contMDiffOn))).prodMk
        (hslice_sm.comp ((contDiff_apply ℝ (fun _ : Fin 4 => ℝ) (1 : Fin 4)).prodMk
          ((contDiff_apply ℝ (fun _ : Fin 4 => ℝ) (2 : Fin 4)).prodMk
            (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) (3 : Fin 4)))).contMDiff.contMDiffOn
          (fun _ hx => hx)))
  have hF4_at0 : ContMDiffAt 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) ∞ F4 0 :=
    hF4_sm.contMDiffAt (hDF4_open.mem_nhds (by simp [hr₀_pos]))
  have hslice_d0 : ∀ w : ℝ × ℝ × ℝ,
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, Coord4) sliceMap (0, 0, 0) w = w.1 • e₁ + w.2.1 • e₂ + w.2.2 • e_z := by
    intro w
    let Llin : (ℝ × ℝ × ℝ) →L[ℝ] Coord4 :=
      (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).smulRight e₁V +
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).smulRight e₂V +
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).smulRight ezV
    have hLlin_sm : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, Coord4) ∞ Llin := Llin.contDiff.contMDiff
    have hL0 : Llin ((0 : ℝ), (0 : ℝ), (0 : ℝ)) = 0 := map_zero Llin
    have hcomp := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) (I' := 𝓘(ℝ, Coord4)) (I'' := 𝓘(ℝ, Coord4))
      (0, 0, 0)
      (by
        rw [hL0]
        exact (hexp_sm.contMDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_exp_pos))).mdifferentiableAt (by simp))
      (hLlin_sm.mdifferentiable (by simp) (0, 0, 0)) w
    rw [hL0] at hcomp
    have hlin : mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, Coord4) Llin (0, 0, 0) w = w.1 • e₁V + w.2.1 • e₂V + w.2.2 • ezV := by
      rw [mfderiv_eq_fderiv, Llin.hasFDerivAt.fderiv]; rfl
    have hstep : mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, Coord4) sliceMap (0, 0, 0) w =
        mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4)
          (fun x : Coord4 => exponential (DSlice S) (DSlice_smooth S) (TotalSpace.mk' Coord4 q₀ x))
          0 (w.1 • e₁V + w.2.1 • e₂V + w.2.2 • ezV) :=
      hcomp.trans (congrArg (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4)
        (fun x : Coord4 => exponential (DSlice S) (DSlice_smooth S) (TotalSpace.mk' Coord4 q₀ x)) 0) hlin)
    exact hstep.trans (congrArg (fun T => T (w.1 • e₁V + w.2.1 • e₂V + w.2.2 • ezV))
      (exponential_zero_and_derivative (DSlice S) (DSlice_smooth S) q₀).2)
  have hcomp_ray : ∀ (v : Coord4),
      mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) F4 0 v =
        mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord4) (fun t : ℝ => F4 (t • v)) 0 (1 : ℝ) := fun v => by
    let Lr : ℝ →L[ℝ] Coord4 := (ContinuousLinearMap.id ℝ ℝ).smulRight v
    have hF4_at : MDifferentiableAt 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) F4 (Lr 0) := by
      rw [map_zero]; exact hF4_at0.mdifferentiableAt (by simp)
    have hcomp := (hF4_at.hasMFDerivAt.comp (0 : ℝ) Lr.hasFDerivAt.hasMFDerivAt).mfderiv
    have heq := congrArg (fun T => T (1 : ℝ)) hcomp
    have hR : ((mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) F4 (Lr 0)).comp Lr) (1 : ℝ) =
        mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) F4 (Lr 0) v := by
      change mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) F4 (Lr 0) ((1 : ℝ) • v) = _
      rw [one_smul]
    have haux : ∀ {x : Coord4} (_ : x = 0),
        mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) F4 x v =
          mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) F4 0 v := by
      rintro _ rfl; rfl
    exact ((haux (map_zero Lr)).symm.trans hR.symm).trans heq.symm
  have hmd_sl : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, Coord4) sliceMap (0, 0, 0) :=
    (hslice_sm.contMDiffAt (hB3_open.mem_nhds (by simp [hr₀_pos]))).mdifferentiableAt (by simp)
  have hF4_d0_0 : (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) F4 0 (Pi.single 0 1) : Coord4) = Xu := by
    have hfun : (fun t : ℝ => F4 (t • (Pi.single 0 1 : Coord4))) =
        fun t => axialSlice S ((u.1 : ℝ) * t) ((u.2 : ℝ) * t) q₀ := by
      funext t; simp [F4, hslice_zero]
    exact (hcomp_ray (Pi.single 0 1)).trans
      ((congrArg (fun g => mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord4) g 0 (1 : ℝ)) hfun).trans
        (mfderiv_axialSlice_lincomb S (u.1 : ℝ) (u.2 : ℝ) q₀))
  have hF4_d0_1 : (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) F4 0 (Pi.single 1 1) : Coord4) = e₁ := by
    let L1 : ℝ →L[ℝ] (ℝ × ℝ × ℝ) := (ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℝ × ℝ)
    have hfun : (fun t : ℝ => F4 (t • (Pi.single 1 1 : Coord4))) = sliceMap ∘ L1 := by
      funext t; simp [F4, L1, axialSlice_zero]; rfl
    have hcomp1 := (hmd_sl.hasMFDerivAt.comp (0 : ℝ) L1.hasFDerivAt.hasMFDerivAt).mfderiv
    have heq1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord4) (sliceMap ∘ L1) 0 (1 : ℝ) =
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, Coord4) sliceMap (0, 0, 0) (1, 0, 0) :=
      congrArg (fun T => T (1 : ℝ)) hcomp1
    exact (hcomp_ray (Pi.single 1 1)).trans
      ((congrArg (fun g => mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord4) g 0 (1 : ℝ)) hfun).trans
        (heq1.trans (by rw [hslice_d0]; simp)))
  have hF4_d0_2 : (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) F4 0 (Pi.single 2 1) : Coord4) = e₂ := by
    let L2 : ℝ →L[ℝ] (ℝ × ℝ × ℝ) :=
      (0 : ℝ →L[ℝ] ℝ).prod ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℝ))
    have hfun : (fun t : ℝ => F4 (t • (Pi.single 2 1 : Coord4))) = sliceMap ∘ L2 := by
      funext t; simp [F4, L2, axialSlice_zero]
    have hcomp2 := (hmd_sl.hasMFDerivAt.comp (0 : ℝ) L2.hasFDerivAt.hasMFDerivAt).mfderiv
    have heq2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord4) (sliceMap ∘ L2) 0 (1 : ℝ) =
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, Coord4) sliceMap (0, 0, 0) (0, 1, 0) :=
      congrArg (fun T => T (1 : ℝ)) hcomp2
    exact (hcomp_ray (Pi.single 2 1)).trans
      ((congrArg (fun g => mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord4) g 0 (1 : ℝ)) hfun).trans
        (heq2.trans (by rw [hslice_d0]; simp)))
  have hF4_d0_3 : (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) F4 0 (Pi.single 3 1) : Coord4) = e_z := by
    let L3 : ℝ →L[ℝ] (ℝ × ℝ × ℝ) :=
      (0 : ℝ →L[ℝ] ℝ).prod ((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ))
    have hfun : (fun t : ℝ => F4 (t • (Pi.single 3 1 : Coord4))) = sliceMap ∘ L3 := by
      funext t; simp [F4, L3, axialSlice_zero]
    have hcomp3 := (hmd_sl.hasMFDerivAt.comp (0 : ℝ) L3.hasFDerivAt.hasMFDerivAt).mfderiv
    have heq3 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord4) (sliceMap ∘ L3) 0 (1 : ℝ) =
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, Coord4) sliceMap (0, 0, 0) (0, 0, 1) :=
      congrArg (fun T => T (1 : ℝ)) hcomp3
    exact (hcomp_ray (Pi.single 3 1)).trans
      ((congrArg (fun g => mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord4) g 0 (1 : ℝ)) hfun).trans
        (heq3.trans (by rw [hslice_d0]; simp)))
  have hF4_bij0 : Function.Bijective (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) F4 0) := by
    have hinj : Function.Injective (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) F4 0) := by
      intro (x : Coord4) (y : Coord4) hxy
      suffices h : x - y = 0 from sub_eq_zero.mp h
      set d : Coord4 := x - y
      have hd0 : (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) F4 0 d : Coord4) = 0 := by rw [map_sub, hxy, sub_self]
      have hexp : d = d 0 • Pi.single 0 1 + d 1 • Pi.single 1 1 +
          d 2 • Pi.single 2 1 + d 3 • Pi.single 3 1 := by ext i; fin_cases i <;> simp
      rw [hexp, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
        hF4_d0_0, hF4_d0_1, hF4_d0_2, hF4_d0_3] at hd0
      change d 0 • Xu + d 1 • e₁ + d 2 • e₂ + d 3 • e_z = 0 at hd0
      have hXu_eq : Xu = nu • e_u := hXu_eu
      rw [hXu_eq, smul_smul] at hd0
      have h0 : d 0 * nu = 0 := by
        have h := congrArg (B e_u) hd0
        simp only [B, map_add, map_smul, map_zero, smul_eq_mul, heu_unit, heN_ou 0, heN_ou 1, heN_ou 2,
          e_z, e₁, e₂, mul_one, mul_zero, add_zero] at h; exact h
      have h1 : d 1 = 0 := by
        have h := congrArg (B e₁) hd0
        have heu1 : B e₁ e_u = 0 := by rw [(gSlice S).symmetric q₀ e₁ e_u]; exact heN_ou 1
        simp only [B, map_add, map_smul, map_zero, smul_eq_mul, heu1, heN_on 1 0, heN_on 1 1, heN_on 1 2,
          e_z, e₁, e₂, ↓reduceIte, Fin.reduceEq, mul_one, mul_zero, add_zero, zero_add] at h; exact h
      have h2 : d 2 = 0 := by
        have h := congrArg (B e₂) hd0
        have heu2 : B e₂ e_u = 0 := by rw [(gSlice S).symmetric q₀ e₂ e_u]; exact heN_ou 2
        simp only [B, map_add, map_smul, map_zero, smul_eq_mul, heu2, heN_on 2 0, heN_on 2 1, heN_on 2 2,
          e_z, e₁, e₂, ↓reduceIte, Fin.reduceEq, mul_one, mul_zero, add_zero, zero_add] at h; exact h
      have h3 : d 3 = 0 := by
        have h := congrArg (B e_z) hd0
        have heuz : B e_z e_u = 0 := by rw [(gSlice S).symmetric q₀ e_z e_u]; exact heN_ou 0
        simp only [B, map_add, map_smul, map_zero, smul_eq_mul, heuz, heN_on 0 0, heN_on 0 1, heN_on 0 2,
          e_z, e₁, e₂, ↓reduceIte, Fin.reduceEq, mul_one, mul_zero, add_zero, zero_add] at h; exact h
      ext i; fin_cases i
      · exact (mul_eq_zero.mp h0).resolve_right hnu_pos.ne'
      · exact h1
      · exact h2
      · exact h3
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  obtain ⟨η, _, _, hη_pos, _, _, _, _, hF4_inj, _, _, _, _, hF4_bij⟩ :=
    local_diffeo_of_bijective_mfderiv rfl hDF4_open (by simp [hr₀_pos]) hF4_sm hF4_bij0
  -- Apply `equivariant_tube_injectivity` on `EuclideanSpace ℝ (Fin 3)`!
  let toR3 : EuclideanSpace ℝ (Fin 3) → ℝ × ℝ × ℝ := fun w => (w 0, w 1, w 2)
  let ofR3 : (ℝ × ℝ × ℝ) → EuclideanSpace ℝ (Fin 3) := fun w => WithLp.toLp 2 ![w.1, w.2.1, w.2.2]
  have hnorm3 : ∀ w : EuclideanSpace ℝ (Fin 3), ‖w‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 := fun w => by
    rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three]
  let sl3 : EuclideanSpace ℝ (Fin 3) → S.SliceInt := fun w => sliceMap (toR3 w)
  let r₁ := min r₀ η
  have hr₁_pos : 0 < r₁ := lt_min hr₀_pos hη_pos
  have hsl3_cont : ContinuousOn sl3 (Metric.ball 0 r₁) :=
    hslice_sm.continuousOn.comp
      ((EuclideanSpace.proj 0).continuous.prodMk
        ((EuclideanSpace.proj 1).continuous.prodMk (EuclideanSpace.proj 2).continuous)).continuousOn
      fun w hw => by
        have hlt : ‖w‖ < r₀ := lt_of_lt_of_le (mem_ball_zero_iff.mp hw) (min_le_left _ _)
        have hsq : ‖w‖ ^ 2 < r₀ ^ 2 := sq_lt_sq' (by linarith [norm_nonneg w, hr₀_pos]) hlt
        show (w 0) ^ 2 + (w 1) ^ 2 + (w 2) ^ 2 < r₀ ^ 2
        rwa [← hnorm3 w]
  have hsl3_inj : Set.InjOn sl3 (Metric.ball 0 r₁) := fun w₁ hw₁ w₂ hw₂ heq => by
    have hmem : ∀ w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) r₁,
        (![0, w 0, w 1, w 2] : Coord4) ∈ Metric.ball 0 η := fun w hw => by
      have hlt : ‖w‖ < η := lt_of_lt_of_le (mem_ball_zero_iff.mp hw) (min_le_right _ _)
      have hsq : w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 < η ^ 2 := by
        rw [← hnorm3 w]; exact sq_lt_sq' (by linarith [norm_nonneg w, hη_pos]) hlt
      rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hη_pos]
      intro i; fin_cases i
      · simpa using hη_pos
      · change |w 0| < η; exact abs_lt_of_sq_lt_sq (by linarith [sq_nonneg (w 1), sq_nonneg (w 2)]) hη_pos.le
      · change |w 1| < η; exact abs_lt_of_sq_lt_sq (by linarith [sq_nonneg (w 0), sq_nonneg (w 2)]) hη_pos.le
      · change |w 2| < η; exact abs_lt_of_sq_lt_sq (by linarith [sq_nonneg (w 0), sq_nonneg (w 1)]) hη_pos.le
    have hEq := hF4_inj (hmem w₁ hw₁) (hmem w₂ hw₂) (by simpa [F4, sl3, toR3, axialSlice_zero] using heq)
    ext i; fin_cases i
    · exact congrFun hEq 1
    · exact congrFun hEq 2
    · exact congrFun hEq 3
  let rot3 : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun θ w =>
    (Real.cos θ * w.1 - Real.sin θ * w.2.1, Real.sin θ * w.1 + Real.cos θ * w.2.1, w.2.2)
  let R3_euc : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun θ₁ θ₂ w =>
    if h : axialSlice S θ₁ θ₂ q₀ = q₀ then
      let θ := ((hstab_iff θ₁ θ₂).mp h).choose
      ofR3 (rot3 θ (toR3 w))
    else w
  have hR3_norm : ∀ θ₁ θ₂ w, axialSlice S θ₁ θ₂ q₀ = q₀ → ‖R3_euc θ₁ θ₂ w‖ = ‖w‖ := fun θ₁ θ₂ w hfix => by
    simp only [R3_euc, hfix, ↓reduceDIte]
    set θ := ((hstab_iff θ₁ θ₂).mp hfix).choose
    have hsq : ‖ofR3 (rot3 θ (toR3 w))‖ ^ 2 = ‖w‖ ^ 2 := by
      rw [hnorm3, hnorm3]
      have hsc := Real.sin_sq_add_cos_sq θ
      dsimp only [ofR3, toR3, rot3]; simp only [Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      linear_combination (w 0 ^ 2 + w 1 ^ 2) * hsc
    have h1 := congrArg Real.sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at h1
  have hR3_equiv : ∀ θ₁ θ₂ w, axialSlice S θ₁ θ₂ q₀ = q₀ → w ∈ Metric.ball 0 r₁ →
      axialSlice S θ₁ θ₂ (sl3 w) = sl3 (R3_euc θ₁ θ₂ w) := fun θ₁ θ₂ w hfix hw => by
    simp only [R3_euc, hfix, ↓reduceDIte]
    set θ := ((hstab_iff θ₁ θ₂).mp hfix).choose
    obtain ⟨p, q, h1, h2⟩ := ((hstab_iff θ₁ θ₂).mp hfix).choose_spec
    have hw_sq : (toR3 w).1 ^ 2 + (toR3 w).2.1 ^ 2 + (toR3 w).2.2 ^ 2 < r₀ ^ 2 := by
      have hlt : ‖w‖ < r₀ := lt_of_lt_of_le (mem_ball_zero_iff.mp hw) (min_le_left _ _)
      have hsq : ‖w‖ ^ 2 < r₀ ^ 2 := sq_lt_sq' (by linarith [norm_nonneg w, hr₀_pos]) hlt
      simpa only [toR3, ← hnorm3 w] using hsq
    have hstep : ∀ (a b t : ℝ) (p q : ℤ),
        a = (v.1 : ℝ) * t + p * (2 * Real.pi) → b = (v.2 : ℝ) * t + q * (2 * Real.pi) →
        axialSlice S a b (sl3 w) = axialSlice S ((v.1 : ℝ) * t) ((v.2 : ℝ) * t) (sl3 w) := by
      rintro _ _ t p q rfl rfl; exact axialSlice_period_z S p q _ _ _
    rw [hstep θ₁ θ₂ θ p q h1 h2]
    simpa [sl3, toR3, ofR3, rot3] using hslice_equiv θ (toR3 w) hw_sq
  let C_uv : ℝ := |(v.1 : ℝ)| + |(v.2 : ℝ)| + 1
  have hC_pos : 0 < C_uv := by positivity
  let η' : ℝ := r₁ / C_uv
  have hη'_pos : 0 < η' := div_pos hr₁_pos hC_pos
  have hη'_le : η' ≤ r₁ := div_le_self hr₁_pos.le (by dsimp only [C_uv]; linarith [abs_nonneg (v.1 : ℝ), abs_nonneg (v.2 : ℝ)])
  have hlocal : ∀ x₁ x₂ : ℝ, |x₁| < η' → |x₂| < η' → ∀ w w' : EuclideanSpace ℝ (Fin 3),
      w ∈ Metric.ball 0 η' → w' ∈ Metric.ball 0 η' →
      axialSlice S x₁ x₂ (sl3 w) = sl3 w' → axialSlice S x₁ x₂ q₀ = q₀ := by
    intro x₁ x₂ hx1 hx2 w w' hw hw' heq
    have hdet_r : (v.1 : ℝ) * (u.2 : ℝ) - (v.2 : ℝ) * (u.1 : ℝ) = 1 := by exact_mod_cast hunim
    let θ : ℝ := (u.2 : ℝ) * x₁ - (u.1 : ℝ) * x₂
    let β : ℝ := -(v.2 : ℝ) * x₁ + (v.1 : ℝ) * x₂
    have hx1_eq : x₁ = (u.1 : ℝ) * β + (v.1 : ℝ) * θ := by dsimp only [θ, β]; linear_combination -x₁ * hdet_r
    have hx2_eq : x₂ = (u.2 : ℝ) * β + (v.2 : ℝ) * θ := by dsimp only [θ, β]; linear_combination -x₂ * hdet_r
    have hβ_lt : |β| < η := by
      have hm1 : |(v.2 : ℝ)| * |x₁| ≤ |(v.2 : ℝ)| * η' := mul_le_mul_of_nonneg_left hx1.le (abs_nonneg _)
      have hm2 : |(v.1 : ℝ)| * |x₂| ≤ |(v.1 : ℝ)| * η' := mul_le_mul_of_nonneg_left hx2.le (abs_nonneg _)
      have h1 : |β| < r₁ := by
        calc |β| ≤ |(v.2 : ℝ)| * |x₁| + |(v.1 : ℝ)| * |x₂| := by
              simpa [β, abs_mul, abs_neg] using abs_add_le (-(v.2 : ℝ) * x₁) ((v.1 : ℝ) * x₂)
          _ ≤ (|(v.2 : ℝ)| + |(v.1 : ℝ)|) * η' := by linarith
          _ < C_uv * η' := mul_lt_mul_of_pos_right (by dsimp only [C_uv]; linarith) hη'_pos
          _ = r₁ := mul_div_cancel₀ r₁ hC_pos.ne'
      exact lt_of_lt_of_le h1 (min_le_right _ _)
    let rw3 := rot3 θ (toR3 w)
    have hrw_sq : rw3.1 ^ 2 + rw3.2.1 ^ 2 + rw3.2.2 ^ 2 < r₁ ^ 2 := by
      have hsc := Real.sin_sq_add_cos_sq θ
      have hlt : ‖w‖ < r₁ := lt_of_lt_of_le (by simpa [Metric.mem_ball, dist_zero_right] using hw) hη'_le
      have hsq : w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 < r₁ ^ 2 := by
        rw [← hnorm3 w]; exact sq_lt_sq' (by linarith [norm_nonneg w, hr₁_pos]) hlt
      have heq_rw : rw3.1 ^ 2 + rw3.2.1 ^ 2 + rw3.2.2 ^ 2 = w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 := by
        dsimp only [rw3, rot3, toR3]; linear_combination (w 0 ^ 2 + w 1 ^ 2) * hsc
      linarith
    have hrw_η : rw3.1 ^ 2 + rw3.2.1 ^ 2 + rw3.2.2 ^ 2 < η ^ 2 :=
      lt_of_lt_of_le hrw_sq (sq_le_sq' (by linarith [hr₁_pos, hη_pos]) (min_le_right r₀ η))
    have hp1 : ![β, rw3.1, rw3.2.1, rw3.2.2] ∈ Metric.ball (0 : Coord4) η := by
      rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hη_pos]
      intro i; fin_cases i
      · exact hβ_lt
      · change |rw3.1| < η; exact abs_lt_of_sq_lt_sq (by linarith [sq_nonneg rw3.2.1, sq_nonneg rw3.2.2]) hη_pos.le
      · change |rw3.2.1| < η; exact abs_lt_of_sq_lt_sq (by linarith [sq_nonneg rw3.1, sq_nonneg rw3.2.2]) hη_pos.le
      · change |rw3.2.2| < η; exact abs_lt_of_sq_lt_sq (by linarith [sq_nonneg rw3.1, sq_nonneg rw3.2.1]) hη_pos.le
    have hp2 : ![0, w' 0, w' 1, w' 2] ∈ Metric.ball (0 : Coord4) η := by
      have hlt : ‖w'‖ < η := lt_of_lt_of_le (by simpa [Metric.mem_ball, dist_zero_right] using hw')
        (hη'_le.trans (min_le_right _ _))
      have hsq : w' 0 ^ 2 + w' 1 ^ 2 + w' 2 ^ 2 < η ^ 2 := by
        rw [← hnorm3 w']; exact sq_lt_sq' (by linarith [norm_nonneg w']) hlt
      rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hη_pos]
      intro i; fin_cases i
      · simpa using hη_pos
      · change |w' 0| < η; exact abs_lt_of_sq_lt_sq (by linarith [sq_nonneg (w' 1), sq_nonneg (w' 2)]) hη_pos.le
      · change |w' 1| < η; exact abs_lt_of_sq_lt_sq (by linarith [sq_nonneg (w' 0), sq_nonneg (w' 2)]) hη_pos.le
      · change |w' 2| < η; exact abs_lt_of_sq_lt_sq (by linarith [sq_nonneg (w' 0), sq_nonneg (w' 1)]) hη_pos.le
    have hF_eq : F4 ![β, rw3.1, rw3.2.1, rw3.2.2] = F4 ![0, w' 0, w' 1, w' 2] := by
      simp only [F4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, mul_zero, axialSlice_zero]
      have hw_r0 : (toR3 w).1 ^ 2 + (toR3 w).2.1 ^ 2 + (toR3 w).2.2 ^ 2 < r₀ ^ 2 := by
        have hlt : ‖w‖ < r₀ := lt_of_lt_of_le (by simpa [Metric.mem_ball, dist_zero_right] using hw)
          (hη'_le.trans (min_le_left _ _))
        have hsq : ‖w‖ ^ 2 < r₀ ^ 2 := sq_lt_sq' (by linarith [norm_nonneg w, hr₀_pos]) hlt
        simpa only [toR3, ← hnorm3 w] using hsq
      rw [← hslice_equiv θ (toR3 w) hw_r0, ← axialSlice_add, ← hx1_eq, ← hx2_eq]
      exact heq
    have hβ0 : β = 0 := congrFun (hF4_inj hp1 hp2 hF_eq) 0
    rw [hx1_eq, hx2_eq, hβ0]; simp only [mul_zero, zero_add]; exact hv_fix θ
  obtain ⟨δ_euc, hδe_pos, hδe_le, htube⟩ := equivariant_tube_injectivity (axialSlice S)
    (axialSlice_smooth S).continuous (axialSlice_zero S) (axialSlice_add S) (axialSlice_period₁ S)
    (axialSlice_period₂ S) q₀ sl3 r₁ hr₁_pos hsl3_cont
    (by simp [sl3, toR3, hslice_zero]) hsl3_inj R3_euc hR3_norm hR3_equiv η' hη'_pos hη'_le hlocal
  -- Take `δ := δ_euc / 2` so `w.1² + w.2.1² < δ² ∧ |w.2.2| < δ` implies `w.1² + w.2.1² + w.2.2² < δ_euc²`!
  let δ : ℝ := δ_euc / 2
  have hδ_pos : 0 < δ := half_pos hδe_pos
  have hcyl_in : ∀ w : ℝ × ℝ × ℝ, w.1 ^ 2 + w.2.1 ^ 2 < δ ^ 2 → |w.2.2| < δ →
      w.1 ^ 2 + w.2.1 ^ 2 + w.2.2 ^ 2 < δ_euc ^ 2 := fun w hw hz => by
    have hz2 : w.2.2 ^ 2 < δ ^ 2 := by
      have h1 := sq_lt_sq' (by linarith [abs_nonneg w.2.2, hδ_pos]) hz
      rwa [sq_abs] at h1
    have h4 : δ_euc ^ 2 = 4 * δ ^ 2 := by dsimp only [δ]; ring
    linarith [sq_nonneg δ]
  have hδe_le_r0 : δ_euc ≤ r₀ := hδe_le.trans (hη'_le.trans (min_le_left _ _))
  have hδe_le_η : δ_euc ≤ η := hδe_le.trans (hη'_le.trans (min_le_right _ _))
  have hδe_sq_r0 : δ_euc ^ 2 ≤ r₀ ^ 2 := sq_le_sq' (by linarith [hδe_pos, hr₀_pos]) hδe_le_r0
  have hδe_sq_η : δ_euc ^ 2 ≤ η ^ 2 := sq_le_sq' (by linarith [hδe_pos, hη_pos]) hδe_le_η
  have hF4_bij_cyl : ∀ w : ℝ × ℝ × ℝ, w.1 ^ 2 + w.2.1 ^ 2 < δ ^ 2 → |w.2.2| < δ →
      Function.Bijective (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) F4 ![0, w.1, w.2.1, w.2.2]) := by
    intro w hw hz
    apply hF4_bij
    have hsq : w.1 ^ 2 + w.2.1 ^ 2 + w.2.2 ^ 2 < η ^ 2 :=
      lt_of_lt_of_le (hcyl_in w hw hz) hδe_sq_η
    rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hη_pos]
    intro i; fin_cases i
    · simpa using hη_pos
    · change |w.1| < η; exact abs_lt_of_sq_lt_sq (by linarith [sq_nonneg w.2.1, sq_nonneg w.2.2]) hη_pos.le
    · change |w.2.1| < η; exact abs_lt_of_sq_lt_sq (by linarith [sq_nonneg w.1, sq_nonneg w.2.2]) hη_pos.le
    · change |w.2.2| < η; exact abs_lt_of_sq_lt_sq (by linarith [sq_nonneg w.1, sq_nonneg w.2.1]) hη_pos.le
  have hreg_iff : ∀ w : ℝ × ℝ × ℝ, w.1 ^ 2 + w.2.1 ^ 2 < δ ^ 2 → |w.2.2| < δ →
      (S.sliceMarking.map (sliceMap w) ∈ regularExterior S ↔ w.1 ≠ 0 ∨ w.2.1 ≠ 0) := by
    intro w hw hz
    rw [sliceMarking_mem_regularExterior_iff]
    constructor
    · intro hlin
      by_contra h0; push Not at h0
      have hv_fix_w : ∀ θ : ℝ, axialSlice S ((v.1 : ℝ) * θ) ((v.2 : ℝ) * θ) (sliceMap w) = sliceMap w := fun θ => by
        have h := hslice_equiv θ w (lt_of_lt_of_le (hcyl_in w hw hz) hδe_sq_r0)
        have hw_eq : (0, 0, w.2.2) = w := Prod.ext h0.1.symm (Prod.ext h0.2.symm rfl)
        simp only [h0.1, h0.2, mul_zero, sub_zero, add_zero] at h
        rwa [hw_eq] at h
      have hv0 : (v.1 : ℝ) • ΦSlice₁ S (sliceMap w) + (v.2 : ℝ) • ΦSlice₂ S (sliceMap w) = 0 := by
        have h1 := mfderiv_axialSlice_lincomb S (v.1 : ℝ) (v.2 : ℝ) (sliceMap w)
        rw [show (fun t : ℝ => axialSlice S ((v.1 : ℝ) * t) ((v.2 : ℝ) * t) (sliceMap w)) = fun _ => sliceMap w
          from funext hv_fix_w, mfderiv_const] at h1
        exact h1.symm
      have hc0 := hlin ![(v.1 : ℝ), (v.2 : ℝ)] (by simpa using hv0)
      have hv1 : v.1 = 0 := by have h := congrFun hc0 0; simp at h; exact_mod_cast h
      have hv2 : v.2 = 0 := by have h := congrFun hc0 1; simp at h; exact_mod_cast h
      have hgp : Int.gcd v.1 v.2 = 1 := hv_prim
      rw [hv1, hv2] at hgp; norm_num at hgp
    · intro hne c hc
      have hdet_r : (v.1 : ℝ) * (u.2 : ℝ) - (v.2 : ℝ) * (u.1 : ℝ) = 1 := by exact_mod_cast hunim
      let a : ℝ := -(v.2 : ℝ) * c 0 + (v.1 : ℝ) * c 1
      let b : ℝ := (u.2 : ℝ) * c 0 - (u.1 : ℝ) * c 1
      have hc0_eq : c 0 = (u.1 : ℝ) * a + (v.1 : ℝ) * b := by dsimp only [a, b]; linear_combination -(c 0) * hdet_r
      have hc1_eq : c 1 = (u.2 : ℝ) * a + (v.2 : ℝ) * b := by dsimp only [a, b]; linear_combination -(c 1) * hdet_r
      have hbij := hF4_bij_cyl w hw hz
      let γ : ℝ → Coord4 := fun t =>
        ![a * t, Real.cos (b * t) * w.1 - Real.sin (b * t) * w.2.1,
          Real.sin (b * t) * w.1 + Real.cos (b * t) * w.2.1, w.2.2]
      have hFγ : F4 ∘ γ = fun t => axialSlice S (c 0 * t) (c 1 * t) (sliceMap w) := by
        funext t
        simp only [Function.comp_apply, F4, γ, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
        rw [← hslice_equiv (b * t) w (lt_of_lt_of_le (hcyl_in w hw hz) hδe_sq_r0), ← axialSlice_add]
        have h1 : (u.1 : ℝ) * (a * t) + (v.1 : ℝ) * (b * t) = c 0 * t := by rw [hc0_eq]; ring
        have h2 : (u.2 : ℝ) * (a * t) + (v.2 : ℝ) * (b * t) = c 1 * t := by rw [hc1_eq]; ring
        rw [h1, h2]
      have hγ_d : HasDerivAt γ (![a, -b * w.2.1, b * w.1, 0] : Coord4) 0 := by
        rw [hasDerivAt_pi]; intro i; fin_cases i
        · simpa [γ] using (hasDerivAt_id (0 : ℝ)).const_mul a
        · have hd1 := ((hasDerivAt_id' (0 : ℝ)).const_mul b).cos.mul_const w.1
          have hd2 := ((hasDerivAt_id' (0 : ℝ)).const_mul b).sin.mul_const w.2.1
          simpa [γ, mul_zero, Real.sin_zero, Real.cos_zero, neg_mul] using hd1.fun_sub hd2
        · have hd1 := ((hasDerivAt_id' (0 : ℝ)).const_mul b).sin.mul_const w.1
          have hd2 := ((hasDerivAt_id' (0 : ℝ)).const_mul b).cos.mul_const w.2.1
          simpa [γ, mul_zero, Real.sin_zero, Real.cos_zero] using hd1.fun_add hd2
        · simpa [γ] using hasDerivAt_const (0 : ℝ) w.2.2
      have hγ0 : γ 0 = ![0, w.1, w.2.1, w.2.2] := by ext i; fin_cases i <;> simp [γ]
      have hF4_at : MDifferentiableAt 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) F4 ![0, w.1, w.2.1, w.2.2] :=
        (hF4_sm.contMDiffAt (hDF4_open.mem_nhds (by
          change w.1 ^ 2 + w.2.1 ^ 2 + w.2.2 ^ 2 < r₀ ^ 2
          exact lt_of_lt_of_le (hcyl_in w hw hz) hδe_sq_r0))).mdifferentiableAt (by simp)
      have hcomp := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, Coord4)) (I'' := 𝓘(ℝ, Coord4)) (0 : ℝ)
        (by rwa [hγ0]) hγ_d.differentiableAt.mdifferentiableAt (1 : ℝ)
      have hvel : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord4) γ 0 (1 : ℝ) = ![a, -b * w.2.1, b * w.1, 0] := by
        rw [hγ_d.hasFDerivAt.hasMFDerivAt.mfderiv]
        change (1 : ℝ) • (![a, -b * w.2.1, b * w.1, 0] : Coord4) = ![a, -b * w.2.1, b * w.1, 0]
        exact one_smul ℝ _
      have h_lhs : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord4) (F4 ∘ γ) 0 (1 : ℝ) = 0 :=
        (congrArg (fun g => mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord4) g 0 (1 : ℝ)) hFγ).trans
          ((mfderiv_axialSlice_lincomb S (c 0) (c 1) (sliceMap w)).trans hc)
      have h_rhs : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord4) (F4 ∘ γ) 0 (1 : ℝ) =
          mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) F4 ![0, w.1, w.2.1, w.2.2] ![a, -b * w.2.1, b * w.1, 0] := by
        refine hcomp.trans ?_
        rw [hγ0]
        exact congrArg (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) F4 ![0, w.1, w.2.1, w.2.2]) hvel
      have hvec0 : ![a, -b * w.2.1, b * w.1, 0] = (0 : Coord4) :=
        hbij.1 (h_rhs.symm.trans (h_lhs.trans (map_zero _).symm))
      have ha0 : a = 0 := congrFun hvec0 0
      have hb0 : b = 0 := by
        by_contra hbn
        have hw1 : w.1 = 0 := (mul_eq_zero.mp (congrFun hvec0 2)).resolve_left hbn
        have hw2 : w.2.1 = 0 := (mul_eq_zero.mp (congrFun hvec0 1)).resolve_left (neg_ne_zero.mpr hbn)
        rcases hne with h | h <;> contradiction
      ext i; fin_cases i
      · change c 0 = 0; rw [hc0_eq, ha0, hb0]; simp
      · change c 1 = 0; rw [hc1_eq, ha0, hb0]; simp
  have haxis_v : ∀ z : ℝ, |z| < δ →
      (v.1 : ℝ) • ΦSlice₁ S (sliceMap (0, 0, z)) + (v.2 : ℝ) • ΦSlice₂ S (sliceMap (0, 0, z)) = 0 ∧
      (u.1 : ℝ) • ΦSlice₁ S (sliceMap (0, 0, z)) + (u.2 : ℝ) • ΦSlice₂ S (sliceMap (0, 0, z)) ≠ 0 := by
    intro z hz
    have h0_sq : (0 : ℝ) ^ 2 + (0 : ℝ) ^ 2 < δ ^ 2 := by simpa using sq_pos_of_pos hδ_pos
    constructor
    · have hv_fix_z : ∀ θ : ℝ, axialSlice S ((v.1 : ℝ) * θ) ((v.2 : ℝ) * θ) (sliceMap (0, 0, z)) =
          sliceMap (0, 0, z) := fun θ => by
        simpa using hslice_equiv θ (0, 0, z) (lt_of_lt_of_le (hcyl_in (0, 0, z) h0_sq hz) hδe_sq_r0)
      have h1 := mfderiv_axialSlice_lincomb S (v.1 : ℝ) (v.2 : ℝ) (sliceMap (0, 0, z))
      rw [show (fun t : ℝ => axialSlice S ((v.1 : ℝ) * t) ((v.2 : ℝ) * t) (sliceMap (0, 0, z))) =
        fun _ => sliceMap (0, 0, z) from funext hv_fix_z, mfderiv_const] at h1
      exact h1.symm
    · intro hu0
      have hbij := hF4_bij_cyl (0, 0, z) h0_sq hz
      let γ : ℝ → Coord4 := fun t => ![t, 0, 0, z]
      have hFγ : F4 ∘ γ = fun t => axialSlice S ((u.1 : ℝ) * t) ((u.2 : ℝ) * t) (sliceMap (0, 0, z)) :=
        funext fun _ => rfl
      have hγ_d : HasDerivAt γ (![1, 0, 0, 0] : Coord4) 0 := by
        rw [hasDerivAt_pi]; intro i; fin_cases i
        · simpa [γ] using hasDerivAt_id' (0 : ℝ)
        · simpa [γ] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
        · simpa [γ] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
        · simpa [γ] using hasDerivAt_const (0 : ℝ) z
      have hγ0 : γ 0 = ![0, 0, 0, z] := by ext i; fin_cases i <;> simp [γ]
      have hF4_at : MDifferentiableAt 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) F4 ![0, 0, 0, z] :=
        (hF4_sm.contMDiffAt (hDF4_open.mem_nhds (by
          change (0 : ℝ) ^ 2 + (0 : ℝ) ^ 2 + z ^ 2 < r₀ ^ 2
          exact lt_of_lt_of_le (hcyl_in (0, 0, z) h0_sq hz) hδe_sq_r0))).mdifferentiableAt (by simp)
      have hcomp := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, Coord4)) (I'' := 𝓘(ℝ, Coord4)) (0 : ℝ)
        (by rwa [hγ0]) hγ_d.differentiableAt.mdifferentiableAt (1 : ℝ)
      have hvel : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord4) γ 0 (1 : ℝ) = ![1, 0, 0, 0] := by
        rw [hγ_d.hasFDerivAt.hasMFDerivAt.mfderiv]
        change (1 : ℝ) • (![1, 0, 0, 0] : Coord4) = ![1, 0, 0, 0]
        exact one_smul ℝ _
      have h_lhs : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord4) (F4 ∘ γ) 0 (1 : ℝ) = 0 :=
        (congrArg (fun g => mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord4) g 0 (1 : ℝ)) hFγ).trans
          ((mfderiv_axialSlice_lincomb S (u.1 : ℝ) (u.2 : ℝ) (sliceMap (0, 0, z))).trans hu0)
      have h_rhs : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord4) (F4 ∘ γ) 0 (1 : ℝ) =
          mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) F4 ![0, 0, 0, z] ![1, 0, 0, 0] := by
        refine hcomp.trans ?_
        rw [hγ0]
        exact congrArg (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) F4 ![0, 0, 0, z]) hvel
      have hvec0 : ![1, 0, 0, 0] = (0 : Coord4) :=
        hbij.1 (h_rhs.symm.trans (h_lhs.trans (map_zero _).symm))
      have := congrFun hvec0 0; norm_num at this
  have htube_open : IsOpen {q : S.SliceInt | ∃ θ₁ θ₂ : ℝ, ∃ w : ℝ × ℝ × ℝ,
      w.1 ^ 2 + w.2.1 ^ 2 < δ ^ 2 ∧ |w.2.2| < δ ∧ axialSlice S θ₁ θ₂ (sliceMap w) = q} := by
    let D : Set Coord4 := {x : Coord4 | |x 0| < δ ∧ x 1 ^ 2 + x 2 ^ 2 < δ ^ 2 ∧ |x 3| < δ}
    have hD_o : IsOpen D :=
      (isOpen_lt (continuous_apply (0 : Fin 4)).abs continuous_const).inter
        ((isOpen_lt (((continuous_apply (1 : Fin 4)).pow 2).add ((continuous_apply (2 : Fin 4)).pow 2))
            continuous_const).inter
          (isOpen_lt (continuous_apply (3 : Fin 4)).abs continuous_const))
    have hD_sub : D ⊆ Metric.ball 0 η := fun x hx => by
      have hsq : x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 < η ^ 2 :=
        lt_of_lt_of_le (hcyl_in (x 1, x 2, x 3) hx.2.1 hx.2.2) hδe_sq_η
      rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hη_pos]
      intro i; fin_cases i
      · exact lt_of_lt_of_le hx.1 (by dsimp only [δ]; linarith)
      · change |x 1| < η
        exact abs_lt_of_sq_lt_sq (by linarith [sq_nonneg (x 2), sq_nonneg (x 3)]) hη_pos.le
      · change |x 2| < η
        exact abs_lt_of_sq_lt_sq (by linarith [sq_nonneg (x 1), sq_nonneg (x 3)]) hη_pos.le
      · change |x 3| < η
        exact abs_lt_of_sq_lt_sq (by linarith [sq_nonneg (x 1), sq_nonneg (x 2)]) hη_pos.le
    have hFD_open : IsOpen (F4 '' D) := isOpen_image_of_bijective_mfderiv rfl hD_o
      (hF4_sm.mono fun x hx => lt_of_lt_of_le (hcyl_in (x 1, x 2, x 3) hx.2.1 hx.2.2) hδe_sq_r0)
      (fun x hx => hF4_bij x (hD_sub hx))
    have heq_set : {q : S.SliceInt | ∃ θ₁ θ₂ : ℝ, ∃ w : ℝ × ℝ × ℝ,
        w.1 ^ 2 + w.2.1 ^ 2 < δ ^ 2 ∧ |w.2.2| < δ ∧ axialSlice S θ₁ θ₂ (sliceMap w) = q} =
        ⋃ (p : ℝ × ℝ), axialSliceHomeo S p.1 p.2 '' (F4 '' D) := by
      ext q; constructor
      · rintro ⟨θ₁, θ₂, w, hw, hz, rfl⟩
        exact Set.mem_iUnion.mpr ⟨(θ₁, θ₂), ⟨sliceMap w, ⟨![0, w.1, w.2.1, w.2.2],
          ⟨by simp [hδ_pos], by simpa using hw, by simpa using hz⟩, by simp [F4, axialSlice_zero]⟩, rfl⟩⟩
      · intro hq
        obtain ⟨⟨θ₁, θ₂⟩, _, ⟨x, hxD, rfl⟩, rfl⟩ := Set.mem_iUnion.mp hq
        exact ⟨θ₁ + (u.1 : ℝ) * x 0, θ₂ + (u.2 : ℝ) * x 0, (x 1, x 2, x 3), hxD.2.1, hxD.2.2,
          by rw [axialSlice_add]; rfl⟩
    rw [heq_set]
    exact isOpen_iUnion fun p => (axialSliceHomeo S p.1 p.2).isOpenMap _ hFD_open
  have htube_inj : ∀ (θ₁ θ₂ : ℝ) (w w' : ℝ × ℝ × ℝ),
      w.1 ^ 2 + w.2.1 ^ 2 < δ ^ 2 → |w.2.2| < δ →
      w'.1 ^ 2 + w'.2.1 ^ 2 < δ ^ 2 → |w'.2.2| < δ →
      (axialSlice S θ₁ θ₂ (sliceMap w) = sliceMap w' ↔
        ∃ (θ : ℝ) (p q : ℤ),
          θ₁ = (v.1 : ℝ) * θ + p * (2 * Real.pi) ∧ θ₂ = (v.2 : ℝ) * θ + q * (2 * Real.pi) ∧
          rot3 θ w = w') := by
    intro θ₁ θ₂ w w' hw hz hw' hz'
    constructor
    · intro heq
      have hwb : ofR3 w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) δ_euc := by
        rw [Metric.mem_ball, dist_zero_right]
        have hsq : ‖ofR3 w‖ ^ 2 < δ_euc ^ 2 := by rw [hnorm3]; simpa [ofR3] using hcyl_in w hw hz
        exact lt_of_pow_lt_pow_left₀ 2 hδe_pos.le hsq
      have hw'b : ofR3 w' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) δ_euc := by
        rw [Metric.mem_ball, dist_zero_right]
        have hsq : ‖ofR3 w'‖ ^ 2 < δ_euc ^ 2 := by rw [hnorm3]; simpa [ofR3] using hcyl_in w' hw' hz'
        exact lt_of_pow_lt_pow_left₀ 2 hδe_pos.le hsq
      obtain ⟨hfix, hRw⟩ := htube θ₁ θ₂ (ofR3 w) (ofR3 w') hwb hw'b
        (by simpa [sl3, toR3, ofR3] using heq)
      simp only [R3_euc, hfix, ↓reduceDIte] at hRw
      set θ := ((hstab_iff θ₁ θ₂).mp hfix).choose
      obtain ⟨p, q, h1, h2⟩ := ((hstab_iff θ₁ θ₂).mp hfix).choose_spec
      refine ⟨θ, p, q, h1, h2, ?_⟩
      have c0 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 0) hRw
      have c1 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 1) hRw
      have c2 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 2) hRw
      exact Prod.ext (by simpa [ofR3, toR3] using c0)
        (Prod.ext (by simpa [ofR3, toR3] using c1) (by simpa [ofR3, toR3] using c2))
    · rintro ⟨θ, p, q, rfl, rfl, rfl⟩
      rw [axialSlice_period_z]
      exact hslice_equiv θ w (lt_of_lt_of_le (hcyl_in w hw hz) hδe_sq_r0)
  exact ⟨v, ⟨⟨hv_prim, u, hunim, hv_van, hXu_ne, e_z, e₁, e₂, hstab_iff,
    δ, hδ_pos, sliceMap, hslice_zero,
    hslice_sm.mono (fun w hw => lt_of_lt_of_le (hcyl_in w hw.1 hw.2) hδe_sq_r0),
    fun θ w hw hz => hslice_equiv θ w (lt_of_lt_of_le (hcyl_in w hw hz) hδe_sq_r0),
    hreg_iff, haxis_v, hF4_bij_cyl, htube_open, htube_inj⟩⟩⟩

end OpenAxisSliceCharts

/-! ## Section 3: Raw Equivariant Axis-Corner Charts (`RawAxisCornerChart`) -/

section RawAxisCornerCharts

/-- Rotation action `(θL, θR)` on `Coord4 = ℝ² × ℝ²`. -/
def rotCoord4 (θL θR : ℝ) (w : Coord4) : Coord4 :=
  ![Real.cos θL * w 0 - Real.sin θL * w 1,
    Real.sin θL * w 0 + Real.cos θL * w 1,
    Real.cos θR * w 2 - Real.sin θR * w 3,
    Real.sin θR * w 2 + Real.cos θR * w 3]

theorem rotCoord4_zero (w : Coord4) : rotCoord4 0 0 w = w := by
  ext i; fin_cases i <;> simp [rotCoord4]

theorem rotCoord4_add (aL aR bL bR : ℝ) (w : Coord4) :
    rotCoord4 (aL + bL) (aR + bR) w = rotCoord4 aL aR (rotCoord4 bL bR w) := by
  ext i; fin_cases i
  · change Real.cos (aL + bL) * w 0 - Real.sin (aL + bL) * w 1 =
      Real.cos aL * (Real.cos bL * w 0 - Real.sin bL * w 1) -
        Real.sin aL * (Real.sin bL * w 0 + Real.cos bL * w 1)
    rw [Real.cos_add, Real.sin_add]; ring
  · change Real.sin (aL + bL) * w 0 + Real.cos (aL + bL) * w 1 =
      Real.sin aL * (Real.cos bL * w 0 - Real.sin bL * w 1) +
        Real.cos aL * (Real.sin bL * w 0 + Real.cos bL * w 1)
    rw [Real.cos_add, Real.sin_add]; ring
  · change Real.cos (aR + bR) * w 2 - Real.sin (aR + bR) * w 3 =
      Real.cos aR * (Real.cos bR * w 2 - Real.sin bR * w 3) -
        Real.sin aR * (Real.sin bR * w 2 + Real.cos bR * w 3)
    rw [Real.cos_add, Real.sin_add]; ring
  · change Real.sin (aR + bR) * w 2 + Real.cos (aR + bR) * w 3 =
      Real.sin aR * (Real.cos bR * w 2 - Real.sin bR * w 3) +
        Real.cos aR * (Real.sin bR * w 2 + Real.cos bR * w 3)
    rw [Real.cos_add, Real.sin_add]; ring

theorem rotCoord4_sq_left (θL θR : ℝ) (w : Coord4) :
    rotCoord4 θL θR w 0 ^ 2 + rotCoord4 θL θR w 1 ^ 2 = w 0 ^ 2 + w 1 ^ 2 := by
  simp only [rotCoord4, Matrix.cons_val_zero, Matrix.cons_val_one]
  have h := Real.sin_sq_add_cos_sq θL; linear_combination (w 0 ^ 2 + w 1 ^ 2) * h

theorem rotCoord4_sq_right (θL θR : ℝ) (w : Coord4) :
    rotCoord4 θL θR w 2 ^ 2 + rotCoord4 θL θR w 3 ^ 2 = w 2 ^ 2 + w 3 ^ 2 := by
  simp only [rotCoord4, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  have h := Real.sin_sq_add_cos_sq θR; linear_combination (w 2 ^ 2 + w 3 ^ 2) * h

theorem rotCoord4_sq_sum (θL θR : ℝ) (w : Coord4) :
    ∑ i : Fin 4, rotCoord4 θL θR w i ^ 2 = ∑ i : Fin 4, w i ^ 2 := by
  simp only [Fin.sum_univ_four]
  linarith [rotCoord4_sq_left θL θR w, rotCoord4_sq_right θL θR w]

/-- Smooth `U(1)²`-equivariant normal-exponential chart around an axis-axis corner
`q₀ ∈ S.SliceInt` (`S.sliceMarking.map q₀ ∈ axisCorners S`), defined on an invariant Euclidean
ball `{w : Coord4 | ∑ i, w i ^ 2 < r_euc ^ 2}` enclosing `{w : Coord4 | ‖w‖ < δ}`.
Consumed directly by `OrbitQuotient.lean` and `BoundaryAndRods.lean`, and upgraded by
`CornerCircularity.lean` into `Interfaces.AxisCornerBochnerChart` (adding `map_circular`). -/
structure RawAxisCornerChart (S : SmoothVacuumBlackHoleExterior) (q₀ : S.SliceInt)
    (vL vR : ℤ × ℤ) where
  vL_prim : PrimitiveLatticeVec vL
  vR_prim : PrimitiveLatticeVec vR
  unimodular : VacuumLens.index vL vR = 1
  r_euc : ℝ
  r_euc_pos : 0 < r_euc
  δ : ℝ
  δ_pos : 0 < δ
  two_δ_le : 2 * δ ≤ r_euc
  sliceMap : Coord4 → S.SliceInt
  sliceMap_zero : sliceMap 0 = q₀
  sliceMap_smooth : ContMDiffOn 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) ∞ sliceMap
    {w : Coord4 | ∑ i : Fin 4, w i ^ 2 < r_euc ^ 2}
  sliceMap_inj : Set.InjOn sliceMap {w : Coord4 | ∑ i : Fin 4, w i ^ 2 < r_euc ^ 2}
  sliceMap_diffeo : ∀ w : Coord4, ∑ i : Fin 4, w i ^ 2 < r_euc ^ 2 →
    Function.Bijective (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) sliceMap w)
  sliceMap_open : IsOpen (sliceMap '' {w : Coord4 | ∑ i : Fin 4, w i ^ 2 < r_euc ^ 2})
  sliceMap_equiv : ∀ (θL θR : ℝ) (w : Coord4), ∑ i : Fin 4, w i ^ 2 < r_euc ^ 2 →
    axialSlice S ((vL.1 : ℝ) * θL + (vR.1 : ℝ) * θR) ((vL.2 : ℝ) * θL + (vR.2 : ℝ) * θR)
      (sliceMap w) = sliceMap (rotCoord4 θL θR w)
  orthonormal_at_zero : ∀ i j : Fin 4,
    (gSlice S).form q₀
      (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) sliceMap 0 (Pi.single i 1))
      (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) sliceMap 0 (Pi.single j 1)) =
    if i = j then 1 else 0
  sliceMap_regular_iff : ∀ w : Coord4, ∑ i : Fin 4, w i ^ 2 < r_euc ^ 2 →
    (S.sliceMarking.map (sliceMap w) ∈ regularExterior S ↔
      (w 0 ≠ 0 ∨ w 1 ≠ 0) ∧ (w 2 ≠ 0 ∨ w 3 ≠ 0))
  sliceMap_left_axis : ∀ w : Coord4, ∑ i : Fin 4, w i ^ 2 < r_euc ^ 2 →
    w 0 = 0 → w 1 = 0 → (w 2 ≠ 0 ∨ w 3 ≠ 0) →
    (vL.1 : ℝ) • ΦSlice₁ S (sliceMap w) + (vL.2 : ℝ) • ΦSlice₂ S (sliceMap w) = 0 ∧
    (vR.1 : ℝ) • ΦSlice₁ S (sliceMap w) + (vR.2 : ℝ) • ΦSlice₂ S (sliceMap w) ≠ 0
  sliceMap_right_axis : ∀ w : Coord4, ∑ i : Fin 4, w i ^ 2 < r_euc ^ 2 →
    w 2 = 0 → w 3 = 0 → (w 0 ≠ 0 ∨ w 1 ≠ 0) →
    (vR.1 : ℝ) • ΦSlice₁ S (sliceMap w) + (vR.2 : ℝ) • ΦSlice₂ S (sliceMap w) = 0 ∧
    (vL.1 : ℝ) • ΦSlice₁ S (sliceMap w) + (vL.2 : ℝ) • ΦSlice₂ S (sliceMap w) ≠ 0

/-- Isotropy classification at an axis-axis corner `q₀ ∈ S.SliceInt`: extracts a unimodular
primitive rod pair `(vL, vR)` and a `gSlice`-orthonormal frame `e : Fin 4 → T_{q₀} SliceInt`
diagonalizing the `T² ↪ SO(4)` isotropy action. Split out of `rawAxisCornerChart_exists` for fast
elaboration. -/
private theorem axis_corner_isotropy (S : SmoothVacuumBlackHoleExterior) {q₀ : S.SliceInt}
    (hcor : S.sliceMarking.map q₀ ∈ axisCorners S) :
    ∃ (vL vR : ℤ × ℤ) (e : Fin 4 → TangentSpace 𝓘(ℝ, Coord4) q₀),
      PrimitiveLatticeVec vL ∧ PrimitiveLatticeVec vR ∧ VacuumLens.index vL vR = 1 ∧
      (∀ θ₁ θ₂ : ℝ, axialSlice S θ₁ θ₂ q₀ = q₀) ∧
      (∀ i j : Fin 4, (gSlice S).form q₀ (e i) (e j) = if i = j then 1 else 0) ∧
      (∀ (θL θR : ℝ) (w : Coord4),
        axialSliceIsoCLM S ((vL.1 : ℝ) * θL + (vR.1 : ℝ) * θR) ((vL.2 : ℝ) * θL + (vR.2 : ℝ) * θR) q₀
          (∑ j : Fin 4, w j • e j) =
        ∑ k : Fin 4, rotCoord4 θL θR w k • e k) := by
  have hfix : ∀ θ₁ θ₂ : ℝ, axialSlice S θ₁ θ₂ q₀ = q₀ := fun θ₁ θ₂ => by
    apply S.sliceMarking.embedded.isEmbedding.injective
    rw [sliceMarking_axialSlice]
    exact axialFlow_fix_of_Φ_zero S hcor.2.1 hcor.2.2 θ₁ θ₂
  let B := (gSlice S).form q₀
  have hB_pos : ∀ v, v ≠ 0 → 0 < B v v := fun v hv => gSlice_pos S q₀ hv
  -- Step 1: Pick a `gSlice`-orthonormal basis `f : Fin 4 → T_{q₀} SliceInt`!
  let Blin : TangentSpace 𝓘(ℝ, Coord4) q₀ →ₗ[ℝ] TangentSpace 𝓘(ℝ, Coord4) q₀ →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun u v => B u v)
      (fun u₁ u₂ v => by simp [B]) (fun c u v => by simp [B])
      (fun u v₁ v₂ => by simp [B]) (fun c u v => by simp [B])
  obtain ⟨fb, hfb_on⟩ := exists_orthonormalBasis_of_posDef Blin ((gSlice S).symmetric q₀) hB_pos
  have hdim4 : Module.finrank ℝ (TangentSpace 𝓘(ℝ, Coord4) q₀) = 4 := by
    change Module.finrank ℝ (Fin 4 → ℝ) = 4; simp
  let f : Fin 4 → TangentSpace 𝓘(ℝ, Coord4) q₀ := fun i => fb (Fin.cast hdim4.symm i)
  have hf_on : ∀ i j : Fin 4, B (f i) (f j) = if i = j then 1 else 0 := fun i j => by
    simpa [f, Blin] using hfb_on (Fin.cast hdim4.symm i) (Fin.cast hdim4.symm j)
  -- Step 2: Isotropy representation `ρ : ℝ × ℝ → SO(4)` in basis `f`
  let ρ : ℝ × ℝ → Matrix (Fin 4) (Fin 4) ℝ := fun x =>
    Matrix.of fun i j => B (f i) (axialSliceIsoCLM S x.1 x.2 q₀ (f j))
  have hρ_cont : Continuous ρ := by
    rw [continuous_pi_iff]; intro i; rw [continuous_pi_iff]; intro j
    rw [continuous_iff_continuousAt]; intro x₀
    have hact_sm : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, Coord4)) 𝓘(ℝ, Coord4) ∞
        (fun z : (ℝ × ℝ) × S.SliceInt => axialSlice S z.1.1 z.1.2 z.2) :=
      (axialSlice_smooth S).comp
        (((contDiff_fst.contMDiff.comp contMDiff_fst).prodMk
          (contDiff_snd.contMDiff.comp contMDiff_fst)).prodMk contMDiff_snd)
    have hcm := continuousAt_mfderiv_isotropy (fun (x : ℝ × ℝ) q => axialSlice S x.1 x.2 q)
      hact_sm (fun x => hfix x.1 x.2) (f j) (x₀ := x₀)
    exact ((gSlice S).form q₀ (f i)).continuous.continuousAt.comp hcm
  have hρ_so4 : ∀ x : ℝ × ℝ, (ρ x)ᵀ * ρ x = 1 ∧ (ρ x).det = 1 := fun x =>
    let h := axialSlice_isotropy_matrix_so4 S f hf_on (hfix x.1 x.2)
    ⟨h.1, h.2.1⟩
  have hρ_0 : ρ (0, 0) = 1 := by
    ext i j
    change B (f i) (axialSliceIsoCLM S 0 0 q₀ (f j)) = _
    rw [axialSliceIsoCLM_zero, ContinuousLinearMap.id_apply, hf_on, Matrix.one_apply]
  have hρ_add : ∀ x y : ℝ × ℝ, ρ (x + y) = ρ x * ρ y := fun x y => by
    have hA := (axialSlice_isotropy_matrix_so4 S f hf_on (hfix x.1 x.2)).2.2.2
    have hB := (axialSlice_isotropy_matrix_so4 S f hf_on (hfix y.1 y.2)).2.2.2
    ext i j
    change B (f i) (axialSliceIsoCLM S (x.1 + y.1) (x.2 + y.2) q₀ (f j)) = _
    rw [axialSliceIsoCLM_comp S (hfix y.1 y.2), ContinuousLinearMap.comp_apply, hB j, map_sum,
      map_sum, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, hA k, map_smul, smul_eq_mul, map_sum]
    simp only [B, map_smul, smul_eq_mul, hf_on, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    exact mul_comm _ _
  have hρ_per : ∀ (x : ℝ × ℝ) (m n : ℤ),
      ρ (x.1 + m * (2 * Real.pi), x.2 + n * (2 * Real.pi)) = ρ x := fun x m n => by
    ext i j; simp only [ρ, Matrix.of_apply, axialSliceIsoCLM_period_z]
  have hρ_faith : ∀ x : ℝ × ℝ, ρ x = 1 →
      ∃ m n : ℤ, x.1 = m * (2 * Real.pi) ∧ x.2 = n * (2 * Real.pi) := fun x h1 => by
    apply axialSlice_fix_tangent_imp_period' S (hfix x.1 x.2)
    obtain ⟨_, _, hexp, hsum⟩ := axialSlice_isotropy_matrix_so4 S f hf_on (hfix x.1 x.2)
    intro v
    conv_lhs => rw [hexp v]
    rw [map_sum]
    conv_rhs => rw [hexp v]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul]; congr 1
    rw [hsum j]
    change ∑ i : Fin 4, ρ x i j • f i = f j
    rw [h1]
    simp only [Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
  obtain ⟨Q, vL, vR, hQ_orth, _, hunim, hQ_conj⟩ :=
    so4_torus_rep_normal_form ρ hρ_cont hρ_so4 hρ_0 hρ_add hρ_per hρ_faith
  have hQ_mul_T : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQ_orth
  have hvL_prim : PrimitiveLatticeVec vL := OrbitSpace.primitive_of_index_one hunim
  have hvR_prim : PrimitiveLatticeVec vR := by
    have hunim_sw : VacuumLens.index vR vL = 1 := by
      unfold VacuumLens.index at hunim ⊢
      rw [show vR.1 * vL.2 - vR.2 * vL.1 = -(vL.1 * vR.2 - vL.2 * vR.1) by ring, Int.natAbs_neg]
      exact hunim
    exact OrbitSpace.primitive_of_index_one hunim_sw
  -- Step 3: Rotated orthonormal frame `e j = ∑ i, Q i j • f i`!
  let e : Fin 4 → TangentSpace 𝓘(ℝ, Coord4) q₀ := fun j => ∑ i : Fin 4, Q i j • f i
  have he_on : ∀ i j : Fin 4, B (e i) (e j) = if i = j then 1 else 0 := fun i j => by
    have hstep : B (e i) (e j) = (Qᵀ * Q) i j := by
      have hL : B (e i) = ∑ a : Fin 4, Q a i • B (f a) := by
        dsimp only [e]; rw [map_sum]; refine Finset.sum_congr rfl fun a _ => map_smul B _ _
      rw [hL, _root_.sum_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [_root_.smul_apply, smul_eq_mul, Matrix.transpose_apply]
      dsimp only [e]
      rw [map_sum]
      simp only [map_smul, smul_eq_mul, hf_on, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [hstep, hQ_orth, Matrix.one_apply]
  have hL_e : ∀ (θL θR : ℝ) (w : Coord4),
      axialSliceIsoCLM S ((vL.1 : ℝ) * θL + (vR.1 : ℝ) * θR) ((vL.2 : ℝ) * θL + (vR.2 : ℝ) * θR) q₀
        (∑ j : Fin 4, w j • e j) =
      ∑ k : Fin 4, rotCoord4 θL θR w k • e k := by
    intro θL θR w
    set x : ℝ × ℝ := ((vL.1 : ℝ) * θL + (vR.1 : ℝ) * θR, (vL.2 : ℝ) * θL + (vR.2 : ℝ) * θR)
    change axialSliceIsoCLM S x.1 x.2 q₀ (∑ j : Fin 4, w j • e j) = _
    have hsum := (axialSlice_isotropy_matrix_so4 S f hf_on (hfix x.1 x.2)).2.2.2
    have hLe_j : ∀ j : Fin 4, axialSliceIsoCLM S x.1 x.2 q₀ (e j) =
        ∑ k : Fin 4, (blockDiag2 (rot2 θL) (rot2 θR)) k j • e k := fun j => by
      have hlhs : axialSliceIsoCLM S x.1 x.2 q₀ (e j) = ∑ a : Fin 4, (ρ x * Q) a j • f a := by
        dsimp only [e]; rw [map_sum]
        have h1 : ∀ b : Fin 4, axialSliceIsoCLM S x.1 x.2 q₀ (Q b j • f b) =
            ∑ a : Fin 4, (Q b j * ρ x a b) • f a := fun b => by
          rw [map_smul, hsum b, Finset.smul_sum]
          refine Finset.sum_congr rfl fun a _ => by rw [smul_smul]
        simp_rw [h1]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Matrix.mul_apply, Finset.sum_smul]
        refine Finset.sum_congr rfl fun b _ => by rw [mul_comm]
      have hrhs : ∑ k : Fin 4, (Qᵀ * ρ x * Q) k j • e k =
          ∑ a : Fin 4, (Q * (Qᵀ * ρ x * Q)) a j • f a := by
        simp_rw [e, Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Matrix.mul_apply, Finset.sum_smul]
        refine Finset.sum_congr rfl fun k _ => by rw [mul_comm]
      have hassoc : Q * (Qᵀ * ρ x * Q) = ρ x * Q := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hQ_mul_T, Matrix.one_mul]
      have hQc : Qᵀ * ρ x * Q = blockDiag2 (rot2 θL) (rot2 θR) := hQ_conj θL θR
      rw [← hQc, hrhs, hassoc, hlhs]
    rw [map_sum]
    have hstep : ∀ j : Fin 4, axialSliceIsoCLM S x.1 x.2 q₀ (w j • e j) =
        ∑ k : Fin 4, (w j * (blockDiag2 (rot2 θL) (rot2 θR)) k j) • e k := fun j => by
      rw [map_smul, hLe_j j, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ => smul_smul _ _ _
    simp_rw [hstep]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_smul]
    congr 1
    fin_cases k <;> simp [Fin.sum_univ_four, blockDiag2, rot2, rotCoord4] <;> ring
  exact ⟨vL, vR, e, hvL_prim, hvR_prim, hunim, hfix, he_on, hL_e⟩

/-- Every axis-axis corner `q₀ ∈ S.SliceInt` (`S.sliceMarking.map q₀ ∈ axisCorners S`) admits a
unimodular primitive rod pair `(vL, vR)` and a `RawAxisCornerChart S q₀ vL vR`. -/
theorem rawAxisCornerChart_exists (S : SmoothVacuumBlackHoleExterior) {q₀ : S.SliceInt}
    (hcor : S.sliceMarking.map q₀ ∈ axisCorners S) :
    ∃ vL vR : ℤ × ℤ, Nonempty (RawAxisCornerChart S q₀ vL vR) := by
  obtain ⟨vL, vR, e, hvL_prim, hvR_prim, hunim, hfix, he_on, hL_e⟩ := axis_corner_isotropy S hcor
  let B := (gSlice S).form q₀
  -- Build `sliceMap` on an invariant Euclidean ball `{w | ∑ w i ^ 2 < r_euc ^ 2}`
  obtain ⟨r_exp, hr_exp_pos, hexp_sm, hexp_inj, hexp_dom, hexp_bij⟩ := slice_exp_ball S q₀
  let eV : Fin 4 → Coord4 := fun i => e i
  let C_e : ℝ := (∑ i : Fin 4, ‖eV i‖) + 1
  have hCe_pos : 0 < C_e := by
    have : 0 ≤ ∑ i : Fin 4, ‖eV i‖ := Finset.sum_nonneg fun i _ => norm_nonneg _
    linarith
  let r_euc : ℝ := r_exp / C_e
  have hr_euc_pos : 0 < r_euc := div_pos hr_exp_pos hCe_pos
  let δ : ℝ := r_euc / 2
  have hδ_pos : 0 < δ := half_pos hr_euc_pos
  let L_e : Coord4 →L[ℝ] Coord4 := ∑ i : Fin 4, (ContinuousLinearMap.proj (R := ℝ) i).smulRight (eV i)
  have hLe_apply : ∀ w : Coord4, L_e w = ∑ i : Fin 4, w i • eV i := fun w => by
    simp [L_e]
  have hLe_bij : Function.Bijective L_e := by
    have hinj : Function.Injective L_e := by
      intro u v huv
      suffices h : u - v = 0 from sub_eq_zero.mp h
      set d := u - v
      have hd0 : ∑ j : Fin 4, d j • e j = 0 := by
        have h1 : L_e d = 0 := by rw [show d = u - v from rfl, map_sub, huv, sub_self]
        simpa only [hLe_apply] using h1
      ext i
      have h1 := congrArg (B (e i)) hd0
      rw [map_sum, map_zero] at h1
      change d i = 0
      simpa only [B, map_smul, smul_eq_mul, he_on, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] using h1
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  have hLe_in : ∀ w : Coord4, ∑ i : Fin 4, w i ^ 2 < r_euc ^ 2 → L_e w ∈ Metric.ball (0 : Coord4) r_exp := by
    intro w hw
    have hwi : ∀ i : Fin 4, |w i| < r_euc := fun i => by
      have hle : w i ^ 2 ≤ ∑ j : Fin 4, w j ^ 2 :=
        Finset.single_le_sum (fun j _ => sq_nonneg (w j)) (Finset.mem_univ i)
      exact abs_lt_of_sq_lt_sq (lt_of_le_of_lt hle hw) hr_euc_pos.le
    rw [Metric.mem_ball, dist_zero_right, hLe_apply]
    calc ‖∑ i : Fin 4, w i • eV i‖
        ≤ ∑ i : Fin 4, ‖w i • eV i‖ := norm_sum_le _ _
      _ = ∑ i : Fin 4, |w i| * ‖eV i‖ := by simp [norm_smul]
      _ ≤ ∑ i : Fin 4, r_euc * ‖eV i‖ :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hwi i).le (norm_nonneg _)
      _ = r_euc * ∑ i : Fin 4, ‖eV i‖ := (Finset.mul_sum _ _ _).symm
      _ < r_euc * C_e := by dsimp only [C_e]; nlinarith
      _ = r_exp := div_mul_cancel₀ r_exp hCe_pos.ne'
  let sliceMap : Coord4 → S.SliceInt := fun w =>
    exponential (DSlice S) (DSlice_smooth S) (TotalSpace.mk' Coord4 q₀ (L_e w))
  have hBeuc_open : IsOpen {w : Coord4 | ∑ i : Fin 4, w i ^ 2 < r_euc ^ 2} :=
    isOpen_lt (continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2) continuous_const
  have hslice_zero : sliceMap 0 = q₀ := by
    simpa [sliceMap] using (exponential_zero_and_derivative (DSlice S) (DSlice_smooth S) q₀).1
  have hslice_sm : ContMDiffOn 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) ∞ sliceMap
      {w : Coord4 | ∑ i : Fin 4, w i ^ 2 < r_euc ^ 2} :=
    hexp_sm.comp L_e.contDiff.contMDiff.contMDiffOn (fun w hw => hLe_in w hw)
  have hslice_inj : Set.InjOn sliceMap {w : Coord4 | ∑ i : Fin 4, w i ^ 2 < r_euc ^ 2} :=
    fun w₁ hw₁ w₂ hw₂ heq => hLe_bij.1 (hexp_inj (hLe_in w₁ hw₁) (hLe_in w₂ hw₂) heq)
  have hLe_sm : ContMDiff 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) ∞ L_e := L_e.contDiff.contMDiff
  have hslice_bij : ∀ w : Coord4, ∑ i : Fin 4, w i ^ 2 < r_euc ^ 2 →
      Function.Bijective (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) sliceMap w) := by
    intro w hw
    have hcomp := mfderiv_comp (I := 𝓘(ℝ, Coord4)) (I' := 𝓘(ℝ, Coord4)) (I'' := 𝓘(ℝ, Coord4)) w
      ((hexp_sm.contMDiffAt (Metric.isOpen_ball.mem_nhds (hLe_in w hw))).mdifferentiableAt (by simp))
      (hLe_sm.mdifferentiable (by simp) w)
    change Function.Bijective (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4)
      ((fun x : Coord4 => exponential (DSlice S) (DSlice_smooth S) (TotalSpace.mk' Coord4 q₀ x)) ∘ L_e) w)
    rw [hcomp, mfderiv_eq_fderiv, L_e.hasFDerivAt.fderiv]
    exact (hexp_bij (L_e w) (hLe_in w hw)).comp hLe_bij
  have hslice_open : IsOpen (sliceMap '' {w : Coord4 | ∑ i : Fin 4, w i ^ 2 < r_euc ^ 2}) :=
    isOpen_image_of_bijective_mfderiv rfl hBeuc_open hslice_sm hslice_bij
  have hslice_equiv : ∀ (θL θR : ℝ) (w : Coord4), ∑ i : Fin 4, w i ^ 2 < r_euc ^ 2 →
      axialSlice S ((vL.1 : ℝ) * θL + (vR.1 : ℝ) * θR) ((vL.2 : ℝ) * θL + (vR.2 : ℝ) * θR)
        (sliceMap w) = sliceMap (rotCoord4 θL θR w) := by
    intro θL θR w hw
    have hnat := (axialSlice_geodesic_naturality S
      ((vL.1 : ℝ) * θL + (vR.1 : ℝ) * θR) ((vL.2 : ℝ) * θL + (vR.2 : ℝ) * θR)).2.2.2 _
      (hexp_dom _ (hLe_in w hw))
    rw [← hnat]; congr 1
    apply TotalSpace.ext
    · exact hfix _ _
    · have hcast : ∀ (p : S.SliceInt) (hp : p = q₀) (x : TangentSpace 𝓘(ℝ, Coord4) p)
          (y : TangentSpace 𝓘(ℝ, Coord4) q₀), (x : Coord4) = (y : Coord4) → HEq x y := by
        rintro _ rfl x y hxy; exact heq_of_eq hxy
      apply hcast _ (hfix _ _)
      change mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) _ q₀ (L_e w) = L_e (rotCoord4 θL θR w)
      rw [hLe_apply, hLe_apply]
      exact hL_e θL θR w
  have horth0 : ∀ i j : Fin 4,
      (gSlice S).form q₀
        (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) sliceMap 0 (Pi.single i 1))
        (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) sliceMap 0 (Pi.single j 1)) =
      if i = j then 1 else 0 := by
    have hd0 : ∀ i : Fin 4, mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) sliceMap 0 (Pi.single i 1) = e i := fun i => by
      have hL0 : L_e 0 = 0 := map_zero L_e
      have hcomp := mfderiv_comp_apply (I := 𝓘(ℝ, Coord4)) (I' := 𝓘(ℝ, Coord4)) (I'' := 𝓘(ℝ, Coord4)) (0 : Coord4)
        (by
          rw [hL0]
          exact (hexp_sm.contMDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_exp_pos))).mdifferentiableAt (by simp))
        (hLe_sm.mdifferentiable (by simp) 0) (Pi.single i 1)
      rw [hL0] at hcomp
      have hlin : mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) L_e 0 (Pi.single i 1) = L_e (Pi.single i 1) := by
        rw [mfderiv_eq_fderiv, L_e.hasFDerivAt.fderiv]; rfl
      have hstep : mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) sliceMap 0 (Pi.single i 1) =
          mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4)
            (fun x : Coord4 => exponential (DSlice S) (DSlice_smooth S) (TotalSpace.mk' Coord4 q₀ x))
            0 (L_e (Pi.single i 1)) :=
        hcomp.trans (congrArg (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4)
          (fun x : Coord4 => exponential (DSlice S) (DSlice_smooth S) (TotalSpace.mk' Coord4 q₀ x)) 0) hlin)
      have hres : mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) sliceMap 0 (Pi.single i 1) = L_e (Pi.single i 1) :=
        hstep.trans (congrArg (fun T => T (L_e (Pi.single i 1)))
          (exponential_zero_and_derivative (DSlice S) (DSlice_smooth S) q₀).2)
      rw [hres, hLe_apply]; simp [Pi.single_apply, eV]
    intro i j; rw [hd0 i, hd0 j]; exact he_on i j
  -- Compute `vL · ΦSlice` and `vR · ΦSlice` at `sliceMap w` via differentiating `hslice_equiv`!
  have hvL_deriv : ∀ w : Coord4, ∑ i : Fin 4, w i ^ 2 < r_euc ^ 2 →
      (vL.1 : ℝ) • ΦSlice₁ S (sliceMap w) + (vL.2 : ℝ) • ΦSlice₂ S (sliceMap w) =
        mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) sliceMap w ![-w 1, w 0, 0, 0] := by
    intro w hw
    let γ : ℝ → Coord4 := fun t => rotCoord4 t 0 w
    have hfun : sliceMap ∘ γ = fun t => axialSlice S ((vL.1 : ℝ) * t) ((vL.2 : ℝ) * t) (sliceMap w) := by
      funext t; simpa [γ] using (hslice_equiv t 0 w hw).symm
    have hγ_d : HasDerivAt γ (![-w 1, w 0, 0, 0] : Coord4) 0 := by
      rw [hasDerivAt_pi]; intro i; fin_cases i
      · have hd1 := (hasDerivAt_id' (0 : ℝ)).cos.mul_const (w 0)
        have hd2 := (hasDerivAt_id' (0 : ℝ)).sin.mul_const (w 1)
        simpa [γ, rotCoord4, Real.sin_zero, Real.cos_zero] using hd1.fun_sub hd2
      · have hd1 := (hasDerivAt_id' (0 : ℝ)).sin.mul_const (w 0)
        have hd2 := (hasDerivAt_id' (0 : ℝ)).cos.mul_const (w 1)
        simpa [γ, rotCoord4, Real.sin_zero, Real.cos_zero] using hd1.fun_add hd2
      · simpa [γ, rotCoord4] using hasDerivAt_const (0 : ℝ) (w 2)
      · simpa [γ, rotCoord4] using hasDerivAt_const (0 : ℝ) (w 3)
    have hγ0 : γ 0 = w := rotCoord4_zero w
    have hsl_md : MDifferentiableAt 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) sliceMap w :=
      (hslice_sm.contMDiffAt (hBeuc_open.mem_nhds hw)).mdifferentiableAt (by simp)
    have hcomp := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, Coord4)) (I'' := 𝓘(ℝ, Coord4)) (0 : ℝ)
      (by rwa [hγ0]) hγ_d.differentiableAt.mdifferentiableAt (1 : ℝ)
    have hvel : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord4) γ 0 (1 : ℝ) = ![-w 1, w 0, 0, 0] := by
      rw [hγ_d.hasFDerivAt.hasMFDerivAt.mfderiv]
      change (1 : ℝ) • (![-w 1, w 0, 0, 0] : Coord4) = ![-w 1, w 0, 0, 0]
      exact one_smul ℝ _
    have h_lhs : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord4) (sliceMap ∘ γ) 0 (1 : ℝ) =
        (vL.1 : ℝ) • ΦSlice₁ S (sliceMap w) + (vL.2 : ℝ) • ΦSlice₂ S (sliceMap w) :=
      (congrArg (fun g => mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord4) g 0 (1 : ℝ)) hfun).trans
        (mfderiv_axialSlice_lincomb S (vL.1 : ℝ) (vL.2 : ℝ) (sliceMap w))
    have h_rhs : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord4) (sliceMap ∘ γ) 0 (1 : ℝ) =
        mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) sliceMap w ![-w 1, w 0, 0, 0] := by
      refine hcomp.trans ?_
      rw [hγ0]
      exact congrArg (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) sliceMap w) hvel
    exact h_lhs.symm.trans h_rhs
  have hvR_deriv : ∀ w : Coord4, ∑ i : Fin 4, w i ^ 2 < r_euc ^ 2 →
      (vR.1 : ℝ) • ΦSlice₁ S (sliceMap w) + (vR.2 : ℝ) • ΦSlice₂ S (sliceMap w) =
        mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) sliceMap w ![0, 0, -w 3, w 2] := by
    intro w hw
    let γ : ℝ → Coord4 := fun t => rotCoord4 0 t w
    have hfun : sliceMap ∘ γ = fun t => axialSlice S ((vR.1 : ℝ) * t) ((vR.2 : ℝ) * t) (sliceMap w) := by
      funext t; simpa [γ] using (hslice_equiv 0 t w hw).symm
    have hγ_d : HasDerivAt γ (![0, 0, -w 3, w 2] : Coord4) 0 := by
      rw [hasDerivAt_pi]; intro i; fin_cases i
      · simpa [γ, rotCoord4] using hasDerivAt_const (0 : ℝ) (w 0)
      · simpa [γ, rotCoord4] using hasDerivAt_const (0 : ℝ) (w 1)
      · have hd1 := (hasDerivAt_id' (0 : ℝ)).cos.mul_const (w 2)
        have hd2 := (hasDerivAt_id' (0 : ℝ)).sin.mul_const (w 3)
        simpa [γ, rotCoord4, Real.sin_zero, Real.cos_zero] using hd1.fun_sub hd2
      · have hd1 := (hasDerivAt_id' (0 : ℝ)).sin.mul_const (w 2)
        have hd2 := (hasDerivAt_id' (0 : ℝ)).cos.mul_const (w 3)
        simpa [γ, rotCoord4, Real.sin_zero, Real.cos_zero] using hd1.fun_add hd2
    have hγ0 : γ 0 = w := rotCoord4_zero w
    have hsl_md : MDifferentiableAt 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) sliceMap w :=
      (hslice_sm.contMDiffAt (hBeuc_open.mem_nhds hw)).mdifferentiableAt (by simp)
    have hcomp := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, Coord4)) (I'' := 𝓘(ℝ, Coord4)) (0 : ℝ)
      (by rwa [hγ0]) hγ_d.differentiableAt.mdifferentiableAt (1 : ℝ)
    have hvel : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord4) γ 0 (1 : ℝ) = ![0, 0, -w 3, w 2] := by
      rw [hγ_d.hasFDerivAt.hasMFDerivAt.mfderiv]
      change (1 : ℝ) • (![0, 0, -w 3, w 2] : Coord4) = ![0, 0, -w 3, w 2]
      exact one_smul ℝ _
    have h_lhs : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord4) (sliceMap ∘ γ) 0 (1 : ℝ) =
        (vR.1 : ℝ) • ΦSlice₁ S (sliceMap w) + (vR.2 : ℝ) • ΦSlice₂ S (sliceMap w) :=
      (congrArg (fun g => mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord4) g 0 (1 : ℝ)) hfun).trans
        (mfderiv_axialSlice_lincomb S (vR.1 : ℝ) (vR.2 : ℝ) (sliceMap w))
    have h_rhs : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord4) (sliceMap ∘ γ) 0 (1 : ℝ) =
        mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) sliceMap w ![0, 0, -w 3, w 2] := by
      refine hcomp.trans ?_
      rw [hγ0]
      exact congrArg (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) sliceMap w) hvel
    exact h_lhs.symm.trans h_rhs
  have hD_pm : vL.1 * vR.2 - vL.2 * vR.1 = 1 ∨ vL.1 * vR.2 - vL.2 * vR.1 = -1 := by
    unfold VacuumLens.index at hunim; exact Int.natAbs_eq_iff.mp hunim
  have hD_ne : ((vL.1 : ℝ) * (vR.2 : ℝ) - (vL.2 : ℝ) * (vR.1 : ℝ)) ≠ 0 := by
    rcases hD_pm with h | h
    · have : (vL.1 : ℝ) * (vR.2 : ℝ) - (vL.2 : ℝ) * (vR.1 : ℝ) = 1 := by exact_mod_cast h
      linarith
    · have : (vL.1 : ℝ) * (vR.2 : ℝ) - (vL.2 : ℝ) * (vR.1 : ℝ) = -1 := by exact_mod_cast h
      linarith
  have hreg_iff : ∀ w : Coord4, ∑ i : Fin 4, w i ^ 2 < r_euc ^ 2 →
      (S.sliceMarking.map (sliceMap w) ∈ regularExterior S ↔
        (w 0 ≠ 0 ∨ w 1 ≠ 0) ∧ (w 2 ≠ 0 ∨ w 3 ≠ 0)) := by
    intro w hw
    rw [sliceMarking_mem_regularExterior_iff]
    constructor
    · intro hlin
      constructor
      · by_contra h0; push Not at h0
        have hv0 := hvL_deriv w hw
        rw [h0.1, h0.2, neg_zero] at hv0
        have hv0' : (vL.1 : ℝ) • ΦSlice₁ S (sliceMap w) + (vL.2 : ℝ) • ΦSlice₂ S (sliceMap w) = 0 := by
          simpa [show (![0, 0, 0, 0] : Coord4) = 0 by ext i; fin_cases i <;> rfl] using hv0
        have hc0 := hlin ![(vL.1 : ℝ), (vL.2 : ℝ)] (by simpa using hv0')
        have hc0_0 : (vL.1 : ℝ) = 0 := by simpa using congrFun hc0 0
        have hc0_1 : (vL.2 : ℝ) = 0 := by simpa using congrFun hc0 1
        have h1 : vL.1 = 0 := by exact_mod_cast hc0_0
        have h2 : vL.2 = 0 := by exact_mod_cast hc0_1
        have hgp : Int.gcd vL.1 vL.2 = 1 := hvL_prim
        rw [h1, h2] at hgp; norm_num at hgp
      · by_contra h0; push Not at h0
        have hv0 := hvR_deriv w hw
        rw [h0.1, h0.2, neg_zero] at hv0
        have hv0' : (vR.1 : ℝ) • ΦSlice₁ S (sliceMap w) + (vR.2 : ℝ) • ΦSlice₂ S (sliceMap w) = 0 := by
          simpa [show (![0, 0, 0, 0] : Coord4) = 0 by ext i; fin_cases i <;> rfl] using hv0
        have hc0 := hlin ![(vR.1 : ℝ), (vR.2 : ℝ)] (by simpa using hv0')
        have hc0_0 : (vR.1 : ℝ) = 0 := by simpa using congrFun hc0 0
        have hc0_1 : (vR.2 : ℝ) = 0 := by simpa using congrFun hc0 1
        have h1 : vR.1 = 0 := by exact_mod_cast hc0_0
        have h2 : vR.2 = 0 := by exact_mod_cast hc0_1
        have hgp : Int.gcd vR.1 vR.2 = 1 := hvR_prim
        rw [h1, h2] at hgp; norm_num at hgp
    · rintro ⟨hL, hR⟩ c hc
      let D : ℝ := (vL.1 : ℝ) * (vR.2 : ℝ) - (vL.2 : ℝ) * (vR.1 : ℝ)
      let a : ℝ := ((vR.2 : ℝ) * c 0 - (vR.1 : ℝ) * c 1) / D
      let b : ℝ := (-(vL.2 : ℝ) * c 0 + (vL.1 : ℝ) * c 1) / D
      have hD_ne' : D ≠ 0 := hD_ne
      have hc0_eq : c 0 = a * (vL.1 : ℝ) + b * (vR.1 : ℝ) := by
        dsimp only [a, b]
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hD_ne']
        dsimp only [D]; ring
      have hc1_eq : c 1 = a * (vL.2 : ℝ) + b * (vR.2 : ℝ) := by
        dsimp only [a, b]
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hD_ne']
        dsimp only [D]; ring
      have hlin_vec : mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) sliceMap w
          (a • ![-w 1, w 0, 0, 0] + b • ![0, 0, -w 3, w 2]) = 0 := by
        rw [map_add, map_smul, map_smul, ← hvL_deriv w hw, ← hvR_deriv w hw]
        have heq : a • ((vL.1 : ℝ) • ΦSlice₁ S (sliceMap w) + (vL.2 : ℝ) • ΦSlice₂ S (sliceMap w)) +
            b • ((vR.1 : ℝ) • ΦSlice₁ S (sliceMap w) + (vR.2 : ℝ) • ΦSlice₂ S (sliceMap w)) =
            c 0 • ΦSlice₁ S (sliceMap w) + c 1 • ΦSlice₂ S (sliceMap w) := by
          rw [hc0_eq, hc1_eq]; module
        rw [heq, hc]
      have hvec0 : a • ![-w 1, w 0, 0, 0] + b • ![0, 0, -w 3, w 2] = (0 : Coord4) :=
        (hslice_bij w hw).1 (by rw [hlin_vec, map_zero])
      have ha0 : a = 0 := by
        by_contra han
        have hw1 : w 1 = 0 := by
          have := congrFun hvec0 0; simp at this
          exact this.resolve_left han
        have hw0 : w 0 = 0 := by
          have := congrFun hvec0 1; simp at this
          exact this.resolve_left han
        rcases hL with h | h <;> contradiction
      have hb0 : b = 0 := by
        by_contra hbn
        have hw3 : w 3 = 0 := by
          have := congrFun hvec0 2; simp at this
          exact this.resolve_left hbn
        have hw2 : w 2 = 0 := by
          have := congrFun hvec0 3; simp at this
          exact this.resolve_left hbn
        rcases hR with h | h <;> contradiction
      ext i; fin_cases i
      · change c 0 = 0; rw [hc0_eq, ha0, hb0]; simp
      · change c 1 = 0; rw [hc1_eq, ha0, hb0]; simp
  have hleft_ax : ∀ w : Coord4, ∑ i : Fin 4, w i ^ 2 < r_euc ^ 2 →
      w 0 = 0 → w 1 = 0 → (w 2 ≠ 0 ∨ w 3 ≠ 0) →
      (vL.1 : ℝ) • ΦSlice₁ S (sliceMap w) + (vL.2 : ℝ) • ΦSlice₂ S (sliceMap w) = 0 ∧
      (vR.1 : ℝ) • ΦSlice₁ S (sliceMap w) + (vR.2 : ℝ) • ΦSlice₂ S (sliceMap w) ≠ 0 := by
    intro w hw h0 h1 h23
    refine ⟨?_, ?_⟩
    · rw [hvL_deriv w hw, h0, h1, neg_zero]
      simp [show (![0, 0, 0, 0] : Coord4) = 0 by ext i; fin_cases i <;> rfl]
    · intro hR0
      rw [hvR_deriv w hw] at hR0
      have hv0 : (![0, 0, -w 3, w 2] : Coord4) = 0 := (hslice_bij w hw).1 (by rw [hR0, map_zero])
      have h3 : w 3 = 0 := neg_eq_zero.mp (congrFun hv0 2)
      have h2 : w 2 = 0 := congrFun hv0 3
      rcases h23 with h | h <;> contradiction
  have hright_ax : ∀ w : Coord4, ∑ i : Fin 4, w i ^ 2 < r_euc ^ 2 →
      w 2 = 0 → w 3 = 0 → (w 0 ≠ 0 ∨ w 1 ≠ 0) →
      (vR.1 : ℝ) • ΦSlice₁ S (sliceMap w) + (vR.2 : ℝ) • ΦSlice₂ S (sliceMap w) = 0 ∧
      (vL.1 : ℝ) • ΦSlice₁ S (sliceMap w) + (vL.2 : ℝ) • ΦSlice₂ S (sliceMap w) ≠ 0 := by
    intro w hw h2 h3 h01
    refine ⟨?_, ?_⟩
    · rw [hvR_deriv w hw, h2, h3, neg_zero]
      simp [show (![0, 0, 0, 0] : Coord4) = 0 by ext i; fin_cases i <;> rfl]
    · intro hL0
      rw [hvL_deriv w hw] at hL0
      have hv0 : (![-w 1, w 0, 0, 0] : Coord4) = 0 := (hslice_bij w hw).1 (by rw [hL0, map_zero])
      have h1 : w 1 = 0 := neg_eq_zero.mp (congrFun hv0 0)
      have h0 : w 0 = 0 := congrFun hv0 1
      rcases h01 with h | h <;> contradiction
  exact ⟨vL, vR, ⟨⟨hvL_prim, hvR_prim, hunim, r_euc, hr_euc_pos, δ, hδ_pos, by dsimp only [δ]; linarith,
    sliceMap, hslice_zero, hslice_sm, hslice_inj, hslice_bij, hslice_open, hslice_equiv,
    horth0, hreg_iff, hleft_ax, hright_ax⟩⟩⟩

end RawAxisCornerCharts

end

end TruthMines.Results.VacuumBlackLensNonexistence.Reduction.OrbitManifold
