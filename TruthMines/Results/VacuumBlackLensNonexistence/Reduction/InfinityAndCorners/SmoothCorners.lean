module

public import TruthMines.Results.VacuumBlackLensNonexistence.Reduction.InfinityAndCorners.Common
public import TruthMines.Results.VacuumBlackLensNonexistence.Reduction.InfinityAndCorners.CornerBounds
public import TruthMines.Results.VacuumBlackLensNonexistence.Reduction.InfinityAndCorners.HadamardDiv
public import TruthMines.Results.VacuumBlackLensNonexistence.Reduction.InfinityAndCorners.SpatialInfinity
public import TruthMines.Results.VacuumBlackLensNonexistence.CornerSlope
public import TruthMines.Results.WeylBlackLens.Faces
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Smooth Axis-Axis Corners, Period Ratios, and Away-from-Horizon Current Bounds

Constructs `CornerSliceModel` and `CornerSlope.GeodesicCornerData` at every smooth axis-axis
corner from `AxisCornerBochnerChart`, discharging `InfinityAndCornersData.{fixed, outer, first,
next, away_currentBound}` together with `nonhorizon_endpoint_currentBound` and
`mfderiv_axialFlow_ray` (reused in `NondegenerateHorizon`).
-/

@[expose] public section

namespace TruthMines.Results.VacuumBlackLensNonexistence.Reduction.InfinityAndCorners

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff Matrix Matrix.Norms.Frobenius
open TruthMines.Results.VacuumLens
open TruthMines.Results.WeylBlackLens
open TruthMines.Results.VacuumBlackLensNonexistence
open TruthMines.Results.VacuumBlackLensNonexistence.WeylMap
open TruthMines.Results.VacuumBlackLensNonexistence.Reduction

/-! ## 1. Manifold Derivative Helpers, Axial Flow Ray Derivative & Lattice Helpers -/

lemma mfderiv_comp_apply_model
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
    {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
    {H'' : Type*} [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''}
    {M'' : Type*} [TopologicalSpace M''] [ChartedSpace H'' M'']
    {f : M' → M''} {g : E → M'} {x : E}
    (hf : MDifferentiableAt I' I'' f (g x)) (hg : MDifferentiableAt 𝓘(ℝ, E) I' g x)
    (v : E) :
    mfderiv 𝓘(ℝ, E) I'' (f ∘ g) x v = mfderiv I' I'' f (g x) (mfderiv 𝓘(ℝ, E) I' g x v) := by
  rw [mfderiv_comp x hf hg]; rfl

lemma mfderiv_clm_apply
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) (x v : E) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) L x v = L v := by
  rw [mfderiv_eq_fderiv_apply, L.hasFDerivAt.fderiv]

lemma mfderiv_smul_model
    {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
    (f : E → M') (x : E) (c : ℝ) (v : E) :
    mfderiv 𝓘(ℝ, E) I' f x (c • v) = c • mfderiv 𝓘(ℝ, E) I' f x v :=
  (mfderiv 𝓘(ℝ, E) I' f x).map_smul c v

lemma mfderiv_of_hasDerivAt_pi
    {ι : Type*} [Fintype ι] {γ : ℝ → (ι → ℝ)} {v : ι → ℝ} {t : ℝ}
    (h : ∀ i : ι, HasDerivAt (fun s => γ s i) (v i) t) :
    MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ι → ℝ) γ t ∧
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ι → ℝ) γ t (1 : ℝ) = v := by
  have hfd : HasFDerivAt γ
      (ContinuousLinearMap.pi fun i => ContinuousLinearMap.toSpanSingleton ℝ (v i)) t :=
    hasFDerivAt_pi.mpr fun i => (h i).hasFDerivAt
  refine ⟨hfd.differentiableAt.mdifferentiableAt, ?_⟩
  rw [mfderiv_eq_fderiv_apply, hfd.fderiv]
  funext i
  simp [ContinuousLinearMap.pi_apply]

/-- Derivative at `0` of the one-parameter axial ray `θ ↦ S.axialFlow (a * θ) (b * θ) p`. -/
theorem mfderiv_axialFlow_ray (S : SmoothVacuumBlackHoleExterior) (a b : ℝ) (p : S.M) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun θ : ℝ => S.axialFlow (a * θ) (b * θ) p) 0 (1 : ℝ) =
      a • S.Φ₁ p + b • S.Φ₂ p := by
  let I_ax := (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, Coord5)
  let F : (ℝ × ℝ) × S.M → S.M := fun x => S.axialFlow x.1.1 x.1.2 x.2
  have hF_md : MDifferentiableAt I_ax 𝓘(ℝ, Coord5) F ((0, 0), p) :=
    S.axial_smooth.mdifferentiable (by simp) ((0, 0), p)
  have hconst_md : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun _ : ℝ => p) 0 :=
    (contMDiff_const (n := (∞ : WithTop ℕ∞))).mdifferentiable (by simp) 0
  have htr : ∀ (y₁ y₂ : (ℝ × ℝ) × S.M), y₁ = y₂ → ∀ v : (ℝ × ℝ) × Coord5,
      mfderiv I_ax 𝓘(ℝ, Coord5) F y₁ v = mfderiv I_ax 𝓘(ℝ, Coord5) F y₂ v := by
    intro y₁ y₂ hy v; subst hy; rfl
  have hray : ∀ c d : ℝ,
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun θ : ℝ => S.axialFlow (c * θ) (d * θ) p) 0 (1 : ℝ) =
      mfderiv I_ax 𝓘(ℝ, Coord5) F ((0, 0), p) ((c, d), (0 : Coord5)) := by
    intro c d
    let γ : ℝ → (ℝ × ℝ) × S.M := fun θ => ((c * θ, d * θ), p)
    have hγ0 : γ 0 = ((0, 0), p) := by simp [γ]
    have h1_hd : HasDerivAt (fun θ : ℝ => c * θ) c 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).const_mul c
    have h2_hd : HasDerivAt (fun θ : ℝ => d * θ) d 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).const_mul d
    have h1_md : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun θ : ℝ => c * θ) 0 :=
      h1_hd.differentiableAt.mdifferentiableAt
    have h2_md : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun θ : ℝ => d * θ) 0 :=
      h2_hd.differentiableAt.mdifferentiableAt
    have hγ_md : MDifferentiableAt 𝓘(ℝ, ℝ) I_ax γ 0 := (h1_md.prodMk h2_md).prodMk hconst_md
    have hF_md' : MDifferentiableAt I_ax 𝓘(ℝ, Coord5) F (γ 0) := by rw [hγ0]; exact hF_md
    have hd1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun θ : ℝ => c * θ) 0 (1 : ℝ) = c := by
      rw [mfderiv_eq_fderiv_apply, h1_hd.hasFDerivAt.fderiv]; simp; rfl
    have hd2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun θ : ℝ => d * θ) 0 (1 : ℝ) = d := by
      rw [mfderiv_eq_fderiv_apply, h2_hd.hasFDerivAt.fderiv]; simp; rfl
    have hdc : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun _ : ℝ => p) 0 (1 : ℝ) = (0 : Coord5) := by
      rw [mfderiv_const]; rfl
    have hdγ : mfderiv 𝓘(ℝ, ℝ) I_ax γ 0 (1 : ℝ) = ((c, d), (0 : Coord5)) := by
      dsimp only [γ, I_ax]
      rw [mfderiv_prodMk (h1_md.prodMk h2_md) hconst_md]
      change (mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (fun θ => (c * θ, d * θ)) 0 (1 : ℝ),
        mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun _ => p) 0 (1 : ℝ)) = ((c, d), (0 : Coord5))
      rw [mfderiv_prodMk h1_md h2_md]
      change ((mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun θ => c * θ) 0 (1 : ℝ),
        mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun θ => d * θ) 0 (1 : ℝ)),
        mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun _ => p) 0 (1 : ℝ)) = ((c, d), (0 : Coord5))
      rw [hd1, hd2, hdc]; rfl
    change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (F ∘ γ) 0 (1 : ℝ) = _
    rw [mfderiv_comp_apply_model hF_md' hγ_md 1, hdγ]
    exact htr (γ 0) ((0, 0), p) hγ0 ((c, d), (0 : Coord5))
  have hΦ₁ : mfderiv I_ax 𝓘(ℝ, Coord5) F (((0 : ℝ), (0 : ℝ)), p) (((1 : ℝ), (0 : ℝ)), (0 : Coord5)) =
      S.Φ₁ p := by
    have h := hray 1 0
    have hfun : (fun θ : ℝ => S.axialFlow (1 * θ) (0 * θ) p) = fun θ : ℝ => S.axialFlow θ 0 p := by
      funext θ; simp
    rw [hfun] at h
    exact h.symm.trans (S.Φ₁_gen p).symm
  have hΦ₂ : mfderiv I_ax 𝓘(ℝ, Coord5) F (((0 : ℝ), (0 : ℝ)), p) (((0 : ℝ), (1 : ℝ)), (0 : Coord5)) =
      S.Φ₂ p := by
    have h := hray 0 1
    have hfun : (fun θ : ℝ => S.axialFlow (0 * θ) (1 * θ) p) = fun θ : ℝ => S.axialFlow 0 θ p := by
      funext θ; simp
    rw [hfun] at h
    exact h.symm.trans (S.Φ₂_gen p).symm
  rw [hray a b]
  let L : ((ℝ × ℝ) × Coord5) →L[ℝ] Coord5 :=
    mfderiv I_ax 𝓘(ℝ, Coord5) F (((0 : ℝ), (0 : ℝ)), p)
  let e₁ : (ℝ × ℝ) × Coord5 := (((1 : ℝ), (0 : ℝ)), (0 : Coord5))
  let e₂ : (ℝ × ℝ) × Coord5 := (((0 : ℝ), (1 : ℝ)), (0 : Coord5))
  have hvec : (((a, b), (0 : Coord5)) : (ℝ × ℝ) × Coord5) = a • e₁ + b • e₂ :=
    Prod.ext (Prod.ext (by simp [e₁, e₂]) (by simp [e₁, e₂]))
      (funext fun _ => by simp [e₁, e₂])
  have hlin : L (((a, b), (0 : Coord5)) : (ℝ × ℝ) × Coord5) =
      a • L e₁ + b • L e₂ :=
    (congrArg L hvec).trans (by rw [L.map_add, L.map_smul, L.map_smul])
  exact hlin.trans (congrArg₂ (fun u v => a • u + b • v) hΦ₁ hΦ₂)

/-- Apply a `2 × 2` integer matrix to a lattice vector `v : ℤ × ℤ`. -/
def matActZ (B : Matrix (Fin 2) (Fin 2) ℤ) (v : ℤ × ℤ) : ℤ × ℤ :=
  (B 0 0 * v.1 + B 0 1 * v.2, B 1 0 * v.1 + B 1 1 * v.2)

lemma matActZ_props {B : Matrix (Fin 2) (Fin 2) ℤ}
    (hB : B = 1 ∨ B = Bridges.angularSwapMat) (v : ℤ × ℤ) :
    killingBasisMatrix 1 B *ᵥ rotation (matActZ B v) = rotation v ∧
    Int.gcd (matActZ B v).1 (matActZ B v).2 = Int.gcd v.1 v.2 := by
  rcases hB with rfl | rfl
  · refine ⟨?_, ?_⟩
    · ext i; fin_cases i <;>
        simp [killingBasisMatrix, matActZ, rotation, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    · simp [matActZ]
  · refine ⟨?_, ?_⟩
    · ext i; fin_cases i <;>
        simp [killingBasisMatrix, Bridges.angularSwapMat, matActZ, rotation,
          Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    · simp [matActZ, Bridges.angularSwapMat]
      exact Int.gcd_comm v.2 v.1

lemma detZ_matActZ_sq {B : Matrix (Fin 2) (Fin 2) ℤ}
    (hB : B = 1 ∨ B = Bridges.angularSwapMat) (u v : ℤ × ℤ) :
    (detZ (matActZ B u) (matActZ B v)) ^ 2 = (detZ u v) ^ 2 := by
  rcases hB with rfl | rfl
  · simp [matActZ, detZ]
  · simp [matActZ, Bridges.angularSwapMat, detZ]
    ring

/-- Adapted `3 × 3` frame change matrix whose columns express `(v0 · Φ, v1 · Φ, T)` in `(T, Φ₁, Φ₂)`. -/
def adaptedCornerMat (v0 v1 : ℤ × ℤ) : Mat :=
  !![0, 0, 1;
     (v0.1 : ℝ), (v1.1 : ℝ), 0;
     (v0.2 : ℝ), (v1.2 : ℝ), 0]

/-- Explicit inverse of `adaptedCornerMat v0 v1` when `detZ v0 v1 = ±1`. -/
def adaptedCornerMatInv (v0 v1 : ℤ × ℤ) : Mat :=
  let D : ℝ := (detZ v0 v1 : ℝ)
  !![0, (v1.2 : ℝ) / D, -(v1.1 : ℝ) / D;
     0, -(v0.2 : ℝ) / D, (v0.1 : ℝ) / D;
     1, 0, 0]

lemma adaptedCornerMat_det (v0 v1 : ℤ × ℤ) :
    (adaptedCornerMat v0 v1).det = (detZ v0 v1 : ℝ) := by
  rw [Matrix.det_fin_three]
  simp [adaptedCornerMat, detZ]
  ring

lemma adaptedCornerMat_mul_inv (v0 v1 : ℤ × ℤ) (hunim : (detZ v0 v1).natAbs = 1) :
    adaptedCornerMatInv v0 v1 * adaptedCornerMat v0 v1 = 1 ∧
    adaptedCornerMat v0 v1 * adaptedCornerMatInv v0 v1 = 1 ∧
    (adaptedCornerMatInv v0 v1).det ^ 2 = 1 := by
  have hD_ne_Z : detZ v0 v1 ≠ 0 := by intro h; simp [h] at hunim
  have hD_ne : (detZ v0 v1 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hD_ne_Z
  have hD_sq_Z : (detZ v0 v1) ^ 2 = 1 := by
    have h := Int.natAbs_eq (detZ v0 v1)
    rw [hunim] at h
    rcases h with h1 | h1 <;> simp [h1]
  have hD_sq : (detZ v0 v1 : ℝ) ^ 2 = 1 := by exact_mod_cast hD_sq_Z
  have hD_def : (detZ v0 v1 : ℝ) = (v0.1 : ℝ) * (v1.2 : ℝ) - (v0.2 : ℝ) * (v1.1 : ℝ) := by
    unfold detZ; push_cast; rfl
  have hL : adaptedCornerMatInv v0 v1 * adaptedCornerMat v0 v1 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [adaptedCornerMatInv, adaptedCornerMat, Matrix.mul_apply, Fin.sum_univ_three] <;>
      (field_simp [hD_ne]; rw [hD_def]; ring)
  have hR : adaptedCornerMat v0 v1 * adaptedCornerMatInv v0 v1 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [adaptedCornerMatInv, adaptedCornerMat, Matrix.mul_apply, Fin.sum_univ_three] <;>
      (field_simp [hD_ne]; rw [hD_def]; ring)
  have hdet : (adaptedCornerMatInv v0 v1).det ^ 2 = 1 := by
    have hmul := congrArg Matrix.det hL
    rw [Matrix.det_mul, Matrix.det_one, adaptedCornerMat_det] at hmul
    have h1 : (adaptedCornerMatInv v0 v1).det ^ 2 * (detZ v0 v1 : ℝ) ^ 2 = 1 := by
      calc (adaptedCornerMatInv v0 v1).det ^ 2 * (detZ v0 v1 : ℝ) ^ 2
          = ((adaptedCornerMatInv v0 v1).det * (detZ v0 v1 : ℝ)) ^ 2 := by ring
        _ = 1 ^ 2 := by rw [hmul]
        _ = 1 := one_pow 2
    rwa [hD_sq, mul_one] at h1
  exact ⟨hL, hR, hdet⟩

lemma adaptedCornerMat_mulVec (v0 v1 : ℤ × ℤ) :
    adaptedCornerMat v0 v1 *ᵥ ![1, 0, 0] = rotation v0 ∧
    adaptedCornerMat v0 v1 *ᵥ ![0, 1, 0] = rotation v1 ∧
    adaptedCornerMat v0 v1 *ᵥ ![0, 0, 1] = time := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (ext i; fin_cases i <;>
      simp [adaptedCornerMat, rotation, time, Matrix.mulVec, dotProduct, Fin.sum_univ_three])

lemma adaptedCornerMatInv_row2 (v0 v1 : ℤ × ℤ) :
    (adaptedCornerMatInv v0 v1)ᵀ *ᵥ ![0, 0, 1] = time := by
  ext i; fin_cases i <;>
    simp [adaptedCornerMatInv, time, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- If `G *ᵥ v = 0` at a simple-kernel rod `n`, then `v` is a scalar multiple of `n`. -/
lemma eq_smul_of_simpleKernel {w : Weyl} {n : Vec} {x : ℝ}
    (hsk : SimpleKernel w n x) {v : Vec} (hv : w.g (0, x) *ᵥ v = 0) :
    ∃ c : ℝ, v = c • n := by
  have hnn_pos : 0 < n ⬝ᵥ n := by
    have hsum : n ⬝ᵥ n = n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 := by
      simp [dotProduct, Fin.sum_univ_three, sq]
    rw [hsum]
    by_contra hle
    push Not at hle
    have h0 : n 0 = 0 := by nlinarith [sq_nonneg (n 0), sq_nonneg (n 1), sq_nonneg (n 2)]
    have h1 : n 1 = 0 := by nlinarith [sq_nonneg (n 0), sq_nonneg (n 1), sq_nonneg (n 2)]
    have h2 : n 2 = 0 := by nlinarith [sq_nonneg (n 0), sq_nonneg (n 1), sq_nonneg (n 2)]
    apply hsk.nonzero
    ext i; fin_cases i <;> simp [h0, h1, h2]
  have hdn : dualVector n ⬝ᵥ n = 1 := by
    unfold dualVector
    rw [smul_dotProduct, smul_eq_mul, inv_mul_cancel₀ hnn_pos.ne']
  let c : ℝ := dualVector n ⬝ᵥ v
  let u : Vec := v - c • n
  have hdu : dualVector n ⬝ᵥ u = 0 := by
    dsimp only [u, c]
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, hdn, mul_one, sub_self]
  let A : Mat := w.g (0, x) + Matrix.vecMulVec (dualVector n) (dualVector n)
  have hAu : A *ᵥ u = 0 := by
    dsimp only [A, u]
    rw [Matrix.add_mulVec, Matrix.mulVec_sub, Matrix.mulVec_smul, hv, hsk.ker, smul_zero,
      sub_zero, zero_add]
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.zero_apply]
    have hfac : ∑ j : Fin 3, dualVector n i * dualVector n j * (v - c • n) j =
        dualVector n i * (dualVector n ⬝ᵥ (v - c • n)) := by
      rw [dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hfac, hdu, mul_zero]
  have hu0 : u = 0 := by
    have hinv : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hsk.rank)
    calc u = (1 : Mat) *ᵥ u := (Matrix.one_mulVec u).symm
      _ = (A⁻¹ * A) *ᵥ u := by rw [hinv]
      _ = A⁻¹ *ᵥ (A *ᵥ u) := by rw [Matrix.mulVec_mulVec]
      _ = A⁻¹ *ᵥ 0 := by rw [hAu]
      _ = 0 := Matrix.mulVec_zero _
  refine ⟨c, ?_⟩
  exact sub_eq_zero.mp hu0

/-- Two primitive integer lattice vectors whose `rotation` embeddings are collinear agree up to sign. -/
lemma primitive_collinear_eq_pm {a b : ℤ × ℤ}
    (ha : Int.gcd a.1 a.2 = 1) (hb : Int.gcd b.1 b.2 = 1)
    {c : ℝ} (hcol : rotation a = c • rotation b) :
    (a.1 = b.1 ∧ a.2 = b.2) ∨ (a.1 = -b.1 ∧ a.2 = -b.2) := by
  have h1 : (a.1 : ℝ) = c * (b.1 : ℝ) := by
    have := congrFun hcol 1
    simpa [rotation] using this
  have h2 : (a.2 : ℝ) = c * (b.2 : ℝ) := by
    have := congrFun hcol 2
    simpa [rotation] using this
  have hcrossR : ((a.1 * b.2 : ℤ) : ℝ) = ((a.2 * b.1 : ℤ) : ℝ) := by
    push_cast; rw [h1, h2]; ring
  have hcross : a.1 * b.2 = a.2 * b.1 := Int.cast_injective hcrossR
  have hcop_a : Nat.Coprime a.1.natAbs a.2.natAbs := ha
  have hcop_b : Nat.Coprime b.1.natAbs b.2.natAbs := hb
  have hnat : a.1.natAbs * b.2.natAbs = a.2.natAbs * b.1.natAbs := by
    have := congrArg Int.natAbs hcross
    simpa [Int.natAbs_mul] using this
  have hd1 : a.1.natAbs ∣ b.1.natAbs :=
    hcop_a.dvd_of_dvd_mul_left ⟨b.2.natAbs, by rw [← hnat]⟩
  have hd1' : b.1.natAbs ∣ a.1.natAbs :=
    hcop_b.dvd_of_dvd_mul_left ⟨a.2.natAbs, by rw [mul_comm, hnat, mul_comm]⟩
  have hd2 : a.2.natAbs ∣ b.2.natAbs :=
    hcop_a.symm.dvd_of_dvd_mul_right ⟨b.1.natAbs, by rw [mul_comm, hnat, mul_comm]⟩
  have hd2' : b.2.natAbs ∣ a.2.natAbs :=
    hcop_b.symm.dvd_of_dvd_mul_right ⟨a.1.natAbs, by rw [← hnat, mul_comm]⟩
  have heq1 : a.1.natAbs = b.1.natAbs := Nat.dvd_antisymm hd1 hd1'
  have heq2 : a.2.natAbs = b.2.natAbs := Nat.dvd_antisymm hd2 hd2'
  rcases Int.natAbs_eq_natAbs_iff.mp heq1 with h1p | h1n <;>
    rcases Int.natAbs_eq_natAbs_iff.mp heq2 with h2p | h2n
  · exact Or.inl ⟨h1p, h2p⟩
  · rw [h1p, h2n] at hcross
    by_cases hb1 : b.1 = 0
    · exact Or.inr ⟨by omega, h2n⟩
    · have hmul0 : b.1 * b.2 = 0 := by linarith
      have hb2 : b.2 = 0 := (mul_eq_zero.mp hmul0).resolve_left hb1
      exact Or.inl ⟨h1p, by omega⟩
  · rw [h1n, h2p] at hcross
    by_cases hb1 : b.1 = 0
    · exact Or.inl ⟨by omega, h2p⟩
    · have hmul0 : b.1 * b.2 = 0 := by linarith
      have hb2 : b.2 = 0 := (mul_eq_zero.mp hmul0).resolve_left hb1
      exact Or.inr ⟨h1n, by omega⟩
  · exact Or.inr ⟨h1n, h2n⟩

/-! ## 2. Swapping Coordinates in `CornerSliceModel` -/

/-- Matrix swapping coordinates `0` and `1` while preserving coordinate `2`. -/
def swap01Mat : Mat :=
  !![0, 1, 0; 1, 0, 0; 0, 0, 1]

lemma swap01Mat_props :
    swap01Matᵀ = swap01Mat ∧ swap01Mat * swap01Mat = 1 ∧ swap01Mat.det = -1 := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [swap01Mat]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [swap01Mat, Matrix.mul_apply, Fin.sum_univ_three]
  · rw [Matrix.det_fin_three]; norm_num [swap01Mat]

/-- Coordinate swap `(u, v) ↦ (v, u)` of a `CornerSliceModel`, negating `sgn` while preserving
all regularity, metric, and Hodge-star properties. -/
def CornerSliceModel.swap {w : Weyl} {x0 : ℝ} (C : CornerSliceModel w x0) :
    CornerSliceModel w x0 :=
  let sw : Plane →L[ℝ] Plane := ContinuousLinearMap.prod
    (ContinuousLinearMap.snd ℝ ℝ ℝ) (ContinuousLinearMap.fst ℝ ℝ ℝ)
  let hsw_sm : ContDiff ℝ 2 (fun z : Plane => (z.2, z.1)) := sw.contDiff
  let U' : Set Plane := sw ⁻¹' C.U
  have hU'_open : IsOpen U' := C.U_open.preimage sw.continuous
  have hbox_sub' : Icc 0 C.δ ×ˢ Icc 0 C.δ ⊆ U' := fun z hz => C.box_sub ⟨hz.2, hz.1⟩
  have hmaps : MapsTo (fun z : Plane => (z.2, z.1)) U' C.U := fun _ hz => hz
  have hDin_eq : ∀ z : Plane,
      scaledCornerInnerDet (C.a11 (z.2, z.1)) (C.a01 (z.2, z.1)) (C.a12 (z.2, z.1))
        (C.a00 (z.2, z.1)) (C.a02 (z.2, z.1)) (C.a22 (z.2, z.1)) z.1 z.2 =
      C.D_in (z.2, z.1) := fun z => by
    unfold CornerSliceModel.D_in scaledCornerInnerDet; ring
  have hM_eq : ∀ z : Plane,
      swap01Matᵀ *
        scaledCornerMat (C.a11 (z.2, z.1)) (C.a01 (z.2, z.1)) (C.a12 (z.2, z.1))
          (C.a00 (z.2, z.1)) (C.a02 (z.2, z.1)) (C.a22 (z.2, z.1)) z.1 z.2 *
      swap01Mat = C.M (z.2, z.1) := fun z => by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [-mul_eq_mul_left_iff, -mul_eq_mul_right_iff, swap01Mat, CornerSliceModel.M,
        scaledCornerMat, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three] <;> ring
  let q' : Plane → BaseMat := fun z =>
    !![C.q (z.2, z.1) 1 1, C.q (z.2, z.1) 0 1;
       C.q (z.2, z.1) 0 1, C.q (z.2, z.1) 0 0]
  have hq'_pos : ∀ z ∈ Icc 0 C.δ ×ˢ Icc 0 C.δ, IsPosDef2 (q' z) := by
    intro z hz
    have hQ := C.q_posDef (z.2, z.1) ⟨hz.2, hz.1⟩
    refine ⟨?_, ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [q']
    · simpa [q'] using hQ.pos11
    · have hd : (q' z).det = (C.q (z.2, z.1)).det := by
        rw [Matrix.det_fin_two, Matrix.det_fin_two]
        have hs := hQ.entry_symm
        simp only [q', Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one]
        rw [hs]; ring
      rw [hd]; exact hQ.det_pos
  { δ := C.δ
    δ_pos := C.δ_pos
    U := U'
    U_open := hU'_open
    box_sub := hbox_sub'
    P := swap01Mat * C.P
    P_det_ne := by
      rw [Matrix.det_mul, swap01Mat_props.2.2]
      exact mul_ne_zero (by norm_num) C.P_det_ne
    a00 := fun z => C.a11 (z.2, z.1)
    a01 := fun z => C.a01 (z.2, z.1)
    a02 := fun z => C.a12 (z.2, z.1)
    a11 := fun z => C.a00 (z.2, z.1)
    a12 := fun z => C.a02 (z.2, z.1)
    a22 := fun z => C.a22 (z.2, z.1)
    a00_sm := C.a11_sm.comp hsw_sm.contDiffOn hmaps
    a01_sm := C.a01_sm.comp hsw_sm.contDiffOn hmaps
    a02_sm := C.a12_sm.comp hsw_sm.contDiffOn hmaps
    a11_sm := C.a00_sm.comp hsw_sm.contDiffOn hmaps
    a12_sm := C.a02_sm.comp hsw_sm.contDiffOn hmaps
    a22_sm := C.a22_sm.comp hsw_sm.contDiffOn hmaps
    innerDet_neg := fun z hz => by
      rw [hDin_eq z]
      exact C.innerDet_neg (z.2, z.1) ⟨hz.2, hz.1⟩
    q := q'
    q_sm := fun i j => by
      fin_cases i <;> fin_cases j <;> dsimp only [q', Matrix.of_apply]
      · exact (C.q_sm 1 1).comp hsw_sm.contDiffOn hmaps
      · exact (C.q_sm 0 1).comp hsw_sm.contDiffOn hmaps
      · exact (C.q_sm 0 1).comp hsw_sm.contDiffOn hmaps
      · exact (C.q_sm 0 0).comp hsw_sm.contDiffOn hmaps
    q_posDef := hq'_pos
    q01_u0 := fun v hv => by simpa [q'] using C.q01_v0 v hv
    q01_v0 := fun u hu => by simpa [q'] using C.q01_u0 u hu
    x := fun z => C.x (z.2, z.1)
    x_cont := C.x_cont.comp sw.continuous.continuousOn (fun _ hz => ⟨hz.2, hz.1⟩)
    x_zero := C.x_zero
    x_diff := fun z hz => (C.x_diff (z.2, z.1) ⟨hz.2, hz.1⟩).comp z sw.differentiableAt
    sgn := -C.sgn
    sgn_pm := by rcases C.sgn_pm with h | h <;> simp [h]
    hodge_eq := fun z hz a => by
      have hz_sw : (z.2, z.1) ∈ Ioo 0 C.δ ×ˢ Ioo 0 C.δ := ⟨hz.2, hz.1⟩
      have hbox_z : z ∈ Icc 0 C.δ ×ˢ Icc 0 C.δ := ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩
      have hbox_sw : (z.2, z.1) ∈ C.box := ⟨Ioo_subset_Icc_self hz.2, Ioo_subset_Icc_self hz.1⟩
      have hQ := C.q_posDef (z.2, z.1) hbox_sw
      have hQ' := hq'_pos z hbox_z
      have hdet_eq : (q' z).det = (C.q (z.2, z.1)).det := by
        rw [Matrix.det_fin_two, Matrix.det_fin_two]
        simp only [q', Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one]
        rw [hQ.entry_symm]; ring
      have hpartial_sw : ∀ (f : Plane → ℝ), DifferentiableAt ℝ f (z.2, z.1) →
          partialP 0 (fun w => f (w.2, w.1)) z = partialP 1 f (z.2, z.1) ∧
          partialP 1 (fun w => f (w.2, w.1)) z = partialP 0 f (z.2, z.1) := by
        intro f hf
        have hc : fderiv ℝ (f ∘ sw) z = (fderiv ℝ f (sw z)).comp (fderiv ℝ sw z) :=
          fderiv_comp z hf sw.differentiableAt
        rw [sw.hasFDerivAt.fderiv] at hc
        constructor
        · change (fderiv ℝ (f ∘ sw) z) (dir 0) = (fderiv ℝ f (z.2, z.1)) (dir 1)
          rw [hc]; rfl
        · change (fderiv ℝ (f ∘ sw) z) (dir 1) = (fderiv ℝ f (z.2, z.1)) (dir 0)
          rw [hc]; rfl
      have hx_sw := hpartial_sw C.x (C.x_diff (z.2, z.1) hz_sw)
      have hy_fun : (fun z' : Plane => 2 * z'.1 * z'.2 *
          Real.sqrt (-(scaledCornerInnerDet (C.a11 (z'.2, z'.1)) (C.a01 (z'.2, z'.1))
            (C.a12 (z'.2, z'.1)) (C.a00 (z'.2, z'.1)) (C.a02 (z'.2, z'.1))
            (C.a22 (z'.2, z'.1)) z'.1 z'.2))) = fun z' : Plane => C.y (z'.2, z'.1) := by
        funext z'
        rw [hDin_eq z', CornerSliceModel.y_eq]
        ring
      have hy_orig : (fun z' : Plane => 2 * z'.1 * z'.2 *
          Real.sqrt (-(scaledCornerInnerDet (C.a00 z') (C.a01 z') (C.a02 z')
            (C.a11 z') (C.a12 z') (C.a22 z') z'.1 z'.2))) = C.y := by
        funext z'
        rw [CornerSliceModel.y_eq]; rfl
      rw [hy_fun]
      have hy_sw := hpartial_sw C.y ((C.y_contDiffAt hbox_sw).differentiableAt (by norm_num))
      have hheq0 := C.hodge_eq (z.2, z.1) hz_sw 0
      have hheq1 := C.hodge_eq (z.2, z.1) hz_sw 1
      rw [hy_orig] at hheq0 hheq1
      have h00' : (q' z)⁻¹ 0 0 = (C.q (z.2, z.1))⁻¹ 1 1 := by
        rw [hQ'.inv_entry_00, hQ.inv_entry_11, hdet_eq]; rfl
      have h11' : (q' z)⁻¹ 1 1 = (C.q (z.2, z.1))⁻¹ 0 0 := by
        rw [hQ'.inv_entry_11, hQ.inv_entry_00, hdet_eq]; rfl
      have h01' : (q' z)⁻¹ 0 1 = (C.q (z.2, z.1))⁻¹ 1 0 := by
        rw [hQ'.inv_entry_01, hQ.inv_entry_10, hdet_eq]; rfl
      have h10' : (q' z)⁻¹ 1 0 = (C.q (z.2, z.1))⁻¹ 0 1 := by
        rw [hQ'.inv_entry_10, hQ.inv_entry_01, hdet_eq]; rfl
      fin_cases a
      · change partialP 0 (fun w => C.x (w.2, w.1)) z =
          -C.sgn * hodgeStar q' (fun w => C.y (w.2, w.1)) z 0
        rw [hx_sw.1, hheq1]
        simp only [hodgeStar, hdet_eq, h10', h11', hy_sw.1, hy_sw.2]
        ring
      · change partialP 1 (fun w => C.x (w.2, w.1)) z =
          -C.sgn * hodgeStar q' (fun w => C.y (w.2, w.1)) z 1
        rw [hx_sw.2, hheq0]
        simp only [hodgeStar, hdet_eq, h00', h01', hy_sw.1, hy_sw.2]
        ring
    gram_eq := fun z hz => by
      have hz_sw : (z.2, z.1) ∈ Ioo 0 C.δ ×ˢ Ioo 0 C.δ := ⟨hz.2, hz.1⟩
      rw [hDin_eq z]
      have hy_comm : 2 * z.1 * z.2 * Real.sqrt (-C.D_in (z.2, z.1)) =
          2 * z.2 * z.1 * Real.sqrt (-C.D_in (z.2, z.1)) := by ring
      rw [hy_comm]
      have hg : w.g (2 * z.2 * z.1 * Real.sqrt (-C.D_in (z.2, z.1)), C.x (z.2, z.1)) =
          C.Pᵀ * C.M (z.2, z.1) * C.P := C.gram_eq (z.2, z.1) hz_sw
      rw [hg, Matrix.transpose_mul]
      calc C.Pᵀ * C.M (z.2, z.1) * C.P
          = C.Pᵀ * (swap01Matᵀ *
              scaledCornerMat (C.a11 (z.2, z.1)) (C.a01 (z.2, z.1)) (C.a12 (z.2, z.1))
                (C.a00 (z.2, z.1)) (C.a02 (z.2, z.1)) (C.a22 (z.2, z.1)) z.1 z.2 *
              swap01Mat) * C.P := by rw [hM_eq z]
        _ = C.Pᵀ * swap01Matᵀ *
              scaledCornerMat (C.a11 (z.2, z.1)) (C.a01 (z.2, z.1)) (C.a12 (z.2, z.1))
                (C.a00 (z.2, z.1)) (C.a02 (z.2, z.1)) (C.a22 (z.2, z.1)) z.1 z.2 *
              (swap01Mat * C.P) := by simp only [Matrix.mul_assoc] }

/-! ## 3. Building `CornerSliceModel` from `AxisCornerBochnerChart` -/

/-- Auxiliary 2D→5D slice map `(u, v) ↦ ![0, u, 0, v, 0]`. -/
private def cornerSliceCLM : Plane →L[ℝ] Coord5 :=
  ContinuousLinearMap.pi fun i =>
    match i with
    | 0 => 0
    | 1 => ContinuousLinearMap.fst ℝ ℝ ℝ
    | 2 => 0
    | 3 => ContinuousLinearMap.snd ℝ ℝ ℝ
    | 4 => 0

private lemma cornerSliceCLM_apply (z : Plane) :
    cornerSliceCLM z = ![0, z.1, 0, z.2, 0] := by
  ext i; fin_cases i <;> rfl

/-- Projection `Coord5 →L[ℝ] Coord4` dropping time coordinate `0`. -/
private def dropTimeCLM : Coord5 →L[ℝ] Coord4 :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj i.succ

private lemma dropTimeCLM_apply (x : Coord5) :
    dropTimeCLM x = ![x 1, x 2, x 3, x 4] := by
  ext i; fin_cases i <;> rfl

/-- Reflection `!(x0, -x1, -x2, x3, x4)` in the first 2-plane. -/
private def refLeftCLM : Coord5 →L[ℝ] Coord5 :=
  ContinuousLinearMap.pi fun i =>
    match i with
    | 0 => ContinuousLinearMap.proj (0 : Fin 5)
    | 1 => -ContinuousLinearMap.proj (1 : Fin 5)
    | 2 => -ContinuousLinearMap.proj (2 : Fin 5)
    | 3 => ContinuousLinearMap.proj (3 : Fin 5)
    | 4 => ContinuousLinearMap.proj (4 : Fin 5)

/-- Reflection `!(x0, x1, x2, -x3, -x4)` in the second 2-plane. -/
private def refRightCLM : Coord5 →L[ℝ] Coord5 :=
  ContinuousLinearMap.pi fun i =>
    match i with
    | 0 => ContinuousLinearMap.proj (0 : Fin 5)
    | 1 => ContinuousLinearMap.proj (1 : Fin 5)
    | 2 => ContinuousLinearMap.proj (2 : Fin 5)
    | 3 => -ContinuousLinearMap.proj (3 : Fin 5)
    | 4 => -ContinuousLinearMap.proj (4 : Fin 5)

private def sLeft : Fin 5 → ℝ
  | 0 => 1 | 1 => -1 | 2 => -1 | 3 => 1 | 4 => 1

private def sRight : Fin 5 → ℝ
  | 0 => 1 | 1 => 1 | 2 => 1 | 3 => -1 | 4 => -1

private lemma slice_norm_eq (z : Plane) :
    ‖(![z.1, 0, z.2, 0] : Coord4)‖ = max |z.1| |z.2| := by
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg (le_max_of_le_left (abs_nonneg _))]
    intro i; fin_cases i
    · simp [Real.norm_eq_abs]
    · simp [le_max_of_le_left (abs_nonneg _)]
    · simp [Real.norm_eq_abs]
    · simp [le_max_of_le_left (abs_nonneg _)]
  · refine max_le ?_ ?_
    · simpa [Real.norm_eq_abs] using norm_le_pi_norm (![z.1, 0, z.2, 0] : Coord4) (0 : Fin 4)
    · simpa [Real.norm_eq_abs] using norm_le_pi_norm (![z.1, 0, z.2, 0] : Coord4) (2 : Fin 4)

/-- 5D Bochner chart map, matching `AxisCornerBochnerChart.{map_diffeo, map_circular}` definitionally. -/
private def bochnerF5 (S : SmoothVacuumBlackHoleExterior) {p₀ : S.M} {v0 v1 : ℤ × ℤ}
    (B : AxisCornerBochnerChart S p₀ v0 v1) (x : Coord5) : S.M :=
  S.stationFlow (x 0) (B.map ![x 1, x 2, x 3, x 4])

/-- 2D quadrant slice `(u, v) ↦ B.map ![u, 0, v, 0]`. -/
private def bochnerSlice (S : SmoothVacuumBlackHoleExterior) {p₀ : S.M} {v0 v1 : ℤ × ℤ}
    (B : AxisCornerBochnerChart S p₀ v0 v1) (z : Plane) : S.M :=
  B.map ![z.1, 0, z.2, 0]

/-- Pullback metric components of `bochnerF5` evaluated along the 2D slice `cornerSliceCLM z`. -/
private def bochnerGS (S : SmoothVacuumBlackHoleExterior) {p₀ : S.M} {v0 v1 : ℤ × ℤ}
    (B : AxisCornerBochnerChart S p₀ v0 v1) (z : Plane) (i j : Fin 5) : ℝ :=
  S.g.form (bochnerF5 S B (cornerSliceCLM z))
    (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (bochnerF5 S B) (cornerSliceCLM z) (Pi.single i 1))
    (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (bochnerF5 S B) (cornerSliceCLM z) (Pi.single j 1))

private lemma bochnerF5_smooth (S : SmoothVacuumBlackHoleExterior) {p₀ : S.M} {v0 v1 : ℤ × ℤ}
    (B : AxisCornerBochnerChart S p₀ v0 v1) :
    ContMDiffOn 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) ∞ (bochnerF5 S B)
      {x : Coord5 | ‖dropTimeCLM x‖ < B.δ} := by
  have hfun : bochnerF5 S B = fun x => S.stationFlow (x 0) (B.map (dropTimeCLM x)) := by
    funext x; simp [bochnerF5, dropTimeCLM_apply]
  rw [hfun]
  have hB_comp : ContMDiffOn 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) ∞ (fun x => B.map (dropTimeCLM x))
      {x : Coord5 | ‖dropTimeCLM x‖ < B.δ} :=
    B.map_smooth.comp dropTimeCLM.contDiff.contMDiff.contMDiffOn (fun _ hx => hx)
  have h0_sm : ContMDiffOn 𝓘(ℝ, Coord5) 𝓘(ℝ, ℝ) ∞ (fun x : Coord5 => x 0)
      {x : Coord5 | ‖dropTimeCLM x‖ < B.δ} :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) (0 : Fin 5)).contDiff.contMDiff.contMDiffOn
  exact S.station_smooth.comp_contMDiffOn (h0_sm.prodMk hB_comp)

private lemma bochnerSlice_maps (S : SmoothVacuumBlackHoleExterior) {p₀ : S.M} {v0 v1 : ℤ × ℤ}
    (B : AxisCornerBochnerChart S p₀ v0 v1) :
    MapsTo cornerSliceCLM (Ioo (-B.δ) B.δ ×ˢ Ioo (-B.δ) B.δ)
      {x : Coord5 | ‖dropTimeCLM x‖ < B.δ} := by
  intro z hz
  show ‖dropTimeCLM (cornerSliceCLM z)‖ < B.δ
  have hd : dropTimeCLM (cornerSliceCLM z) = ![z.1, 0, z.2, 0] := by
    ext i; fin_cases i <;> rfl
  rw [hd, slice_norm_eq]
  exact max_lt (abs_lt.mpr hz.1) (abs_lt.mpr hz.2)

private lemma bochnerF5_on_slice (S : SmoothVacuumBlackHoleExterior) {p₀ : S.M} {v0 v1 : ℤ × ℤ}
    (B : AxisCornerBochnerChart S p₀ v0 v1) (z : Plane) :
    bochnerF5 S B (cornerSliceCLM z) = bochnerSlice S B z := by
  have heq : (![cornerSliceCLM z 1, cornerSliceCLM z 2, cornerSliceCLM z 3, cornerSliceCLM z 4] : Coord4) =
      ![z.1, 0, z.2, 0] := by
    ext i; fin_cases i <;> rfl
  change S.stationFlow 0 (B.map _) = B.map ![z.1, 0, z.2, 0]
  rw [heq, S.station_zero]

private lemma bochnerGS_smooth (S : SmoothVacuumBlackHoleExterior) {p₀ : S.M} {v0 v1 : ℤ × ℤ}
    (B : AxisCornerBochnerChart S p₀ v0 v1) (i j : Fin 5) :
    ContDiffOn ℝ ∞ (fun z => bochnerGS S B z i j) (Ioo (-B.δ) B.δ ×ˢ Ioo (-B.δ) B.δ) := by
  have hU5_open : IsOpen {x : Coord5 | ‖dropTimeCLM x‖ < B.δ} :=
    isOpen_lt (continuous_norm.comp dropTimeCLM.continuous) continuous_const
  exact (smooth_pullback_form_on S hU5_open (bochnerF5_smooth S B) (Pi.single i 1) (Pi.single j 1)).comp
    cornerSliceCLM.contDiff.contDiffOn (bochnerSlice_maps S B)

private lemma bochnerF5_tangents (S : SmoothVacuumBlackHoleExterior) {p₀ : S.M} {v0 v1 : ℤ × ℤ}
    (B : AxisCornerBochnerChart S p₀ v0 v1) {z : Plane}
    (hz : z ∈ Ioo (-B.δ) B.δ ×ˢ Ioo (-B.δ) B.δ) :
    mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (bochnerF5 S B) (cornerSliceCLM z) (Pi.single 0 1) =
      S.T (bochnerSlice S B z) ∧
    z.1 • mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (bochnerF5 S B) (cornerSliceCLM z) (Pi.single 2 1) =
      (v0.1 : ℝ) • S.Φ₁ (bochnerSlice S B z) + (v0.2 : ℝ) • S.Φ₂ (bochnerSlice S B z) ∧
    z.2 • mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (bochnerF5 S B) (cornerSliceCLM z) (Pi.single 4 1) =
      (v1.1 : ℝ) • S.Φ₁ (bochnerSlice S B z) + (v1.2 : ℝ) • S.Φ₂ (bochnerSlice S B z) := by
  have hU5_open : IsOpen {x : Coord5 | ‖dropTimeCLM x‖ < B.δ} :=
    isOpen_lt (continuous_norm.comp dropTimeCLM.continuous) continuous_const
  have hF_md : MDifferentiableAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (bochnerF5 S B) (cornerSliceCLM z) :=
    ((bochnerF5_smooth S B).contMDiffAt
      (hU5_open.mem_nhds (bochnerSlice_maps S B hz))).mdifferentiableAt (by simp)
  have hw_lt : ‖(![z.1, 0, z.2, 0] : Coord4)‖ < B.δ := by
    rw [slice_norm_eq]; exact max_lt (abs_lt.mpr hz.1) (abs_lt.mpr hz.2)
  refine ⟨?_, ?_, ?_⟩
  · let γ : ℝ → Coord5 := fun s => ![s, z.1, 0, z.2, 0]
    have hγ0 : γ 0 = cornerSliceCLM z := by ext k; fin_cases k <;> rfl
    obtain ⟨hγ_md, hγ_d⟩ := mfderiv_of_hasDerivAt_pi (γ := γ) (v := Pi.single 0 1) (t := 0) (fun i => by
      fin_cases i
      · simpa [γ] using hasDerivAt_id' (0 : ℝ)
      · simpa [γ] using hasDerivAt_const (0 : ℝ) z.1
      · simpa [γ] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
      · simpa [γ] using hasDerivAt_const (0 : ℝ) z.2
      · simpa [γ] using hasDerivAt_const (0 : ℝ) (0 : ℝ))
    have hF_md' : MDifferentiableAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (bochnerF5 S B) (γ 0) := by
      rw [hγ0]; exact hF_md
    have hc := mfderiv_comp_apply_model hF_md' hγ_md (1 : ℝ)
    rw [hγ_d, hγ0] at hc
    have hfun : bochnerF5 S B ∘ γ = fun s => S.stationFlow s (bochnerSlice S B z) := by
      funext s
      have h4 : (![γ s 1, γ s 2, γ s 3, γ s 4] : Coord4) = ![z.1, 0, z.2, 0] := by
        ext k; fin_cases k <;> rfl
      have h0 : γ s 0 = s := rfl
      change S.stationFlow (γ s 0) (B.map ![γ s 1, γ s 2, γ s 3, γ s 4]) =
        S.stationFlow s (B.map ![z.1, 0, z.2, 0])
      rw [h0, h4]
    rw [hfun] at hc
    rw [← hc]
    exact (S.T_gen (bochnerSlice S B z)).symm
  · let γ : ℝ → Coord5 := fun θ => ![0, Real.cos θ * z.1, Real.sin θ * z.1, z.2, 0]
    have hγ0 : γ 0 = cornerSliceCLM z := by ext k; fin_cases k <;> simp [γ, cornerSliceCLM_apply]
    obtain ⟨hγ_md, hγ_d⟩ := mfderiv_of_hasDerivAt_pi (γ := γ) (v := z.1 • Pi.single 2 1) (t := 0) (fun i => by
      fin_cases i
      · simpa [γ] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
      · simpa [γ] using (Real.hasDerivAt_cos 0).mul_const z.1
      · simpa [γ] using (Real.hasDerivAt_sin 0).mul_const z.1
      · simpa [γ] using hasDerivAt_const (0 : ℝ) z.2
      · simpa [γ] using hasDerivAt_const (0 : ℝ) (0 : ℝ))
    have hF_md' : MDifferentiableAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (bochnerF5 S B) (γ 0) := by
      rw [hγ0]; exact hF_md
    have hc := mfderiv_comp_apply_model hF_md' hγ_md (1 : ℝ)
    rw [hγ_d, mfderiv_smul_model, hγ0] at hc
    have hfun : bochnerF5 S B ∘ γ =
        fun θ => S.axialFlow ((v0.1 : ℝ) * θ) ((v0.2 : ℝ) * θ) (bochnerSlice S B z) := by
      funext θ
      have heq := B.map_equivariant θ 0 ![z.1, 0, z.2, 0] hw_lt
      have harg : (![Real.cos θ * ![z.1, 0, z.2, 0] 0 - Real.sin θ * ![z.1, 0, z.2, 0] 1,
          Real.sin θ * ![z.1, 0, z.2, 0] 0 + Real.cos θ * ![z.1, 0, z.2, 0] 1,
          Real.cos 0 * ![z.1, 0, z.2, 0] 2 - Real.sin 0 * ![z.1, 0, z.2, 0] 3,
          Real.sin 0 * ![z.1, 0, z.2, 0] 2 + Real.cos 0 * ![z.1, 0, z.2, 0] 3] : Coord4) =
          ![Real.cos θ * z.1, Real.sin θ * z.1, z.2, 0] := by
        ext k; fin_cases k <;> simp
      rw [harg] at heq
      simp only [mul_zero, add_zero] at heq
      have h4 : (![γ θ 1, γ θ 2, γ θ 3, γ θ 4] : Coord4) =
          ![Real.cos θ * z.1, Real.sin θ * z.1, z.2, 0] := by
        ext k; fin_cases k <;> rfl
      change S.stationFlow 0 (B.map ![γ θ 1, γ θ 2, γ θ 3, γ θ 4]) = _
      rw [S.station_zero, h4]
      exact heq.symm
    rw [hfun] at hc
    rw [← hc]
    exact mfderiv_axialFlow_ray S v0.1 v0.2 (bochnerSlice S B z)
  · let γ : ℝ → Coord5 := fun θ => ![0, z.1, 0, Real.cos θ * z.2, Real.sin θ * z.2]
    have hγ0 : γ 0 = cornerSliceCLM z := by ext k; fin_cases k <;> simp [γ, cornerSliceCLM_apply]
    obtain ⟨hγ_md, hγ_d⟩ := mfderiv_of_hasDerivAt_pi (γ := γ) (v := z.2 • Pi.single 4 1) (t := 0) (fun i => by
      fin_cases i
      · simpa [γ] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
      · simpa [γ] using hasDerivAt_const (0 : ℝ) z.1
      · simpa [γ] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
      · simpa [γ] using (Real.hasDerivAt_cos 0).mul_const z.2
      · simpa [γ] using (Real.hasDerivAt_sin 0).mul_const z.2)
    have hF_md' : MDifferentiableAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (bochnerF5 S B) (γ 0) := by
      rw [hγ0]; exact hF_md
    have hc := mfderiv_comp_apply_model hF_md' hγ_md (1 : ℝ)
    rw [hγ_d, mfderiv_smul_model, hγ0] at hc
    have hfun : bochnerF5 S B ∘ γ =
        fun θ => S.axialFlow ((v1.1 : ℝ) * θ) ((v1.2 : ℝ) * θ) (bochnerSlice S B z) := by
      funext θ
      have heq := B.map_equivariant 0 θ ![z.1, 0, z.2, 0] hw_lt
      have harg : (![Real.cos 0 * ![z.1, 0, z.2, 0] 0 - Real.sin 0 * ![z.1, 0, z.2, 0] 1,
          Real.sin 0 * ![z.1, 0, z.2, 0] 0 + Real.cos 0 * ![z.1, 0, z.2, 0] 1,
          Real.cos θ * ![z.1, 0, z.2, 0] 2 - Real.sin θ * ![z.1, 0, z.2, 0] 3,
          Real.sin θ * ![z.1, 0, z.2, 0] 2 + Real.cos θ * ![z.1, 0, z.2, 0] 3] : Coord4) =
          ![z.1, 0, Real.cos θ * z.2, Real.sin θ * z.2] := by
        ext k; fin_cases k <;> simp
      rw [harg] at heq
      simp only [mul_zero, zero_add] at heq
      have h4 : (![γ θ 1, γ θ 2, γ θ 3, γ θ 4] : Coord4) =
          ![z.1, 0, Real.cos θ * z.2, Real.sin θ * z.2] := by
        ext k; fin_cases k <;> rfl
      change S.stationFlow 0 (B.map ![γ θ 1, γ θ 2, γ θ 3, γ θ 4]) = _
      rw [S.station_zero, h4]
      exact heq.symm
    rw [hfun] at hc
    rw [← hc]
    exact mfderiv_axialFlow_ray S v1.1 v1.2 (bochnerSlice S B z)

private lemma bochnerGS_parities (S : SmoothVacuumBlackHoleExterior) {p₀ : S.M} {v0 v1 : ℤ × ℤ}
    (B : AxisCornerBochnerChart S p₀ v0 v1) {z : Plane}
    (hz : z ∈ Ioo (-B.δ) B.δ ×ˢ Ioo (-B.δ) B.δ) (i j : Fin 5) :
    bochnerGS S B (-z.1, z.2) i j = sLeft i * sLeft j * bochnerGS S B z i j ∧
    bochnerGS S B (z.1, -z.2) i j = sRight i * sRight j * bochnerGS S B z i j := by
  let U5 : Set Coord5 := {x : Coord5 | ‖dropTimeCLM x‖ < B.δ}
  have hU5_open : IsOpen U5 := isOpen_lt (continuous_norm.comp dropTimeCLM.continuous) continuous_const
  have hF5_sm : ContMDiffOn 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) ∞ (bochnerF5 S B) U5 := bochnerF5_smooth S B
  have hxU : cornerSliceCLM z ∈ U5 := bochnerSlice_maps S B hz
  have hF_md_z : MDifferentiableAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (bochnerF5 S B) (cornerSliceCLM z) :=
    (hF5_sm.contMDiffAt (hU5_open.mem_nhds hxU)).mdifferentiableAt (by simp)
  have hstep : ∀ (RCLM : Coord5 →L[ℝ] Coord5) (sFn : Fin 5 → ℝ) (a₁ a₂ : ℝ) (z' : Plane),
      z' ∈ Ioo (-B.δ) B.δ ×ˢ Ioo (-B.δ) B.δ →
      RCLM (cornerSliceCLM z) = cornerSliceCLM z' →
      (∀ k : Fin 5, RCLM (Pi.single k 1) = sFn k • Pi.single k 1) →
      (∀ k : Fin 5, sFn k * sFn k = 1) →
      (∀ x ∈ U5, bochnerF5 S B (RCLM x) = S.axialFlow a₁ a₂ (bochnerF5 S B x)) →
      bochnerGS S B z' i j = sFn i * sFn j * bochnerGS S B z i j := by
    intro RCLM sFn a₁ a₂ z' hz' hrx hsingle hs_sq href
    let φ : S.M → S.M := S.axialFlow a₁ a₂
    have hφ_sm : ContMDiff 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) ∞ φ := by
      have h1 : ContMDiff 𝓘(ℝ, Coord5) ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, Coord5)) ∞
          (fun x : S.M => ((a₁, a₂), x)) :=
        (contMDiff_const.prodMk contMDiff_const).prodMk contMDiff_id
      exact S.axial_smooth.comp h1
    have hφ_md : MDifferentiableAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) φ (bochnerF5 S B (cornerSliceCLM z)) :=
      hφ_sm.mdifferentiable (by simp) _
    have hF_md_rz : MDifferentiableAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (bochnerF5 S B) (RCLM (cornerSliceCLM z)) := by
      rw [hrx]; exact (hF5_sm.contMDiffAt (hU5_open.mem_nhds (bochnerSlice_maps S B hz'))).mdifferentiableAt (by simp)
    have hev : (bochnerF5 S B ∘ RCLM) =ᶠ[𝓝 (cornerSliceCLM z)] (φ ∘ bochnerF5 S B) :=
      Filter.eventuallyEq_of_mem (hU5_open.mem_nhds hxU) (fun x hx => href x hx)
    have hvec : ∀ k : Fin 5,
        sFn k • mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (bochnerF5 S B) (cornerSliceCLM z') (Pi.single k 1) =
        mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) φ (bochnerF5 S B (cornerSliceCLM z))
          (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (bochnerF5 S B) (cornerSliceCLM z) (Pi.single k 1)) := by
      intro k
      have hk := congrArg (fun L => L (Pi.single k 1))
        (hev.mfderiv_eq (I := 𝓘(ℝ, Coord5)) (I' := 𝓘(ℝ, Coord5)))
      have hL : mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (bochnerF5 S B ∘ RCLM) (cornerSliceCLM z) (Pi.single k 1) =
          sFn k • mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (bochnerF5 S B) (cornerSliceCLM z') (Pi.single k 1) := by
        rw [mfderiv_comp_apply_model hF_md_rz RCLM.differentiableAt.mdifferentiableAt,
            mfderiv_clm_apply, hsingle k, mfderiv_smul_model, hrx]
      have hR : mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (φ ∘ bochnerF5 S B) (cornerSliceCLM z) (Pi.single k 1) =
          mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) φ (bochnerF5 S B (cornerSliceCLM z))
            (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (bochnerF5 S B) (cornerSliceCLM z) (Pi.single k 1)) :=
        mfderiv_comp_apply_model hφ_md hF_md_z (Pi.single k 1)
      exact hL.symm.trans (hk.trans hR)
    have hpt : φ (bochnerF5 S B (cornerSliceCLM z)) = bochnerF5 S B (cornerSliceCLM z') := by
      rw [← hrx]; exact (href _ hxU).symm
    have hform : S.g.form (bochnerF5 S B (cornerSliceCLM z'))
        (sFn i • mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (bochnerF5 S B) (cornerSliceCLM z') (Pi.single i 1))
        (sFn j • mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (bochnerF5 S B) (cornerSliceCLM z') (Pi.single j 1)) =
        bochnerGS S B z i j := by
      rw [hvec i, hvec j, ← hpt]
      exact S.axial_isom a₁ a₂ (bochnerF5 S B (cornerSliceCLM z)) _ _
    simp only [map_smul, smul_apply, smul_eq_mul] at hform
    have h1 : sFn i * (sFn j * bochnerGS S B z' i j) = bochnerGS S B z i j := by
      dsimp only [bochnerGS] at hform ⊢; linarith
    calc bochnerGS S B z' i j
        = (sFn i * sFn i) * ((sFn j * sFn j) * bochnerGS S B z' i j) := by rw [hs_sq i, hs_sq j]; ring
      _ = sFn i * sFn j * (sFn i * (sFn j * bochnerGS S B z' i j)) := by ring
      _ = sFn i * sFn j * bochnerGS S B z i j := by rw [h1]
  refine ⟨?_, ?_⟩
  · refine hstep refLeftCLM sLeft ((v0.1 : ℝ) * Real.pi) ((v0.2 : ℝ) * Real.pi) (-z.1, z.2)
      ⟨⟨by linarith [hz.1.2], by linarith [hz.1.1]⟩, hz.2⟩
      (by ext k; fin_cases k <;> simp [refLeftCLM, cornerSliceCLM_apply])
      (fun k => by ext m; fin_cases k <;> fin_cases m <;> simp [refLeftCLM, sLeft])
      (fun k => by fin_cases k <;> simp [sLeft])
      (fun x hx => ?_)
    have heq := B.map_equivariant Real.pi 0 (dropTimeCLM x) hx
    have harg : (![Real.cos Real.pi * dropTimeCLM x 0 - Real.sin Real.pi * dropTimeCLM x 1,
        Real.sin Real.pi * dropTimeCLM x 0 + Real.cos Real.pi * dropTimeCLM x 1,
        Real.cos 0 * dropTimeCLM x 2 - Real.sin 0 * dropTimeCLM x 3,
        Real.sin 0 * dropTimeCLM x 2 + Real.cos 0 * dropTimeCLM x 3] : Coord4) =
        ![refLeftCLM x 1, refLeftCLM x 2, refLeftCLM x 3, refLeftCLM x 4] := by
      ext k; fin_cases k <;> simp [dropTimeCLM_apply, refLeftCLM]
    rw [harg] at heq
    simp only [mul_zero, add_zero] at heq
    change S.stationFlow (x 0) (B.map ![refLeftCLM x 1, refLeftCLM x 2, refLeftCLM x 3, refLeftCLM x 4]) =
      S.axialFlow _ _ (S.stationFlow (x 0) (B.map ![x 1, x 2, x 3, x 4]))
    rw [← heq, dropTimeCLM_apply, S.flow_comm]
  · refine hstep refRightCLM sRight ((v1.1 : ℝ) * Real.pi) ((v1.2 : ℝ) * Real.pi) (z.1, -z.2)
      ⟨hz.1, ⟨by linarith [hz.2.2], by linarith [hz.2.1]⟩⟩
      (by ext k; fin_cases k <;> simp [refRightCLM, cornerSliceCLM_apply])
      (fun k => by ext m; fin_cases k <;> fin_cases m <;> simp [refRightCLM, sRight])
      (fun k => by fin_cases k <;> simp [sRight])
      (fun x hx => ?_)
    have heq := B.map_equivariant 0 Real.pi (dropTimeCLM x) hx
    have harg : (![Real.cos 0 * dropTimeCLM x 0 - Real.sin 0 * dropTimeCLM x 1,
        Real.sin 0 * dropTimeCLM x 0 + Real.cos 0 * dropTimeCLM x 1,
        Real.cos Real.pi * dropTimeCLM x 2 - Real.sin Real.pi * dropTimeCLM x 3,
        Real.sin Real.pi * dropTimeCLM x 2 + Real.cos Real.pi * dropTimeCLM x 3] : Coord4) =
        ![refRightCLM x 1, refRightCLM x 2, refRightCLM x 3, refRightCLM x 4] := by
      ext k; fin_cases k <;> simp [dropTimeCLM_apply, refRightCLM]
    rw [harg] at heq
    simp only [mul_zero, zero_add] at heq
    change S.stationFlow (x 0) (B.map ![refRightCLM x 1, refRightCLM x 2, refRightCLM x 3, refRightCLM x 4]) =
      S.axialFlow _ _ (S.stationFlow (x 0) (B.map ![x 1, x 2, x 3, x 4]))
    rw [← heq, dropTimeCLM_apply, S.flow_comm]

private lemma bochnerGS_at_zero (S : SmoothVacuumBlackHoleExterior) {p₀ : S.M} {v0 v1 : ℤ × ℤ}
    (B : AxisCornerBochnerChart S p₀ v0 v1) :
    bochnerGS S B (0, 0) 2 2 = 1 ∧
    bochnerGS S B (0, 0) 4 4 = 1 ∧
    bochnerGS S B (0, 0) 1 1 = 1 ∧
    bochnerGS S B (0, 0) 3 3 = 1 ∧
    bochnerGS S B (0, 0) 1 3 = 0 ∧
    bochnerGS S B (0, 0) 0 0 < 0 := by
  have hU5_open : IsOpen {x : Coord5 | ‖dropTimeCLM x‖ < B.δ} :=
    isOpen_lt (continuous_norm.comp dropTimeCLM.continuous) continuous_const
  have hF5_sm := bochnerF5_smooth S B
  have h00_R0 : ((0, 0) : Plane) ∈ Ioo (-B.δ) B.δ ×ˢ Ioo (-B.δ) B.δ :=
    ⟨⟨neg_lt_zero.mpr B.δ_pos, B.δ_pos⟩, ⟨neg_lt_zero.mpr B.δ_pos, B.δ_pos⟩⟩
  have hslice0 : cornerSliceCLM (0, 0) = 0 := map_zero cornerSliceCLM
  have hzero4 : (![0, 0, 0, 0] : Coord4) = 0 := by ext i; fin_cases i <;> rfl
  have hσ0 : bochnerSlice S B (0, 0) = p₀ := by simp [bochnerSlice, hzero4, B.map_zero]
  have hF5_0 : bochnerF5 S B (cornerSliceCLM (0, 0)) = p₀ := by rw [bochnerF5_on_slice, hσ0]
  have hF5_succ_0 : ∀ k : Fin 4,
      mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (bochnerF5 S B) (cornerSliceCLM (0, 0)) (Pi.single k.succ 1) =
        mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord5) B.map 0 (Pi.single k 1) := by
    intro k
    let ι : Coord4 →L[ℝ] Coord5 := ContinuousLinearMap.pi fun i =>
      match i with
      | 0 => 0
      | 1 => ContinuousLinearMap.proj (0 : Fin 4)
      | 2 => ContinuousLinearMap.proj (1 : Fin 4)
      | 3 => ContinuousLinearMap.proj (2 : Fin 4)
      | 4 => ContinuousLinearMap.proj (3 : Fin 4)
    have hι0 : ι 0 = cornerSliceCLM (0, 0) := by rw [map_zero, hslice0]
    have hι_single : ι (Pi.single k 1) = Pi.single k.succ 1 := by
      ext i; fin_cases k <;> fin_cases i <;> simp [ι, Fin.succ]
    have hF_md : MDifferentiableAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (bochnerF5 S B) (ι 0) := by
      rw [hι0]
      exact (hF5_sm.contMDiffAt (hU5_open.mem_nhds (bochnerSlice_maps S B h00_R0))).mdifferentiableAt (by simp)
    have hc := mfderiv_comp_apply_model hF_md ι.differentiableAt.mdifferentiableAt (Pi.single k 1)
    rw [mfderiv_clm_apply, hι_single, hι0] at hc
    have hfun : bochnerF5 S B ∘ ι = B.map := by
      funext w
      have h4 : (![ι w 1, ι w 2, ι w 3, ι w 4] : Coord4) = w := by ext j; fin_cases j <;> rfl
      change S.stationFlow 0 (B.map ![ι w 1, ι w 2, ι w 3, ι w 4]) = B.map w
      rw [h4, S.station_zero]
    rw [hfun] at hc
    exact hc.symm
  have hgS0_orth : ∀ i j : Fin 4, bochnerGS S B (0, 0) i.succ j.succ = if i = j then 1 else 0 := by
    intro i j
    unfold bochnerGS
    rw [hF5_succ_0 i, hF5_succ_0 j, hF5_0]
    exact B.orthonormal_at_zero i j
  have hT_eq : mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (bochnerF5 S B) (cornerSliceCLM (0, 0))
      (Pi.single 0 1) = S.T p₀ := by
    have h := (bochnerF5_tangents S B h00_R0).1
    rwa [hσ0] at h
  have hneg : bochnerGS S B (0, 0) 0 0 < 0 := by
    let e4 : Fin 4 → TangentSpace 𝓘(ℝ, Coord5) p₀ :=
      fun k => mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord5) B.map 0 (Pi.single k 1)
    have hT_ne : S.T p₀ ≠ 0 := by
      have hbij := B.map_diffeo 0 (by simp [B.δ_pos])
      have hzero5 : (![0, (0 : Coord4) 0, (0 : Coord4) 1, (0 : Coord4) 2, (0 : Coord4) 3] : Coord5) =
          cornerSliceCLM (0, 0) := by
        ext k; fin_cases k <;> simp [cornerSliceCLM_apply]
      rw [hzero5] at hbij
      rw [← hT_eq]
      intro h0
      have hinj := hbij.1
      have hker := hinj (show mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (bochnerF5 S B) (cornerSliceCLM (0, 0))
          (Pi.single 0 1) = mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (bochnerF5 S B) (cornerSliceCLM (0, 0)) 0 by
        exact h0.trans (map_zero _).symm)
      have hne : (Pi.single (0 : Fin 5) (1 : ℝ) : Coord5) ≠ 0 := by
        intro h; have := congrFun h 0; norm_num at this
      exact hne hker
    have hT_orth : ∀ k : Fin 4, S.g.form p₀ (S.T p₀) (e4 k) = 0 := by
      intro k
      have heq : bochnerGS S B (0, 0) 0 k.succ = S.g.form p₀ (S.T p₀) (e4 k) := by
        unfold bochnerGS
        rw [hT_eq, hF5_succ_0 k, hF5_0]
      rw [← heq]
      fin_cases k
      · have hc := B.map_circular 0 0 le_rfl le_rfl (by rw [hzero4]; simp [B.δ_pos])
          0 (by simp) 1 (by simp)
        unfold bochnerGS
        rw [cornerSliceCLM_apply]
        exact hc
      · have hp := (bochnerGS_parities S B h00_R0 0 2).1
        simp only [neg_zero] at hp
        change bochnerGS S B (0, 0) 0 2 = 1 * (-1) * bochnerGS S B (0, 0) 0 2 at hp
        change bochnerGS S B (0, 0) 0 2 = 0
        linarith
      · have hc := B.map_circular 0 0 le_rfl le_rfl (by rw [hzero4]; simp [B.δ_pos])
          0 (by simp) 3 (by simp)
        unfold bochnerGS
        rw [cornerSliceCLM_apply]
        exact hc
      · have hp := (bochnerGS_parities S B h00_R0 0 4).2
        simp only [neg_zero] at hp
        change bochnerGS S B (0, 0) 0 4 = 1 * (-1) * bochnerGS S B (0, 0) 0 4 at hp
        change bochnerGS S B (0, 0) 0 4 = 0
        linarith
    have hlt := form_lt_zero_of_orth_four_orthonormal S p₀ e4 B.orthonormal_at_zero hT_ne hT_orth
    have h00 : bochnerGS S B (0, 0) 0 0 = S.g.form p₀ (S.T p₀) (S.T p₀) := by
      unfold bochnerGS; rw [hT_eq, hF5_0]
    rwa [h00]
  exact ⟨by simpa using hgS0_orth 1 1, by simpa using hgS0_orth 3 3,
    by simpa using hgS0_orth 0 0, by simpa using hgS0_orth 2 2,
    by simpa using hgS0_orth 0 2, hneg⟩

private lemma bochnerSlice_schur_eq (S : SmoothVacuumBlackHoleExterior) {p₀ : S.M} {v0 v1 : ℤ × ℤ}
    (B : AxisCornerBochnerChart S p₀ v0 v1) {z : Plane}
    (hz : z ∈ Ioo (-B.δ) B.δ ×ˢ Ioo (-B.δ) B.δ) (hu : 0 ≤ z.1) (hv : 0 ≤ z.2) :
    sectionSchurMetric S (bochnerSlice S B) z =
      !![bochnerGS S B z 1 1, bochnerGS S B z 1 3;
         bochnerGS S B z 1 3, bochnerGS S B z 3 3] := by
  have hU5_open : IsOpen {x : Coord5 | ‖dropTimeCLM x‖ < B.δ} :=
    isOpen_lt (continuous_norm.comp dropTimeCLM.continuous) continuous_const
  have hw_lt : ‖(![z.1, 0, z.2, 0] : Coord4)‖ < B.δ := by
    rw [slice_norm_eq]; exact max_lt (abs_lt.mpr hz.1) (abs_lt.mpr hz.2)
  have hdσ : ∀ α : Fin 2,
      mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) (bochnerSlice S B) z (dir α) =
        mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (bochnerF5 S B) (cornerSliceCLM z)
          (Pi.single (if α = 0 then (1 : Fin 5) else 3) 1) := by
    intro α
    have hfun : bochnerSlice S B = bochnerF5 S B ∘ cornerSliceCLM :=
      funext fun w => (bochnerF5_on_slice S B w).symm
    rw [hfun]
    have hF_md : MDifferentiableAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (bochnerF5 S B) (cornerSliceCLM z) :=
      ((bochnerF5_smooth S B).contMDiffAt
        (hU5_open.mem_nhds (bochnerSlice_maps S B hz))).mdifferentiableAt (by simp)
    rw [mfderiv_comp_apply_model hF_md cornerSliceCLM.differentiableAt.mdifferentiableAt, mfderiv_clm_apply]
    congr 1
    fin_cases α <;> (funext k; fin_cases k <;> simp [cornerSliceCLM_apply, dir])
  have hcirc : ∀ i ∈ ({0, 2, 4} : Finset (Fin 5)), ∀ j ∈ ({1, 3} : Finset (Fin 5)),
      bochnerGS S B z i j = 0 := by
    intro i hi j hj
    have hc := B.map_circular z.1 z.2 hu hv hw_lt i hi j hj
    unfold bochnerGS
    rw [cornerSliceCLM_apply]
    exact hc
  let Q : Mat := adaptedCornerMat v0 v1
  let Qinv : Mat := adaptedCornerMatInv v0 v1
  obtain ⟨_, hQ_mul_inv, _⟩ := adaptedCornerMat_mul_inv v0 v1 B.unimodular
  let Cmat : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i α =>
    S.g.form (bochnerSlice S B z)
      ((![S.T (bochnerSlice S B z), S.Φ₁ (bochnerSlice S B z), S.Φ₂ (bochnerSlice S B z)] : Fin 3 → _) i)
      (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) (bochnerSlice S B) z (dir α))
  obtain ⟨hd0, hd2, hd4⟩ := bochnerF5_tangents S B hz
  have hQC : Qᵀ * Cmat = 0 := by
    ext a α
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply, Cmat, Matrix.of_apply]
    have hlin : ∑ k : Fin 3, Q k a *
        S.g.form (bochnerSlice S B z)
          ((![S.T (bochnerSlice S B z), S.Φ₁ (bochnerSlice S B z), S.Φ₂ (bochnerSlice S B z)] : Fin 3 → _) k)
          (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) (bochnerSlice S B) z (dir α)) =
        S.g.form (bochnerSlice S B z)
          (∑ k : Fin 3, Q k a • ((![S.T (bochnerSlice S B z), S.Φ₁ (bochnerSlice S B z),
            S.Φ₂ (bochnerSlice S B z)] : Fin 3 → _) k))
          (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) (bochnerSlice S B) z (dir α)) := by
      simp only [Fin.sum_univ_three, map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
    rw [hlin, hdσ α]
    have hj_mem : (if α = 0 then (1 : Fin 5) else 3) ∈ ({1, 3} : Finset (Fin 5)) := by
      fin_cases α <;> simp
    fin_cases a <;> dsimp only
    · let e2 : TangentSpace 𝓘(ℝ, Coord5) (bochnerSlice S B z) :=
        mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (bochnerF5 S B) (cornerSliceCLM z) (Pi.single 2 1)
      let ej : TangentSpace 𝓘(ℝ, Coord5) (bochnerSlice S B z) :=
        mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (bochnerF5 S B) (cornerSliceCLM z)
          (Pi.single (if α = 0 then (1 : Fin 5) else 3) 1)
      have hsum : ∑ k : Fin 3, Q k ⟨0, by decide⟩ • (![S.T (bochnerSlice S B z), S.Φ₁ (bochnerSlice S B z),
          S.Φ₂ (bochnerSlice S B z)] : Fin 3 → _) k = z.1 • e2 := by
        simp [Fin.sum_univ_three, Q, adaptedCornerMat]
        exact hd2.symm
      change S.g.form (bochnerSlice S B z) _ ej = 0
      rw [hsum, map_smul, smul_apply, smul_eq_mul, ← bochnerF5_on_slice S B z]
      change z.1 * bochnerGS S B z 2 _ = 0
      rw [hcirc 2 (by simp) _ hj_mem, mul_zero]
    · let e4 : TangentSpace 𝓘(ℝ, Coord5) (bochnerSlice S B z) :=
        mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (bochnerF5 S B) (cornerSliceCLM z) (Pi.single 4 1)
      let ej : TangentSpace 𝓘(ℝ, Coord5) (bochnerSlice S B z) :=
        mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (bochnerF5 S B) (cornerSliceCLM z)
          (Pi.single (if α = 0 then (1 : Fin 5) else 3) 1)
      have hsum : ∑ k : Fin 3, Q k ⟨1, by decide⟩ • (![S.T (bochnerSlice S B z), S.Φ₁ (bochnerSlice S B z),
          S.Φ₂ (bochnerSlice S B z)] : Fin 3 → _) k = z.2 • e4 := by
        simp [Fin.sum_univ_three, Q, adaptedCornerMat]
        exact hd4.symm
      change S.g.form (bochnerSlice S B z) _ ej = 0
      rw [hsum, map_smul, smul_apply, smul_eq_mul, ← bochnerF5_on_slice S B z]
      change z.2 * bochnerGS S B z 4 _ = 0
      rw [hcirc 4 (by simp) _ hj_mem, mul_zero]
    · have hsum : ∑ k : Fin 3, Q k ⟨2, by decide⟩ • (![S.T (bochnerSlice S B z), S.Φ₁ (bochnerSlice S B z),
          S.Φ₂ (bochnerSlice S B z)] : Fin 3 → _) k =
          mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (bochnerF5 S B) (cornerSliceCLM z) (Pi.single 0 1) := by
        simp [Fin.sum_univ_three, Q, adaptedCornerMat, hd0]
      rw [hsum, ← bochnerF5_on_slice S B z]
      exact hcirc 0 (by simp) _ hj_mem
  have hC0 : Cmat = 0 := by
    have hQt_inv : Qinvᵀ * Qᵀ = 1 := by rw [← Matrix.transpose_mul, hQ_mul_inv, Matrix.transpose_one]
    calc Cmat = 1 * Cmat := (Matrix.one_mul Cmat).symm
      _ = (Qinvᵀ * Qᵀ) * Cmat := by rw [hQt_inv]
      _ = Qinvᵀ * (Qᵀ * Cmat) := by rw [Matrix.mul_assoc]
      _ = Qinvᵀ * (0 : Matrix (Fin 3) (Fin 2) ℝ) := by rw [hQC]
      _ = 0 := Matrix.mul_zero _
  unfold sectionSchurMetric
  dsimp only
  change Matrix.of (fun α β : Fin 2 => S.g.form (bochnerSlice S B z) _ _) -
      Cmatᵀ * (S.killingGram (bochnerSlice S B z))⁻¹ * Cmat = _
  rw [hC0, Matrix.transpose_zero, Matrix.zero_mul, Matrix.zero_mul, sub_zero]
  ext α β
  rw [Matrix.of_apply, hdσ α, hdσ β, ← bochnerF5_on_slice S B z]
  fin_cases α <;> fin_cases β
  · rfl
  · rfl
  · exact S.g.symmetric _ _ _
  · rfl

/-- From an `AxisCornerBochnerChart S p₀ v0 v1` with `c2.orbitMap p₀ = (0, x0)`, build a
`CornerSliceModel c2.w x0` oriented with `C.sgn = -1`, paired with the corresponding primitive
unimodular lattice vectors `(w0, w1)` in `S`'s `(Φ₁, Φ₂)` basis. -/
theorem cornerSliceModel_of_bochnerChart (S : SmoothVacuumBlackHoleExterior)
    (c1 : OrbitManifoldData S) (c2 : GlobalWeylMapData S c1)
    {p₀ : S.M} {v0 v1 : ℤ × ℤ} {x0 : ℝ}
    (B : AxisCornerBochnerChart S p₀ v0 v1)
    (horb0 : c2.orbitMap p₀ = (0, x0)) :
    ∃ (w0 w1 : ℤ × ℤ) (C : CornerSliceModel c2.w x0),
      Int.gcd w0.1 w0.2 = 1 ∧ Int.gcd w1.1 w1.2 = 1 ∧
      (detZ w0 w1).natAbs = 1 ∧
      C.sgn = -1 ∧
      C.P = adaptedCornerMatInv w0 w1 * killingBasisMatrix 1 c2.basis ∧
      C.a00 (0, 0) = 1 ∧ C.a11 (0, 0) = 1 ∧ C.a22 (0, 0) < 0 ∧
      C.q (0, 0) 0 0 = 1 ∧ C.q (0, 0) 1 1 = 1 ∧
      c2.w.g (0, x0) = C.Pᵀ * C.M (0, 0) * C.P := by
  let R0 : Set Plane := Ioo (-B.δ) B.δ ×ˢ Ioo (-B.δ) B.δ
  have hR0_open : IsOpen R0 := isOpen_Ioo.prod isOpen_Ioo
  have h00_R0 : ((0, 0) : Plane) ∈ R0 :=
    ⟨⟨neg_lt_zero.mpr B.δ_pos, B.δ_pos⟩, ⟨neg_lt_zero.mpr B.δ_pos, B.δ_pos⟩⟩
  let gS := bochnerGS S B
  have hgS_sm : ∀ i j : Fin 5, ContDiffOn ℝ ∞ (fun z => gS z i j) R0 := bochnerGS_smooth S B
  have hgS_symm : ∀ z i j, gS z i j = gS z j i := fun z i j => S.g.symmetric _ _ _
  -- Vanishing along axes from `bochnerGS_parities`
  have hg20_u0 : ∀ v ∈ Ioo (-B.δ) B.δ, gS (0, v) 2 0 = 0 := fun v hv => by
    have hp := (bochnerGS_parities S B (z := (0, v)) ⟨⟨neg_lt_zero.mpr B.δ_pos, B.δ_pos⟩, hv⟩ 2 0).1
    simp only [neg_zero] at hp
    change gS (0, v) 2 0 = (-1) * 1 * gS (0, v) 2 0 at hp; linarith
  have hg40_v0 : ∀ u ∈ Ioo (-B.δ) B.δ, gS (u, 0) 4 0 = 0 := fun u hu => by
    have hp := (bochnerGS_parities S B (z := (u, 0)) ⟨hu, ⟨neg_lt_zero.mpr B.δ_pos, B.δ_pos⟩⟩ 4 0).2
    simp only [neg_zero] at hp
    change gS (u, 0) 4 0 = (-1) * 1 * gS (u, 0) 4 0 at hp; linarith
  have hg24_u0 : ∀ v ∈ Ioo (-B.δ) B.δ, gS (0, v) 2 4 = 0 := fun v hv => by
    have hp := (bochnerGS_parities S B (z := (0, v)) ⟨⟨neg_lt_zero.mpr B.δ_pos, B.δ_pos⟩, hv⟩ 2 4).1
    simp only [neg_zero] at hp
    change gS (0, v) 2 4 = (-1) * 1 * gS (0, v) 2 4 at hp; linarith
  have hg13_u0 : ∀ v ∈ Ioo (-B.δ) B.δ, gS (0, v) 1 3 = 0 := fun v hv => by
    have hp := (bochnerGS_parities S B (z := (0, v)) ⟨⟨neg_lt_zero.mpr B.δ_pos, B.δ_pos⟩, hv⟩ 1 3).1
    simp only [neg_zero] at hp
    change gS (0, v) 1 3 = (-1) * 1 * gS (0, v) 1 3 at hp; linarith
  have hg13_v0 : ∀ u ∈ Ioo (-B.δ) B.δ, gS (u, 0) 1 3 = 0 := fun u hu => by
    have hp := (bochnerGS_parities S B (z := (u, 0)) ⟨hu, ⟨neg_lt_zero.mpr B.δ_pos, B.δ_pos⟩⟩ 1 3).2
    simp only [neg_zero] at hp
    change gS (u, 0) 1 3 = 1 * (-1) * gS (u, 0) 1 3 at hp; linarith
  -- Hadamard divisions for `a02, a12, a01`
  obtain ⟨ha02_sm, ha02_eq, _⟩ := hadamard_div_u B.δ_pos B.δ_pos (hgS_sm 2 0) hg20_u0
  obtain ⟨ha12_sm, ha12_eq, _⟩ := hadamard_div_v B.δ_pos B.δ_pos (hgS_sm 4 0) hg40_v0
  obtain ⟨h24u_sm, h24u_eq, _⟩ := hadamard_div_u B.δ_pos B.δ_pos (hgS_sm 2 4) hg24_u0
  let f24u : Plane → ℝ := fun z => ∫ t in (0 : ℝ)..1, partialP 0 (fun w => gS w 2 4) (t * z.1, z.2)
  have hf24u_v0 : ∀ u ∈ Ioo (-B.δ) B.δ, f24u (u, 0) = 0 := by
    intro u hu
    have hpar24 : ∀ u' ∈ Ioo (-B.δ) B.δ, ∀ v' ∈ Ioo (-B.δ) B.δ,
        gS (u', -v') 2 4 = (-1 : ℝ) * gS (u', v') 2 4 := fun u' hu' v' hv' => by
      have hp := (bochnerGS_parities S B (z := (u', v')) ⟨hu', hv'⟩ 2 4).2
      change gS (u', -v') 2 4 = 1 * (-1) * gS (u', v') 2 4 at hp; linarith
    have hzero_int : ∀ t ∈ uIcc (0 : ℝ) 1, partialP 0 (fun w => gS w 2 4) (t * u, 0) = 0 := by
      intro t ht
      rw [uIcc_of_le zero_le_one] at ht
      have htu : t * u ∈ Ioo (-B.δ) B.δ := abs_lt.mp <| by
        rw [abs_mul, abs_of_nonneg ht.1]
        exact lt_of_le_of_lt (by simpa using mul_le_mul_of_nonneg_right ht.2 (abs_nonneg u))
          (abs_lt.mpr hu)
      have hneg := partialP_0_neg_v (hgS_sm 2 4) hpar24 htu ⟨neg_lt_zero.mpr B.δ_pos, B.δ_pos⟩
      simp only [neg_zero] at hneg; linarith
    calc f24u (u, 0) = ∫ t in (0 : ℝ)..1, (0 : ℝ) := intervalIntegral.integral_congr hzero_int
      _ = 0 := intervalIntegral.integral_zero
  obtain ⟨ha01_sm, ha01_eq, _⟩ := hadamard_div_v B.δ_pos B.δ_pos h24u_sm hf24u_v0
  let a00 : Plane → ℝ := fun z => gS z 2 2
  let a01 : Plane → ℝ := fun z => ∫ t in (0 : ℝ)..1, partialP 1 f24u (z.1, t * z.2)
  let a02 : Plane → ℝ := fun z => ∫ t in (0 : ℝ)..1, partialP 0 (fun w => gS w 2 0) (t * z.1, z.2)
  let a11 : Plane → ℝ := fun z => gS z 4 4
  let a12 : Plane → ℝ := fun z => ∫ t in (0 : ℝ)..1, partialP 1 (fun w => gS w 4 0) (z.1, t * z.2)
  let a22 : Plane → ℝ := fun z => gS z 0 0
  let qBase : Plane → BaseMat := fun z => !![gS z 1 1, gS z 1 3; gS z 1 3, gS z 3 3]
  obtain ⟨ha00_0, ha11_0, hq00_0, hq11_0, hq01_0, ha22_0_neg⟩ := bochnerGS_at_zero S B
  -- Shrink to `[0, δ]²` where `Din < 0` and `IsPosDef2 (qBase z)`
  let Din : Plane → ℝ := fun z =>
    scaledCornerInnerDet (a00 z) (a01 z) (a02 z) (a11 z) (a12 z) (a22 z) z.1 z.2
  have hDin_0 : Din (0, 0) < 0 := by
    have heq : Din (0, 0) = a22 (0, 0) := by
      dsimp only [Din, scaledCornerInnerDet, a00, a11, a22, gS]
      rw [ha00_0, ha11_0]; ring
    rwa [heq]
  have hDin_cont : ContinuousAt Din (0, 0) := by
    have h00 : ContinuousAt a00 (0, 0) := ((hgS_sm 2 2).contDiffAt (hR0_open.mem_nhds h00_R0)).continuousAt
    have h01 : ContinuousAt a01 (0, 0) := (ha01_sm.contDiffAt (hR0_open.mem_nhds h00_R0)).continuousAt
    have h02 : ContinuousAt a02 (0, 0) := (ha02_sm.contDiffAt (hR0_open.mem_nhds h00_R0)).continuousAt
    have h11 : ContinuousAt a11 (0, 0) := ((hgS_sm 4 4).contDiffAt (hR0_open.mem_nhds h00_R0)).continuousAt
    have h12 : ContinuousAt a12 (0, 0) := (ha12_sm.contDiffAt (hR0_open.mem_nhds h00_R0)).continuousAt
    have h22 : ContinuousAt a22 (0, 0) := ((hgS_sm 0 0).contDiffAt (hR0_open.mem_nhds h00_R0)).continuousAt
    unfold Din scaledCornerInnerDet; fun_prop
  have hq00_cont : ContinuousAt (fun z => qBase z 0 0) (0, 0) :=
    ((hgS_sm 1 1).contDiffAt (hR0_open.mem_nhds h00_R0)).continuousAt
  have hqdet_cont : ContinuousAt (fun z => (qBase z).det) (0, 0) := by
    have h11 : ContinuousAt (fun z => gS z 1 1) (0, 0) :=
      ((hgS_sm 1 1).contDiffAt (hR0_open.mem_nhds h00_R0)).continuousAt
    have h13 : ContinuousAt (fun z => gS z 1 3) (0, 0) :=
      ((hgS_sm 1 3).contDiffAt (hR0_open.mem_nhds h00_R0)).continuousAt
    have h33 : ContinuousAt (fun z => gS z 3 3) (0, 0) :=
      ((hgS_sm 3 3).contDiffAt (hR0_open.mem_nhds h00_R0)).continuousAt
    have hdet_eq : (fun z => (qBase z).det) = fun z => gS z 1 1 * gS z 3 3 - gS z 1 3 * gS z 1 3 := by
      funext z; rw [Matrix.det_fin_two]; simp [qBase]
    rw [hdet_eq]; fun_prop
  have hqdet_0 : 0 < (qBase (0, 0)).det := by
    rw [Matrix.det_fin_two]
    have h00 : qBase (0, 0) 0 0 = 1 := hq00_0
    have h11 : qBase (0, 0) 1 1 = 1 := hq11_0
    have h01 : qBase (0, 0) 0 1 = 0 := hq01_0
    have h10 : qBase (0, 0) 1 0 = 0 := hq01_0
    rw [h00, h11, h01, h10]; norm_num
  have hev_cond : ∀ᶠ z in 𝓝 ((0, 0) : Plane),
      Din z < 0 ∧ 0 < qBase z 0 0 ∧ 0 < (qBase z).det :=
    (hDin_cont.eventually (Iio_mem_nhds hDin_0)).and
      ((hq00_cont.eventually (Ioi_mem_nhds (by show (0 : ℝ) < gS (0, 0) 1 1; linarith [hq00_0]))).and
        (hqdet_cont.eventually (Ioi_mem_nhds hqdet_0)))
  rw [Metric.eventually_nhds_iff] at hev_cond
  obtain ⟨r_c, hr_c_pos, hr_c⟩ := hev_cond
  let δ : ℝ := min (B.δ / 2) (r_c / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos B.δ_pos) (half_pos hr_c_pos)
  have hδ_lt_B : δ < B.δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self B.δ_pos)
  have hδ_lt_r : δ < r_c := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr_c_pos)
  have hbox_sub_R0 : Icc 0 δ ×ˢ Icc 0 δ ⊆ R0 := fun z hz =>
    ⟨⟨by linarith [hz.1.1, B.δ_pos], lt_of_le_of_lt hz.1.2 hδ_lt_B⟩,
     ⟨by linarith [hz.2.1, B.δ_pos], lt_of_le_of_lt hz.2.2 hδ_lt_B⟩⟩
  have hbox_cond : ∀ z ∈ Icc 0 δ ×ˢ Icc 0 δ, Din z < 0 ∧ IsPosDef2 (qBase z) := by
    intro z hz
    have hdist : dist z (0, 0) < r_c := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero,
        abs_of_nonneg hz.1.1, abs_of_nonneg hz.2.1]
      exact max_lt (lt_of_le_of_lt hz.1.2 hδ_lt_r) (lt_of_le_of_lt hz.2.2 hδ_lt_r)
    obtain ⟨hd, h00, hdet⟩ := hr_c hdist
    refine ⟨hd, ⟨?_, h00, hdet⟩⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [qBase]
  -- Algebraic Gram factorization on `R0`
  let Q : Mat := adaptedCornerMat v0 v1
  let Qinv : Mat := adaptedCornerMatInv v0 v1
  have hunim_detZ : (detZ v0 v1).natAbs = 1 := B.unimodular
  obtain ⟨hQinv_mul, hQ_mul_inv, hQinv_det_sq⟩ := adaptedCornerMat_mul_inv v0 v1 hunim_detZ
  let P : Mat := Qinv * killingBasisMatrix 1 c2.basis
  have hP_det_ne : P.det ≠ 0 := by
    rw [Matrix.det_mul]
    have h1 : Qinv.det ≠ 0 := fun h => by rw [h] at hQinv_det_sq; norm_num at hQinv_det_sq
    have h2 : (killingBasisMatrix 1 c2.basis).det ≠ 0 := by
      have hp := (killingBasisMatrix_props c2.basis_std_or_swap).2.2
      intro h; rw [h] at hp; norm_num at hp
    exact mul_ne_zero h1 h2
  have hgram_Q : ∀ z ∈ R0,
      Qᵀ * S.killingGram (bochnerSlice S B z) * Q =
        scaledCornerMat (a00 z) (a01 z) (a02 z) (a11 z) (a12 z) (a22 z) z.1 z.2 := by
    intro z hz
    obtain ⟨hd0, hd2, hd4⟩ := bochnerF5_tangents S B hz
    let K : Fin 3 → TangentSpace 𝓘(ℝ, Coord5) (bochnerSlice S B z) :=
      ![S.T (bochnerSlice S B z), S.Φ₁ (bochnerSlice S B z), S.Φ₂ (bochnerSlice S B z)]
    let e2 : TangentSpace 𝓘(ℝ, Coord5) (bochnerF5 S B (cornerSliceCLM z)) :=
      mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (bochnerF5 S B) (cornerSliceCLM z) (Pi.single 2 1)
    let e4 : TangentSpace 𝓘(ℝ, Coord5) (bochnerF5 S B (cornerSliceCLM z)) :=
      mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (bochnerF5 S B) (cornerSliceCLM z) (Pi.single 4 1)
    let e0 : TangentSpace 𝓘(ℝ, Coord5) (bochnerF5 S B (cornerSliceCLM z)) :=
      mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (bochnerF5 S B) (cornerSliceCLM z) (Pi.single 0 1)
    let E : Fin 3 → TangentSpace 𝓘(ℝ, Coord5) (bochnerSlice S B z) :=
      ![z.1 • e2, z.2 • e4, e0]
    have hKE : ∀ a : Fin 3, ∑ k : Fin 3, Q k a • K k = E a := by
      intro a; fin_cases a
      · simp [Fin.sum_univ_three, Q, adaptedCornerMat, K, E, e2, hd2]
      · simp [Fin.sum_univ_three, Q, adaptedCornerMat, K, E, e4, hd4]
      · simp [Fin.sum_univ_three, Q, adaptedCornerMat, K, E, e0, hd0]
    have hentry : ∀ a b : Fin 3,
        (Qᵀ * S.killingGram (bochnerSlice S B z) * Q) a b =
          S.g.form (bochnerSlice S B z) (E a) (E b) := by
      intro a b
      rw [← hKE a, ← hKE b]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, SmoothVacuumBlackHoleExterior.killingGram,
        Matrix.of_apply, Fin.sum_univ_three, map_add, map_smul, add_apply, smul_apply, smul_eq_mul, K]
      ring
    have ha02z := ha02_eq z hz
    have ha12z := ha12_eq z hz
    have ha01z : gS z 2 4 = z.1 * z.2 * a01 z := by
      have h1 := h24u_eq z hz
      have h2 := ha01_eq z hz
      change gS z 2 4 = z.1 * f24u z at h1
      change f24u z = z.2 * a01 z at h2
      rw [h1, h2]; ring
    ext a b
    rw [hentry a b, ← bochnerF5_on_slice S B z]
    fin_cases a <;> fin_cases b
    · change S.g.form _ (z.1 • e2) (z.1 • e2) = z.1 ^ 2 * a00 z
      rw [map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul]
      change z.1 * (z.1 * gS z 2 2) = z.1 ^ 2 * a00 z; simp only [a00]; ring
    · change S.g.form _ (z.1 • e2) (z.2 • e4) = z.1 ^ 2 * z.2 ^ 2 * a01 z
      rw [map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul]
      change z.2 * (z.1 * gS z 2 4) = z.1 ^ 2 * z.2 ^ 2 * a01 z; rw [ha01z]; ring
    · change S.g.form _ (z.1 • e2) e0 = z.1 ^ 2 * a02 z
      rw [map_smul, smul_apply, smul_eq_mul]
      change z.1 * gS z 2 0 = z.1 ^ 2 * a02 z; rw [ha02z]; ring
    · change S.g.form _ (z.2 • e4) (z.1 • e2) = z.1 ^ 2 * z.2 ^ 2 * a01 z
      rw [map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul]
      change z.1 * (z.2 * gS z 4 2) = z.1 ^ 2 * z.2 ^ 2 * a01 z; rw [hgS_symm, ha01z]; ring
    · change S.g.form _ (z.2 • e4) (z.2 • e4) = z.2 ^ 2 * a11 z
      rw [map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul]
      change z.2 * (z.2 * gS z 4 4) = z.2 ^ 2 * a11 z; simp only [a11]; ring
    · change S.g.form _ (z.2 • e4) e0 = z.2 ^ 2 * a12 z
      rw [map_smul, smul_apply, smul_eq_mul]
      change z.2 * gS z 4 0 = z.2 ^ 2 * a12 z; rw [ha12z]; ring
    · change S.g.form _ e0 (z.1 • e2) = z.1 ^ 2 * a02 z
      rw [map_smul, smul_eq_mul]
      change z.1 * gS z 0 2 = z.1 ^ 2 * a02 z; rw [hgS_symm, ha02z]; ring
    · change S.g.form _ e0 (z.2 • e4) = z.2 ^ 2 * a12 z
      rw [map_smul, smul_eq_mul]
      change z.2 * gS z 0 4 = z.2 ^ 2 * a12 z; rw [hgS_symm, ha12z]; ring
    · rfl
  have hgram_P : ∀ z ∈ R0,
      c2.w.g (c2.orbitMap (bochnerSlice S B z)) =
        Pᵀ * scaledCornerMat (a00 z) (a01 z) (a02 z) (a11 z) (a12 z) (a22 z) z.1 z.2 * P := by
    intro z hz
    have hw_lt : ‖(![z.1, 0, z.2, 0] : Coord4)‖ < B.δ := by
      rw [slice_norm_eq]; exact max_lt (abs_lt.mpr hz.1) (abs_lt.mpr hz.2)
    have hmem_ext : bochnerSlice S B z ∈ S.exterior := B.map_mem_exterior _ hw_lt
    rw [c2.gram_pullback _ hmem_ext, ← hgram_Q z hz]
    have hQt_inv : Qinvᵀ * Qᵀ = 1 := by rw [← Matrix.transpose_mul, hQ_mul_inv, Matrix.transpose_one]
    dsimp only [P]
    rw [Matrix.transpose_mul]
    calc (killingBasisMatrix 1 c2.basis)ᵀ * S.killingGram (bochnerSlice S B z) *
            killingBasisMatrix 1 c2.basis
        = (killingBasisMatrix 1 c2.basis)ᵀ * (1 * S.killingGram (bochnerSlice S B z) * 1) *
            killingBasisMatrix 1 c2.basis := by simp
      _ = (killingBasisMatrix 1 c2.basis)ᵀ *
            ((Qinvᵀ * Qᵀ) * S.killingGram (bochnerSlice S B z) * (Q * Qinv)) *
            killingBasisMatrix 1 c2.basis := by rw [hQt_inv, hQ_mul_inv]
      _ = (killingBasisMatrix 1 c2.basis)ᵀ * Qinvᵀ *
            (Qᵀ * S.killingGram (bochnerSlice S B z) * Q) *
            (Qinv * killingBasisMatrix 1 c2.basis) := by simp only [Matrix.mul_assoc]
  -- Apply `hodge_pullback_general` on `O := Ioo 0 δ ×ˢ Ioo 0 δ`
  let O : Set Plane := Ioo 0 δ ×ˢ Ioo 0 δ
  have hO_open : IsOpen O := isOpen_Ioo.prod isOpen_Ioo
  have hO_conn : IsConnected O := (isConnected_Ioo hδ_pos).prod (isConnected_Ioo hδ_pos)
  have hO_sub_R0 : O ⊆ R0 := fun z hz => hbox_sub_R0 ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩
  have hσ_sm : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) ∞ (bochnerSlice S B) R0 := by
    have heq : bochnerSlice S B = bochnerF5 S B ∘ cornerSliceCLM :=
      funext fun z => (bochnerF5_on_slice S B z).symm
    rw [heq]
    exact (bochnerF5_smooth S B).comp cornerSliceCLM.contDiff.contMDiff.contMDiffOn
      (bochnerSlice_maps S B)
  have hσ_reg : ∀ z ∈ O, bochnerSlice S B z ∈ regularExterior S := by
    intro z hz
    have hzR := hO_sub_R0 hz
    have hw_lt : ‖(![z.1, 0, z.2, 0] : Coord4)‖ < B.δ := by
      rw [slice_norm_eq]; exact max_lt (abs_lt.mpr hzR.1) (abs_lt.mpr hzR.2)
    exact (B.map_regular_iff _ hw_lt).2 ⟨Or.inl hz.1.1.ne', Or.inl hz.2.1.ne'⟩
  have hschur_eq : ∀ z ∈ O, sectionSchurMetric S (bochnerSlice S B) z = qBase z :=
    fun z hz => bochnerSlice_schur_eq S B (hO_sub_R0 hz) hz.1.1.le hz.2.1.le
  have hq_pos_O : ∀ z ∈ O, IsPosDef2 (sectionSchurMetric S (bochnerSlice S B) z) := fun z hz => by
    rw [hschur_eq z hz]
    exact (hbox_cond z ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩).2
  have hq_cont_O : ∀ a b : Fin 2,
      ContinuousOn (fun z => sectionSchurMetric S (bochnerSlice S B) z a b) O := by
    intro a b
    have hqBase_cont : ContinuousOn (fun z => qBase z a b) O := by
      fin_cases a <;> fin_cases b <;> dsimp only [qBase, Matrix.of_apply]
      · exact (hgS_sm 1 1).continuousOn.mono hO_sub_R0
      · exact (hgS_sm 1 3).continuousOn.mono hO_sub_R0
      · exact (hgS_sm 1 3).continuousOn.mono hO_sub_R0
      · exact (hgS_sm 3 3).continuousOn.mono hO_sub_R0
    exact hqBase_cont.congr fun z hz => by rw [hschur_eq z hz]
  obtain ⟨horb_sm, sgn, hsgn_pm, hhodge⟩ :=
    hodge_pullback_general S c1 c2 hO_open hO_conn (hσ_sm.mono hO_sub_R0) hσ_reg hq_pos_O hq_cont_O
  have hy_O : ∀ z ∈ O, (c2.orbitMap (bochnerSlice S B z)).1 = 2 * z.1 * z.2 * Real.sqrt (-Din z) := by
    intro z hz
    rw [orbitMap_y_eq_doubledArea S c1 c2 (hσ_reg z hz)]
    have hQdet : (Qᵀ * S.killingGram (bochnerSlice S B z) * Q).det =
        (S.killingGram (bochnerSlice S B z)).det := by
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, adaptedCornerMat_det]
      have hD_sq_Z : (detZ v0 v1) ^ 2 = 1 := by
        have h := Int.natAbs_eq (detZ v0 v1); rw [hunim_detZ] at h
        rcases h with h1 | h1 <;> simp [h1]
      have hD_sq : (detZ v0 v1 : ℝ) ^ 2 = 1 := by exact_mod_cast hD_sq_Z
      calc (detZ v0 v1 : ℝ) * (S.killingGram (bochnerSlice S B z)).det * (detZ v0 v1 : ℝ)
          = (detZ v0 v1 : ℝ) ^ 2 * (S.killingGram (bochnerSlice S B z)).det := by ring
        _ = (S.killingGram (bochnerSlice S B z)).det := by rw [hD_sq, one_mul]
    rw [← hQdet, hgram_Q z (hO_sub_R0 hz), scaledCornerMat_det]
    have hneg : -(z.1 ^ 2 * z.2 ^ 2 * Din z) = (z.1 * z.2) ^ 2 * (-Din z) := by ring
    rw [hneg, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_nonneg hz.1.1.le hz.2.1.le)]
    ring
  let xFn : Plane → ℝ := fun z => (c2.orbitMap (bochnerSlice S B z)).2
  have hzero4 : (![0, 0, 0, 0] : Coord4) = 0 := by ext i; fin_cases i <;> rfl
  have hσ0 : bochnerSlice S B (0, 0) = p₀ := by simp [bochnerSlice, hzero4, B.map_zero]
  have hx_cont : ContinuousOn xFn (Icc 0 δ ×ˢ Icc 0 δ) := by
    have hσ_ext : MapsTo (bochnerSlice S B) (Icc 0 δ ×ˢ Icc 0 δ) S.exterior := fun z hz =>
      B.map_mem_exterior _ (by
        have hzR := hbox_sub_R0 hz
        rw [slice_norm_eq]; exact max_lt (abs_lt.mpr hzR.1) (abs_lt.mpr hzR.2))
    exact continuous_snd.comp_continuousOn
      (c2.orbitMap_continuous.comp (hσ_sm.continuousOn.mono hbox_sub_R0) hσ_ext)
  have hx_zero : xFn (0, 0) = x0 := by simp [xFn, hσ0, horb0]
  have hsnd_sm : ContDiff ℝ ∞ (fun p : Plane => p.2) := (ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff
  let C0 : CornerSliceModel c2.w x0 :=
    { δ := δ
      δ_pos := hδ_pos
      U := R0
      U_open := hR0_open
      box_sub := hbox_sub_R0
      P := P
      P_det_ne := hP_det_ne
      a00 := a00
      a01 := a01
      a02 := a02
      a11 := a11
      a12 := a12
      a22 := a22
      a00_sm := (hgS_sm 2 2).of_le (by simp)
      a01_sm := ha01_sm.of_le (by simp)
      a02_sm := ha02_sm.of_le (by simp)
      a11_sm := (hgS_sm 4 4).of_le (by simp)
      a12_sm := ha12_sm.of_le (by simp)
      a22_sm := (hgS_sm 0 0).of_le (by simp)
      innerDet_neg := fun z hz => (hbox_cond z hz).1
      q := qBase
      q_sm := fun i j => by
        fin_cases i <;> fin_cases j <;> dsimp only [qBase, Matrix.of_apply]
        · exact (hgS_sm 1 1).of_le (by simp)
        · exact (hgS_sm 1 3).of_le (by simp)
        · exact (hgS_sm 1 3).of_le (by simp)
        · exact (hgS_sm 3 3).of_le (by simp)
      q_posDef := fun z hz => (hbox_cond z hz).2
      q01_u0 := fun v hv => hg13_u0 v ⟨by linarith [hv.1, B.δ_pos], lt_of_le_of_lt hv.2 hδ_lt_B⟩
      q01_v0 := fun u hu => hg13_v0 u ⟨by linarith [hu.1, B.δ_pos], lt_of_le_of_lt hu.2 hδ_lt_B⟩
      x := xFn
      x_cont := hx_cont
      x_zero := hx_zero
      x_diff := fun z hz =>
        ((hsnd_sm.comp_contDiffOn horb_sm).differentiableOn (by simp) z hz).differentiableAt
          (hO_open.mem_nhds hz)
      sgn := sgn
      sgn_pm := hsgn_pm
      hodge_eq := fun z hz a => by
        have hh := hhodge z hz a
        have hev_y : (fun z' : Plane => (c2.orbitMap (bochnerSlice S B z')).1) =ᶠ[𝓝 z]
            fun z' : Plane => 2 * z'.1 * z'.2 * Real.sqrt (-Din z') :=
          Filter.eventuallyEq_of_mem (hO_open.mem_nhds hz) hy_O
        have hpy0 : partialP 0 (fun z' : Plane => (c2.orbitMap (bochnerSlice S B z')).1) z =
            partialP 0 (fun z' : Plane => 2 * z'.1 * z'.2 * Real.sqrt (-Din z')) z := by
          unfold partialP; rw [hev_y.fderiv_eq]
        have hpy1 : partialP 1 (fun z' : Plane => (c2.orbitMap (bochnerSlice S B z')).1) z =
            partialP 1 (fun z' : Plane => 2 * z'.1 * z'.2 * Real.sqrt (-Din z')) z := by
          unfold partialP; rw [hev_y.fderiv_eq]
        dsimp only [hodgeStar, xFn] at hh ⊢
        rw [hschur_eq z hz, hpy0, hpy1] at hh
        exact hh
      gram_eq := fun z hz => by
        have hpair : (2 * z.1 * z.2 * Real.sqrt (-Din z), xFn z) =
            c2.orbitMap (bochnerSlice S B z) :=
          Prod.ext (hy_O z hz).symm rfl
        rw [hpair]
        exact hgram_P z (hO_sub_R0 hz) }
  have hg0 : c2.w.g (0, x0) = C0.Pᵀ * C0.M (0, 0) * C0.P := by
    have h := hgram_P (0, 0) h00_R0
    rw [hσ0, horb0] at h
    exact h
  rcases hsgn_pm with hsgn1 | hsgnm1
  · refine ⟨v1, v0, C0.swap, B.vR_prim, B.vL_prim, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [detZ_antisymm, Int.natAbs_neg]; exact hunim_detZ
    · simp [CornerSliceModel.swap, C0, hsgn1]
    · have hswapQ : swap01Mat * adaptedCornerMatInv v0 v1 = adaptedCornerMatInv v1 v0 := by
        have hD_ant : (detZ v1 v0 : ℝ) = -(detZ v0 v1 : ℝ) := by
          rw [detZ_antisymm]; push_cast; rfl
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [swap01Mat, adaptedCornerMatInv, Matrix.mul_apply, Fin.sum_univ_three, hD_ant] <;>
          ring
      change swap01Mat * (Qinv * killingBasisMatrix 1 c2.basis) =
        adaptedCornerMatInv v1 v0 * killingBasisMatrix 1 c2.basis
      rw [← Matrix.mul_assoc, hswapQ]
    · exact ha11_0
    · exact ha00_0
    · exact ha22_0_neg
    · exact hq11_0
    · exact hq00_0
    · have hM0 : swap01Matᵀ * C0.swap.M (0, 0) * swap01Mat = C0.M (0, 0) := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [swap01Mat, CornerSliceModel.swap, CornerSliceModel.M, scaledCornerMat,
            Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
      rw [hg0, ← hM0]
      change C0.Pᵀ * (swap01Matᵀ * C0.swap.M (0, 0) * swap01Mat) * C0.P =
        (swap01Mat * C0.P)ᵀ * C0.swap.M (0, 0) * (swap01Mat * C0.P)
      rw [Matrix.transpose_mul swap01Mat C0.P]; simp only [Matrix.mul_assoc]
  · exact ⟨v0, v1, C0, B.vL_prim, B.vR_prim, hunim_detZ, hsgnm1, rfl,
      ha00_0, ha11_0, ha22_0_neg, hq00_0, hq11_0, hg0⟩

/-! ## 4. Local Pattern Faces at Non-Horizon Sites -/

/-- At every non-horizon site `i ∈ (c2.e.chain d).sites.erase c2.e.h`, extract the adjacent
primitive lattice vectors `(uL, uR)` and an open neighborhood `(x0 - ε, x0 + ε)` whose two halves
avoid `c2.e.endpoints` and have constant kernel directions `rotation uL` and `rotation uR`. -/
lemma nonhorizon_site_local_faces (S : SmoothVacuumBlackHoleExterior)
    (c1 : OrbitManifoldData S) (c2 : GlobalWeylMapData S c1)
    (d : End) {i : ℝ} (hi : i ∈ (c2.e.chain d).sites.erase c2.e.h) :
    let x0 := d.height c2.e.h i
    ∃ (uL uR : ℤ × ℤ) (ε : ℝ), 0 < ε ∧
      Int.gcd uL.1 uL.2 = 1 ∧ Int.gcd uR.1 uR.2 = 1 ∧
      c2.e.face .left x0 = rotation uL ∧
      c2.e.face .right x0 = rotation uR ∧
      (∀ z ∈ Ioo (x0 - ε) x0, z ∉ c2.e.endpoints ∧ c2.e.n z = rotation uL) ∧
      (∀ z ∈ Ioo x0 (x0 + ε), z ∉ c2.e.endpoints ∧ c2.e.n z = rotation uR) := by
  have hi_ne : i ≠ c2.e.h := (Finset.mem_erase.mp hi).1
  have hi_mem : i ∈ (c2.e.chain d).sites := (Finset.mem_erase.mp hi).2
  have hi_gt : c2.e.h < i := lt_of_le_of_ne (c2.ends_bounds d i hi_mem).1 hi_ne.symm
  let S_lt : Finset ℝ := (c2.e.chain d).sites.filter (· < i)
  have hS_lt_ne : S_lt.Nonempty := ⟨c2.e.h, Finset.mem_filter.mpr ⟨c2.ends_start d, hi_gt⟩⟩
  let i_prev : ℝ := S_lt.max' hS_lt_ne
  have hi_prev_mem : i_prev ∈ (c2.e.chain d).sites :=
    (Finset.mem_filter.mp (Finset.max'_mem S_lt hS_lt_ne)).1
  have hi_prev_lt : i_prev < i :=
    (Finset.mem_filter.mp (Finset.max'_mem S_lt hS_lt_ne)).2
  have hi_prev_ge : c2.e.h ≤ i_prev := (c2.ends_bounds d i_prev hi_prev_mem).1
  have hi_prev_max : ∀ j ∈ (c2.e.chain d).sites, j < i → j ≤ i_prev := fun j hj hji =>
    Finset.le_max' S_lt j (Finset.mem_filter.mpr ⟨hj, hji⟩)
  let x0 : ℝ := d.height c2.e.h i
  have hex_ep : ∃ ε₁ > 0, ∀ z : ℝ, z ≠ x0 → |z - x0| < ε₁ → z ∉ c2.e.endpoints := by
    let E' := c2.e.endpoints.erase x0
    by_cases hne : E'.Nonempty
    · let m := E'.inf' hne (fun t => |t - x0|)
      have hm_pos : 0 < m := by
        rw [Finset.lt_inf'_iff]
        intro t ht
        exact abs_pos.mpr (sub_ne_zero.mpr (Finset.mem_erase.mp ht).1)
      refine ⟨m, hm_pos, fun z hzne hdist hmem => ?_⟩
      have hle : m ≤ |z - x0| := Finset.inf'_le (fun t => |t - x0|) (Finset.mem_erase.mpr ⟨hzne, hmem⟩)
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      refine ⟨1, one_pos, fun z hzne _ hmem => ?_⟩
      have : z ∈ E' := Finset.mem_erase.mpr ⟨hzne, hmem⟩
      rw [hne] at this; exact Finset.notMem_empty z this
  have hex_gt : ∃ ε₂ > 0, ∀ j ∈ (c2.e.chain d).sites, i < j → i + ε₂ ≤ j := by
    let S_gt := (c2.e.chain d).sites.filter (i < ·)
    by_cases hne : S_gt.Nonempty
    · let m := S_gt.min' hne
      have hm_gt : i < m := (Finset.mem_filter.mp (Finset.min'_mem S_gt hne)).2
      refine ⟨m - i, sub_pos.mpr hm_gt, fun j hj hij => ?_⟩
      have hle : m ≤ j := Finset.min'_le S_gt j (Finset.mem_filter.mpr ⟨hj, hij⟩)
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      refine ⟨1, one_pos, fun j hj hij => ?_⟩
      have : j ∈ S_gt := Finset.mem_filter.mpr ⟨hj, hij⟩
      rw [hne] at this; exact (Finset.notMem_empty j this).elim
  obtain ⟨ε₁, hε₁_pos, hε₁⟩ := hex_ep
  obtain ⟨ε₂, hε₂_pos, hε₂⟩ := hex_gt
  let ε : ℝ := min (min ε₁ ε₂) (min (i - i_prev) (i - c2.e.h))
  have hε_pos : 0 < ε :=
    lt_min (lt_min hε₁_pos hε₂_pos) (lt_min (sub_pos.mpr hi_prev_lt) (sub_pos.mpr hi_gt))
  have hε_le1 : ε ≤ ε₁ := le_trans (min_le_left _ _) (min_le_left _ _)
  have hε_le2 : ε ≤ ε₂ := le_trans (min_le_left _ _) (min_le_right _ _)
  have hε_le_prev : ε ≤ i - i_prev := le_trans (min_le_right _ _) (min_le_left _ _)
  have hε_le_h : ε ≤ i - c2.e.h := le_trans (min_le_right _ _) (min_le_right _ _)
  cases d with
  | right =>
    let uL : ℤ × ℤ := c2.e.right.rod i_prev
    let uR : ℤ × ℤ := c2.e.right.rod i
    have hL : ∀ z ∈ Ioo (x0 - ε) x0, z ∉ c2.e.endpoints ∧ c2.e.n z = rotation uL := by
      intro z hz
      have hdist : |z - x0| < ε₁ := by
        rw [abs_of_neg (sub_neg.mpr hz.2)]; linarith [hz.1, hε_le1]
      refine ⟨hε₁ z hz.2.ne hdist, ?_⟩
      have hz_gt_h : c2.e.h < z := by dsimp [x0, End.height] at hz; linarith [hz.1, hε_le_h]
      have hz_nonneg : ¬z < 0 := not_lt.mpr (le_trans c2.length hz_gt_h.le)
      simp only [Pattern.n, hz_nonneg, ↓reduceIte, hz_gt_h, Chain.direction]
      have hprev : c2.e.right.previous c2.e.h z = i_prev := by
        refine VacuumExterior.before_site hi_prev_mem hi_prev_ge ?_ ?_
        · dsimp [x0, End.height] at hz; linarith [hz.1, hε_le_prev]
        · intro j hj hjz
          exact hi_prev_max j hj (lt_trans hjz hz.2)
      rw [hprev]
    have hR : ∀ z ∈ Ioo x0 (x0 + ε), z ∉ c2.e.endpoints ∧ c2.e.n z = rotation uR := by
      intro z hz
      have hdist : |z - x0| < ε₁ := by
        rw [abs_of_pos (sub_pos.mpr hz.1)]; linarith [hz.2, hε_le1]
      refine ⟨hε₁ z hz.1.ne' hdist, ?_⟩
      have hz_gt_h : c2.e.h < z := lt_trans hi_gt hz.1
      have hz_nonneg : ¬z < 0 := not_lt.mpr (le_trans c2.length hz_gt_h.le)
      simp only [Pattern.n, hz_nonneg, ↓reduceIte, hz_gt_h, Chain.direction]
      have hprev : c2.e.right.previous c2.e.h z = i := by
        refine VacuumExterior.before_site hi_mem (c2.ends_bounds .right i hi_mem).1 hz.1 ?_
        intro j hj hjz
        by_contra hgt; push Not at hgt
        have hle := hε₂ j hj hgt
        dsimp [x0, End.height] at hz
        linarith [hz.2, hε_le2]
      rw [hprev]
    refine ⟨uL, uR, ε, hε_pos, (c2.ends_primitive .right i_prev hi_prev_mem).1,
      (c2.ends_primitive .right i hi_mem).1, ?_, ?_, hL, hR⟩
    · have htend : Tendsto c2.e.n (𝓝[<] x0) (𝓝 (rotation uL)) :=
        tendsto_const_nhds.congr' (Filter.eventuallyEq_of_mem (Ioo_mem_nhdsLT (by linarith : x0 - ε < x0))
          fun z hz => (hL z hz).2.symm)
      unfold Pattern.face End.germ
      exact htend.limUnder_eq
    · have htend : Tendsto c2.e.n (𝓝[>] x0) (𝓝 (rotation uR)) :=
        tendsto_const_nhds.congr' (Filter.eventuallyEq_of_mem (Ioo_mem_nhdsGT (by linarith : x0 < x0 + ε))
          fun z hz => (hR z hz).2.symm)
      unfold Pattern.face End.germ
      exact htend.limUnder_eq
  | left =>
    let uL : ℤ × ℤ := c2.e.left.rod i
    let uR : ℤ × ℤ := c2.e.left.rod i_prev
    have hL : ∀ z ∈ Ioo (x0 - ε) x0, z ∉ c2.e.endpoints ∧ c2.e.n z = rotation uL := by
      intro z hz
      have hdist : |z - x0| < ε₁ := by
        rw [abs_of_neg (sub_neg.mpr hz.2)]; linarith [hz.1, hε_le1]
      refine ⟨hε₁ z hz.2.ne hdist, ?_⟩
      have hz_neg : z < 0 := by dsimp [x0, End.height] at hz; linarith [hz.2, hi_gt]
      simp only [Pattern.n, hz_neg, ↓reduceIte, Chain.direction]
      have hprev : c2.e.left.previous c2.e.h (c2.e.h - z) = i := by
        refine VacuumExterior.before_site hi_mem (c2.ends_bounds .left i hi_mem).1 ?_ ?_
        · dsimp [x0, End.height] at hz; linarith [hz.2]
        · intro j hj hjz
          by_contra hgt; push Not at hgt
          have hle := hε₂ j hj hgt
          dsimp [x0, End.height] at hz
          linarith [hz.1, hε_le2]
      rw [hprev]
    have hR : ∀ z ∈ Ioo x0 (x0 + ε), z ∉ c2.e.endpoints ∧ c2.e.n z = rotation uR := by
      intro z hz
      have hdist : |z - x0| < ε₁ := by
        rw [abs_of_pos (sub_pos.mpr hz.1)]; linarith [hz.2, hε_le1]
      refine ⟨hε₁ z hz.1.ne' hdist, ?_⟩
      have hz_neg : z < 0 := by dsimp [x0, End.height] at hz; linarith [hz.2, hε_le_h]
      simp only [Pattern.n, hz_neg, ↓reduceIte, Chain.direction]
      have hprev : c2.e.left.previous c2.e.h (c2.e.h - z) = i_prev := by
        refine VacuumExterior.before_site hi_prev_mem hi_prev_ge ?_ ?_
        · dsimp [x0, End.height] at hz; linarith [hz.2, hε_le_prev]
        · intro j hj hjz
          dsimp [x0, End.height] at hz
          exact hi_prev_max j hj (by linarith [hz.1])
      rw [hprev]
    refine ⟨uL, uR, ε, hε_pos, (c2.ends_primitive .left i hi_mem).1,
      (c2.ends_primitive .left i_prev hi_prev_mem).1, ?_, ?_, hL, hR⟩
    · have htend : Tendsto c2.e.n (𝓝[<] x0) (𝓝 (rotation uL)) :=
        tendsto_const_nhds.congr' (Filter.eventuallyEq_of_mem (Ioo_mem_nhdsLT (by linarith : x0 - ε < x0))
          fun z hz => (hL z hz).2.symm)
      unfold Pattern.face End.germ
      exact htend.limUnder_eq
    · have htend : Tendsto c2.e.n (𝓝[>] x0) (𝓝 (rotation uR)) :=
        tendsto_const_nhds.congr' (Filter.eventuallyEq_of_mem (Ioo_mem_nhdsGT (by linarith : x0 < x0 + ε))
          fun z hz => (hR z hz).2.symm)
      unfold Pattern.face End.germ
      exact htend.limUnder_eq

/-! ## 5. Building `GeodesicCornerData` & Smooth Corner Package at Every Non-Horizon Site -/

/-- Permutation matrix moving `(0, 1, 2)` of `GeodesicCornerData` (`(T, vL, vR)`) to `(2, 0, 1)` of
`CornerSliceModel` (`(vL, vR, T)`). -/
private def permCornerMat : Mat :=
  !![0, 1, 0;
     0, 0, 1;
     1, 0, 0]

/-- Permuted Gram matrix `G(p, q) = permᵀ * C.M(p, q) * perm` in `(T, vL, vR)` order. -/
private def permCornerGram {w : Weyl} {x0 : ℝ} (C : CornerSliceModel w x0) (p q : ℝ) : Mat :=
  permCornerMatᵀ * C.M (p, q) * permCornerMat

private lemma permCornerGram_ent {w : Weyl} {x0 : ℝ} (C : CornerSliceModel w x0) (p q : ℝ) :
    permCornerGram C p q 0 0 = C.a22 (p, q) ∧
    permCornerGram C p q 0 1 = p ^ 2 * C.a02 (p, q) ∧
    permCornerGram C p q 0 2 = q ^ 2 * C.a12 (p, q) ∧
    permCornerGram C p q 1 1 = p ^ 2 * C.a00 (p, q) ∧
    permCornerGram C p q 1 2 = p ^ 2 * q ^ 2 * C.a01 (p, q) ∧
    permCornerGram C p q 2 2 = q ^ 2 * C.a11 (p, q) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [permCornerGram, permCornerMat, CornerSliceModel.M, scaledCornerMat, Matrix.mul_apply,
      Matrix.transpose_apply, Fin.sum_univ_three]

/-- Build `GeodesicCornerData` directly from a `CornerSliceModel` at `x0` once the local faces,
signs, and metric continuity have been established. -/
private def geodesicCornerData_of_sliceModel
    {w : Weyl} {e : Pattern} {x0 : ℝ} {C : CornerSliceModel w x0}
    {uL uR w0' w1' : ℤ × ℤ} {ε_ep δ₁ r0 : ℝ}
    (hC_sgn : C.sgn = -1)
    (ha00_0 : C.a00 (0, 0) = 1) (ha11_0 : C.a11 (0, 0) = 1)
    (hq00_0 : C.q (0, 0) 0 0 = 1) (hq11_0 : C.q (0, 0) 1 1 = 1)
    (hr0_pos : 0 < r0) (hr0_sq : -(r0 ^ 2) = C.a22 (0, 0))
    (hδ₁_pos : 0 < δ₁) (hδ₁_lt : δ₁ < C.δ)
    (hfaceL : e.face .left x0 = rotation uL) (hfaceR : e.face .right x0 = rotation uR)
    (hmetric_at : w.g (0, x0) = -(r0 ^ 2) • Matrix.vecMulVec time time)
    (hmetric_cont : ContinuousAt (fun z => w.g (0, z)) x0)
    (hopen_cont : ∀ z : ℝ, z ≠ x0 → |z - x0| < ε_ep → ContinuousAt w.g (0, z))
    (hxL_lt : ∀ q ∈ Ioc 0 C.δ, C.x (0, q) < x0)
    (hxR_gt : ∀ p ∈ Ioc 0 C.δ, x0 < C.x (p, 0))
    (hx_near_bd : ∀ z ∈ Icc 0 δ₁ ×ˢ Icc 0 δ₁, |C.x z - x0| < ε_ep)
    (hP_w0' : C.P *ᵥ rotation w0' = ![1, 0, 0]) (hP_w1' : C.P *ᵥ rotation w1' = ![0, 1, 0])
    (hw0'_pm : rotation w0' = rotation uL ∨ rotation w0' = -rotation uL)
    (hw1'_pm : rotation w1' = rotation uR ∨ rotation w1' = -rotation uR)
    (hdet_uLR_sq : (detZ uL uR) ^ 2 = 1) :
    GeodesicCornerData w e x0 r0 1 1 :=
  have hG_ent := permCornerGram_ent C
  have hbox1_sub : Icc 0 δ₁ ×ˢ Icc 0 δ₁ ⊆ C.box := fun z hz =>
    ⟨⟨hz.1.1, le_trans hz.1.2 hδ₁_lt.le⟩, ⟨hz.2.1, le_trans hz.2.2 hδ₁_lt.le⟩⟩
  have hG_cont_box : ContinuousOn (fun z : Plane => permCornerGram C z.1 z.2) C.box :=
    (continuousOn_const.mul C.M_contOn_box).mul continuousOn_const
  have ha00_cont_box : ContinuousOn C.a00 C.box := C.a00_sm.continuousOn.mono C.box_sub
  have ha01_cont_box : ContinuousOn C.a01 C.box := C.a01_sm.continuousOn.mono C.box_sub
  have ha02_cont_box : ContinuousOn C.a02 C.box := C.a02_sm.continuousOn.mono C.box_sub
  have ha11_cont_box : ContinuousOn C.a11 C.box := C.a11_sm.continuousOn.mono C.box_sub
  have ha12_cont_box : ContinuousOn C.a12 C.box := C.a12_sm.continuousOn.mono C.box_sub
  have ha22_cont_box : ContinuousOn C.a22 C.box := C.a22_sm.continuousOn.mono C.box_sub
  have hnhds_p : ∀ q ∈ Icc 0 δ₁,
      Tendsto (fun p : ℝ => ((p, q) : Plane)) (𝓝[>] 0) (𝓝[C.box] (0, q)) := fun q hq => by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).prodMk_nhds tendsto_const_nhds) ?_
    filter_upwards [Ioo_mem_nhdsGT C.δ_pos] with p hp
    exact ⟨Ioo_subset_Icc_self hp, ⟨hq.1, le_trans hq.2 hδ₁_lt.le⟩⟩
  have hnhds_q : ∀ p ∈ Icc 0 δ₁,
      Tendsto (fun q : ℝ => ((p, q) : Plane)) (𝓝[>] 0) (𝓝[C.box] (p, 0)) := fun p hp => by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_const_nhds.prodMk_nhds (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)) ?_
    filter_upwards [Ioo_mem_nhdsGT C.δ_pos] with q hq
    exact ⟨⟨hp.1, le_trans hp.2 hδ₁_lt.le⟩, Ioo_subset_Icc_self hq⟩
  let D_Z : ℤ := detZ uL uR
  let mZ : ℤ × ℤ := (uR.2, -uR.1)
  let nZ : ℤ × ℤ := (-uL.2, uL.1)
  have heff : ∀ t₁ t₂ : ℝ,
      (∃ k₁ k₂ : ℤ,
        (mZ.1 : ℝ) * t₁ + (mZ.2 : ℝ) * t₂ = k₁ ∧ (nZ.1 : ℝ) * t₁ + (nZ.2 : ℝ) * t₂ = k₂) →
      ∃ a₁ a₂ : ℤ, t₁ = a₁ ∧ t₂ = a₂ := by
    rintro t₁ t₂ ⟨k₁, k₂, h1, h2⟩
    refine ⟨D_Z * (uL.1 * k₁ + uR.1 * k₂), D_Z * (uL.2 * k₁ + uR.2 * k₂), ?_, ?_⟩
    · have hD_sqR : (D_Z : ℝ) ^ 2 = 1 := by exact_mod_cast hdet_uLR_sq
      have hDR : (D_Z : ℝ) = (uL.1 : ℝ) * (uR.2 : ℝ) - (uL.2 : ℝ) * (uR.1 : ℝ) := by
        dsimp [D_Z, detZ]; push_cast; rfl
      push_cast
      have hlin : (uL.1 : ℝ) * (k₁ : ℝ) + (uR.1 : ℝ) * (k₂ : ℝ) = (D_Z : ℝ) * t₁ := by
        rw [← h1, ← h2, hDR]; dsimp [mZ, nZ]; push_cast; ring
      calc t₁ = (D_Z : ℝ) ^ 2 * t₁ := by rw [hD_sqR, one_mul]
        _ = (D_Z : ℝ) * ((D_Z : ℝ) * t₁) := by ring
        _ = (D_Z : ℝ) * ((uL.1 : ℝ) * (k₁ : ℝ) + (uR.1 : ℝ) * (k₂ : ℝ)) := by rw [hlin]
    · have hD_sqR : (D_Z : ℝ) ^ 2 = 1 := by exact_mod_cast hdet_uLR_sq
      have hDR : (D_Z : ℝ) = (uL.1 : ℝ) * (uR.2 : ℝ) - (uL.2 : ℝ) * (uR.1 : ℝ) := by
        dsimp [D_Z, detZ]; push_cast; rfl
      push_cast
      have hlin : (uL.2 : ℝ) * (k₁ : ℝ) + (uR.2 : ℝ) * (k₂ : ℝ) = (D_Z : ℝ) * t₂ := by
        rw [← h1, ← h2, hDR]; dsimp [mZ, nZ]; push_cast; ring
      calc t₂ = (D_Z : ℝ) ^ 2 * t₂ := by rw [hD_sqR, one_mul]
        _ = (D_Z : ℝ) * ((D_Z : ℝ) * t₂) := by ring
        _ = (D_Z : ℝ) * ((uL.2 : ℝ) * (k₁ : ℝ) + (uR.2 : ℝ) * (k₂ : ℝ)) := by rw [hlin]
  { r_pos := hr0_pos
    aL_pos := one_pos
    aR_pos := one_pos
    m := mZ
    n := nZ
    vL := uL
    vR := uR
    εL := D_Z
    εR := D_Z
    heff := heff
    hεL := hdet_uLR_sq
    hεR := hdet_uLR_sq
    hmL := by dsimp [mZ, D_Z, detZ]; ring
    hnL := by dsimp [nZ]; ring
    hmR := by dsimp [mZ]; ring
    hnR := by dsimp [nZ, D_Z, detZ]; ring
    face_left := hfaceL
    face_right := hfaceR
    metric_at := hmetric_at
    metric_cont := hmetric_cont
    δ := δ₁
    δ_pos := hδ₁_pos
    G := permCornerGram C
    G_symm := fun p _ q _ => by
      dsimp only [permCornerGram, CornerSliceModel.M]
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        scaledCornerMat_symm, Matrix.mul_assoc]
    G_det_left := fun q _ => by
      dsimp only [permCornerGram]
      rw [Matrix.det_mul, Matrix.det_mul, CornerSliceModel.M, scaledCornerMat_det]
      simp
    G_det_right := fun p _ => by
      dsimp only [permCornerGram]
      rw [Matrix.det_mul, Matrix.det_mul, CornerSliceModel.M, scaledCornerMat_det]
      simp
    aL_sq := fun q => C.a00 (0, q)
    aR_sq := fun p => C.a11 (p, 0)
    aL_sq_cont := ha00_cont_box.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun q hq => hbox1_sub ⟨⟨le_rfl, hδ₁_pos.le⟩, hq⟩)
    aR_sq_cont := ha11_cont_box.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun p hp => hbox1_sub ⟨hp, ⟨le_rfl, hδ₁_pos.le⟩⟩)
    aL_sq_lim := by
      have h := (ha00_cont_box (0, 0) ⟨⟨le_rfl, C.δ_pos.le⟩, ⟨le_rfl, C.δ_pos.le⟩⟩).tendsto.comp
        (hnhds_q 0 ⟨le_rfl, hδ₁_pos.le⟩)
      rw [ha00_0] at h
      have h1 : (1 : ℝ) = 1 ^ 2 := by norm_num
      rw [h1] at h; exact h
    aR_sq_lim := by
      have h := (ha11_cont_box (0, 0) ⟨⟨le_rfl, C.δ_pos.le⟩, ⟨le_rfl, C.δ_pos.le⟩⟩).tendsto.comp
        (hnhds_p 0 ⟨le_rfl, hδ₁_pos.le⟩)
      rw [ha11_0] at h
      have h1 : (1 : ℝ) = 1 ^ 2 := by norm_num
      rw [h1] at h; exact h
    G_cont_left := hG_cont_box.comp (f := fun q : ℝ => ((0 : ℝ), q))
      (continuous_const.prodMk continuous_id).continuousOn
      (fun q hq => hbox1_sub ⟨⟨le_rfl, hδ₁_pos.le⟩, hq⟩)
    G_cont_right := hG_cont_box.comp (f := fun p : ℝ => (p, (0 : ℝ)))
      (continuous_id.prodMk continuous_const).continuousOn
      (fun p hp => hbox1_sub ⟨hp, ⟨le_rfl, hδ₁_pos.le⟩⟩)
    G_lim_p_00 := fun q hq => by
      have h := (ha22_cont_box (0, q) (hbox1_sub ⟨⟨le_rfl, hδ₁_pos.le⟩, Ioc_subset_Icc_self hq⟩)).tendsto.comp
        (hnhds_p q (Ioc_subset_Icc_self hq))
      rw [(hG_ent 0 q).1]
      exact h.congr fun p => ((hG_ent p q).1).symm
    G_lim_p_22 := fun q hq => by
      have h := ((ha11_cont_box (0, q) (hbox1_sub ⟨⟨le_rfl, hδ₁_pos.le⟩, Ioc_subset_Icc_self hq⟩)).tendsto.comp
        (hnhds_p q (Ioc_subset_Icc_self hq))).const_mul (q ^ 2)
      rw [(hG_ent 0 q).2.2.2.2.2]
      exact h.congr fun p => ((hG_ent p q).2.2.2.2.2).symm
    G_lim_p_02 := fun q hq => by
      have h := ((ha12_cont_box (0, q) (hbox1_sub ⟨⟨le_rfl, hδ₁_pos.le⟩, Ioc_subset_Icc_self hq⟩)).tendsto.comp
        (hnhds_p q (Ioc_subset_Icc_self hq))).const_mul (q ^ 2)
      rw [(hG_ent 0 q).2.2.1]
      exact h.congr fun p => ((hG_ent p q).2.2.1).symm
    G_lim_p_11 := fun q hq => by
      have h := (ha00_cont_box (0, q) (hbox1_sub ⟨⟨le_rfl, hδ₁_pos.le⟩, Ioc_subset_Icc_self hq⟩)).tendsto.comp
        (hnhds_p q (Ioc_subset_Icc_self hq))
      refine h.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with p (hp : 0 < p)
      dsimp only [Function.comp_apply]
      rw [(hG_ent p q).2.2.2.1]; field_simp [hp.ne']
    G_lim_p_01 := fun q hq => by
      have h := (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).mul
        ((ha02_cont_box (0, q) (hbox1_sub ⟨⟨le_rfl, hδ₁_pos.le⟩, Ioc_subset_Icc_self hq⟩)).tendsto.comp
          (hnhds_p q (Ioc_subset_Icc_self hq)))
      rw [zero_mul] at h
      refine h.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with p (hp : 0 < p)
      dsimp only [Function.comp_apply, id_eq]
      rw [(hG_ent p q).2.1]; field_simp [hp.ne']
    G_lim_p_12 := fun q hq => by
      have h := ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).mul
        (tendsto_const_nhds (x := q ^ 2))).mul
        ((ha01_cont_box (0, q) (hbox1_sub ⟨⟨le_rfl, hδ₁_pos.le⟩, Ioc_subset_Icc_self hq⟩)).tendsto.comp
          (hnhds_p q (Ioc_subset_Icc_self hq)))
      simp only [zero_mul] at h
      refine h.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with p (hp : 0 < p)
      dsimp only [Function.comp_apply, id_eq]
      rw [(hG_ent p q).2.2.2.2.1]; field_simp [hp.ne']
    G_lim_q_00 := fun p hp => by
      have h := (ha22_cont_box (p, 0) (hbox1_sub ⟨Ioc_subset_Icc_self hp, ⟨le_rfl, hδ₁_pos.le⟩⟩)).tendsto.comp
        (hnhds_q p (Ioc_subset_Icc_self hp))
      rw [(hG_ent p 0).1]
      exact h.congr fun q => ((hG_ent p q).1).symm
    G_lim_q_11 := fun p hp => by
      have h := ((ha00_cont_box (p, 0) (hbox1_sub ⟨Ioc_subset_Icc_self hp, ⟨le_rfl, hδ₁_pos.le⟩⟩)).tendsto.comp
        (hnhds_q p (Ioc_subset_Icc_self hp))).const_mul (p ^ 2)
      rw [(hG_ent p 0).2.2.2.1]
      exact h.congr fun q => ((hG_ent p q).2.2.2.1).symm
    G_lim_q_01 := fun p hp => by
      have h := ((ha02_cont_box (p, 0) (hbox1_sub ⟨Ioc_subset_Icc_self hp, ⟨le_rfl, hδ₁_pos.le⟩⟩)).tendsto.comp
        (hnhds_q p (Ioc_subset_Icc_self hp))).const_mul (p ^ 2)
      rw [(hG_ent p 0).2.1]
      exact h.congr fun q => ((hG_ent p q).2.1).symm
    G_lim_q_22 := fun p hp => by
      have h := (ha11_cont_box (p, 0) (hbox1_sub ⟨Ioc_subset_Icc_self hp, ⟨le_rfl, hδ₁_pos.le⟩⟩)).tendsto.comp
        (hnhds_q p (Ioc_subset_Icc_self hp))
      refine h.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with q (hq : 0 < q)
      dsimp only [Function.comp_apply]
      rw [(hG_ent p q).2.2.2.2.2]; field_simp [hq.ne']
    G_lim_q_02 := fun p hp => by
      have h := (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).mul
        ((ha12_cont_box (p, 0) (hbox1_sub ⟨Ioc_subset_Icc_self hp, ⟨le_rfl, hδ₁_pos.le⟩⟩)).tendsto.comp
          (hnhds_q p (Ioc_subset_Icc_self hp)))
      rw [zero_mul] at h
      refine h.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with q (hq : 0 < q)
      dsimp only [Function.comp_apply, id_eq]
      rw [(hG_ent p q).2.2.1]; field_simp [hq.ne']
    G_lim_q_12 := fun p hp => by
      have h := ((tendsto_const_nhds (x := p ^ 2)).mul
        (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)).mul
        ((ha01_cont_box (p, 0) (hbox1_sub ⟨Ioc_subset_Icc_self hp, ⟨le_rfl, hδ₁_pos.le⟩⟩)).tendsto.comp
          (hnhds_q p (Ioc_subset_Icc_self hp)))
      simp only [mul_zero, zero_mul] at h
      refine h.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with q (hq : 0 < q)
      dsimp only [Function.comp_apply, id_eq]
      rw [(hG_ent p q).2.2.2.2.1]; field_simp [hq.ne']
    G0_lim_00_L := by
      have h := (ha22_cont_box (0, 0) ⟨⟨le_rfl, C.δ_pos.le⟩, ⟨le_rfl, C.δ_pos.le⟩⟩).tendsto.comp
        (hnhds_q 0 ⟨le_rfl, hδ₁_pos.le⟩)
      rw [← hr0_sq] at h
      exact h.congr fun q => ((hG_ent 0 q).1).symm
    G0_lim_22_L := by
      have h := (ha11_cont_box (0, 0) ⟨⟨le_rfl, C.δ_pos.le⟩, ⟨le_rfl, C.δ_pos.le⟩⟩).tendsto.comp
        (hnhds_q 0 ⟨le_rfl, hδ₁_pos.le⟩)
      rw [ha11_0] at h
      have h1 : (1 : ℝ) = 1 ^ 2 := by norm_num
      rw [h1] at h
      refine h.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with q (hq : 0 < q)
      dsimp only [Function.comp_apply]
      rw [(hG_ent 0 q).2.2.2.2.2]; field_simp [hq.ne']
    G0_lim_02_L := by
      have h := (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).mul
        ((ha12_cont_box (0, 0) ⟨⟨le_rfl, C.δ_pos.le⟩, ⟨le_rfl, C.δ_pos.le⟩⟩).tendsto.comp
          (hnhds_q 0 ⟨le_rfl, hδ₁_pos.le⟩))
      rw [zero_mul] at h
      refine h.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with q (hq : 0 < q)
      dsimp only [Function.comp_apply, id_eq]
      rw [(hG_ent 0 q).2.2.1]; field_simp [hq.ne']
    G0_lim_00_R := by
      have h := (ha22_cont_box (0, 0) ⟨⟨le_rfl, C.δ_pos.le⟩, ⟨le_rfl, C.δ_pos.le⟩⟩).tendsto.comp
        (hnhds_p 0 ⟨le_rfl, hδ₁_pos.le⟩)
      rw [← hr0_sq] at h
      exact h.congr fun p => ((hG_ent p 0).1).symm
    G0_lim_11_R := by
      have h := (ha00_cont_box (0, 0) ⟨⟨le_rfl, C.δ_pos.le⟩, ⟨le_rfl, C.δ_pos.le⟩⟩).tendsto.comp
        (hnhds_p 0 ⟨le_rfl, hδ₁_pos.le⟩)
      rw [ha00_0] at h
      have h1 : (1 : ℝ) = 1 ^ 2 := by norm_num
      rw [h1] at h
      refine h.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with p (hp : 0 < p)
      dsimp only [Function.comp_apply]
      rw [(hG_ent p 0).2.2.2.1]; field_simp [hp.ne']
    G0_lim_01_R := by
      have h := (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).mul
        ((ha02_cont_box (0, 0) ⟨⟨le_rfl, C.δ_pos.le⟩, ⟨le_rfl, C.δ_pos.le⟩⟩).tendsto.comp
          (hnhds_p 0 ⟨le_rfl, hδ₁_pos.le⟩))
      rw [zero_mul] at h
      refine h.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with p (hp : 0 < p)
      dsimp only [Function.comp_apply, id_eq]
      rw [(hG_ent p 0).2.1]; field_simp [hp.ne']
    qpp_L := fun q => C.q (0, q) 0 0
    qqq_L := fun q => C.q (0, q) 1 1
    qpp_R := fun p => C.q (p, 0) 0 0
    qqq_R := fun p => C.q (p, 0) 1 1
    qpp_L_pos := fun q hq => (C.q_posDef (0, q) (hbox1_sub ⟨⟨le_rfl, hδ₁_pos.le⟩, hq⟩)).pos00
    qqq_L_pos := fun q hq => (C.q_posDef (0, q) (hbox1_sub ⟨⟨le_rfl, hδ₁_pos.le⟩, hq⟩)).pos11
    qpp_R_pos := fun p hp => (C.q_posDef (p, 0) (hbox1_sub ⟨hp, ⟨le_rfl, hδ₁_pos.le⟩⟩)).pos00
    qqq_R_pos := fun p hp => (C.q_posDef (p, 0) (hbox1_sub ⟨hp, ⟨le_rfl, hδ₁_pos.le⟩⟩)).pos11
    qpp_L_cont := ((C.q_sm 0 0).continuousOn.mono C.box_sub).comp
      (continuous_const.prodMk continuous_id).continuousOn
      (fun q hq => hbox1_sub ⟨⟨le_rfl, hδ₁_pos.le⟩, hq⟩)
    qqq_L_cont := ((C.q_sm 1 1).continuousOn.mono C.box_sub).comp
      (continuous_const.prodMk continuous_id).continuousOn
      (fun q hq => hbox1_sub ⟨⟨le_rfl, hδ₁_pos.le⟩, hq⟩)
    qpp_R_cont := ((C.q_sm 0 0).continuousOn.mono C.box_sub).comp
      (continuous_id.prodMk continuous_const).continuousOn
      (fun p hp => hbox1_sub ⟨hp, ⟨le_rfl, hδ₁_pos.le⟩⟩)
    qqq_R_cont := ((C.q_sm 1 1).continuousOn.mono C.box_sub).comp
      (continuous_id.prodMk continuous_const).continuousOn
      (fun p hp => hbox1_sub ⟨hp, ⟨le_rfl, hδ₁_pos.le⟩⟩)
    hodge_ratio_L := by
      have h1 := ((C.q_sm 1 1).continuousOn.mono C.box_sub (0, 0)
        ⟨⟨le_rfl, C.δ_pos.le⟩, ⟨le_rfl, C.δ_pos.le⟩⟩).tendsto.comp (hnhds_q 0 ⟨le_rfl, hδ₁_pos.le⟩)
      have h0 := ((C.q_sm 0 0).continuousOn.mono C.box_sub (0, 0)
        ⟨⟨le_rfl, C.δ_pos.le⟩, ⟨le_rfl, C.δ_pos.le⟩⟩).tendsto.comp (hnhds_q 0 ⟨le_rfl, hδ₁_pos.le⟩)
      rw [hq11_0] at h1; rw [hq00_0] at h0
      have h := h1.div h0 one_ne_zero
      rw [div_one] at h
      exact h.congr fun _ => rfl
    hodge_ratio_R := by
      have h0 := ((C.q_sm 0 0).continuousOn.mono C.box_sub (0, 0)
        ⟨⟨le_rfl, C.δ_pos.le⟩, ⟨le_rfl, C.δ_pos.le⟩⟩).tendsto.comp (hnhds_p 0 ⟨le_rfl, hδ₁_pos.le⟩)
      have h1 := ((C.q_sm 1 1).continuousOn.mono C.box_sub (0, 0)
        ⟨⟨le_rfl, C.δ_pos.le⟩, ⟨le_rfl, C.δ_pos.le⟩⟩).tendsto.comp (hnhds_p 0 ⟨le_rfl, hδ₁_pos.le⟩)
      rw [hq00_0] at h0; rw [hq11_0] at h1
      have h := h0.div h1 one_ne_zero
      rw [div_one] at h
      exact h.congr fun _ => rfl
    gram_eq_left := fun q hq => by
      dsimp only
      have hx_eq : x0 - ∫ s in (0 : ℝ)..q,
          Real.sqrt (C.q (0, s) 1 1 / C.q (0, s) 0 0) *
            (2 * Real.sqrt (C.a00 (0, s) * (permCornerGram C 0 s 0 2 ^ 2 -
              permCornerGram C 0 s 0 0 * permCornerGram C 0 s 2 2))) =
          C.x (0, q) := by
        rw [C.x_on_u_zero ⟨hq.1.le, le_trans hq.2 hδ₁_lt.le⟩]
        have hneg : (∫ s in (0 : ℝ)..q,
            C.sgn * (Real.sqrt (C.q (0, s) 1 1 / C.q (0, s) 0 0) * (s * C.hArea (0, s)))) =
            -(∫ s in (0 : ℝ)..q,
              Real.sqrt (C.q (0, s) 1 1 / C.q (0, s) 0 0) * (s * C.hArea (0, s))) := by
          rw [hC_sgn, ← intervalIntegral.integral_neg]
          refine intervalIntegral.integral_congr fun s _ => by ring
        rw [hneg, sub_eq_add_neg]
        congr 2
        refine intervalIntegral.integral_congr fun s hs => ?_
        rw [uIcc_of_le hq.1.le] at hs
        congr 1
        have hrad_eq : C.a00 (0, s) * (permCornerGram C 0 s 0 2 ^ 2 -
            permCornerGram C 0 s 0 0 * permCornerGram C 0 s 2 2) =
            s ^ 2 * (-C.D_in (0, s)) := by
          rw [(hG_ent 0 s).1, (hG_ent 0 s).2.2.1, (hG_ent 0 s).2.2.2.2.2]
          unfold CornerSliceModel.D_in scaledCornerInnerDet; ring
        rw [hrad_eq, Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs.1]
        unfold CornerSliceModel.hArea; ring
      rw [hx_eq]
      have hlt := hxL_lt q ⟨hq.1, le_trans hq.2 hδ₁_lt.le⟩
      have hbd := hx_near_bd (0, q) ⟨⟨le_rfl, hδ₁_pos.le⟩, Ioc_subset_Icc_self hq⟩
      have hcont_q : ContinuousAt w.g (0, C.x (0, q)) :=
        hopen_cont (C.x (0, q)) hlt.ne hbd
      rw [C.axis_metric_on_u_zero ⟨hq.1, lt_of_le_of_lt hq.2 hδ₁_lt⟩ hcont_q]
      have hquad_pm : rotation uR ⬝ᵥ (C.Pᵀ * C.M (0, q) * C.P) *ᵥ rotation uR =
          rotation w1' ⬝ᵥ (C.Pᵀ * C.M (0, q) * C.P) *ᵥ rotation w1' := by
        rcases hw1'_pm with h | h
        · rw [h]
        · have hu : rotation uR = -rotation w1' := by rw [h, neg_neg]
          rw [hu, Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg]
      rw [hquad_pm, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hP_w1',
        Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, hP_w1']
      rw [(hG_ent 0 q).2.2.2.2.2]
      simp [CornerSliceModel.M, scaledCornerMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    gram_eq_right := fun p hp => by
      dsimp only
      have hx_eq : x0 + ∫ s in (0 : ℝ)..p,
          Real.sqrt (C.q (s, 0) 0 0 / C.q (s, 0) 1 1) *
            (2 * Real.sqrt (C.a11 (s, 0) * (permCornerGram C s 0 0 1 ^ 2 -
              permCornerGram C s 0 0 0 * permCornerGram C s 0 1 1))) =
          C.x (p, 0) := by
        rw [C.x_on_v_zero ⟨hp.1.le, le_trans hp.2 hδ₁_lt.le⟩]
        have hneg : (∫ s in (0 : ℝ)..p,
            C.sgn * (Real.sqrt (C.q (s, 0) 0 0 / C.q (s, 0) 1 1) * (s * C.hArea (s, 0)))) =
            -(∫ s in (0 : ℝ)..p,
              Real.sqrt (C.q (s, 0) 0 0 / C.q (s, 0) 1 1) * (s * C.hArea (s, 0))) := by
          rw [hC_sgn, ← intervalIntegral.integral_neg]
          refine intervalIntegral.integral_congr fun s _ => by ring
        rw [hneg, sub_neg_eq_add]
        congr 1
        refine intervalIntegral.integral_congr fun s hs => ?_
        rw [uIcc_of_le hp.1.le] at hs
        congr 1
        have hrad_eq : C.a11 (s, 0) * (permCornerGram C s 0 0 1 ^ 2 -
            permCornerGram C s 0 0 0 * permCornerGram C s 0 1 1) =
            s ^ 2 * (-C.D_in (s, 0)) := by
          rw [(hG_ent s 0).1, (hG_ent s 0).2.1, (hG_ent s 0).2.2.2.1]
          unfold CornerSliceModel.D_in scaledCornerInnerDet; ring
        rw [hrad_eq, Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs.1]
        unfold CornerSliceModel.hArea; ring
      rw [hx_eq]
      have hgt := hxR_gt p ⟨hp.1, le_trans hp.2 hδ₁_lt.le⟩
      have hbd := hx_near_bd (p, 0) ⟨Ioc_subset_Icc_self hp, ⟨le_rfl, hδ₁_pos.le⟩⟩
      have hcont_p : ContinuousAt w.g (0, C.x (p, 0)) :=
        hopen_cont (C.x (p, 0)) hgt.ne' hbd
      rw [C.axis_metric_on_v_zero ⟨hp.1, lt_of_le_of_lt hp.2 hδ₁_lt⟩ hcont_p]
      have hquad_pm : rotation uL ⬝ᵥ (C.Pᵀ * C.M (p, 0) * C.P) *ᵥ rotation uL =
          rotation w0' ⬝ᵥ (C.Pᵀ * C.M (p, 0) * C.P) *ᵥ rotation w0' := by
        rcases hw0'_pm with h | h
        · rw [h]
        · have hu : rotation uL = -rotation w0' := by rw [h, neg_neg]
          rw [hu, Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg]
      rw [hquad_pm, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hP_w0',
        Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, hP_w0']
      rw [(hG_ent p 0).2.2.2.1]
      simp [CornerSliceModel.M, scaledCornerMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three] }

/-- Simultaneous corner regularity, left/right smooth periods (`a = b = 1`), and closed half-disk
current bound at any non-horizon site `i ∈ (c2.e.chain d).sites.erase c2.e.h`. -/
theorem smooth_corner_package_at_site (S : SmoothVacuumBlackHoleExterior)
    (c1 : OrbitManifoldData S) (c2 : GlobalWeylMapData S c1)
    (d : End) {i : ℝ} (hi : i ∈ (c2.e.chain d).sites.erase c2.e.h) :
    let x0 := d.height c2.e.h i
    Corner c2.w x0 (lapse c2.w x0) ∧
    period c2.w c2.e .left x0 1 1 ∧
    period c2.w c2.e .right x0 1 1 ∧
    ∃ r M : ℝ, 0 < r ∧ ∀ p : Plane, 0 ≤ p.1 → rad x0 p < r →
      ‖c2.w.U p‖ ≤ M ∧ ‖c2.w.V p‖ ≤ M := by
  intro x0
  obtain ⟨p₀, hp₀_corner, horb0⟩ := c2.corners_correspondence d i hi
  have hchart_ex : ∃ v0 v1 : ℤ × ℤ, Nonempty (AxisCornerBochnerChart S p₀ v0 v1) := by
    rcases c1.corners_cover p₀ hp₀_corner with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨_, _, ⟨c1.cornerLeftChart k⟩⟩
    · exact ⟨_, _, ⟨c1.cornerRightChart k⟩⟩
  obtain ⟨v0_raw, v1_raw, ⟨B⟩⟩ := hchart_ex
  obtain ⟨w0, w1, C, hw0_gcd, hw1_gcd, hw_unim, hC_sgn, hC_P, ha00_0, ha11_0, ha22_0_neg,
    hq00_0, hq11_0, hg0⟩ := cornerSliceModel_of_bochnerChart S c1 c2 B horb0
  obtain ⟨uL, uR, ε_ep, hε_ep_pos, huL_gcd, huR_gcd, hfaceL, hfaceR, hL_ep, hR_ep⟩ :=
    nonhorizon_site_local_faces S c1 c2 d hi
  have hopen_cont : ∀ z : ℝ, z ≠ x0 → |z - x0| < ε_ep → ContinuousAt c2.w.g (0, z) := by
    intro z hzne hdist
    have hnot : z ∉ c2.e.endpoints := by
      rcases lt_or_gt_of_ne hzne with hlt | hgt
      · exact (hL_ep z ⟨by rw [abs_of_neg (sub_neg.mpr hlt)] at hdist; linarith, hlt⟩).1
      · exact (hR_ep z ⟨hgt, by rw [abs_of_pos (sub_pos.mpr hgt)] at hdist; linarith⟩).1
    exact (WeylMap.simpleKernel_of_rodFactorization (c2.openRods z hnot)).continuous
  have hmetric_cont : ContinuousAt (fun z => c2.w.g (0, z)) x0 :=
    C.axis_continuousAt_of_open_cont hg0 ⟨ε_ep, hε_ep_pos, hopen_cont⟩
  have hcur_bd : ∃ r M : ℝ, 0 < r ∧ ∀ p : Plane, 0 ≤ p.1 → rad x0 p < r →
      ‖c2.w.U p‖ ≤ M ∧ ‖c2.w.V p‖ ≤ M := by
    obtain ⟨r0, M0, hr0, hopen_bd⟩ := C.halfDisk_currentBound (fun q hq => c2.chart.gram q hq)
    exact currentBound_closed_halfDisk_of_open c2.chart hr0 hopen_bd
  have hFL_pos : ∀ s ∈ Ioo 0 C.δ,
      0 < Real.sqrt (C.q (0, s) 1 1 / C.q (0, s) 0 0) * (s * C.hArea (0, s)) := by
    intro s hs
    have hmem : ((0, s) : Plane) ∈ C.box := ⟨⟨le_rfl, C.δ_pos.le⟩, Ioo_subset_Icc_self hs⟩
    have hQ := C.q_posDef (0, s) hmem
    have hq_pos : 0 < C.q (0, s) 1 1 / C.q (0, s) 0 0 := div_pos hQ.pos11 hQ.pos00
    exact mul_pos (Real.sqrt_pos.mpr hq_pos) (mul_pos hs.1 (C.hArea_pos hmem))
  have hFR_pos : ∀ s ∈ Ioo 0 C.δ,
      0 < Real.sqrt (C.q (s, 0) 0 0 / C.q (s, 0) 1 1) * (s * C.hArea (s, 0)) := by
    intro s hs
    have hmem : ((s, 0) : Plane) ∈ C.box := ⟨Ioo_subset_Icc_self hs, ⟨le_rfl, C.δ_pos.le⟩⟩
    have hQ := C.q_posDef (s, 0) hmem
    have hq_pos : 0 < C.q (s, 0) 0 0 / C.q (s, 0) 1 1 := div_pos hQ.pos00 hQ.pos11
    exact mul_pos (Real.sqrt_pos.mpr hq_pos) (mul_pos hs.1 (C.hArea_pos hmem))
  have hxL_lt : ∀ q ∈ Ioc 0 C.δ, C.x (0, q) < x0 := by
    intro q hq
    rw [C.x_on_u_zero (Ioc_subset_Icc_self hq)]
    have hneg : (∫ s in (0 : ℝ)..q,
        C.sgn * (Real.sqrt (C.q (0, s) 1 1 / C.q (0, s) 0 0) * (s * C.hArea (0, s)))) =
        -(∫ s in (0 : ℝ)..q,
          Real.sqrt (C.q (0, s) 1 1 / C.q (0, s) 0 0) * (s * C.hArea (0, s))) := by
      rw [hC_sgn, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun s _ => by ring
    rw [hneg]
    have hcont_f : ContinuousOn
        (fun s => Real.sqrt (C.q (0, s) 1 1 / C.q (0, s) 0 0) * (s * C.hArea (0, s))) (Icc 0 q) := by
      have h1 : ContinuousOn (fun s => hodgeStar C.q C.y (0, s) 1) (Icc 0 q) :=
        (C.hodgeStar_y_contOn 1).comp (continuous_const.prodMk continuous_id).continuousOn
          (fun s hs => ⟨⟨le_rfl, C.δ_pos.le⟩, ⟨hs.1, le_trans hs.2 hq.2⟩⟩)
      exact h1.congr fun s hs => (C.hodgeStar_on_u_zero ⟨hs.1, le_trans hs.2 hq.2⟩).symm
    have hint_pos : 0 < ∫ s in (0 : ℝ)..q,
        Real.sqrt (C.q (0, s) 1 1 / C.q (0, s) 0 0) * (s * C.hArea (0, s)) :=
      intervalIntegral.integral_pos hq.1 hcont_f
        (fun s hs => mul_nonneg (Real.sqrt_nonneg _)
          (mul_nonneg hs.1.le (C.hArea_pos ⟨⟨le_rfl, C.δ_pos.le⟩, ⟨hs.1.le, le_trans hs.2 hq.2⟩⟩).le))
        ⟨q / 2, ⟨(half_pos hq.1).le, (half_lt_self hq.1).le⟩,
          hFL_pos (q / 2) ⟨half_pos hq.1, lt_of_lt_of_le (half_lt_self hq.1) hq.2⟩⟩
    linarith
  have hxR_gt : ∀ p ∈ Ioc 0 C.δ, x0 < C.x (p, 0) := by
    intro p hp
    rw [C.x_on_v_zero (Ioc_subset_Icc_self hp)]
    have hneg : (∫ s in (0 : ℝ)..p,
        C.sgn * (Real.sqrt (C.q (s, 0) 0 0 / C.q (s, 0) 1 1) * (s * C.hArea (s, 0)))) =
        -(∫ s in (0 : ℝ)..p,
          Real.sqrt (C.q (s, 0) 0 0 / C.q (s, 0) 1 1) * (s * C.hArea (s, 0))) := by
      rw [hC_sgn, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun s _ => by ring
    rw [hneg]
    have hcont_f : ContinuousOn
        (fun s => Real.sqrt (C.q (s, 0) 0 0 / C.q (s, 0) 1 1) * (s * C.hArea (s, 0))) (Icc 0 p) := by
      have h1 : ContinuousOn (fun s => -hodgeStar C.q C.y (s, 0) 0) (Icc 0 p) :=
        ((C.hodgeStar_y_contOn 0).neg).comp (continuous_id.prodMk continuous_const).continuousOn
          (fun s hs => ⟨⟨hs.1, le_trans hs.2 hp.2⟩, ⟨le_rfl, C.δ_pos.le⟩⟩)
      exact h1.congr fun s hs => by
        dsimp only; rw [C.hodgeStar_on_v_zero ⟨hs.1, le_trans hs.2 hp.2⟩, neg_neg]
    have hint_pos : 0 < ∫ s in (0 : ℝ)..p,
        Real.sqrt (C.q (s, 0) 0 0 / C.q (s, 0) 1 1) * (s * C.hArea (s, 0)) :=
      intervalIntegral.integral_pos hp.1 hcont_f
        (fun s hs => mul_nonneg (Real.sqrt_nonneg _)
          (mul_nonneg hs.1.le (C.hArea_pos ⟨⟨hs.1.le, le_trans hs.2 hp.2⟩, ⟨le_rfl, C.δ_pos.le⟩⟩).le))
        ⟨p / 2, ⟨(half_pos hp.1).le, (half_lt_self hp.1).le⟩,
          hFR_pos (p / 2) ⟨half_pos hp.1, lt_of_lt_of_le (half_lt_self hp.1) hp.2⟩⟩
    linarith
  have hx_near : ∃ δ₁ : ℝ, 0 < δ₁ ∧ δ₁ < C.δ ∧
      ∀ z ∈ Icc 0 δ₁ ×ˢ Icc 0 δ₁, |C.x z - x0| < ε_ep := by
    have hcont0 := C.x_cont (0, 0) ⟨⟨le_rfl, C.δ_pos.le⟩, ⟨le_rfl, C.δ_pos.le⟩⟩
    rw [ContinuousWithinAt, C.x_zero] at hcont0
    have hev := hcont0.eventually (Metric.ball_mem_nhds x0 hε_ep_pos)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨r, hr_pos, hr⟩ := hev
    let δ₁ : ℝ := min (C.δ / 2) (r / 2)
    refine ⟨δ₁, lt_min (half_pos C.δ_pos) (half_pos hr_pos),
      lt_of_le_of_lt (min_le_left _ _) (half_lt_self C.δ_pos), fun z hz => ?_⟩
    have hdist : dist z (0, 0) < r := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero,
        abs_of_nonneg hz.1.1, abs_of_nonneg hz.2.1]
      exact max_lt (lt_of_le_of_lt hz.1.2 (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr_pos)))
        (lt_of_le_of_lt hz.2.2 (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr_pos)))
    have hbox_z : z ∈ C.box :=
      ⟨⟨hz.1.1, le_trans hz.1.2 (le_trans (min_le_left _ _) (half_lt_self C.δ_pos).le)⟩,
       ⟨hz.2.1, le_trans hz.2.2 (le_trans (min_le_left _ _) (half_lt_self C.δ_pos).le)⟩⟩
    simpa [Real.dist_eq] using hr hdist hbox_z
  obtain ⟨δ₁, hδ₁_pos, hδ₁_lt, hx_near_bd⟩ := hx_near
  let w0' : ℤ × ℤ := matActZ c2.basis w0
  let w1' : ℤ × ℤ := matActZ c2.basis w1
  obtain ⟨hKB_w0, hw0'_gcd⟩ := matActZ_props c2.basis_std_or_swap w0
  obtain ⟨hKB_w1, hw1'_gcd⟩ := matActZ_props c2.basis_std_or_swap w1
  rw [hw0_gcd] at hw0'_gcd
  rw [hw1_gcd] at hw1'_gcd
  obtain ⟨hQinv_mul, _, _⟩ := adaptedCornerMat_mul_inv w0 w1 hw_unim
  obtain ⟨hQ_e0, hQ_e1, _⟩ := adaptedCornerMat_mulVec w0 w1
  have hP_w0' : C.P *ᵥ rotation w0' = ![1, 0, 0] := by
    rw [hC_P, ← Matrix.mulVec_mulVec, hKB_w0, ← hQ_e0, Matrix.mulVec_mulVec, hQinv_mul, Matrix.one_mulVec]
  have hP_w1' : C.P *ᵥ rotation w1' = ![0, 1, 0] := by
    rw [hC_P, ← Matrix.mulVec_mulVec, hKB_w1, ← hQ_e1, Matrix.mulVec_mulVec, hQinv_mul, Matrix.one_mulVec]
  have hL_pt : C.x (0, δ₁) ∈ Ioo (x0 - ε_ep) x0 := by
    have hlt := hxL_lt δ₁ ⟨hδ₁_pos, hδ₁_lt.le⟩
    have hbd := hx_near_bd (0, δ₁) ⟨⟨le_rfl, hδ₁_pos.le⟩, ⟨hδ₁_pos.le, le_rfl⟩⟩
    rw [abs_of_neg (sub_neg.mpr hlt)] at hbd
    exact ⟨by linarith, hlt⟩
  have hR_pt : C.x (δ₁, 0) ∈ Ioo x0 (x0 + ε_ep) := by
    have hgt := hxR_gt δ₁ ⟨hδ₁_pos, hδ₁_lt.le⟩
    have hbd := hx_near_bd (δ₁, 0) ⟨⟨hδ₁_pos.le, le_rfl⟩, ⟨le_rfl, hδ₁_pos.le⟩⟩
    rw [abs_of_pos (sub_pos.mpr hgt)] at hbd
    exact ⟨hgt, by linarith⟩
  have hw0'_pm : rotation w0' = rotation uL ∨ rotation w0' = -rotation uL := by
    obtain ⟨hnot, hn_eq⟩ := hL_ep (C.x (0, δ₁)) hL_pt
    have hsk := WeylMap.simpleKernel_of_rodFactorization (c2.openRods (C.x (0, δ₁)) hnot)
    rw [hn_eq] at hsk
    have hg_eq := C.axis_metric_on_u_zero ⟨hδ₁_pos, hδ₁_lt⟩ hsk.continuous
    have hker0 : c2.w.g (0, C.x (0, δ₁)) *ᵥ rotation w0' = 0 := by
      rw [hg_eq, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hP_w0']
      have hM0 : C.M (0, δ₁) *ᵥ ![1, 0, 0] = 0 := by
        ext k; fin_cases k <;>
          simp [CornerSliceModel.M, scaledCornerMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      rw [hM0, Matrix.mulVec_zero]
    obtain ⟨c, hc⟩ := eq_smul_of_simpleKernel hsk hker0
    rcases primitive_collinear_eq_pm hw0'_gcd huL_gcd hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; dsimp only [w0']; ext k; fin_cases k
      · simp [rotation]
      · simp [rotation, h1]
      · simp [rotation, h2]
    · right; dsimp only [w0']; ext k; fin_cases k
      · simp [rotation]
      · simp [rotation, h1]
      · simp [rotation, h2]
  have hw1'_pm : rotation w1' = rotation uR ∨ rotation w1' = -rotation uR := by
    obtain ⟨hnot, hn_eq⟩ := hR_ep (C.x (δ₁, 0)) hR_pt
    have hsk := WeylMap.simpleKernel_of_rodFactorization (c2.openRods (C.x (δ₁, 0)) hnot)
    rw [hn_eq] at hsk
    have hg_eq := C.axis_metric_on_v_zero ⟨hδ₁_pos, hδ₁_lt⟩ hsk.continuous
    have hker1 : c2.w.g (0, C.x (δ₁, 0)) *ᵥ rotation w1' = 0 := by
      rw [hg_eq, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hP_w1']
      have hM1 : C.M (δ₁, 0) *ᵥ ![0, 1, 0] = 0 := by
        ext k; fin_cases k <;>
          simp [CornerSliceModel.M, scaledCornerMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      rw [hM1, Matrix.mulVec_zero]
    obtain ⟨c, hc⟩ := eq_smul_of_simpleKernel hsk hker1
    rcases primitive_collinear_eq_pm hw1'_gcd huR_gcd hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; dsimp only [w1']; ext k; fin_cases k
      · simp [rotation]
      · simp [rotation, h1]
      · simp [rotation, h2]
    · right; dsimp only [w1']; ext k; fin_cases k
      · simp [rotation]
      · simp [rotation, h1]
      · simp [rotation, h2]
  have hdet_uLR_sq : (detZ uL uR) ^ 2 = 1 := by
    have hw_sq_Z : (detZ w0 w1) ^ 2 = 1 := by
      have h := Int.natAbs_eq (detZ w0 w1); rw [hw_unim] at h
      rcases h with h1 | h1 <;> simp [h1]
    have hw'_sq : (detZ w0' w1') ^ 2 = 1 := by
      rw [detZ_matActZ_sq c2.basis_std_or_swap, hw_sq_Z]
    have h0_eq : (w0'.1 = uL.1 ∧ w0'.2 = uL.2) ∨ (w0'.1 = -uL.1 ∧ w0'.2 = -uL.2) := by
      rcases hw0'_pm with h | h
      · left
        have h1 : (w0'.1 : ℝ) = uL.1 := by simpa [rotation] using congrFun h 1
        have h2 : (w0'.2 : ℝ) = uL.2 := by simpa [rotation] using congrFun h 2
        exact ⟨Int.cast_injective h1, Int.cast_injective h2⟩
      · right
        have h1 : (w0'.1 : ℝ) = -(uL.1 : ℝ) := by simpa [rotation] using congrFun h 1
        have h2 : (w0'.2 : ℝ) = -(uL.2 : ℝ) := by simpa [rotation] using congrFun h 2
        exact ⟨Int.cast_injective (by push_cast; exact h1),
               Int.cast_injective (by push_cast; exact h2)⟩
    have h1_eq : (w1'.1 = uR.1 ∧ w1'.2 = uR.2) ∨ (w1'.1 = -uR.1 ∧ w1'.2 = -uR.2) := by
      rcases hw1'_pm with h | h
      · left
        have h1 : (w1'.1 : ℝ) = uR.1 := by simpa [rotation] using congrFun h 1
        have h2 : (w1'.2 : ℝ) = uR.2 := by simpa [rotation] using congrFun h 2
        exact ⟨Int.cast_injective h1, Int.cast_injective h2⟩
      · right
        have h1 : (w1'.1 : ℝ) = -(uR.1 : ℝ) := by simpa [rotation] using congrFun h 1
        have h2 : (w1'.2 : ℝ) = -(uR.2 : ℝ) := by simpa [rotation] using congrFun h 2
        exact ⟨Int.cast_injective (by push_cast; exact h1),
               Int.cast_injective (by push_cast; exact h2)⟩
    rcases h0_eq with ⟨h01, h02⟩ | ⟨h01, h02⟩ <;> rcases h1_eq with ⟨h11, h12⟩ | ⟨h11, h12⟩
    · have : detZ w0' w1' = detZ uL uR := by unfold detZ; rw [h01, h02, h11, h12]
      rwa [← this]
    · have : detZ w0' w1' = -detZ uL uR := by unfold detZ; rw [h01, h02, h11, h12]; ring
      rw [this, neg_sq] at hw'_sq; exact hw'_sq
    · have : detZ w0' w1' = -detZ uL uR := by unfold detZ; rw [h01, h02, h11, h12]; ring
      rw [this, neg_sq] at hw'_sq; exact hw'_sq
    · have : detZ w0' w1' = detZ uL uR := by unfold detZ; rw [h01, h02, h11, h12]; ring
      rwa [← this]
  let r0 : ℝ := Real.sqrt (-C.a22 (0, 0))
  have hr0_pos : 0 < r0 := Real.sqrt_pos.mpr (neg_pos.mpr ha22_0_neg)
  have hr0_sq : -(r0 ^ 2) = C.a22 (0, 0) := by
    rw [Real.sq_sqrt (neg_nonneg.mpr ha22_0_neg.le)]; ring
  have hmetric_at : c2.w.g (0, x0) = -(r0 ^ 2) • Matrix.vecMulVec time time := by
    rw [hg0, hr0_sq]
    have hM00 : C.M (0, 0) = C.a22 (0, 0) • Matrix.vecMulVec (![0, 0, 1] : Vec) (![0, 0, 1] : Vec) := by
      ext a b; fin_cases a <;> fin_cases b <;>
        simp [CornerSliceModel.M, scaledCornerMat]
    have hPt_e2 : C.Pᵀ *ᵥ (![0, 0, 1] : Vec) = time := by
      rw [hC_P, Matrix.transpose_mul, ← Matrix.mulVec_mulVec, adaptedCornerMatInv_row2]
      have hK_sym := (killingBasisMatrix_props c2.basis_std_or_swap).1
      rw [hK_sym]
      ext k; fin_cases k <;>
        simp [killingBasisMatrix, time, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    rw [hM00, Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    ext a b
    have h1 : ((C.Pᵀ * Matrix.vecMulVec (![0, 0, 1] : Vec) (![0, 0, 1] : Vec) * C.P) : Mat) a b =
        (C.Pᵀ *ᵥ (![0, 0, 1] : Vec)) a * (C.Pᵀ *ᵥ (![0, 0, 1] : Vec)) b := by
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_three]
    rw [h1, hPt_e2, Matrix.vecMulVec_apply]
  let GCD : GeodesicCornerData c2.w c2.e x0 r0 1 1 :=
    geodesicCornerData_of_sliceModel hC_sgn ha00_0 ha11_0 hq00_0 hq11_0 hr0_pos hr0_sq
      hδ₁_pos hδ₁_lt hfaceL hfaceR hmetric_at hmetric_cont hopen_cont
      hxL_lt hxR_gt hx_near_bd hP_w0' hP_w1' hw0'_pm hw1'_pm hdet_uLR_sq
  obtain ⟨hcor, hperL, hperR⟩ := GCD.smooth_corner_and_periods
  exact ⟨hcor, hperL, hperR, hcur_bd⟩

/-! ## 6. Exported Seam C3 Fields (`fixed`, `outer`, `first`, `next`, `away_currentBound`) -/

theorem smooth_corners_fixed (S : SmoothVacuumBlackHoleExterior)
    (c1 : OrbitManifoldData S) (c2 : GlobalWeylMapData S c1) :
    ∀ d : End, ∀ i ∈ (c2.e.chain d).sites.erase c2.e.h,
      Corner c2.w (d.height c2.e.h i) (lapse c2.w (d.height c2.e.h i)) :=
  fun d _ hi => (smooth_corner_package_at_site S c1 c2 d hi).1

theorem smooth_corners_outer (S : SmoothVacuumBlackHoleExterior)
    (c1 : OrbitManifoldData S) (c2 : GlobalWeylMapData S c1) :
    ∀ d : End, c2.e.h < (c2.e.chain d).tip →
      period c2.w c2.e d (d.height c2.e.h (c2.e.chain d).tip) 1 (c2.e.angles d).first := by
  intro d hlt
  have hi : (c2.e.chain d).tip ∈ (c2.e.chain d).sites.erase c2.e.h :=
    Finset.mem_erase.mpr ⟨hlt.ne', c2.ends_last d⟩
  have hpkg := smooth_corner_package_at_site S c1 c2 d hi
  rw [c2.angles_smooth d]
  change period c2.w c2.e d (d.height c2.e.h (c2.e.chain d).tip) 1 1
  cases d
  · exact hpkg.2.1
  · exact hpkg.2.2.1

theorem smooth_corners_first (S : SmoothVacuumBlackHoleExterior)
    (c1 : OrbitManifoldData S) (c2 : GlobalWeylMapData S c1) :
    c2.e.h < c2.e.left.tip →
      period c2.w c2.e .right (c2.e.h - c2.e.left.tip) (c2.e.angles .left).first 1 := by
  intro hlt
  have hi : c2.e.left.tip ∈ (c2.e.chain .left).sites.erase c2.e.h :=
    Finset.mem_erase.mpr ⟨hlt.ne', c2.ends_last .left⟩
  have hpkg := smooth_corner_package_at_site S c1 c2 .left hi
  rw [c2.angles_smooth .left]
  exact hpkg.2.2.1

theorem smooth_corners_next (S : SmoothVacuumBlackHoleExterior)
    (c1 : OrbitManifoldData S) (c2 : GlobalWeylMapData S c1) :
    ∀ t ∈ c2.e.left.sites, c2.e.h < t → adjacent c2.e.left.sites t c2.e.left.tip →
      period c2.w c2.e .left (c2.e.h - t) (c2.e.angles .left).first (c2.e.angles .left).next := by
  intro t ht hlt _
  have hi : t ∈ (c2.e.chain .left).sites.erase c2.e.h :=
    Finset.mem_erase.mpr ⟨hlt.ne', ht⟩
  have hpkg := smooth_corner_package_at_site S c1 c2 .left hi
  rw [c2.angles_smooth .left]
  exact hpkg.2.1

/-- Closed half-disk current bound around every non-horizon endpoint `x0 ∈ c2.e.endpoints`
(`x0 ≠ 0` and `x0 ≠ c2.e.h`), shared by `away_currentBound` and `nondeg_currentBound`. -/
theorem nonhorizon_endpoint_currentBound (S : SmoothVacuumBlackHoleExterior)
    (c1 : OrbitManifoldData S) (c2 : GlobalWeylMapData S c1)
    {x0 : ℝ} (hx0 : x0 ∈ c2.e.endpoints) (hne0 : x0 ≠ 0) (hneh : x0 ≠ c2.e.h) :
    ∃ r M : ℝ, 0 < r ∧ ∀ p : Plane, 0 ≤ p.1 → rad x0 p < r →
      ‖c2.w.U p‖ ≤ M ∧ ‖c2.w.V p‖ ≤ M := by
  unfold Pattern.endpoints at hx0
  rcases Finset.mem_union.mp hx0 with hR | hL
  · have hi : x0 ∈ (c2.e.chain .right).sites.erase c2.e.h :=
      Finset.mem_erase.mpr ⟨hneh, hR⟩
    exact (smooth_corner_package_at_site S c1 c2 .right hi).2.2.2
  · obtain ⟨i, hi_mem, hi_eq⟩ := Finset.mem_image.mp hL
    have hi_ne : i ≠ c2.e.h := by intro h; rw [h, sub_self] at hi_eq; exact hne0 hi_eq.symm
    have hi : i ∈ (c2.e.chain .left).sites.erase c2.e.h :=
      Finset.mem_erase.mpr ⟨hi_ne, hi_mem⟩
    have hpkg := (smooth_corner_package_at_site S c1 c2 .left hi).2.2.2
    simpa [End.height, hi_eq] using hpkg

/-- Unconditional away-from-horizon current bound (`InfinityAndCornersData.away_currentBound`). -/
theorem away_currentBound_of_data (S : SmoothVacuumBlackHoleExterior)
    (c1 : OrbitManifoldData S) (c2 : GlobalWeylMapData S c1) :
    ∀ r_ext : ℝ, 0 < r_ext → ∀ C : ℝ, ∃ M : ℝ,
      ∀ p : Plane, 0 ≤ p.1 → p.1 ≤ C → |p.2| ≤ C →
        (∀ x_H ∈ Set.Icc 0 c2.e.h, r_ext < rad x_H p) →
        ‖c2.w.U p‖ ≤ M ∧ ‖c2.w.V p‖ ≤ M := by
  intro r_ext hr_ext C
  let K : Set Plane :=
    {p : Plane | 0 ≤ p.1 ∧ p.1 ≤ C ∧ |p.2| ≤ C ∧ ∀ x_H ∈ Icc 0 c2.e.h, r_ext ≤ rad x_H p}
  have hK_closed : IsClosed K := by
    have h1 : IsClosed {p : Plane | (0 : ℝ) ≤ p.1} := isClosed_le continuous_const continuous_fst
    have h2 : IsClosed {p : Plane | p.1 ≤ C} := isClosed_le continuous_fst continuous_const
    have h3 : IsClosed {p : Plane | |p.2| ≤ C} := isClosed_le continuous_snd.abs continuous_const
    have h4 : IsClosed (⋂ x_H ∈ Icc 0 c2.e.h, {p : Plane | r_ext ≤ rad x_H p}) := by
      refine isClosed_biInter fun x_H _ => ?_
      have hrad_cont : Continuous (rad x_H) := by
        unfold rad; fun_prop
      exact isClosed_le continuous_const hrad_cont
    have hK_eq : K = {p : Plane | (0 : ℝ) ≤ p.1} ∩ {p : Plane | p.1 ≤ C} ∩
        {p : Plane | |p.2| ≤ C} ∩ ⋂ x_H ∈ Icc 0 c2.e.h, {p : Plane | r_ext ≤ rad x_H p} := by
      ext p; simp [K, and_assoc]
    rw [hK_eq]
    exact ((h1.inter h2).inter h3).inter h4
  have hK_sub : K ⊆ Icc 0 C ×ˢ Icc (-C) C := fun p hp =>
    ⟨⟨hp.1, hp.2.1⟩, abs_le.mp hp.2.2.1⟩
  have hK_compact : IsCompact K :=
    (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hK_closed hK_sub
  have hK_nonneg : ∀ p ∈ K, 0 ≤ p.1 := fun p hp => hp.1
  have hloc : ∀ x0 ∈ c2.e.endpoints, (0, x0) ∈ K →
      ∃ r M : ℝ, 0 < r ∧ ∀ p : Plane, 0 ≤ p.1 → rad x0 p < r →
        ‖c2.w.U p‖ ≤ M ∧ ‖c2.w.V p‖ ≤ M := by
    intro x0 hx0 hmemK
    have hne0 : x0 ≠ 0 := by
      intro h0
      have hle := hmemK.2.2.2 0 ⟨le_rfl, c2.length⟩
      rw [h0] at hle
      have hrad0 : rad 0 (0, 0) = 0 := by simp [rad]
      linarith
    have hneh : x0 ≠ c2.e.h := by
      intro hh
      have hle := hmemK.2.2.2 c2.e.h ⟨c2.length, le_rfl⟩
      rw [hh] at hle
      have hradh : rad c2.e.h (0, c2.e.h) = 0 := by simp [rad]
      linarith
    exact nonhorizon_endpoint_currentBound S c1 c2 hx0 hne0 hneh
  obtain ⟨M, hM⟩ := currentBound_on_compact_of_endpoint_bounds c2.chart hK_compact hK_nonneg hloc
  exact ⟨M, fun p hp0 hpC hpx hrad => hM p ⟨hp0, hpC, hpx, fun x_H hxH => (hrad x_H hxH).le⟩⟩

end

end TruthMines.Results.VacuumBlackLensNonexistence.Reduction.InfinityAndCorners
