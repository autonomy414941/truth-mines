module

public import TruthMines.Results.VacuumBlackLensNonexistence.Asymptotics.Decay
public import TruthMines.Results.VacuumBlackLensNonexistence.Asymptotics.RotationPlanes
public import TruthMines.Results.VacuumBlackLensNonexistence.Asymptotics.MixedDecay
public import TruthMines.Results.VacuumBlackLensNonexistence.Asymptotics.WeylAsymptotics
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Topology.MetricSpace.Contracting

/-!
# End-to-End Closure of Asymptotic Flatness into `Weyl.Asymptotic`, `TimeSlices.far`, and `AxialEnd.far`

Closes the `B1` differentiated asymptotic flatness pillar unconditionally for **every** positive
asymptotic falloff exponent `α > 0` (with zero remaining elliptic-regularity boundary):

1. **5D end-chart interface (`SmoothAsymptoticDecay` → `DecayInf`)**:
   Restricts Track 1's `SmoothAsymptoticDecay α R_end` on `Coord5 = Fin 5 → ℝ` to `DecayInf` on
   `Vec4 = Fin 4 → ℝ`, together with orthogonal pullback covariance (`orthPull Q`,
   `DecayInf.orthPull_sub_mink5`, `ricci5_orthPull`) wiring `RotationPlanes.standard_rotation_planes_rebasing`
   directly into standard rotation planes.
2. **Automatic `circularMixed` decomposition**:
   Shows that any symmetric, `U(1)²`-invariant, circular 5D metric `g` on `ext4 R₀` satisfies
   `metricOdd g = circularMixed f₁ f₂ k` pointwise on all of `ext4 R₀` (including both axes),
   immediately unlocking the nonlinear vacuum Ricci bootstrap `vacuum_circular_mixed_decay_five_halves`
   and derivative-level axis-divisible bounds `circularMixed_polar_deriv_bounds` for arbitrary `α > 0`.
3. **Discharging `DoubledCoordHyp`**:
   Extracts the 3×3 Killing Gram factor `gramS`, area coordinate `areaPol`, and 2D base metric
   `(q11, q12, q22)` (with `|q12| ≤ C p q₀ l^{-2-α}` from reflection parity and 1-step MVT) to
   discharge `DoubledCoordHyp R₁ α` and establish `HasFDerivAt` of `(areaPol, x_pol)`.
4. **Uniform exterior surjectivity via Banach fixed point**:
   Constructs a `1/2`-contraction `Ψ` on `[3/4, 5/4] × [-1/4, 1/4]` using the exact flat inverse
   `F₀⁻¹(y, x) = (√((R - x)/2), √((R + x)/2))` (where `y*` cancels uniformly down to `y* → 0⁺`)
   to invert `(areaPol, x_pol)` onto `{0 < q.1, R_W < rad 0 q}` via `ContractingWith.exists_fixedPoint'`.
5. **Forward chain rule + Cramer's rule → `PolarAsymptoticBridge w` → end-to-end theorems**:
   Discharges `PolarAsymptoticBridge w` unconditionally, yielding `w.Asymptotic`,
   `Weyl.TimeSlices.far`, outer `AxialEnd.far`, general-torus-end rebasing, and exact
   Track-4-compatible `ExteriorBridge.AsymptoticCornerData` / `B1WeylChartData.lapseFar` inputs.
-/

@[expose] public section

namespace TruthMines.Results.VacuumBlackLensNonexistence.Asymptotics

noncomputable section

open Set Filter Topology Matrix Real
open scoped ContDiff
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.WeylBlackLens

/-! ## Section 1: 5D End-Chart Interface, Orthogonal Rebasing, and `circularMixed` Extraction -/

/-- Five-dimensional coordinate model `ℝ⁵ = ℝ_t × ℝ⁴` (matching `Statement/Spacetime.lean`). -/
abbrev Coord5 : Type := Fin 5 → ℝ

/-- Euclidean radius in the four spatial coordinates `(x₁, x₂, x₃, x₄)`. -/
def spatialRadius (x : Coord5) : ℝ :=
  Real.sqrt (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2)

/-- Stationary time translation `x ↦ x + s e₀` in `ℝ⁵`. -/
def timeShift5 (s : ℝ) (x : Coord5) : Coord5 :=
  x + s • Pi.single 0 1

/-- Standard `U(1)²` rotation in the `(1, 2)` and `(3, 4)` spatial planes of `ℝ⁵`. -/
def axialRot5 (θ₁ θ₂ : ℝ) (x : Coord5) : Coord5 :=
  ![x 0,
    Real.cos θ₁ * x 1 - Real.sin θ₁ * x 2,
    Real.sin θ₁ * x 1 + Real.cos θ₁ * x 2,
    Real.cos θ₂ * x 3 - Real.sin θ₂ * x 4,
    Real.sin θ₂ * x 3 + Real.cos θ₂ * x 4]

/-- Flat five-dimensional Minkowski metric `η = diag(-1, 1, 1, 1, 1)`. -/
def minkowski5 : Mat5 :=
  Matrix.diagonal ![-1, 1, 1, 1, 1]

/-- Outer asymptotically Cartesian coordinate domain `{x ∈ ℝ⁵ | R < r(x)}`. -/
def endDomain (R : ℝ) : Set Coord5 :=
  {x | R < spatialRadius x}

/-- Differentiated `O_∞(r^{-α})` decay on `{x ∈ ℝ⁵ | R < r(x)}`: every `k`-th Fréchet
derivative decays as `O(r^{-α - k})`. -/
def SmoothAsymptoticDecay (α R : ℝ) (f : Coord5 → ℝ) : Prop :=
  ∀ k : ℕ, ∃ C : ℝ, ∀ x : Coord5, R < spatialRadius x →
    ‖iteratedFDeriv ℝ k f x‖ ≤ C * (spatialRadius x) ^ (-α - (k : ℝ))

/-- Spatial slice embedding `Z ↦ (0, Z₀, Z₁, Z₂, Z₃)` from `Vec4` into `Coord5`. -/
def embed4 (Z : Vec4) : Coord5 :=
  ![0, Z 0, Z 1, Z 2, Z 3]

/-- Continuous linear map version of `embed4`. -/
def embed4CLM : Vec4 →L[ℝ] Coord5 :=
  LinearMap.toContinuousLinearMap
    { toFun := embed4
      map_add' := fun x y => by ext i; fin_cases i <;> simp [embed4]
      map_smul' := fun c x => by ext i; fin_cases i <;> simp [embed4] }

@[simp]
theorem embed4CLM_apply (Z : Vec4) : embed4CLM Z = embed4 Z := rfl

theorem spatialRadius_embed4 (Z : Vec4) : spatialRadius (embed4 Z) = rad4 Z := by
  simp [spatialRadius, rad4, embed4, Fin.sum_univ_four]

theorem norm_embed4_e4 (m : Fin 4) : ‖embed4 (e4 m)‖ = 1 := by
  rw [Pi.norm_def]
  have h1 : ∀ i : Fin 5, ‖embed4 (e4 m) i‖₊ ≤ 1 := fun i => by
    fin_cases m <;> fin_cases i <;> simp [embed4, e4]
  have h2 : (1 : NNReal) ≤ Finset.univ.sup (fun i : Fin 5 => ‖embed4 (e4 m) i‖₊) := by
    have hmem : m.succ ∈ (Finset.univ : Finset (Fin 5)) := Finset.mem_univ _
    have hle := Finset.le_sup (f := fun i : Fin 5 => ‖embed4 (e4 m) i‖₊) hmem
    have hval : ‖embed4 (e4 m) m.succ‖₊ = 1 := by fin_cases m <;> simp [embed4, e4]
    rwa [hval] at hle
  have hsup : Finset.univ.sup (fun i : Fin 5 => ‖embed4 (e4 m) i‖₊) = 1 :=
    le_antisymm (Finset.sup_le fun i _ => h1 i) h2
  simp [hsup]

theorem isOpen_endDomain (R : ℝ) : IsOpen (endDomain R) := by
  have hcont : Continuous spatialRadius := by
    unfold spatialRadius
    exact ((((continuous_apply 1).pow 2).add ((continuous_apply 2).pow 2)).add
      ((continuous_apply 3).pow 2) |>.add ((continuous_apply 4).pow 2)).sqrt
  exact isOpen_lt continuous_const hcont

private theorem partialIter_embed4 {f : Coord5 → ℝ} {R₀ : ℝ}
    (hcd : ContDiffOn ℝ ∞ f (endDomain R₀)) (L : List (Fin 4)) :
    ∀ Z ∈ ext4 R₀,
      partialIter L (fun W => f (embed4 W)) Z =
        iteratedFDeriv ℝ L.length f (embed4 Z) (fun i => embed4 (e4 (L.get i))) := by
  have hopen5 := isOpen_endDomain R₀
  have hopen4 := isOpen_ext4 R₀
  induction L with
  | nil =>
    intro Z _
    simp [partialIter, iteratedFDeriv_zero_apply]
  | cons m ms ih =>
    intro Z hZ
    simp only [partialIter]
    let v : Fin ms.length → Coord5 := fun i => embed4 (e4 (ms.get i))
    have hcongr : ∀ W ∈ ext4 R₀,
        partialIter ms (fun X => f (embed4 X)) W =
          iteratedFDeriv ℝ ms.length f (embed4 W) v := fun W hW => ih W hW
    rw [D4_congr_open m hopen4 hZ hcongr]
    have hZ5 : embed4 Z ∈ endDomain R₀ := by
      show R₀ < spatialRadius (embed4 Z); rw [spatialRadius_embed4]; exact hZ
    have hcd_at : ContDiffAt ℝ ∞ f (embed4 Z) := hcd.contDiffAt (hopen5.mem_nhds hZ5)
    have hdiff_it : DifferentiableAt ℝ (iteratedFDeriv ℝ ms.length f) (embed4 Z) :=
      (hcd_at.iteratedFDeriv_right (m := 1) (by
        change ((1 : ℕ∞) : WithTop ℕ∞) + ((ms.length : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)
        exact_mod_cast (le_top : (1 : ℕ∞) + (ms.length : ℕ∞) ≤ ⊤))).differentiableAt one_ne_zero
    have hcomp : HasFDerivAt (fun W => iteratedFDeriv ℝ ms.length f (embed4 W))
        ((fderiv ℝ (iteratedFDeriv ℝ ms.length f) (embed4 Z)).comp embed4CLM) Z :=
      hdiff_it.hasFDerivAt.comp Z embed4CLM.hasFDerivAt
    let eval_v : ContinuousMultilinearMap ℝ (fun _ : Fin ms.length => Coord5) ℝ →L[ℝ] ℝ :=
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin ms.length => Coord5) ℝ v
    have hcomp2 : HasFDerivAt (fun W => iteratedFDeriv ℝ ms.length f (embed4 W) v)
        (eval_v.comp ((fderiv ℝ (iteratedFDeriv ℝ ms.length f) (embed4 Z)).comp embed4CLM)) Z :=
      eval_v.hasFDerivAt.comp Z hcomp
    have hD4 : D4 m (fun W => iteratedFDeriv ℝ ms.length f (embed4 W) v) Z =
        fderiv ℝ (iteratedFDeriv ℝ ms.length f) (embed4 Z) (embed4 (e4 m)) v := by
      rw [D4, hcomp2.fderiv]
      simp [eval_v, ContinuousLinearMap.comp_apply]
    rw [hD4]
    have hsucc : iteratedFDeriv ℝ (ms.length + 1) f (embed4 Z)
        (fun i : Fin (ms.length + 1) => embed4 (e4 ((m :: ms).get i))) =
        fderiv ℝ (iteratedFDeriv ℝ ms.length f) (embed4 Z) (embed4 (e4 m)) v := by
      rw [iteratedFDeriv_succ_apply_left]
      congr 1
    exact hsucc.symm

/-- **Restricting 5D `SmoothAsymptoticDecay` to 4D `DecayInf`** on the spatial slice `t = 0`. -/
theorem decayInf_of_smoothAsymptoticDecay {f : Coord5 → ℝ} {R₀ α : ℝ} (hR₀ : 0 < R₀)
    (hcd : ContDiffOn ℝ ∞ f (endDomain R₀)) (hdec : SmoothAsymptoticDecay α R₀ f) :
    DecayInf (fun Z => f (embed4 Z)) R₀ α := by
  have hmaps : MapsTo embed4CLM (ext4 R₀) (endDomain R₀) := fun Z hZ => by
    show R₀ < spatialRadius (embed4 Z); rw [spatialRadius_embed4]; exact hZ
  refine ⟨hcd.comp embed4CLM.contDiff.contDiffOn hmaps, fun L => ?_⟩
  obtain ⟨C, hC⟩ := hdec L.length
  refine ⟨max C 0, le_max_right _ _, fun Z hZ => ?_⟩
  have hZ5 : R₀ < spatialRadius (embed4 Z) := by rw [spatialRadius_embed4]; exact hZ
  have hr_pos : 0 < rad4 Z := lt_trans hR₀ hZ
  rw [partialIter_embed4 hcd L Z hZ]
  have hnorm : |iteratedFDeriv ℝ L.length f (embed4 Z) (fun i => embed4 (e4 (L.get i)))| ≤
      ‖iteratedFDeriv ℝ L.length f (embed4 Z)‖ := by
    have h1 := ContinuousMultilinearMap.le_opNorm
      (iteratedFDeriv ℝ L.length f (embed4 Z)) (fun i => embed4 (e4 (L.get i)))
    have hprod : (∏ i : Fin L.length, ‖embed4 (e4 (L.get i))‖) = 1 :=
      Finset.prod_eq_one fun i _ => norm_embed4_e4 (L.get i)
    rw [hprod, mul_one] at h1
    simpa [Real.norm_eq_abs] using h1
  have hb := hC (embed4 Z) hZ5
  rw [spatialRadius_embed4] at hb
  exact hnorm.trans (hb.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
    (Real.rpow_nonneg hr_pos.le _)))

/-! ### Orthogonal Lift `liftMat4` and Orthogonal Pullback `orthPull` -/

/-- Block-diagonal 5×5 lift `diag(1, A)` of a 4×4 spatial matrix `A`. -/
def liftMat4 (A : Mat4) : Mat5 :=
  Matrix.of fun i j =>
    Fin.cases (Fin.cases 1 (fun _ => 0) j) (fun i' => Fin.cases 0 (fun j' => A i' j') j) i

@[simp]
theorem liftMat4_zero_zero (A : Mat4) : liftMat4 A 0 0 = 1 := rfl

@[simp]
theorem liftMat4_zero_succ (A : Mat4) (j : Fin 4) : liftMat4 A 0 j.succ = 0 := rfl

@[simp]
theorem liftMat4_succ_zero (A : Mat4) (i : Fin 4) : liftMat4 A i.succ 0 = 0 := rfl

@[simp]
theorem liftMat4_succ_succ (A : Mat4) (i j : Fin 4) : liftMat4 A i.succ j.succ = A i j := rfl

theorem liftMat4_one : liftMat4 1 = 1 := by
  ext i j
  refine Fin.cases
    (Fin.cases (by simp) (fun k => by simp [(Fin.succ_ne_zero k).symm]) j)
    (fun i' => Fin.cases (by simp [Fin.succ_ne_zero]) (fun j' => by
      simp [Matrix.one_apply, Fin.succ_inj]) j) i

theorem liftMat4_transpose (A : Mat4) : (liftMat4 A)ᵀ = liftMat4 Aᵀ := by
  ext i j
  refine Fin.cases (Fin.cases (by simp) (fun k => by simp) j)
    (fun i' => Fin.cases (by simp) (fun j' => by simp) j) i

theorem liftMat4_mul (A B : Mat4) : liftMat4 A * liftMat4 B = liftMat4 (A * B) := by
  ext i j
  refine Fin.cases
    (Fin.cases (by simp [Matrix.mul_apply, Fin.sum_univ_succ])
      (fun j' => by simp [Matrix.mul_apply, Fin.sum_univ_succ]) j)
    (fun i' => Fin.cases (by simp [Matrix.mul_apply, Fin.sum_univ_succ])
      (fun j' => by simp [Matrix.mul_apply, Fin.sum_univ_succ]) j) i

theorem liftMat4_orth_left {Q : Mat4} (hQ : Qᵀ * Q = 1) :
    (liftMat4 Q)ᵀ * liftMat4 Q = 1 := by
  rw [liftMat4_transpose, liftMat4_mul, hQ, liftMat4_one]

private theorem orth4_mul_transpose {Q : Mat4} (hQ : Qᵀ * Q = 1) : Q * Qᵀ = 1 := by
  have hdet : Q.det ≠ 0 := by
    intro h0
    have := congrArg Matrix.det hQ
    simp [Matrix.det_mul, Matrix.det_transpose, h0] at this
  have hinv : Q⁻¹ = Qᵀ := by
    calc Q⁻¹ = 1 * Q⁻¹ := (Matrix.one_mul _).symm
      _ = (Qᵀ * Q) * Q⁻¹ := by rw [hQ]
      _ = Qᵀ * (Q * Q⁻¹) := Matrix.mul_assoc _ _ _
      _ = Qᵀ * 1 := by rw [Matrix.mul_nonsing_inv Q (isUnit_iff_ne_zero.mpr hdet)]
      _ = Qᵀ := Matrix.mul_one _
  rw [← hinv, Matrix.mul_nonsing_inv Q (isUnit_iff_ne_zero.mpr hdet)]

theorem liftMat4_orth_right {Q : Mat4} (hQ : Qᵀ * Q = 1) :
    liftMat4 Q * (liftMat4 Q)ᵀ = 1 := by
  rw [liftMat4_transpose, liftMat4_mul, orth4_mul_transpose hQ, liftMat4_one]

theorem liftMat4_mink5 {Q : Mat4} (hQ : Qᵀ * Q = 1) :
    (liftMat4 Q)ᵀ * mink5 * liftMat4 Q = mink5 := by
  have hcomm : mink5 * liftMat4 Q = liftMat4 Q * mink5 := by
    ext i j
    refine Fin.cases
      (Fin.cases (by simp [Matrix.mul_apply, mink5_apply])
        (fun j' => by simp [Matrix.mul_apply, mink5_apply]) j)
      (fun i' => Fin.cases (by simp [Matrix.mul_apply, mink5_apply])
        (fun j' => by simp [Matrix.mul_apply, mink5_apply]) j) i
  rw [Matrix.mul_assoc, hcomm, ← Matrix.mul_assoc, liftMat4_orth_left hQ, Matrix.one_mul]

theorem axialRot5_embed4 (θ₁ θ₂ : ℝ) (Z : Vec4) :
    axialRot5 θ₁ θ₂ (embed4 Z) = embed4 (blockRot θ₁ θ₂ *ᵥ Z) := by
  ext i
  fin_cases i <;>
    simp [axialRot5, embed4, blockRot, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring

theorem rad4_mulVec_orth {Q : Mat4} (hQ : Qᵀ * Q = 1) (Z : Vec4) :
    rad4 (Q *ᵥ Z) = rad4 Z := by
  unfold rad4
  congr 1
  have hdot : (Q *ᵥ Z) ⬝ᵥ (Q *ᵥ Z) = Z ⬝ᵥ Z := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, hQ, Matrix.vecMul_one]
  simpa [dotProduct, sq] using hdot

/-- Orthogonal pullback of a stationary 5D metric field under `Q ∈ O(4)`. -/
def orthPull (Q : Mat4) (g : Vec4 → Mat5) (Z : Vec4) : Mat5 :=
  (liftMat4 Q)ᵀ * g (Q *ᵥ Z) * liftMat4 Q

theorem orthPull_mul (Q₁ Q₂ : Mat4) (g : Vec4 → Mat5) :
    orthPull Q₁ (orthPull Q₂ g) = orthPull (Q₂ * Q₁) g := by
  ext Z i j
  simp only [orthPull, Matrix.mulVec_mulVec, ← liftMat4_mul, Matrix.transpose_mul,
    Matrix.mul_assoc]

theorem orthPull_symm {Q : Mat4} {g : Vec4 → Mat5} {Z : Vec4}
    (hsymm : (g (Q *ᵥ Z))ᵀ = g (Q *ᵥ Z)) : (orthPull Q g Z)ᵀ = orthPull Q g Z := by
  simp only [orthPull, Matrix.transpose_mul, Matrix.transpose_transpose, hsymm, Matrix.mul_assoc]

private theorem D4_comp_orth {Q : Mat4} {f : Vec4 → ℝ} {Z : Vec4} (m : Fin 4)
    (hf : DifferentiableAt ℝ f (Q *ᵥ Z)) :
    D4 m (fun W => f (Q *ᵥ W)) Z = ∑ k : Fin 4, Q k m * D4 k f (Q *ᵥ Z) := by
  let L : Vec4 →L[ℝ] Vec4 := Q.mulVecLin.toContinuousLinearMap
  have hL : ∀ W, L W = Q *ᵥ W := fun _ => rfl
  have hcomp : HasFDerivAt (fun W => f (Q *ᵥ W)) ((fderiv ℝ f (Q *ᵥ Z)).comp L) Z :=
    hf.hasFDerivAt.comp Z L.hasFDerivAt
  have hQe : Q *ᵥ e4 m = ∑ k : Fin 4, Q k m • e4 k := by
    ext r
    fin_cases r <;> fin_cases m <;>
      simp [Matrix.mulVec, dotProduct, e4, Fin.sum_univ_four]
  rw [D4, hcomp.fderiv, ContinuousLinearMap.comp_apply, hL, hQe, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, smul_eq_mul]; rfl

private theorem D5_comp_orth {Q : Mat4} {f : Vec4 → ℝ} {Z : Vec4} (μ : Fin 5)
    (hf : DifferentiableAt ℝ f (Q *ᵥ Z)) :
    D5 μ (fun W => f (Q *ᵥ W)) Z = ∑ ν : Fin 5, liftMat4 Q ν μ * D5 ν f (Q *ᵥ Z) := by
  refine Fin.cases ?_ (fun m => ?_) μ
  · rw [D5_zero, Fin.sum_univ_succ]
    simp [D5_zero]
  · rw [D5_succ, D4_comp_orth m hf]
    symm
    rw [Fin.sum_univ_succ, liftMat4_zero_succ, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun k _ => by rw [liftMat4_succ_succ, D5_succ]

private theorem partialIter_const_mul_open {R₀ : ℝ} {f : Vec4 → ℝ}
    (hf : ContDiffOn ℝ ∞ f (ext4 R₀)) (c : ℝ) (L : List (Fin 4)) :
    ∀ Z ∈ ext4 R₀, partialIter L (fun W => c * f W) Z = c * partialIter L f Z := by
  have hopen := isOpen_ext4 R₀
  induction L with
  | nil => intro Z _; rfl
  | cons m ms ih =>
    intro Z hZ
    simp only [partialIter]
    rw [D4_congr_open m hopen hZ ih]
    have hdiff : DifferentiableAt ℝ (partialIter ms f) Z :=
      ((contDiffOn_partialIter hopen hf ms).differentiableOn (by simp) Z hZ).differentiableAt
        (hopen.mem_nhds hZ)
    exact D4_const_mul c m hdiff

private theorem partialIter_add_open {R₀ : ℝ} {f g : Vec4 → ℝ}
    (hf : ContDiffOn ℝ ∞ f (ext4 R₀)) (hg : ContDiffOn ℝ ∞ g (ext4 R₀)) (L : List (Fin 4)) :
    ∀ Z ∈ ext4 R₀, partialIter L (fun W => f W + g W) Z =
      partialIter L f Z + partialIter L g Z := by
  have hopen := isOpen_ext4 R₀
  induction L with
  | nil => intro Z _; rfl
  | cons m ms ih =>
    intro Z hZ
    simp only [partialIter]
    rw [D4_congr_open m hopen hZ ih]
    have hdf : DifferentiableAt ℝ (partialIter ms f) Z :=
      ((contDiffOn_partialIter hopen hf ms).differentiableOn (by simp) Z hZ).differentiableAt
        (hopen.mem_nhds hZ)
    have hdg : DifferentiableAt ℝ (partialIter ms g) Z :=
      ((contDiffOn_partialIter hopen hg ms).differentiableOn (by simp) Z hZ).differentiableAt
        (hopen.mem_nhds hZ)
    exact D4_add m hdf hdg

private theorem partialIter_finset_sum_open {ι : Type*} (s : Finset ι) {R₀ : ℝ}
    {f : ι → Vec4 → ℝ} (hf : ∀ a ∈ s, ContDiffOn ℝ ∞ (f a) (ext4 R₀)) (L : List (Fin 4)) :
    ∀ Z ∈ ext4 R₀, partialIter L (fun W => ∑ a ∈ s, f a W) Z =
      ∑ a ∈ s, partialIter L (f a) Z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro Z hZ
    have h0 : ∀ K : List (Fin 4), ∀ W ∈ ext4 R₀, partialIter K (fun _ => (0 : ℝ)) W = 0 := by
      intro K
      induction K with
      | nil => intro _ _; rfl
      | cons m ms ihK =>
        intro W hW
        simp only [partialIter]
        rw [D4_congr_open m (isOpen_ext4 R₀) hW ihK, D4_const]
    simpa using h0 L Z hZ
  | insert a s ha ih =>
    intro Z hZ
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs : ContDiffOn ℝ ∞ (fun W => ∑ b ∈ s, f b W) (ext4 R₀) :=
      ContDiffOn.sum fun b hb => hf b (Finset.mem_insert_of_mem hb)
    have hcongr : ∀ W ∈ ext4 R₀, (∑ b ∈ insert a s, f b W) = f a W + ∑ b ∈ s, f b W :=
      fun W _ => Finset.sum_insert ha
    rw [partialIter_congr_open (isOpen_ext4 R₀) hcongr L Z hZ,
      partialIter_add_open hfa hfs L Z hZ,
      ih (fun b hb => hf b (Finset.mem_insert_of_mem hb)) Z hZ, Finset.sum_insert ha]

/-- **Closure of `DecayInf` under orthogonal spatial rotations `Q ∈ O(4)`.** -/
theorem DecayInf.comp_orth {Q : Mat4} (hQ : Qᵀ * Q = 1) {f : Vec4 → ℝ} {R₀ α : ℝ}
    (hf : DecayInf f R₀ α) : DecayInf (fun Z => f (Q *ᵥ Z)) R₀ α := by
  let Lq : Vec4 →L[ℝ] Vec4 := Q.mulVecLin.toContinuousLinearMap
  have hmaps : MapsTo Lq (ext4 R₀) (ext4 R₀) := fun Z hZ => by
    show R₀ < rad4 (Q *ᵥ Z); rw [rad4_mulVec_orth hQ]; exact hZ
  have hcd : ContDiffOn ℝ ∞ (fun Z => f (Q *ᵥ Z)) (ext4 R₀) :=
    hf.1.comp Lq.contDiff.contDiffOn hmaps
  refine ⟨hcd, ?_⟩
  suffices hbound : ∀ (L : List (Fin 4)) (g : Vec4 → ℝ) (β : ℝ), DecayInf g R₀ β →
      ∃ C ≥ 0, ∀ Z : Vec4, R₀ < rad4 Z →
        |partialIter L (fun W => g (Q *ᵥ W)) Z| ≤ C * (rad4 Z) ^ (-β - (L.length : ℝ)) from
    fun L => hbound L f α hf
  intro L
  induction L using List.reverseRecOn with
  | nil =>
    intro g β hg
    obtain ⟨C, hC, hb⟩ := hg.2 []
    refine ⟨C, hC, fun Z hZ => ?_⟩
    have hQZ : R₀ < rad4 (Q *ᵥ Z) := by rw [rad4_mulVec_orth hQ]; exact hZ
    simpa [partialIter, rad4_mulVec_orth hQ] using hb (Q *ᵥ Z) hQZ
  | append_singleton ms m ih =>
    intro g β hg
    have hopen := isOpen_ext4 R₀
    have hD4_eq : ∀ W ∈ ext4 R₀,
        D4 m (fun X => g (Q *ᵥ X)) W = ∑ k : Fin 4, Q k m * D4 k g (Q *ᵥ W) := fun W hW => by
      have hQW : Q *ᵥ W ∈ ext4 R₀ := by show R₀ < rad4 (Q *ᵥ W); rw [rad4_mulVec_orth hQ]; exact hW
      have hdiff := (hg.1.differentiableOn (by simp) _ hQW).differentiableAt (hopen.mem_nhds hQW)
      exact D4_comp_orth m hdiff
    have hcd_k : ∀ k : Fin 4, ContDiffOn ℝ ∞ (fun W => Q k m * D4 k g (Q *ᵥ W)) (ext4 R₀) :=
      fun k => contDiffOn_const.mul ((hg.partialDeriv k).1.comp Lq.contDiff.contDiffOn hmaps)
    have hk_bd : ∀ k : Fin 4, ∃ Ck ≥ 0, ∀ Z : Vec4, R₀ < rad4 Z →
        |partialIter ms (fun W => D4 k g (Q *ᵥ W)) Z| ≤
          Ck * (rad4 Z) ^ (-(β + 1) - (ms.length : ℝ)) :=
      fun k => ih (D4 k g) (β + 1) (hg.partialDeriv k)
    choose Ck hCk_nn hCk_bd using hk_bd
    refine ⟨∑ k : Fin 4, |Q k m| * Ck k,
      Finset.sum_nonneg fun k _ => mul_nonneg (abs_nonneg _) (hCk_nn k), fun Z hZ => ?_⟩
    rw [partialIter_append, show partialIter [m] (fun W => g (Q *ᵥ W)) =
        D4 m (fun W => g (Q *ᵥ W)) from rfl,
      partialIter_congr_open hopen hD4_eq ms Z hZ,
      partialIter_finset_sum_open Finset.univ (fun k _ => hcd_k k) ms Z hZ]
    have hexp : -(β + 1) - (ms.length : ℝ) = -β - ((ms ++ [m]).length : ℝ) := by
      simp [List.length_append]; ring
    calc |∑ k : Fin 4, partialIter ms (fun W => Q k m * D4 k g (Q *ᵥ W)) Z|
        ≤ ∑ k : Fin 4, |partialIter ms (fun W => Q k m * D4 k g (Q *ᵥ W)) Z| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k : Fin 4, |Q k m| * |partialIter ms (fun W => D4 k g (Q *ᵥ W)) Z| := by
          refine Finset.sum_congr rfl fun k _ => ?_
          have hcd_k' : ContDiffOn ℝ ∞ (fun W => D4 k g (Q *ᵥ W)) (ext4 R₀) :=
            (hg.partialDeriv k).1.comp Lq.contDiff.contDiffOn hmaps
          rw [partialIter_const_mul_open hcd_k' (Q k m) ms Z hZ, abs_mul]
      _ ≤ ∑ k : Fin 4, |Q k m| * (Ck k * (rad4 Z) ^ (-β - ((ms ++ [m]).length : ℝ))) := by
          refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          rw [← hexp]; exact hCk_bd k Z hZ
      _ = (∑ k : Fin 4, |Q k m| * Ck k) * (rad4 Z) ^ (-β - ((ms ++ [m]).length : ℝ)) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring

/-- **Closure of `g - η = O_∞(l^{-α})` under orthogonal pullback `orthPull Q`.** -/
theorem DecayInf.orthPull_sub_mink5 {Q : Mat4} (hQ : Qᵀ * Q = 1) {g : Vec4 → Mat5} {R₀ α : ℝ}
    (hg : ∀ i j : Fin 5, DecayInf (fun Z => g Z i j - mink5 i j) R₀ α) (i j : Fin 5) :
    DecayInf (fun Z => orthPull Q g Z i j - mink5 i j) R₀ α := by
  have heq : (fun Z => orthPull Q g Z i j - mink5 i j) =
      fun Z => ∑ r : Fin 5, ∑ c : Fin 5,
        (liftMat4 Q r i * liftMat4 Q c j) * (g (Q *ᵥ Z) r c - mink5 r c) := by
    ext Z
    have hmat : orthPull Q g Z - mink5 =
        (liftMat4 Q)ᵀ * (g (Q *ᵥ Z) - mink5) * liftMat4 Q := by
      rw [orthPull, Matrix.mul_sub, Matrix.sub_mul, liftMat4_mink5 hQ]
    have hcomp := congrFun (congrFun hmat i) j
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul] at hcomp
    rw [hcomp, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => by ring
  rw [heq]
  refine DecayInf.finset_sum Finset.univ fun r _ => DecayInf.finset_sum Finset.univ fun c _ => ?_
  exact ((hg r c).comp_orth hQ).const_mul _

/-- **Orthogonal covariance of `ricci5`**: pulling back a smooth nondegenerate stationary metric by
`Q ∈ O(4)` pulls back `ricci5` covariantly. In particular, vacuum `ricci5 g = 0` is preserved. -/
theorem ricci5_orthPull {Q : Mat4} (hQ : Qᵀ * Q = 1) {g : Vec4 → Mat5} {R₀ : ℝ}
    (hsm : ∀ i j : Fin 5, ContDiffOn ℝ ∞ (fun Z => g Z i j) (ext4 R₀))
    (hdet : ∀ Z ∈ ext4 R₀, (g Z).det ≠ 0) {Z : Vec4} (hZ : Z ∈ ext4 R₀) :
    ricci5 (orthPull Q g) Z = (liftMat4 Q)ᵀ * ricci5 g (Q *ᵥ Z) * liftMat4 Q := by
  set L : Mat5 := liftMat4 Q
  have hL_left : Lᵀ * L = 1 := liftMat4_orth_left hQ
  have hL_right : L * Lᵀ = 1 := liftMat4_orth_right hQ
  have hsum_row : ∀ a b : Fin 5, ∑ k : Fin 5, L a k * L b k = if a = b then 1 else 0 := fun a b => by
    have h := congrFun (congrFun hL_right a) b
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using h
  have hopen := isOpen_ext4 R₀
  have hQW : ∀ W ∈ ext4 R₀, Q *ᵥ W ∈ ext4 R₀ := fun W hW => by
    show R₀ < rad4 (Q *ᵥ W); rw [rad4_mulVec_orth hQ]; exact hW
  have hinv_orth : ∀ W ∈ ext4 R₀, (orthPull Q g W)⁻¹ = Lᵀ * (g (Q *ᵥ W))⁻¹ * L := fun W hW => by
    have hginv : (g (Q *ᵥ W))⁻¹ * g (Q *ᵥ W) = 1 :=
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hdet _ (hQW W hW)))
    refine Matrix.inv_eq_left_inv ?_
    calc (Lᵀ * (g (Q *ᵥ W))⁻¹ * L) * (Lᵀ * g (Q *ᵥ W) * L)
        = Lᵀ * (g (Q *ᵥ W))⁻¹ * (L * Lᵀ) * g (Q *ᵥ W) * L := by simp only [Matrix.mul_assoc]
      _ = Lᵀ * ((g (Q *ᵥ W))⁻¹ * g (Q *ᵥ W)) * L := by
          rw [hL_right, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hginv, Matrix.mul_one, hL_left]
  have hD5_g : ∀ (W : Vec4), W ∈ ext4 R₀ → ∀ μ r c : Fin 5,
      D5 μ (fun X => orthPull Q g X r c) W =
        ∑ μ' : Fin 5, ∑ r' : Fin 5, ∑ c' : Fin 5,
          L μ' μ * L r' r * L c' c * D5 μ' (fun X => g X r' c') (Q *ᵥ W) := by
    intro W hW μ r c
    have hexp : (fun X => orthPull Q g X r c) =
        fun X => ∑ r' : Fin 5, ∑ c' : Fin 5, (L r' r * L c' c) * g (Q *ᵥ X) r' c' := by
      ext X
      simp only [orthPull, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r' _ => Finset.sum_congr rfl fun c' _ => by ring
    rw [hexp]
    have hdiff_rc : ∀ r' c' : Fin 5, DifferentiableAt ℝ (fun X => g (Q *ᵥ X) r' c') W := fun r' c' => by
      have hd := ((hsm r' c').differentiableOn (by simp) _ (hQW W hW)).differentiableAt
        (hopen.mem_nhds (hQW W hW))
      exact hd.comp W Q.mulVecLin.toContinuousLinearMap.differentiableAt
    have hD5_sum : ∀ {ι : Type} (s : Finset ι) (F : ι → Vec4 → ℝ),
        (∀ a ∈ s, DifferentiableAt ℝ (F a) W) →
        D5 μ (fun X => ∑ a ∈ s, F a X) W = ∑ a ∈ s, D5 μ (F a) W := by
      intro ι s F hF
      refine Fin.cases (by simp [D5_zero]) (fun m => ?_) μ
      rw [D5_succ]
      simp_rw [D5_succ]
      unfold D4
      have hhas : HasFDerivAt (fun X => ∑ a ∈ s, F a X) (∑ a ∈ s, fderiv ℝ (F a) W) W := by
        have hfun : (fun X => ∑ a ∈ s, F a X) = ∑ a ∈ s, F a := by ext X; simp [Finset.sum_apply]
        rw [hfun]
        exact HasFDerivAt.sum fun a ha => (hF a ha).hasFDerivAt
      rw [hhas.fderiv, _root_.sum_apply]
    have hdiff_row : ∀ r' : Fin 5,
        DifferentiableAt ℝ (fun X => ∑ c' : Fin 5, L r' r * L c' c * g (Q *ᵥ X) r' c') W := fun r' => by
      have hfun : (fun X => ∑ c' : Fin 5, L r' r * L c' c * g (Q *ᵥ X) r' c') =
          ∑ c' : Fin 5, fun X => L r' r * L c' c * g (Q *ᵥ X) r' c' := by ext X; simp [Finset.sum_apply]
      rw [hfun]
      exact DifferentiableAt.sum fun c' _ => (hdiff_rc r' c').const_mul _
    let F_row : Fin 5 → Vec4 → ℝ := fun r' X => ∑ c' : Fin 5, L r' r * L c' c * g (Q *ᵥ X) r' c'
    have houter : D5 μ (fun X => ∑ r' : Fin 5, ∑ c' : Fin 5, L r' r * L c' c * g (Q *ᵥ X) r' c') W =
        ∑ r' : Fin 5, D5 μ (F_row r') W :=
      hD5_sum Finset.univ F_row (fun r' _ => hdiff_row r')
    rw [houter]
    have hinner : ∀ r' : Fin 5,
        D5 μ (F_row r') W =
          ∑ c' : Fin 5, ∑ μ' : Fin 5,
            L μ' μ * L r' r * L c' c * D5 μ' (fun X => g X r' c') (Q *ᵥ W) := fun r' => by
      let F_col : Fin 5 → Vec4 → ℝ := fun c' X => L r' r * L c' c * g (Q *ᵥ X) r' c'
      have hin : D5 μ (F_row r') W = ∑ c' : Fin 5, D5 μ (F_col c') W :=
        hD5_sum Finset.univ F_col (fun c' _ => (hdiff_rc r' c').const_mul _)
      rw [hin]
      refine Finset.sum_congr rfl fun c' _ => ?_
      have hd := ((hsm r' c').differentiableOn (by simp) _ (hQW W hW)).differentiableAt
        (hopen.mem_nhds (hQW W hW))
      have hcm : D5 μ (fun X => (L r' r * L c' c) * g (Q *ᵥ X) r' c') W =
          (L r' r * L c' c) * D5 μ (fun X => g (Q *ᵥ X) r' c') W := by
        refine Fin.cases (by simp [D5_zero]) (fun m => ?_) μ
        rw [D5_succ, D5_succ]; exact D4_const_mul _ m (hdiff_rc r' c')
      rw [hcm, D5_comp_orth μ hd, Finset.mul_sum]
      refine Finset.sum_congr rfl fun μ' _ => by ring
    simp_rw [hinner]
    calc ∑ r' : Fin 5, ∑ c' : Fin 5, ∑ μ' : Fin 5,
            L μ' μ * L r' r * L c' c * D5 μ' (fun X => g X r' c') (Q *ᵥ W)
        = ∑ r' : Fin 5, ∑ μ' : Fin 5, ∑ c' : Fin 5,
            L μ' μ * L r' r * L c' c * D5 μ' (fun X => g X r' c') (Q *ᵥ W) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ μ' : Fin 5, ∑ r' : Fin 5, ∑ c' : Fin 5,
            L μ' μ * L r' r * L c' c * D5 μ' (fun X => g X r' c') (Q *ᵥ W) := Finset.sum_comm
  have hchr : ∀ W ∈ ext4 R₀, ∀ a i j : Fin 5,
      christoffel5 (orthPull Q g) W a i j =
        ∑ a' : Fin 5, ∑ i' : Fin 5, ∑ j' : Fin 5,
          L a' a * L i' i * L j' j * christoffel5 g (Q *ᵥ W) a' i' j' := by
    intro W hW a i j
    simp only [christoffel5, Coordinate.christoffel, hinv_orth W hW]
    have hinv_e : ∀ k : Fin 5, (Lᵀ * (g (Q *ᵥ W))⁻¹ * L) a k =
        ∑ a' : Fin 5, ∑ k' : Fin 5, L a' a * L k' k * (g (Q *ᵥ W))⁻¹ a' k' := fun k => by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun k' _ => by ring
    have hbr : ∀ k : Fin 5,
        D5 i (fun X => orthPull Q g X j k) W + D5 j (fun X => orthPull Q g X i k) W -
          D5 k (fun X => orthPull Q g X i j) W =
        ∑ i' : Fin 5, ∑ j' : Fin 5, ∑ m' : Fin 5,
          L i' i * L j' j * L m' k *
            (D5 i' (fun X => g X j' m') (Q *ᵥ W) + D5 j' (fun X => g X i' m') (Q *ᵥ W) -
              D5 m' (fun X => g X i' j') (Q *ᵥ W)) := fun k => by
      rw [hD5_g W hW i j k, hD5_g W hW j i k, hD5_g W hW k i j]
      have hs2 : (∑ j' : Fin 5, ∑ i' : Fin 5, ∑ m' : Fin 5,
            L j' j * L i' i * L m' k * D5 j' (fun X => g X i' m') (Q *ᵥ W)) =
          ∑ i' : Fin 5, ∑ j' : Fin 5, ∑ m' : Fin 5,
            L i' i * L j' j * L m' k * D5 j' (fun X => g X i' m') (Q *ᵥ W) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun j' _ =>
          Finset.sum_congr rfl fun m' _ => by ring
      have hs3 : (∑ m' : Fin 5, ∑ i' : Fin 5, ∑ j' : Fin 5,
            L m' k * L i' i * L j' j * D5 m' (fun X => g X i' j') (Q *ᵥ W)) =
          ∑ i' : Fin 5, ∑ j' : Fin 5, ∑ m' : Fin 5,
            L i' i * L j' j * L m' k * D5 m' (fun X => g X i' j') (Q *ᵥ W) := by
        calc ∑ m' : Fin 5, ∑ i' : Fin 5, ∑ j' : Fin 5,
                L m' k * L i' i * L j' j * D5 m' (fun X => g X i' j') (Q *ᵥ W)
            = ∑ i' : Fin 5, ∑ m' : Fin 5, ∑ j' : Fin 5,
                L m' k * L i' i * L j' j * D5 m' (fun X => g X i' j') (Q *ᵥ W) := Finset.sum_comm
          _ = ∑ i' : Fin 5, ∑ j' : Fin 5, ∑ m' : Fin 5,
                L m' k * L i' i * L j' j * D5 m' (fun X => g X i' j') (Q *ᵥ W) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun j' _ =>
              Finset.sum_congr rfl fun m' _ => by ring
      rw [hs2, hs3, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i' _ => ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j' _ => ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m' _ => by ring
    let B : Fin 5 → Fin 5 → Fin 5 → ℝ := fun i' j' m' =>
      D5 i' (fun X => g X j' m') (Q *ᵥ W) + D5 j' (fun X => g X i' m') (Q *ᵥ W) -
        D5 m' (fun X => g X i' j') (Q *ᵥ W)
    have hbig : ∑ k : Fin 5, (Lᵀ * (g (Q *ᵥ W))⁻¹ * L) a k *
          (D5 i (fun X => orthPull Q g X j k) W + D5 j (fun X => orthPull Q g X i k) W -
            D5 k (fun X => orthPull Q g X i j) W) =
        ∑ a' : Fin 5, ∑ i' : Fin 5, ∑ j' : Fin 5,
          L a' a * L i' i * L j' j * ∑ k' : Fin 5, (g (Q *ᵥ W))⁻¹ a' k' * B i' j' k' := by
      have hexp : ∀ k : Fin 5, (Lᵀ * (g (Q *ᵥ W))⁻¹ * L) a k *
          (D5 i (fun X => orthPull Q g X j k) W + D5 j (fun X => orthPull Q g X i k) W -
            D5 k (fun X => orthPull Q g X i j) W) =
          ∑ a' : Fin 5, ∑ i' : Fin 5, ∑ j' : Fin 5, ∑ k' : Fin 5, ∑ m' : Fin 5,
            (L k' k * L m' k) * (L a' a * L i' i * L j' j * (g (Q *ᵥ W))⁻¹ a' k' * B i' j' m') := by
        intro k
        rw [hinv_e k, hbr k, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a' _ => ?_
        rw [Finset.sum_mul]
        calc ∑ k' : Fin 5, L a' a * L k' k * (g (Q *ᵥ W))⁻¹ a' k' *
                ∑ i' : Fin 5, ∑ j' : Fin 5, ∑ m' : Fin 5, L i' i * L j' j * L m' k * B i' j' m'
            = ∑ k' : Fin 5, ∑ i' : Fin 5, ∑ j' : Fin 5, ∑ m' : Fin 5,
                (L k' k * L m' k) * (L a' a * L i' i * L j' j * (g (Q *ᵥ W))⁻¹ a' k' * B i' j' m') := by
              refine Finset.sum_congr rfl fun k' _ => ?_
              simp only [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun j' _ =>
                Finset.sum_congr rfl fun m' _ => by ring
          _ = ∑ i' : Fin 5, ∑ k' : Fin 5, ∑ j' : Fin 5, ∑ m' : Fin 5, _ := Finset.sum_comm
          _ = ∑ i' : Fin 5, ∑ j' : Fin 5, ∑ k' : Fin 5, ∑ m' : Fin 5, _ :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      simp_rw [hexp]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a' _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i' _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j' _ => ?_
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k' _ => ?_
      rw [Finset.sum_comm]
      calc ∑ m' : Fin 5, ∑ k : Fin 5,
              L k' k * L m' k * (L a' a * L i' i * L j' j * (g (Q *ᵥ W))⁻¹ a' k' * B i' j' m')
          = ∑ m' : Fin 5, (∑ k : Fin 5, L k' k * L m' k) *
              (L a' a * L i' i * L j' j * (g (Q *ᵥ W))⁻¹ a' k' * B i' j' m') :=
            Finset.sum_congr rfl fun m' _ => (Finset.sum_mul _ _ _).symm
        _ = L a' a * L i' i * L j' j * ((g (Q *ᵥ W))⁻¹ a' k' * B i' j' k') := by
            simp_rw [hsum_row k']
            simp [mul_assoc]
    rw [hbig, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i' _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j' _ => by ring
  -- Differentiability of `christoffel5 g` at `Q *ᵥ Z` for computing `D5` of `christoffel5`.
  have hdiff_chr : ∀ a' i' j' : Fin 5, DifferentiableAt ℝ (fun X => christoffel5 g X a' i' j') (Q *ᵥ Z) := by
    intro a' i' j'
    have hQZ := hQW Z hZ
    have hcd_fprod : ∀ {ι : Type} [DecidableEq ι] (s : Finset ι) (F : ι → Vec4 → ℝ),
        (∀ x ∈ s, ContDiffOn ℝ ∞ (F x) (ext4 R₀)) →
        ContDiffOn ℝ ∞ (fun X => ∏ x ∈ s, F x X) (ext4 R₀) := by
      intro ι _ s F hF
      induction s using Finset.induction_on with
      | empty => simpa using (contDiffOn_const (c := (1 : ℝ)))
      | @insert x t hx ih =>
        have heq : (fun X => ∏ y ∈ insert x t, F y X) = fun X => F x X * ∏ y ∈ t, F y X := by
          ext X; exact Finset.prod_insert hx
        rw [heq]
        exact (hF x (Finset.mem_insert_self x t)).mul
          (ih fun y hy => hF y (Finset.mem_insert_of_mem hy))
    have hdet_cd : ContDiffOn ℝ ∞ (fun X => (g X).det) (ext4 R₀) := by
      have heq : (fun X => (g X).det) =
          fun X => ∑ σ : Equiv.Perm (Fin 5), ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ r : Fin 5, g X (σ r) r := by
        ext X; simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
      rw [heq]
      exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul
        (hcd_fprod Finset.univ (fun r X => g X (σ r) r) fun r _ => hsm (σ r) r)
    have hinv_cd : ∀ r c : Fin 5, ContDiffOn ℝ ∞ (fun X => (g X)⁻¹ r c) (ext4 R₀) := fun r c => by
      have heq : (fun X => (g X)⁻¹ r c) =
          fun X => ((g X).det)⁻¹ * ((g X).updateRow c (Pi.single r 1)).det := by
        ext X; rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Matrix.adjugate_apply, Ring.inverse_eq_inv']
      rw [heq]
      refine (hdet_cd.inv hdet).mul ?_
      have hadj : (fun X => ((g X).updateRow c (Pi.single r 1)).det) =
          fun X => ∑ σ : Equiv.Perm (Fin 5), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
            ∏ k : Fin 5, (if σ k = c then Pi.single (M := fun _ => ℝ) r (1 : ℝ) k else g X (σ k) k) := by
        ext X
        simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
        refine Finset.sum_congr rfl fun σ _ => congrArg _ (Finset.prod_congr rfl fun k _ => ?_)
        by_cases h : σ k = c
        · simp [h, Matrix.updateRow_self]
        · simp [h, Matrix.updateRow_ne]
      rw [hadj]
      refine ContDiffOn.sum fun σ _ => contDiffOn_const.mul
        (hcd_fprod Finset.univ (fun k X => if σ k = c then Pi.single (M := fun _ => ℝ) r (1 : ℝ) k else g X (σ k) k)
          fun k _ => ?_)
      by_cases h : σ k = c
      · simp only [h, ite_true]; exact contDiffOn_const
      · simp only [h, ite_false]; exact hsm (σ k) k
    have hD5_cd : ∀ μ r c : Fin 5, ContDiffOn ℝ ∞ (D5 μ (fun X => g X r c)) (ext4 R₀) := fun μ r c => by
      refine Fin.cases ?_ (fun m => contDiffOn_D4_top hopen (hsm r c) m) μ
      have h0 : D5 0 (fun X => g X r c) = fun _ => 0 := funext fun X => D5_zero _ X
      rw [h0]; exact contDiffOn_const
    have hchr_cd : ContDiffOn ℝ ∞ (fun X => christoffel5 g X a' i' j') (ext4 R₀) := by
      unfold christoffel5 Coordinate.christoffel
      exact contDiffOn_const.mul (ContDiffOn.sum fun k _ =>
        (hinv_cd a' k).mul (((hD5_cd i' j' k).add (hD5_cd j' i' k)).sub (hD5_cd k i' j')))
    exact (hchr_cd.differentiableOn (by simp) _ hQZ).differentiableAt (hopen.mem_nhds hQZ)
  have hD5_chr : ∀ μ a r c : Fin 5,
      D5 μ (fun X => christoffel5 (orthPull Q g) X a r c) Z =
        ∑ μ' : Fin 5, ∑ a' : Fin 5, ∑ r' : Fin 5, ∑ c' : Fin 5,
          L μ' μ * L a' a * L r' r * L c' c *
            D5 μ' (fun X => christoffel5 g X a' r' c') (Q *ᵥ Z) := by
    intro μ a r c
    have hD5_congr : ∀ {f₁ f₂ : Vec4 → ℝ}, (∀ W ∈ ext4 R₀, f₁ W = f₂ W) → D5 μ f₁ Z = D5 μ f₂ Z :=
      fun heq => Fin.cases (by simp [D5_zero]) (fun m => D4_congr_open m hopen hZ heq) μ
    rw [hD5_congr (fun W hW => hchr W hW a r c)]
    have hdiff_t : ∀ a' r' c' : Fin 5,
        DifferentiableAt ℝ (fun X => christoffel5 g (Q *ᵥ X) a' r' c') Z := fun a' r' c' =>
      (hdiff_chr a' r' c').comp Z Q.mulVecLin.toContinuousLinearMap.differentiableAt
    have hD5_sum : ∀ {ι : Type} (s : Finset ι) (F : ι → Vec4 → ℝ),
        (∀ x ∈ s, DifferentiableAt ℝ (F x) Z) →
        D5 μ (fun X => ∑ x ∈ s, F x X) Z = ∑ x ∈ s, D5 μ (F x) Z := by
      intro ι s F hF
      refine Fin.cases (by simp [D5_zero]) (fun m => ?_) μ
      rw [D5_succ]; simp_rw [D5_succ]; unfold D4
      have hhas : HasFDerivAt (fun X => ∑ x ∈ s, F x X) (∑ x ∈ s, fderiv ℝ (F x) Z) Z := by
        have hfun : (fun X => ∑ x ∈ s, F x X) = ∑ x ∈ s, F x := by ext X; simp [Finset.sum_apply]
        rw [hfun]
        exact HasFDerivAt.sum fun x hx => (hF x hx).hasFDerivAt
      rw [hhas.fderiv, _root_.sum_apply]
    have hdiff_c : ∀ a' r' : Fin 5,
        DifferentiableAt ℝ (fun X => ∑ c' : Fin 5, L a' a * L r' r * L c' c * christoffel5 g (Q *ᵥ X) a' r' c') Z :=
      fun a' r' => by
        have hfun : (fun X => ∑ c' : Fin 5, L a' a * L r' r * L c' c * christoffel5 g (Q *ᵥ X) a' r' c') =
            ∑ c' : Fin 5, fun X => L a' a * L r' r * L c' c * christoffel5 g (Q *ᵥ X) a' r' c' := by
          ext X; simp [Finset.sum_apply]
        rw [hfun]; exact DifferentiableAt.sum fun c' _ => (hdiff_t a' r' c').const_mul _
    have hdiff_rc : ∀ a' : Fin 5,
        DifferentiableAt ℝ (fun X => ∑ r' : Fin 5, ∑ c' : Fin 5,
          L a' a * L r' r * L c' c * christoffel5 g (Q *ᵥ X) a' r' c') Z := fun a' => by
        have hfun : (fun X => ∑ r' : Fin 5, ∑ c' : Fin 5,
            L a' a * L r' r * L c' c * christoffel5 g (Q *ᵥ X) a' r' c') =
            ∑ r' : Fin 5, fun X => ∑ c' : Fin 5,
              L a' a * L r' r * L c' c * christoffel5 g (Q *ᵥ X) a' r' c' := by
          ext X; simp [Finset.sum_apply]
        rw [hfun]; exact DifferentiableAt.sum fun r' _ => hdiff_c a' r'
    let Fa : Fin 5 → Vec4 → ℝ := fun a' X => ∑ r' : Fin 5, ∑ c' : Fin 5,
      L a' a * L r' r * L c' c * christoffel5 g (Q *ᵥ X) a' r' c'
    change D5 μ (fun X => ∑ a' : Fin 5, Fa a' X) Z = _
    rw [hD5_sum Finset.univ Fa (fun a' _ => hdiff_rc a')]
    have hstep : ∀ a' : Fin 5,
        D5 μ (Fa a') Z =
          ∑ r' : Fin 5, ∑ c' : Fin 5, ∑ μ' : Fin 5,
            L μ' μ * L a' a * L r' r * L c' c *
              D5 μ' (fun X => christoffel5 g X a' r' c') (Q *ᵥ Z) := fun a' => by
      let Fr : Fin 5 → Vec4 → ℝ := fun r' X => ∑ c' : Fin 5,
        L a' a * L r' r * L c' c * christoffel5 g (Q *ᵥ X) a' r' c'
      change D5 μ (fun X => ∑ r' : Fin 5, Fr r' X) Z = _
      rw [hD5_sum Finset.univ Fr (fun r' _ => hdiff_c a' r')]
      refine Finset.sum_congr rfl fun r' _ => ?_
      let Fc : Fin 5 → Vec4 → ℝ := fun c' X =>
        L a' a * L r' r * L c' c * christoffel5 g (Q *ᵥ X) a' r' c'
      change D5 μ (fun X => ∑ c' : Fin 5, Fc c' X) Z = _
      rw [hD5_sum Finset.univ Fc (fun c' _ => (hdiff_t a' r' c').const_mul _)]
      refine Finset.sum_congr rfl fun c' _ => ?_
      have hcm : D5 μ (fun X => (L a' a * L r' r * L c' c) * christoffel5 g (Q *ᵥ X) a' r' c') Z =
          (L a' a * L r' r * L c' c) * D5 μ (fun X => christoffel5 g (Q *ᵥ X) a' r' c') Z := by
        refine Fin.cases (by simp [D5_zero]) (fun m => ?_) μ
        rw [D5_succ, D5_succ]; exact D4_const_mul _ m (hdiff_t a' r' c')
      rw [hcm, D5_comp_orth μ (hdiff_chr a' r' c'), Finset.mul_sum]
      refine Finset.sum_congr rfl fun μ' _ => by ring
    simp_rw [hstep]
    calc ∑ a' : Fin 5, ∑ r' : Fin 5, ∑ c' : Fin 5, ∑ μ' : Fin 5,
            L μ' μ * L a' a * L r' r * L c' c * D5 μ' (fun X => christoffel5 g X a' r' c') (Q *ᵥ Z)
        = ∑ a' : Fin 5, ∑ r' : Fin 5, ∑ μ' : Fin 5, ∑ c' : Fin 5, _ :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ a' : Fin 5, ∑ μ' : Fin 5, ∑ r' : Fin 5, ∑ c' : Fin 5, _ :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ μ' : Fin 5, ∑ a' : Fin 5, ∑ r' : Fin 5, ∑ c' : Fin 5, _ := Finset.sum_comm
  ext i j
  simp only [ricci5, Coordinate.ricci, Coordinate.riemann, Matrix.mul_apply, Matrix.transpose_apply]
  -- Evaluate the four pieces using the orthogonal pair-contraction identity `hpair`.
  have hpair : ∀ (H : Fin 5 → Fin 5 → ℝ),
      ∑ a : Fin 5, ∑ x : Fin 5, ∑ y : Fin 5, L x a * L y a * H x y = ∑ x : Fin 5, H x x := by
    intro H
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    have h1 : ∀ y : Fin 5, ∑ a : Fin 5, L x a * L y a * H x y =
        (∑ a : Fin 5, L x a * L y a) * H x y := fun y => (Finset.sum_mul _ _ _).symm
    simp_rw [h1, hsum_row x]
    simp
  have hT1 : ∑ a : Fin 5, D5 a (fun X => christoffel5 (orthPull Q g) X a j i) Z =
      ∑ i' : Fin 5, ∑ j' : Fin 5, L i' i * L j' j *
        ∑ a' : Fin 5, D5 a' (fun X => christoffel5 g X a' j' i') (Q *ᵥ Z) := by
    simp_rw [hD5_chr]
    have hre : ∀ a : Fin 5,
        (∑ μ' : Fin 5, ∑ a' : Fin 5, ∑ j' : Fin 5, ∑ i' : Fin 5,
          L μ' a * L a' a * L j' j * L i' i * D5 μ' (fun X => christoffel5 g X a' j' i') (Q *ᵥ Z)) =
        ∑ μ' : Fin 5, ∑ a' : Fin 5, L μ' a * L a' a *
          (∑ j' : Fin 5, ∑ i' : Fin 5, L j' j * L i' i *
            D5 μ' (fun X => christoffel5 g X a' j' i') (Q *ᵥ Z)) := fun a => by
      refine Finset.sum_congr rfl fun μ' _ => Finset.sum_congr rfl fun a' _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j' _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i' _ => by ring
    simp_rw [hre]
    rw [hpair]
    calc ∑ a' : Fin 5, ∑ j' : Fin 5, ∑ i' : Fin 5,
            L j' j * L i' i * D5 a' (fun X => christoffel5 g X a' j' i') (Q *ᵥ Z)
        = ∑ j' : Fin 5, ∑ a' : Fin 5, ∑ i' : Fin 5,
            L j' j * L i' i * D5 a' (fun X => christoffel5 g X a' j' i') (Q *ᵥ Z) := Finset.sum_comm
      _ = ∑ j' : Fin 5, ∑ i' : Fin 5, ∑ a' : Fin 5,
            L j' j * L i' i * D5 a' (fun X => christoffel5 g X a' j' i') (Q *ᵥ Z) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ i' : Fin 5, ∑ j' : Fin 5, ∑ a' : Fin 5,
            L j' j * L i' i * D5 a' (fun X => christoffel5 g X a' j' i') (Q *ᵥ Z) := Finset.sum_comm
      _ = ∑ i' : Fin 5, ∑ j' : Fin 5, L i' i * L j' j *
            ∑ a' : Fin 5, D5 a' (fun X => christoffel5 g X a' j' i') (Q *ᵥ Z) := by
          refine Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun j' _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a' _ => by ring
  have hT2 : ∑ a : Fin 5, D5 j (fun X => christoffel5 (orthPull Q g) X a a i) Z =
      ∑ i' : Fin 5, ∑ j' : Fin 5, L i' i * L j' j *
        ∑ a' : Fin 5, D5 j' (fun X => christoffel5 g X a' a' i') (Q *ᵥ Z) := by
    simp_rw [hD5_chr]
    have hre : ∀ a : Fin 5,
        (∑ j' : Fin 5, ∑ a' : Fin 5, ∑ b' : Fin 5, ∑ i' : Fin 5,
          L j' j * L a' a * L b' a * L i' i * D5 j' (fun X => christoffel5 g X a' b' i') (Q *ᵥ Z)) =
        ∑ a' : Fin 5, ∑ b' : Fin 5, L a' a * L b' a *
          (∑ j' : Fin 5, ∑ i' : Fin 5, L j' j * L i' i *
            D5 j' (fun X => christoffel5 g X a' b' i') (Q *ᵥ Z)) := fun a => by
      calc ∑ j' : Fin 5, ∑ a' : Fin 5, ∑ b' : Fin 5, ∑ i' : Fin 5,
              L j' j * L a' a * L b' a * L i' i * D5 j' (fun X => christoffel5 g X a' b' i') (Q *ᵥ Z)
          = ∑ a' : Fin 5, ∑ j' : Fin 5, ∑ b' : Fin 5, ∑ i' : Fin 5,
              L j' j * L a' a * L b' a * L i' i * D5 j' (fun X => christoffel5 g X a' b' i') (Q *ᵥ Z) := Finset.sum_comm
        _ = ∑ a' : Fin 5, ∑ b' : Fin 5, ∑ j' : Fin 5, ∑ i' : Fin 5,
              L j' j * L a' a * L b' a * L i' i * D5 j' (fun X => christoffel5 g X a' b' i') (Q *ᵥ Z) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := by
            refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j' _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i' _ => by ring
    simp_rw [hre]
    rw [hpair]
    calc ∑ a' : Fin 5, ∑ j' : Fin 5, ∑ i' : Fin 5,
            L j' j * L i' i * D5 j' (fun X => christoffel5 g X a' a' i') (Q *ᵥ Z)
        = ∑ j' : Fin 5, ∑ a' : Fin 5, ∑ i' : Fin 5,
            L j' j * L i' i * D5 j' (fun X => christoffel5 g X a' a' i') (Q *ᵥ Z) := Finset.sum_comm
      _ = ∑ j' : Fin 5, ∑ i' : Fin 5, ∑ a' : Fin 5,
            L j' j * L i' i * D5 j' (fun X => christoffel5 g X a' a' i') (Q *ᵥ Z) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ i' : Fin 5, ∑ j' : Fin 5, ∑ a' : Fin 5,
            L j' j * L i' i * D5 j' (fun X => christoffel5 g X a' a' i') (Q *ᵥ Z) := Finset.sum_comm
      _ = ∑ i' : Fin 5, ∑ j' : Fin 5, L i' i * L j' j *
            ∑ a' : Fin 5, D5 j' (fun X => christoffel5 g X a' a' i') (Q *ᵥ Z) := by
          refine Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun j' _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a' _ => by ring
  have hQ_contract : ∀ (F : Fin 5 → Fin 5 → Fin 5 → Fin 5 → Fin 5 → Fin 5 → ℝ),
      (∑ a : Fin 5, ∑ k : Fin 5,
        (∑ a' : Fin 5, ∑ b' : Fin 5, ∑ k' : Fin 5, L a' a * L b' a * L k' k *
          (∑ m' : Fin 5, ∑ j' : Fin 5, ∑ i' : Fin 5, L m' k * L j' j * L i' i *
            F a' b' k' m' j' i'))) =
      ∑ i' : Fin 5, ∑ j' : Fin 5, L i' i * L j' j *
        ∑ a' : Fin 5, ∑ k' : Fin 5, F a' a' k' k' j' i' := by
    intro F
    have hk_step : ∀ a : Fin 5,
        (∑ k : Fin 5, ∑ a' : Fin 5, ∑ b' : Fin 5, ∑ k' : Fin 5, L a' a * L b' a * L k' k *
          (∑ m' : Fin 5, ∑ j' : Fin 5, ∑ i' : Fin 5, L m' k * L j' j * L i' i *
            F a' b' k' m' j' i')) =
        ∑ a' : Fin 5, ∑ b' : Fin 5, L a' a * L b' a *
          (∑ k' : Fin 5, ∑ j' : Fin 5, ∑ i' : Fin 5, L j' j * L i' i * F a' b' k' k' j' i') := by
      intro a
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a' _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b' _ => ?_
      have hfactor : ∀ k : Fin 5,
          (∑ k' : Fin 5, L a' a * L b' a * L k' k *
            ∑ m' : Fin 5, ∑ j' : Fin 5, ∑ i' : Fin 5, L m' k * L j' j * L i' i *
              F a' b' k' m' j' i') =
          (L a' a * L b' a) *
            (∑ k' : Fin 5, ∑ m' : Fin 5, L k' k * L m' k *
              (∑ j' : Fin 5, ∑ i' : Fin 5, L j' j * L i' i * F a' b' k' m' j' i')) := fun k => by
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k' _ => Finset.sum_congr rfl fun m' _ =>
          Finset.sum_congr rfl fun j' _ => Finset.sum_congr rfl fun i' _ => by ring
      simp_rw [hfactor]
      rw [← Finset.mul_sum, hpair]
    simp_rw [hk_step]
    rw [hpair]
    calc ∑ a' : Fin 5, ∑ k' : Fin 5, ∑ j' : Fin 5, ∑ i' : Fin 5,
            L j' j * L i' i * F a' a' k' k' j' i'
        = ∑ a' : Fin 5, ∑ j' : Fin 5, ∑ k' : Fin 5, ∑ i' : Fin 5,
            L j' j * L i' i * F a' a' k' k' j' i' :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ j' : Fin 5, ∑ a' : Fin 5, ∑ k' : Fin 5, ∑ i' : Fin 5,
            L j' j * L i' i * F a' a' k' k' j' i' := Finset.sum_comm
      _ = ∑ j' : Fin 5, ∑ a' : Fin 5, ∑ i' : Fin 5, ∑ k' : Fin 5,
            L j' j * L i' i * F a' a' k' k' j' i' :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ j' : Fin 5, ∑ i' : Fin 5, ∑ a' : Fin 5, ∑ k' : Fin 5,
            L j' j * L i' i * F a' a' k' k' j' i' :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ i' : Fin 5, ∑ j' : Fin 5, ∑ a' : Fin 5, ∑ k' : Fin 5,
            L j' j * L i' i * F a' a' k' k' j' i' := Finset.sum_comm
      _ = ∑ i' : Fin 5, ∑ j' : Fin 5, L i' i * L j' j *
            ∑ a' : Fin 5, ∑ k' : Fin 5, F a' a' k' k' j' i' := by
          refine Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun j' _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a' _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k' _ => by ring
  have hT3 : ∑ a : Fin 5, ∑ k : Fin 5,
      christoffel5 (orthPull Q g) Z a a k * christoffel5 (orthPull Q g) Z k j i =
      ∑ i' : Fin 5, ∑ j' : Fin 5, L i' i * L j' j *
        ∑ a' : Fin 5, ∑ k' : Fin 5,
          christoffel5 g (Q *ᵥ Z) a' a' k' * christoffel5 g (Q *ᵥ Z) k' j' i' := by
    have heq : ∀ a k : Fin 5,
        christoffel5 (orthPull Q g) Z a a k * christoffel5 (orthPull Q g) Z k j i =
        ∑ a' : Fin 5, ∑ b' : Fin 5, ∑ k' : Fin 5, L a' a * L b' a * L k' k *
          (∑ m' : Fin 5, ∑ j' : Fin 5, ∑ i' : Fin 5, L m' k * L j' j * L i' i *
            (christoffel5 g (Q *ᵥ Z) a' b' k' * christoffel5 g (Q *ᵥ Z) m' j' i')) := by
      intro a k
      rw [hchr Z hZ a a k, hchr Z hZ k j i]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a' _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b' _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k' _ => ?_
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m' _ => Finset.sum_congr rfl fun j' _ =>
        Finset.sum_congr rfl fun i' _ => by ring
    simp_rw [heq]
    exact hQ_contract (fun a' b' k' m' j' i' =>
      christoffel5 g (Q *ᵥ Z) a' b' k' * christoffel5 g (Q *ᵥ Z) m' j' i')
  have hT4 : ∑ a : Fin 5, ∑ k : Fin 5,
      christoffel5 (orthPull Q g) Z a j k * christoffel5 (orthPull Q g) Z k a i =
      ∑ i' : Fin 5, ∑ j' : Fin 5, L i' i * L j' j *
        ∑ a' : Fin 5, ∑ k' : Fin 5,
          christoffel5 g (Q *ᵥ Z) a' j' k' * christoffel5 g (Q *ᵥ Z) k' a' i' := by
    have heq : ∀ a k : Fin 5,
        christoffel5 (orthPull Q g) Z a j k * christoffel5 (orthPull Q g) Z k a i =
        ∑ a' : Fin 5, ∑ b' : Fin 5, ∑ k' : Fin 5, L a' a * L b' a * L k' k *
          (∑ m' : Fin 5, ∑ j' : Fin 5, ∑ i' : Fin 5, L m' k * L j' j * L i' i *
            (christoffel5 g (Q *ᵥ Z) a' j' k' * christoffel5 g (Q *ᵥ Z) m' b' i')) := by
      intro a k
      rw [hchr Z hZ a j k, hchr Z hZ k a i]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a' _ => ?_
      have hmid : (∑ j' : Fin 5, ∑ k' : Fin 5,
            L a' a * L j' j * L k' k * christoffel5 g (Q *ᵥ Z) a' j' k') *
          (∑ m' : Fin 5, ∑ b' : Fin 5, ∑ i' : Fin 5,
            L m' k * L b' a * L i' i * christoffel5 g (Q *ᵥ Z) m' b' i') =
          ∑ j' : Fin 5, ∑ k' : Fin 5, ∑ m' : Fin 5, ∑ b' : Fin 5, ∑ i' : Fin 5,
            L a' a * L b' a * L k' k * (L m' k * L j' j * L i' i *
              (christoffel5 g (Q *ᵥ Z) a' j' k' * christoffel5 g (Q *ᵥ Z) m' b' i')) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j' _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k' _ => ?_
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m' _ => Finset.sum_congr rfl fun b' _ =>
          Finset.sum_congr rfl fun i' _ => by ring
      rw [hmid]
      calc ∑ j' : Fin 5, ∑ k' : Fin 5, ∑ m' : Fin 5, ∑ b' : Fin 5, ∑ i' : Fin 5,
              L a' a * L b' a * L k' k * (L m' k * L j' j * L i' i *
                (christoffel5 g (Q *ᵥ Z) a' j' k' * christoffel5 g (Q *ᵥ Z) m' b' i'))
          = ∑ k' : Fin 5, ∑ j' : Fin 5, ∑ m' : Fin 5, ∑ b' : Fin 5, ∑ i' : Fin 5, _ := Finset.sum_comm
        _ = ∑ k' : Fin 5, ∑ m' : Fin 5, ∑ j' : Fin 5, ∑ b' : Fin 5, ∑ i' : Fin 5, _ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ k' : Fin 5, ∑ m' : Fin 5, ∑ b' : Fin 5, ∑ j' : Fin 5, ∑ i' : Fin 5, _ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ k' : Fin 5, ∑ b' : Fin 5, ∑ m' : Fin 5, ∑ j' : Fin 5, ∑ i' : Fin 5, _ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ b' : Fin 5, ∑ k' : Fin 5, ∑ m' : Fin 5, ∑ j' : Fin 5, ∑ i' : Fin 5, _ := Finset.sum_comm
        _ = _ := by
            refine Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun k' _ => ?_
            simp only [Finset.mul_sum]
    simp_rw [heq]
    exact hQ_contract (fun a' b' k' m' j' i' =>
      christoffel5 g (Q *ᵥ Z) a' j' k' * christoffel5 g (Q *ᵥ Z) m' b' i')
  have hsplit : ∑ a : Fin 5,
      (D5 a (fun X => christoffel5 (orthPull Q g) X a j i) Z -
        D5 j (fun X => christoffel5 (orthPull Q g) X a a i) Z +
        ∑ k : Fin 5, (christoffel5 (orthPull Q g) Z a a k * christoffel5 (orthPull Q g) Z k j i -
          christoffel5 (orthPull Q g) Z a j k * christoffel5 (orthPull Q g) Z k a i)) =
      (∑ a : Fin 5, D5 a (fun X => christoffel5 (orthPull Q g) X a j i) Z) -
      (∑ a : Fin 5, D5 j (fun X => christoffel5 (orthPull Q g) X a a i) Z) +
      (∑ a : Fin 5, ∑ k : Fin 5, christoffel5 (orthPull Q g) Z a a k * christoffel5 (orthPull Q g) Z k j i) -
      (∑ a : Fin 5, ∑ k : Fin 5, christoffel5 (orthPull Q g) Z a j k * christoffel5 (orthPull Q g) Z k a i) := by
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]; ring
  rw [hsplit, hT1, hT2, hT3, hT4]
  have hrhs : ∑ x : Fin 5, (∑ x_1 : Fin 5, L x_1 i *
      ∑ a' : Fin 5, (D5 a' (fun X => christoffel5 g X a' x x_1) (Q *ᵥ Z) -
        D5 x (fun X => christoffel5 g X a' a' x_1) (Q *ᵥ Z) +
        ∑ k' : Fin 5, (christoffel5 g (Q *ᵥ Z) a' a' k' * christoffel5 g (Q *ᵥ Z) k' x x_1 -
          christoffel5 g (Q *ᵥ Z) a' x k' * christoffel5 g (Q *ᵥ Z) k' a' x_1))) * L x j =
      ∑ i' : Fin 5, ∑ j' : Fin 5, L i' i * L j' j *
        ((∑ a' : Fin 5, D5 a' (fun X => christoffel5 g X a' j' i') (Q *ᵥ Z)) -
         (∑ a' : Fin 5, D5 j' (fun X => christoffel5 g X a' a' i') (Q *ᵥ Z)) +
         (∑ a' : Fin 5, ∑ k' : Fin 5, christoffel5 g (Q *ᵥ Z) a' a' k' * christoffel5 g (Q *ᵥ Z) k' j' i') -
         (∑ a' : Fin 5, ∑ k' : Fin 5, christoffel5 g (Q *ᵥ Z) a' j' k' * christoffel5 g (Q *ᵥ Z) k' a' i')) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun j' _ => ?_
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]; ring
  rw [hrhs]
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun j' _ => ?_
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring

/-! ### Automatic `metricOdd = circularMixed` Extraction from `U(1)²`-Invariance and Circularity -/

/-- Polar slice point `![p, 0, q₀, 0]` in `Vec4`. -/
def sliceVec (p q₀ : ℝ) : Vec4 := ![p, 0, q₀, 0]

theorem rad4_sliceVec (p q₀ : ℝ) : rad4 (sliceVec p q₀) = rad2 p q₀ := by
  simp [rad4, rad2, sliceVec, Fin.sum_univ_four]

private theorem exists_angle_polar (a b : ℝ) :
    ∃ θ : ℝ, Real.sqrt (a ^ 2 + b ^ 2) * Real.cos θ = a ∧
      Real.sqrt (a ^ 2 + b ^ 2) * Real.sin θ = b := by
  set r := Real.sqrt (a ^ 2 + b ^ 2)
  by_cases hr : r = 0
  · have hsq : a ^ 2 + b ^ 2 = 0 := by
      have h := congrArg (· ^ 2) hr
      rw [Real.sq_sqrt (by positivity), zero_pow (by norm_num)] at h
      exact h
    have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    exact ⟨0, by simp [hr, ha], by simp [hr, hb]⟩
  · have hr_pos : 0 < r := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hr)
    have hsq : r ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
    have hca : -1 ≤ a / r := by
      rw [le_div_iff₀ hr_pos]; nlinarith [sq_nonneg b]
    have hcb : a / r ≤ 1 := by
      rw [div_le_iff₀ hr_pos]; nlinarith [sq_nonneg b]
    have hsin_sq : Real.sqrt (1 - (a / r) ^ 2) = |b| / r := by
      have h1 : 1 - (a / r) ^ 2 = (|b| / r) ^ 2 := by
        rw [div_pow, div_pow, sq_abs, one_sub_div (pow_ne_zero 2 hr_pos.ne'), hsq]; ring
      rw [h1, Real.sqrt_sq (div_nonneg (abs_nonneg b) hr_pos.le)]
    by_cases hb : 0 ≤ b
    · refine ⟨Real.arccos (a / r), ?_, ?_⟩
      · rw [Real.cos_arccos hca hcb]; field_simp [hr_pos.ne']
      · rw [Real.sin_arccos, hsin_sq, abs_of_nonneg hb]; field_simp [hr_pos.ne']
    · refine ⟨-Real.arccos (a / r), ?_, ?_⟩
      · rw [Real.cos_neg, Real.cos_arccos hca hcb]; field_simp [hr_pos.ne']
      · rw [Real.sin_neg, Real.sin_arccos, hsin_sq, abs_of_neg (lt_of_not_ge hb)]
        field_simp [hr_pos.ne']

/-- Axial oddness on the slice: `blockRot π 0` and `blockRot 0 π` force off-plane entries to vanish
at the corresponding axes (`p = 0` or `q₀ = 0`). -/
theorem axis_vanishing_of_inv {g : Vec4 → Mat5} {R₀ : ℝ}
    (hinv : ∀ θ₁ θ₂, ∀ Z ∈ ext4 R₀, orthPull (blockRot θ₁ θ₂) g Z = g Z) :
    (∀ q₀ : ℝ, R₀ < |q₀| →
      g ![0, 0, q₀, 0] 0 2 = 0 ∧ g ![0, 0, q₀, 0] 2 4 = 0 ∧ g ![0, 0, q₀, 0] 1 3 = 0) ∧
    (∀ p : ℝ, R₀ < |p| →
      g ![p, 0, 0, 0] 0 4 = 0 ∧ g ![p, 0, 0, 0] 2 4 = 0 ∧ g ![p, 0, 0, 0] 1 3 = 0) := by
  have hpi0 : liftMat4 (blockRot π 0) = Matrix.diagonal ![1, -1, -1, 1, 1] := by
    ext i j
    refine Fin.cases
      (Fin.cases (by simp) (fun j' => by simp [(Fin.succ_ne_zero j').symm]) j)
      (fun i' => Fin.cases (by simp [Fin.succ_ne_zero])
        (fun j' => by
          simp only [liftMat4_succ_succ, Matrix.diagonal_apply, Fin.succ_inj, Matrix.cons_val_succ]
          fin_cases i' <;> fin_cases j' <;> simp [blockRot]) j) i
  have h0pi : liftMat4 (blockRot 0 π) = Matrix.diagonal ![1, 1, 1, -1, -1] := by
    ext i j
    refine Fin.cases
      (Fin.cases (by simp) (fun j' => by simp [(Fin.succ_ne_zero j').symm]) j)
      (fun i' => Fin.cases (by simp [Fin.succ_ne_zero])
        (fun j' => by
          simp only [liftMat4_succ_succ, Matrix.diagonal_apply, Fin.succ_inj, Matrix.cons_val_succ]
          fin_cases i' <;> fin_cases j' <;> simp [blockRot]) j) i
  constructor
  · intro q₀ hq
    have hZ : (![0, 0, q₀, 0] : Vec4) ∈ ext4 R₀ := by
      show R₀ < rad4 ![0, 0, q₀, 0]
      simpa [rad4, Fin.sum_univ_four, Real.sqrt_sq_eq_abs] using hq
    have hfix : blockRot π 0 *ᵥ ![0, 0, q₀, 0] = ![0, 0, q₀, 0] := by
      ext i; fin_cases i <;> simp [blockRot, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    have heq := hinv π 0 ![0, 0, q₀, 0] hZ
    rw [orthPull, hfix, hpi0, Matrix.diagonal_transpose] at heq
    have h02 := congrFun (congrFun heq 0) 2
    have h24 := congrFun (congrFun heq 2) 4
    have h13 := congrFun (congrFun heq 1) 3
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons,
      Matrix.tail_cons, one_mul, neg_one_mul, mul_one, mul_neg_one] at h02 h24 h13
    exact ⟨by linarith, by linarith, by linarith⟩
  · intro p hp
    have hZ : (![p, 0, 0, 0] : Vec4) ∈ ext4 R₀ := by
      show R₀ < rad4 ![p, 0, 0, 0]
      simpa [rad4, Fin.sum_univ_four, Real.sqrt_sq_eq_abs] using hp
    have hfix : blockRot 0 π *ᵥ ![p, 0, 0, 0] = ![p, 0, 0, 0] := by
      ext i; fin_cases i <;> simp [blockRot, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    have heq := hinv 0 π ![p, 0, 0, 0] hZ
    rw [orthPull, hfix, h0pi, Matrix.diagonal_transpose] at heq
    have h04 := congrFun (congrFun heq 0) 4
    have h24 := congrFun (congrFun heq 2) 4
    have h13 := congrFun (congrFun heq 1) 3
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons,
      Matrix.tail_cons, one_mul, mul_neg_one] at h04 h24 h13
    exact ⟨by linarith, by linarith, by linarith⟩

private theorem liftMat4_blockRot_eq (θ₁ θ₂ : ℝ) :
    liftMat4 (blockRot θ₁ θ₂) =
      Matrix.of ![![1, 0, 0, 0, 0],
                  ![0, Real.cos θ₁, -Real.sin θ₁, 0, 0],
                  ![0, Real.sin θ₁, Real.cos θ₁, 0, 0],
                  ![0, 0, 0, Real.cos θ₂, -Real.sin θ₂],
                  ![0, 0, 0, Real.sin θ₂, Real.cos θ₂]] := by
  ext a b
  refine Fin.cases
    (Fin.cases (by simp) (fun b' => by simp only [liftMat4_zero_succ]; fin_cases b' <;> rfl) b)
    (fun a' => Fin.cases (by simp only [liftMat4_succ_zero]; fin_cases a' <;> rfl)
      (fun b' => by
        simp only [liftMat4_succ_succ, Matrix.of_apply, Matrix.cons_val_succ]
        fin_cases a' <;> fin_cases b' <;> simp [blockRot]) b) a

private theorem sum_reflSign_mul (i j : Fin 5) :
    ∑ b : Bool × Bool × Bool, reflSign b i * reflSign b j =
      if (i = j ∨ (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1)) then 8 else 0 := by
  let F : Bool × Bool × Bool → ℝ := fun b => reflSign b i * reflSign b j
  change ∑ b, F b = _
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, F]
  fin_cases i <;> fin_cases j <;> simp [reflSign] <;> norm_num

private theorem conj_odd_slice_eq_circularMixed (p q₀ θ₁ θ₂ a02 a04 a24 v1 v2 vk : ℝ)
    (Z : Vec4) (h0 : p * Real.cos θ₁ = Z 0) (h1 : p * Real.sin θ₁ = Z 1)
    (h2 : q₀ * Real.cos θ₂ = Z 2) (h3 : q₀ * Real.sin θ₂ = Z 3)
    (hp : p * v1 = a02) (hq : q₀ * v2 = a04) (hpq : p * q₀ * vk = a24)
    (G : Mat5)
    (hG : ∀ i j : Fin 5, G i j =
      match i, j with
      | 0, 2 | 2, 0 => a02
      | 0, 4 | 4, 0 => a04
      | 2, 4 | 4, 2 => a24
      | _, _ => 0) :
    liftMat4 (blockRot θ₁ θ₂) * G * (liftMat4 (blockRot θ₁ θ₂))ᵀ =
      Matrix.of ![![0, -Z 1 * v1, Z 0 * v1, -Z 3 * v2, Z 2 * v2],
                  ![-Z 1 * v1, 0, 0, Z 1 * Z 3 * vk, -Z 1 * Z 2 * vk],
                  ![Z 0 * v1, 0, 0, -Z 0 * Z 3 * vk, Z 0 * Z 2 * vk],
                  ![-Z 3 * v2, Z 1 * Z 3 * vk, -Z 0 * Z 3 * vk, 0, 0],
                  ![Z 2 * v2, -Z 1 * Z 2 * vk, Z 0 * Z 2 * vk, 0, 0]] := by
  rw [liftMat4_blockRot_eq]
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_five, hG]
  fin_cases i <;> fin_cases j <;>
    simp [← hp, ← hq, ← hpq, ← h0, ← h1, ← h2, ← h3] <;> ring

/-- **Automatic `circularMixed` extraction**: for any symmetric, `U(1)²`-invariant, circular
stationary metric `g` on `ext4 R₀`, `metricOdd g` equals `circularMixed f₁ f₂ k` pointwise on
all of `ext4 R₀`, where `f₁, f₂, k` are extracted directly from the polar slice `![p, 0, q₀, 0]`. -/
theorem metricOdd_eq_circularMixed_of_invariant_circular {g : Vec4 → Mat5} {R₀ : ℝ}
    (hsymm : ∀ Z ∈ ext4 R₀, (g Z)ᵀ = g Z)
    (hinv : ∀ θ₁ θ₂, ∀ Z ∈ ext4 R₀, orthPull (blockRot θ₁ θ₂) g Z = g Z)
    (hcirc : ∀ p q₀ : ℝ, 0 ≤ p → 0 ≤ q₀ → R₀ < rad2 p q₀ →
      ∀ i ∈ ({0, 2, 4} : Finset (Fin 5)), ∀ j ∈ ({1, 3} : Finset (Fin 5)),
        g (sliceVec p q₀) i j = 0) :
    let f₁ : ℝ → ℝ → ℝ := fun p q₀ => g (sliceVec p q₀) 0 2 / p
    let f₂ : ℝ → ℝ → ℝ := fun p q₀ => g (sliceVec p q₀) 0 4 / q₀
    let k : ℝ → ℝ → ℝ := fun p q₀ => g (sliceVec p q₀) 2 4 / (p * q₀)
    ∀ Z ∈ ext4 R₀, metricOdd g Z = circularMixed f₁ f₂ k Z := by
  intro f₁ f₂ k Z hZ
  set p := Real.sqrt (Z 0 ^ 2 + Z 1 ^ 2)
  set q₀ := Real.sqrt (Z 2 ^ 2 + Z 3 ^ 2)
  have hp_nn : 0 ≤ p := Real.sqrt_nonneg _
  have hq_nn : 0 ≤ q₀ := Real.sqrt_nonneg _
  obtain ⟨θ₁, hθ₁c, hθ₁s⟩ := exists_angle_polar (Z 0) (Z 1)
  obtain ⟨θ₂, hθ₂c, hθ₂s⟩ := exists_angle_polar (Z 2) (Z 3)
  set Zs := sliceVec p q₀
  have hrad_eq : rad2 p q₀ = rad4 Z := by
    simp only [rad2, rad4, Fin.sum_univ_four, p, q₀, Real.sq_sqrt (by positivity : 0 ≤ Z 0 ^ 2 + Z 1 ^ 2),
      Real.sq_sqrt (by positivity : 0 ≤ Z 2 ^ 2 + Z 3 ^ 2)]
    congr 1; ring
  have hZs_mem : Zs ∈ ext4 R₀ := by
    show R₀ < rad4 Zs; rw [rad4_sliceVec, hrad_eq]; exact hZ
  change p * Real.cos θ₁ = Z 0 at hθ₁c
  change p * Real.sin θ₁ = Z 1 at hθ₁s
  change q₀ * Real.cos θ₂ = Z 2 at hθ₂c
  change q₀ * Real.sin θ₂ = Z 3 at hθ₂s
  have hZ_rot : blockRot θ₁ θ₂ *ᵥ Zs = Z := by
    ext i; fin_cases i <;>
      simp [blockRot, Zs, sliceVec, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;>
      linarith [hθ₁c, hθ₁s, hθ₂c, hθ₂s]
  have hrot_inv : ∀ a b : ℝ, ∀ W ∈ ext4 R₀,
      g (blockRot a b *ᵥ W) = liftMat4 (blockRot a b) * g W * (liftMat4 (blockRot a b))ᵀ := by
    intro a b W hW
    have hW' : blockRot a b *ᵥ W ∈ ext4 R₀ := by
      show R₀ < rad4 (blockRot a b *ᵥ W)
      rw [rad4_mulVec_orth (by rw [blockRot_transpose, ← blockRot_add, neg_add_cancel, neg_add_cancel, blockRot_zero])]
      exact hW
    have h := hinv (-a) (-b) (blockRot a b *ᵥ W) hW'
    rw [orthPull, Matrix.mulVec_mulVec, ← blockRot_add, neg_add_cancel, neg_add_cancel,
      blockRot_zero, Matrix.one_mulVec, liftMat4_transpose, blockRot_transpose, neg_neg, neg_neg,
      ← blockRot_transpose a b, ← liftMat4_transpose] at h
    exact h.symm
  -- Express `g (reflVec b Z)` via `reflSign` and `blockRot θ₁ θ₂`.
  have hrefl_rot : ∀ b : Bool × Bool × Bool,
      reflPull b g Z =
        liftMat4 (blockRot θ₁ θ₂) *
          (Matrix.diagonal (reflSign b) * g Zs * Matrix.diagonal (reflSign b)) *
          (liftMat4 (blockRot θ₁ θ₂))ᵀ := by
    intro b
    rcases b with ⟨b0, b1, b2⟩
    let s1 : ℝ := if b1 then -1 else 1
    let s2 : ℝ := if b2 then -1 else 1
    have hvec : reflVec (b0, b1, b2) Z = blockRot (s1 * θ₁) (s2 * θ₂) *ᵥ Zs := by
      rw [← hZ_rot]
      ext i
      fin_cases i <;> cases b1 <;> cases b2 <;>
        simp [reflVec, reflSign, blockRot, Zs, sliceVec, s1, s2, Matrix.mulVec, dotProduct,
          Fin.sum_univ_four, Real.cos_neg, Real.sin_neg]
    have hcomm : Matrix.diagonal (reflSign (b0, b1, b2)) * liftMat4 (blockRot (s1 * θ₁) (s2 * θ₂)) =
        liftMat4 (blockRot θ₁ θ₂) * Matrix.diagonal (reflSign (b0, b1, b2)) := by
      ext i j
      simp only [Matrix.diagonal_mul, Matrix.mul_diagonal]
      refine Fin.cases
        (Fin.cases (by simp) (fun j' => by simp) j)
        (fun i' => Fin.cases (by simp)
          (fun j' => by
            simp only [liftMat4_succ_succ, reflSign]
            fin_cases i' <;> fin_cases j' <;>
              first
              | (simp [blockRot]; done)
              | (cases b1 <;> simp [blockRot, s1, Real.cos_neg, Real.sin_neg]; done)
              | (cases b2 <;> simp [blockRot, s2, Real.cos_neg, Real.sin_neg])) j) i
    have hcommT : (liftMat4 (blockRot (s1 * θ₁) (s2 * θ₂)))ᵀ * Matrix.diagonal (reflSign (b0, b1, b2)) =
        Matrix.diagonal (reflSign (b0, b1, b2)) * (liftMat4 (blockRot θ₁ θ₂))ᵀ := by
      have h := congrArg Matrix.transpose hcomm
      simpa [Matrix.transpose_mul, Matrix.diagonal_transpose] using h
    have hrp : reflPull (b0, b1, b2) g Z =
        Matrix.diagonal (reflSign (b0, b1, b2)) * g (reflVec (b0, b1, b2) Z) *
          Matrix.diagonal (reflSign (b0, b1, b2)) := by
      ext i j; simp [reflPull, Matrix.mul_apply, Matrix.diagonal_apply]; ring
    rw [hrp, hvec, hrot_inv (s1 * θ₁) (s2 * θ₂) Zs hZs_mem]
    calc Matrix.diagonal (reflSign (b0, b1, b2)) *
            (liftMat4 (blockRot (s1 * θ₁) (s2 * θ₂)) * g Zs * (liftMat4 (blockRot (s1 * θ₁) (s2 * θ₂)))ᵀ) *
            Matrix.diagonal (reflSign (b0, b1, b2))
        = (Matrix.diagonal (reflSign (b0, b1, b2)) * liftMat4 (blockRot (s1 * θ₁) (s2 * θ₂))) * g Zs *
            ((liftMat4 (blockRot (s1 * θ₁) (s2 * θ₂)))ᵀ * Matrix.diagonal (reflSign (b0, b1, b2))) := by
          simp only [Matrix.mul_assoc]
      _ = liftMat4 (blockRot θ₁ θ₂) * (Matrix.diagonal (reflSign (b0, b1, b2)) * g Zs *
            Matrix.diagonal (reflSign (b0, b1, b2))) * (liftMat4 (blockRot θ₁ θ₂))ᵀ := by
          rw [hcomm, hcommT]; simp only [Matrix.mul_assoc]
  -- Compute the odd part of `g Zs` under `ℤ₂³` reflections.
  let Gs_odd : Mat5 := g Zs - (1 / 8 : ℝ) • ∑ b : Bool × Bool × Bool,
    Matrix.diagonal (reflSign b) * g Zs * Matrix.diagonal (reflSign b)
  have hodd_conj : metricOdd g Z =
      liftMat4 (blockRot θ₁ θ₂) * Gs_odd * (liftMat4 (blockRot θ₁ θ₂))ᵀ := by
    rw [metricOdd, metricEven, ← hZ_rot, hrot_inv θ₁ θ₂ Zs hZs_mem, hZ_rot]
    simp_rw [hrefl_rot]
    rw [← Finset.sum_mul, ← Finset.mul_sum, ← Matrix.smul_mul, ← Matrix.mul_smul,
      ← Matrix.sub_mul, ← Matrix.mul_sub]
  -- Identify every entry of `Gs_odd` using symmetry and circularity on the slice.
  have hsymm_s : ∀ i j : Fin 5, g Zs j i = g Zs i j := fun i j => by
    have := congrFun (congrFun (hsymm Zs hZs_mem) i) j
    simpa [Matrix.transpose_apply] using this
  have hcirc_s : ∀ i ∈ ({0, 2, 4} : Finset (Fin 5)), ∀ j ∈ ({1, 3} : Finset (Fin 5)),
      g Zs i j = 0 := fun i hi j hj => hcirc p q₀ hp_nn hq_nn (by rw [hrad_eq]; exact hZ) i hi j hj
  have hGs_odd : ∀ i j : Fin 5, Gs_odd i j =
      match i, j with
      | 0, 2 | 2, 0 => g Zs 0 2
      | 0, 4 | 4, 0 => g Zs 0 4
      | 2, 4 | 4, 2 => g Zs 2 4
      | _, _ => 0 := by
    intro i j
    have heval : Gs_odd i j =
        (1 - (1 / 8 : ℝ) * ∑ b : Bool × Bool × Bool, reflSign b i * reflSign b j) * g Zs i j := by
      simp only [Gs_odd, Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
      have hterm : ∀ b : Bool × Bool × Bool,
          (Matrix.diagonal (reflSign b) * g Zs * Matrix.diagonal (reflSign b)) i j =
            (reflSign b i * reflSign b j) * g Zs i j := fun b => by
        simp [Matrix.mul_apply, Matrix.diagonal_apply]; ring
      simp_rw [hterm, ← Finset.sum_mul]; ring
    rw [heval]
    rw [sum_reflSign_mul]
    have hzero : ∀ a b : Fin 5,
        (a ∈ ({0, 2, 4} : Finset (Fin 5)) ∧ b ∈ ({1, 3} : Finset (Fin 5))) ∨
        (b ∈ ({0, 2, 4} : Finset (Fin 5)) ∧ a ∈ ({1, 3} : Finset (Fin 5))) → g Zs a b = 0 := by
      rintro a b (⟨ha, hb⟩ | ⟨hb, ha⟩)
      · exact hcirc_s a ha b hb
      · rw [hsymm_s]; exact hcirc_s b hb a ha
    fin_cases i <;> fin_cases j <;>
      first
      | (norm_num; done)
      | (norm_num; exact hsymm_s _ _)
      | (norm_num; exact hzero _ _ (by decide))
  -- Axis divisibility on the slice (`p * f₁ p q₀ = g Zs 0 2`, etc.) even when `p = 0` or `q₀ = 0`.
  have ⟨hax_p0, hax_q0⟩ := axis_vanishing_of_inv hinv
  have hp_f1 : p * f₁ p q₀ = g Zs 0 2 := by
    by_cases hp0 : p = 0
    · have hq_gt : R₀ < |q₀| := by
        rw [abs_of_nonneg hq_nn]
        have h1 : R₀ < rad2 0 q₀ := by rw [← hp0, hrad_eq]; exact hZ
        simpa [rad2, Real.sqrt_sq hq_nn] using h1
      simp [f₁, hp0, Zs, sliceVec, (hax_p0 q₀ hq_gt).1]
    · simp only [f₁, Zs]; field_simp [hp0]
  have hq_f2 : q₀ * f₂ p q₀ = g Zs 0 4 := by
    by_cases hq0 : q₀ = 0
    · have hp_gt : R₀ < |p| := by
        rw [abs_of_nonneg hp_nn]
        have h1 : R₀ < rad2 p 0 := by rw [← hq0, hrad_eq]; exact hZ
        simpa [rad2, Real.sqrt_sq hp_nn] using h1
      simp [f₂, hq0, Zs, sliceVec, (hax_q0 p hp_gt).1]
    · simp only [f₂, Zs]; field_simp [hq0]
  have hpq_k : p * q₀ * k p q₀ = g Zs 2 4 := by
    by_cases hp0 : p = 0
    · have hq_gt : R₀ < |q₀| := by
        rw [abs_of_nonneg hq_nn]
        have h1 : R₀ < rad2 0 q₀ := by rw [← hp0, hrad_eq]; exact hZ
        simpa [rad2, Real.sqrt_sq hq_nn] using h1
      simp [k, hp0, Zs, sliceVec, (hax_p0 q₀ hq_gt).2.1]
    · by_cases hq0 : q₀ = 0
      · have hp_gt : R₀ < |p| := by
          rw [abs_of_nonneg hp_nn]
          have h1 : R₀ < rad2 p 0 := by rw [← hq0, hrad_eq]; exact hZ
          simpa [rad2, Real.sqrt_sq hp_nn] using h1
        simp [k, hq0, Zs, sliceVec, (hax_q0 p hp_gt).2.1]
      · simp only [k, Zs]; field_simp [hp0, hq0]
  have hcm_eq : circularMixed f₁ f₂ k Z =
      Matrix.of ![![0, -Z 1 * f₁ p q₀, Z 0 * f₁ p q₀, -Z 3 * f₂ p q₀, Z 2 * f₂ p q₀],
                  ![-Z 1 * f₁ p q₀, 0, 0, Z 1 * Z 3 * k p q₀, -Z 1 * Z 2 * k p q₀],
                  ![Z 0 * f₁ p q₀, 0, 0, -Z 0 * Z 3 * k p q₀, Z 0 * Z 2 * k p q₀],
                  ![-Z 3 * f₂ p q₀, Z 1 * Z 3 * k p q₀, -Z 0 * Z 3 * k p q₀, 0, 0],
                  ![Z 2 * f₂ p q₀, -Z 1 * Z 2 * k p q₀, Z 0 * Z 2 * k p q₀, 0, 0]] := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [circularMixed, p, q₀]
  rw [hodd_conj, hcm_eq]
  exact conj_odd_slice_eq_circularMixed p q₀ θ₁ θ₂ (g Zs 0 2) (g Zs 0 4) (g Zs 2 4)
    (f₁ p q₀) (f₂ p q₀) (k p q₀) Z hθ₁c hθ₁s hθ₂c hθ₂s hp_f1 hq_f2 hpq_k Gs_odd hGs_odd

/-! ## Section 2: Polar Gram Extraction, `q12` Axis Decay, and Discharging `DoubledCoordHyp` -/

/-- Index embedding `{0, 1, 2} ↪ {0, 2, 4}` for the Killing symmetry block `(t, φ₁, φ₂)` on the
polar slice `![p, 0, q₀, 0]`. -/
def symIdx : Fin 3 → Fin 5 := ![0, 2, 4]

/-- Symmetric-factor 3×3 Killing Gram matrix `S(p, q₀)` on the polar slice `![p, 0, q₀, 0]`. -/
def gramS (g : Vec4 → Mat5) (p q₀ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j : Fin 3 => g (sliceVec p q₀) (symIdx i) (symIdx j)

/-- Full 3×3 Killing Gram matrix `G(p, q₀) = diag(1, p, q₀) · S(p, q₀) · diag(1, p, q₀)` in the
basis `(T, Φ₁, Φ₂)` along the polar slice `![p, 0, q₀, 0]`. -/
def gramPol (g : Vec4 → Mat5) (p q₀ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![1, p, q₀] * gramS g p q₀ * Matrix.diagonal ![1, p, q₀]

/-- Doubled Weyl area coordinate `y(p, q₀) = 2 √(-det G(p, q₀))` on the polar slice. -/
def areaPol (g : Vec4 → Mat5) (p q₀ : ℝ) : ℝ :=
  2 * Real.sqrt (-(gramPol g p q₀).det)

/-- Base 2D quotient metric components `q₁₁, q₁₂, q₂₂` along the polar slice `![p, 0, q₀, 0]`. -/
def baseQ11 (g : Vec4 → Mat5) (p q₀ : ℝ) : ℝ := g (sliceVec p q₀) 1 1
def baseQ12 (g : Vec4 → Mat5) (p q₀ : ℝ) : ℝ := g (sliceVec p q₀) 1 3
def baseQ22 (g : Vec4 → Mat5) (p q₀ : ℝ) : ℝ := g (sliceVec p q₀) 3 3

theorem gramPol_det (g : Vec4 → Mat5) (p q₀ : ℝ) :
    (gramPol g p q₀).det = p ^ 2 * q₀ ^ 2 * (gramS g p q₀).det := by
  simp only [gramPol, Matrix.det_mul, Matrix.det_diagonal, Fin.prod_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  ring

theorem gramPol_symm {g : Vec4 → Mat5} {p q₀ : ℝ}
    (hsymm : (g (sliceVec p q₀))ᵀ = g (sliceVec p q₀)) :
    (gramPol g p q₀)ᵀ = gramPol g p q₀ := by
  have hS : (gramS g p q₀)ᵀ = gramS g p q₀ := by
    ext i j
    have := congrFun (congrFun hsymm (symIdx i)) (symIdx j)
    simpa [gramS, Matrix.transpose_apply] using this
  simp [gramPol, Matrix.transpose_mul, Matrix.diagonal_transpose, hS, Matrix.mul_assoc]

/-- **Base off-diagonal metric decay `|q₁₂| ≤ C p q₀ l^{-2-α}`** from reflection parity at both
axes and 1-step MVT along the shorter coordinate (staying strictly inside `ext4 R₀` for
`l > √2 · R₀`). -/
theorem baseQ12_axis_decay {g : Vec4 → Mat5} {R₀ α : ℝ} (hR₀ : 1 ≤ R₀) (hα : 0 < α)
    (hdec : DecayInf (fun Z => g Z 1 3 - mink5 1 3) R₀ α)
    (hinv : ∀ θ₁ θ₂, ∀ Z ∈ ext4 R₀, orthPull (blockRot θ₁ θ₂) g Z = g Z) :
    ∃ C ≥ 0, ∀ p q₀ : ℝ, 0 < p → 0 < q₀ → Real.sqrt 2 * R₀ < rad2 p q₀ →
      |baseQ12 g p q₀| ≤ C * p * q₀ * (rad2 p q₀) ^ (-2 - α) := by
  have hdec13 : DecayInf (fun Z => g Z 1 3) R₀ α := by
    simpa [mink5_apply] using hdec
  obtain ⟨C0, hC0, hb0⟩ := hdec13.2 [0]
  obtain ⟨C2, hC2, hb2⟩ := hdec13.2 [2]
  have ⟨hax_p0, hax_q0⟩ := axis_vanishing_of_inv hinv
  have hopen := isOpen_ext4 R₀
  let C : ℝ := max C0 C2 * (Real.sqrt 2) ^ (2 + α)
  refine ⟨C, mul_nonneg (le_trans hC0 (le_max_left _ _)) (by positivity), fun p q₀ hp hq hl => ?_⟩
  set l := rad2 p q₀
  have hl_pos : 0 < l := lt_trans (by positivity) hl
  have hsq2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hpow_fac : (l / Real.sqrt 2) ^ (-α - 1) = (Real.sqrt 2) ^ (1 + α) * l ^ (-α - 1) := by
    rw [Real.div_rpow hl_pos.le hsq2_pos.le, div_eq_mul_inv,
      ← Real.rpow_neg hsq2_pos.le, show -(-α - 1) = 1 + α by ring, mul_comm]
  by_cases hpq : p ≤ q₀
  · -- `q₀ ≥ l / √2 > R₀`: apply 1-step MVT in `t ∈ [0, p]` at fixed `q₀`.
    have hq_ge : l / Real.sqrt 2 ≤ q₀ := by
      rw [div_le_iff₀ hsq2_pos]
      have hsq : l ^ 2 ≤ (q₀ * Real.sqrt 2) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        have : l ^ 2 = p ^ 2 + q₀ ^ 2 := Real.sq_sqrt (by positivity)
        nlinarith
      nlinarith [hl_pos, mul_pos hq hsq2_pos]
    have hq_gt : R₀ < q₀ := lt_of_lt_of_le ((lt_div_iff₀ hsq2_pos).mpr (by linarith)) hq_ge
    let φ : ℝ → ℝ := fun t => g (sliceVec t q₀) 1 3
    have hφ0 : φ 0 = 0 := (hax_p0 q₀ (by rwa [abs_of_pos hq])).2.2
    have hφ_deriv : ∀ t ∈ Icc (0 : ℝ) p,
        HasDerivAt φ (D4 0 (fun W => g W 1 3) (sliceVec t q₀)) t := fun t ht => by
      have hmem : sliceVec t q₀ ∈ ext4 R₀ := by
        show R₀ < rad4 (sliceVec t q₀); rw [rad4_sliceVec]
        exact lt_of_lt_of_le hq_gt (by
          rw [rad2]; exact le_trans (le_of_eq (Real.sqrt_sq hq.le).symm)
            (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg t])))
      have hdiff := (hdec13.1.differentiableOn (by simp) _ hmem).differentiableAt (hopen.mem_nhds hmem)
      have hline : HasDerivAt (fun s : ℝ => sliceVec s q₀) (e4 0) t := by
        have h1 : (fun s : ℝ => sliceVec s q₀) = fun s => sliceVec t q₀ + (s - t) • e4 0 := by
          ext s i; fin_cases i <;> simp [sliceVec, e4]
        rw [h1]
        simpa using ((hasDerivAt_id t).sub_const t).smul_const (e4 0) |>.const_add (sliceVec t q₀)
      exact hdiff.hasFDerivAt.comp_hasDerivAt t hline
    have hcont : ContinuousOn φ (Icc 0 p) := fun t ht => (hφ_deriv t ht).continuousAt.continuousWithinAt
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope φ (fun t => D4 0 (fun W => g W 1 3) (sliceVec t q₀))
      hp hcont (fun t ht => hφ_deriv t ⟨ht.1.le, ht.2.le⟩)
    have hφp : baseQ12 g p q₀ = p * D4 0 (fun W => g W 1 3) (sliceVec ξ q₀) := by
      have h := (eq_div_iff (sub_ne_zero.mpr hp.ne')).mp hslope
      simpa [φ, hφ0, baseQ12, mul_comm] using h.symm
    have hrad_ξ : l / Real.sqrt 2 ≤ rad4 (sliceVec ξ q₀) := by
      rw [rad4_sliceVec, rad2]
      exact hq_ge.trans (le_trans (le_of_eq (Real.sqrt_sq hq.le).symm)
        (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ξ])))
    have hξ_gt : R₀ < rad4 (sliceVec ξ q₀) :=
      lt_of_lt_of_le ((lt_div_iff₀ hsq2_pos).mpr (by linarith)) hrad_ξ
    have hbd := hb0 (sliceVec ξ q₀) hξ_gt
    simp only [partialIter, List.length_singleton, Nat.cast_one] at hbd
    have hmon : (rad4 (sliceVec ξ q₀)) ^ (-α - 1) ≤ (l / Real.sqrt 2) ^ (-α - 1) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hrad_ξ (by linarith)
    have hl_le : 1 ≤ Real.sqrt 2 * q₀ * l ^ (-1 : ℝ) := by
      rw [Real.rpow_neg_one, ← div_eq_mul_inv, one_le_div hl_pos]
      have := (div_le_iff₀ hsq2_pos).mp hq_ge; linarith
    have hexp : l ^ (-α - 1) * l ^ (-1 : ℝ) = l ^ (-2 - α) := by
      rw [← Real.rpow_add hl_pos]; congr 1; ring
    have hsq2_mul : (Real.sqrt 2) ^ (1 + α) * Real.sqrt 2 = (Real.sqrt 2) ^ (2 + α) := by
      conv_rhs => rw [show (2 + α : ℝ) = (1 + α) + 1 by ring, Real.rpow_add hsq2_pos, Real.rpow_one]
    calc |baseQ12 g p q₀| = p * |D4 0 (fun W => g W 1 3) (sliceVec ξ q₀)| := by
          rw [hφp, abs_mul, abs_of_pos hp]
      _ ≤ p * (C0 * (rad4 (sliceVec ξ q₀)) ^ (-α - 1)) := mul_le_mul_of_nonneg_left hbd hp.le
      _ ≤ p * (max C0 C2 * (l / Real.sqrt 2) ^ (-α - 1)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (le_max_left _ _) hmon
            (Real.rpow_nonneg (lt_trans (by linarith) hξ_gt).le _) (le_trans hC0 (le_max_left _ _))) hp.le
      _ = p * max C0 C2 * (Real.sqrt 2) ^ (1 + α) * l ^ (-α - 1) := by rw [hpow_fac]; ring
      _ ≤ p * max C0 C2 * (Real.sqrt 2) ^ (1 + α) * l ^ (-α - 1) * (Real.sqrt 2 * q₀ * l ^ (-1 : ℝ)) :=
          le_mul_of_one_le_right (by
            have : 0 ≤ max C0 C2 := le_trans hC0 (le_max_left _ _)
            positivity) hl_le
      _ = C * p * q₀ * l ^ (-2 - α) := by
          dsimp only [C]
          calc p * max C0 C2 * (Real.sqrt 2) ^ (1 + α) * l ^ (-α - 1) * (Real.sqrt 2 * q₀ * l ^ (-1 : ℝ))
              = max C0 C2 * ((Real.sqrt 2) ^ (1 + α) * Real.sqrt 2) * p * q₀ * (l ^ (-α - 1) * l ^ (-1 : ℝ)) := by ring
            _ = max C0 C2 * (Real.sqrt 2) ^ (2 + α) * p * q₀ * l ^ (-2 - α) := by rw [hsq2_mul, hexp]
  · -- `q₀ < p`: symmetric 1-step MVT in `s ∈ [0, q₀]` at fixed `p ≥ l / √2 > R₀`.
    have hqp : q₀ ≤ p := le_of_not_ge hpq
    have hp_ge : l / Real.sqrt 2 ≤ p := by
      rw [div_le_iff₀ hsq2_pos]
      have hsq : l ^ 2 ≤ (p * Real.sqrt 2) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        have : l ^ 2 = p ^ 2 + q₀ ^ 2 := Real.sq_sqrt (by positivity)
        nlinarith
      nlinarith [hl_pos, mul_pos hp hsq2_pos]
    have hp_gt : R₀ < p := lt_of_lt_of_le ((lt_div_iff₀ hsq2_pos).mpr (by linarith)) hp_ge
    let ψ : ℝ → ℝ := fun s => g (sliceVec p s) 1 3
    have hψ0 : ψ 0 = 0 := (hax_q0 p (by rwa [abs_of_pos hp])).2.2
    have hψ_deriv : ∀ s ∈ Icc (0 : ℝ) q₀,
        HasDerivAt ψ (D4 2 (fun W => g W 1 3) (sliceVec p s)) s := fun s hs => by
      have hmem : sliceVec p s ∈ ext4 R₀ := by
        show R₀ < rad4 (sliceVec p s); rw [rad4_sliceVec]
        exact lt_of_lt_of_le hp_gt (by
          rw [rad2]; exact le_trans (le_of_eq (Real.sqrt_sq hp.le).symm)
            (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg s])))
      have hdiff := (hdec13.1.differentiableOn (by simp) _ hmem).differentiableAt (hopen.mem_nhds hmem)
      have hline : HasDerivAt (fun t : ℝ => sliceVec p t) (e4 2) s := by
        have h1 : (fun t : ℝ => sliceVec p t) = fun t => sliceVec p s + (t - s) • e4 2 := by
          ext t i; fin_cases i <;> simp [sliceVec, e4]
        rw [h1]
        simpa using ((hasDerivAt_id s).sub_const s).smul_const (e4 2) |>.const_add (sliceVec p s)
      exact hdiff.hasFDerivAt.comp_hasDerivAt s hline
    have hcont : ContinuousOn ψ (Icc 0 q₀) := fun s hs => (hψ_deriv s hs).continuousAt.continuousWithinAt
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope ψ (fun s => D4 2 (fun W => g W 1 3) (sliceVec p s))
      hq hcont (fun s hs => hψ_deriv s ⟨hs.1.le, hs.2.le⟩)
    have hψq : baseQ12 g p q₀ = q₀ * D4 2 (fun W => g W 1 3) (sliceVec p ξ) := by
      have h := (eq_div_iff (sub_ne_zero.mpr hq.ne')).mp hslope
      simpa [ψ, hψ0, baseQ12, mul_comm] using h.symm
    have hrad_ξ : l / Real.sqrt 2 ≤ rad4 (sliceVec p ξ) := by
      rw [rad4_sliceVec, rad2]
      exact hp_ge.trans (le_trans (le_of_eq (Real.sqrt_sq hp.le).symm)
        (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ξ])))
    have hξ_gt : R₀ < rad4 (sliceVec p ξ) :=
      lt_of_lt_of_le ((lt_div_iff₀ hsq2_pos).mpr (by linarith)) hrad_ξ
    have hbd := hb2 (sliceVec p ξ) hξ_gt
    simp only [partialIter, List.length_singleton, Nat.cast_one] at hbd
    have hmon : (rad4 (sliceVec p ξ)) ^ (-α - 1) ≤ (l / Real.sqrt 2) ^ (-α - 1) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hrad_ξ (by linarith)
    have hl_le : 1 ≤ Real.sqrt 2 * p * l ^ (-1 : ℝ) := by
      rw [Real.rpow_neg_one, ← div_eq_mul_inv, one_le_div hl_pos]
      have := (div_le_iff₀ hsq2_pos).mp hp_ge; linarith
    have hexp : l ^ (-α - 1) * l ^ (-1 : ℝ) = l ^ (-2 - α) := by
      rw [← Real.rpow_add hl_pos]; congr 1; ring
    have hsq2_mul : (Real.sqrt 2) ^ (1 + α) * Real.sqrt 2 = (Real.sqrt 2) ^ (2 + α) := by
      conv_rhs => rw [show (2 + α : ℝ) = (1 + α) + 1 by ring, Real.rpow_add hsq2_pos, Real.rpow_one]
    calc |baseQ12 g p q₀| = q₀ * |D4 2 (fun W => g W 1 3) (sliceVec p ξ)| := by
          rw [hψq, abs_mul, abs_of_pos hq]
      _ ≤ q₀ * (C2 * (rad4 (sliceVec p ξ)) ^ (-α - 1)) := mul_le_mul_of_nonneg_left hbd hq.le
      _ ≤ q₀ * (max C0 C2 * (l / Real.sqrt 2) ^ (-α - 1)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (le_max_right _ _) hmon
            (Real.rpow_nonneg (lt_trans (by linarith) hξ_gt).le _) (le_trans hC0 (le_max_left _ _))) hq.le
      _ = q₀ * max C0 C2 * (Real.sqrt 2) ^ (1 + α) * l ^ (-α - 1) := by rw [hpow_fac]; ring
      _ ≤ q₀ * max C0 C2 * (Real.sqrt 2) ^ (1 + α) * l ^ (-α - 1) * (Real.sqrt 2 * p * l ^ (-1 : ℝ)) :=
          le_mul_of_one_le_right (by
            have : 0 ≤ max C0 C2 := le_trans hC0 (le_max_left _ _)
            positivity) hl_le
      _ = C * p * q₀ * l ^ (-2 - α) := by
          dsimp only [C]
          calc q₀ * max C0 C2 * (Real.sqrt 2) ^ (1 + α) * l ^ (-α - 1) * (Real.sqrt 2 * p * l ^ (-1 : ℝ))
              = max C0 C2 * ((Real.sqrt 2) ^ (1 + α) * Real.sqrt 2) * p * q₀ * (l ^ (-α - 1) * l ^ (-1 : ℝ)) := by ring
            _ = max C0 C2 * (Real.sqrt 2) ^ (2 + α) * p * q₀ * l ^ (-2 - α) := by rw [hsq2_mul, hexp]

/-- Total Fréchet differentiability on `ℝ × ℝ` from continuous first partial derivative and
existing second partial derivative (via 1D MVT in the first coordinate). -/
theorem hasFDerivAt_of_continuous_partials {f fx fy : ℝ × ℝ → ℝ} {s : Set (ℝ × ℝ)} {z₀ : ℝ × ℝ}
    (hs : IsOpen s) (hz₀ : z₀ ∈ s)
    (hfx : ∀ z ∈ s, HasDerivAt (fun t => f (t, z.2)) (fx z) z.1)
    (hfy : HasDerivAt (fun t => f (z₀.1, t)) (fy z₀) z₀.2)
    (hfx_cont : ContinuousAt fx z₀) :
    HasFDerivAt f
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (fx z₀) +
       (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (fy z₀)) z₀ := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.isOpen_iff.mp hs z₀ hz₀
  obtain ⟨r₂, hr₂_pos, hr₂_cont⟩ := Metric.continuousAt_iff.mp hfx_cont (c / 2) (half_pos hc)
  have hfy_lo := (hasDerivAt_iff_isLittleO_nhds_zero.mp hfy)
  rw [Asymptotics.isLittleO_iff] at hfy_lo
  obtain ⟨r₃, hr₃_pos, hr₃_bd⟩ := Metric.eventually_nhds_iff.mp (hfy_lo (half_pos hc))
  let δ : ℝ := min r₁ (min r₂ r₃)
  have hδ_pos : 0 < δ := lt_min hr₁_pos (lt_min hr₂_pos hr₃_pos)
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ × ℝ) hδ_pos] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  have hh1 : |h.1| < δ := lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using norm_fst_le h) hh
  have hh2 : |h.2| < δ := lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using norm_snd_le h) hh
  -- Bound the `y`-increment using `hfy`.
  have hy_bd : |f (z₀.1, z₀.2 + h.2) - f z₀ - h.2 * fy z₀| ≤ (c / 2) * ‖h‖ := by
    have hmem3 : dist h.2 0 < r₃ := by
      rw [dist_zero_right, Real.norm_eq_abs]
      exact lt_of_lt_of_le hh2 (le_trans (min_le_right _ _) (min_le_right _ _))
    have hb := hr₃_bd hmem3
    simp only [smul_eq_mul, Real.norm_eq_abs] at hb
    calc |f (z₀.1, z₀.2 + h.2) - f z₀ - h.2 * fy z₀|
        ≤ c / 2 * |h.2| := hb
      _ ≤ c / 2 * ‖h‖ := mul_le_mul_of_nonneg_left
          (by simpa [Real.norm_eq_abs] using norm_snd_le h) (half_pos hc).le
  -- Bound the `x`-increment using MVT + continuity of `fx`.
  have hx_bd : |f (z₀.1 + h.1, z₀.2 + h.2) - f (z₀.1, z₀.2 + h.2) - h.1 * fx z₀| ≤ (c / 2) * ‖h‖ := by
    by_cases h1 : h.1 = 0
    · simp only [h1, add_zero, sub_self, zero_mul, abs_zero]
      exact mul_nonneg (half_pos hc).le (norm_nonneg h)
    · have hseg_mem : ∀ t : ℝ, |t - z₀.1| ≤ |h.1| → (t, z₀.2 + h.2) ∈ s := fun t ht => by
        refine hr₁_sub ?_
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
        refine ⟨lt_of_le_of_lt (by simpa [Real.dist_eq] using ht)
          (lt_of_lt_of_le hh1 (min_le_left _ _)), ?_⟩
        rw [Real.dist_eq, add_sub_cancel_left]
        exact lt_of_lt_of_le hh2 (min_le_left _ _)
      have hex_ξ : ∃ ξ : ℝ, |ξ - z₀.1| ≤ |h.1| ∧
          f (z₀.1 + h.1, z₀.2 + h.2) - f (z₀.1, z₀.2 + h.2) = h.1 * fx (ξ, z₀.2 + h.2) := by
        rcases lt_or_gt_of_ne h1 with hneg | hpos
        · have hlt : z₀.1 + h.1 < z₀.1 := by linarith
          have hder : ∀ t ∈ Icc (z₀.1 + h.1) z₀.1,
              HasDerivAt (fun u => f (u, z₀.2 + h.2)) (fx (t, z₀.2 + h.2)) t := fun t ht =>
            hfx (t, z₀.2 + h.2) (hseg_mem t (by
              rw [abs_of_neg hneg, abs_le]; constructor <;> linarith [ht.1, ht.2]))
          obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun u => f (u, z₀.2 + h.2))
            (fun t => fx (t, z₀.2 + h.2)) hlt
            (fun t ht => (hder t ht).continuousAt.continuousWithinAt)
            (fun t ht => hder t ⟨ht.1.le, ht.2.le⟩)
          refine ⟨ξ, ?_, ?_⟩
          · rw [abs_of_neg hneg, abs_le]; constructor <;> linarith [hξ.1, hξ.2]
          · have hsub : z₀.1 - (z₀.1 + h.1) = -h.1 := by ring
            have he := (eq_div_iff (show z₀.1 - (z₀.1 + h.1) ≠ 0 by linarith)).mp hslope
            rw [hsub] at he; linarith
        · have hlt : z₀.1 < z₀.1 + h.1 := by linarith
          have hder : ∀ t ∈ Icc z₀.1 (z₀.1 + h.1),
              HasDerivAt (fun u => f (u, z₀.2 + h.2)) (fx (t, z₀.2 + h.2)) t := fun t ht =>
            hfx (t, z₀.2 + h.2) (hseg_mem t (by
              rw [abs_of_pos hpos, abs_le]; constructor <;> linarith [ht.1, ht.2]))
          obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun u => f (u, z₀.2 + h.2))
            (fun t => fx (t, z₀.2 + h.2)) hlt
            (fun t ht => (hder t ht).continuousAt.continuousWithinAt)
            (fun t ht => hder t ⟨ht.1.le, ht.2.le⟩)
          refine ⟨ξ, ?_, ?_⟩
          · rw [abs_of_pos hpos, abs_le]; constructor <;> linarith [hξ.1, hξ.2]
          · have hsub : z₀.1 + h.1 - z₀.1 = h.1 := by ring
            have he := (eq_div_iff (show z₀.1 + h.1 - z₀.1 ≠ 0 by linarith)).mp hslope
            rw [hsub] at he; linarith
      obtain ⟨ξ, hξ_bd, hξ_eq⟩ := hex_ξ
      have hdist_ξ : dist (ξ, z₀.2 + h.2) z₀ < r₂ := by
        rw [Prod.dist_eq, max_lt_iff]
        refine ⟨lt_of_le_of_lt (by simpa [Real.dist_eq] using hξ_bd)
          (lt_of_lt_of_le hh1 (le_trans (min_le_right _ _) (min_le_left _ _))), ?_⟩
        rw [Real.dist_eq, add_sub_cancel_left]
        exact lt_of_lt_of_le hh2 (le_trans (min_le_right _ _) (min_le_left _ _))
      have hfx_diff : |fx (ξ, z₀.2 + h.2) - fx z₀| < c / 2 := by
        simpa [Real.dist_eq] using hr₂_cont hdist_ξ
      have hdiff_eq : f (z₀.1 + h.1, z₀.2 + h.2) - f (z₀.1, z₀.2 + h.2) - h.1 * fx z₀ =
          h.1 * (fx (ξ, z₀.2 + h.2) - fx z₀) := by rw [hξ_eq]; ring
      rw [hdiff_eq, abs_mul]
      calc |h.1| * |fx (ξ, z₀.2 + h.2) - fx z₀|
          ≤ |h.1| * (c / 2) := mul_le_mul_of_nonneg_left hfx_diff.le (abs_nonneg _)
        _ = (c / 2) * |h.1| := mul_comm _ _
        _ ≤ (c / 2) * ‖h‖ := mul_le_mul_of_nonneg_left
            (by simpa [Real.norm_eq_abs] using norm_fst_le h) (half_pos hc).le
  have hlin_eval :
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (fx z₀) +
       (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (fy z₀)) h =
      h.1 * fx z₀ + h.2 * fy z₀ := by
    simp [ContinuousLinearMap.smulRight_apply]
  rw [Real.norm_eq_abs, hlin_eval]
  have htri : f (z₀ + h) - f z₀ - (h.1 * fx z₀ + h.2 * fy z₀) =
      (f (z₀.1 + h.1, z₀.2 + h.2) - f (z₀.1, z₀.2 + h.2) - h.1 * fx z₀) +
      (f (z₀.1, z₀.2 + h.2) - f z₀ - h.2 * fy z₀) := by
    show f (z₀.1 + h.1, z₀.2 + h.2) - f (z₀.1, z₀.2) - (h.1 * fx z₀ + h.2 * fy z₀) = _
    ring
  rw [htri]
  calc |(f (z₀.1 + h.1, z₀.2 + h.2) - f (z₀.1, z₀.2 + h.2) - h.1 * fx z₀) +
        (f (z₀.1, z₀.2 + h.2) - f z₀ - h.2 * fy z₀)|
      ≤ |f (z₀.1 + h.1, z₀.2 + h.2) - f (z₀.1, z₀.2 + h.2) - h.1 * fx z₀| +
        |f (z₀.1, z₀.2 + h.2) - f z₀ - h.2 * fy z₀| := abs_add_le _ _
    _ ≤ (c / 2) * ‖h‖ + (c / 2) * ‖h‖ := add_le_add hx_bd hy_bd
    _ = c * ‖h‖ := by ring

/-- **Discharging `DoubledCoordHyp` directly from `DecayInf` and the 2D Hodge duality equations**:
produces `R₁ ≥ R₀`, `H : DoubledCoordHyp R₁ α` with `H.y = areaPol g` and `H.x = x_pol`, plus
total Fréchet differentiability `HasFDerivAt` of `(areaPol g, x_pol)` on the far open quadrant. -/
theorem doubledCoordHyp_of_decay {g : Vec4 → Mat5} {x_pol : ℝ → ℝ → ℝ} {R₀ α : ℝ}
    (hR₀ : 1 ≤ R₀) (hα : 0 < α)
    (hdec : ∀ i j : Fin 5, DecayInf (fun Z => g Z i j - mink5 i j) R₀ α)
    (hinv : ∀ θ₁ θ₂, ∀ Z ∈ ext4 R₀, orthPull (blockRot θ₁ θ₂) g Z = g Z)
    (hx_dp : ∀ p q₀ : ℝ, 0 < p → 0 < q₀ → R₀ < rad2 p q₀ →
      HasDerivAt (fun s => x_pol s q₀)
        (-(baseQ11 g p q₀ * deriv (fun t => areaPol g p t) q₀ -
           baseQ12 g p q₀ * deriv (fun s => areaPol g s q₀) p) /
          Real.sqrt (baseQ11 g p q₀ * baseQ22 g p q₀ - (baseQ12 g p q₀) ^ 2)) p)
    (hx_dq : ∀ p q₀ : ℝ, 0 < p → 0 < q₀ → R₀ < rad2 p q₀ →
      HasDerivAt (fun s => x_pol p s)
        ((baseQ22 g p q₀ * deriv (fun s => areaPol g s q₀) p -
          baseQ12 g p q₀ * deriv (fun t => areaPol g p t) q₀) /
          Real.sqrt (baseQ11 g p q₀ * baseQ22 g p q₀ - (baseQ12 g p q₀) ^ 2)) q₀) :
    ∃ R₁ ≥ R₀, ∃ H : DoubledCoordHyp R₁ α,
      H.y = areaPol g ∧ H.x = x_pol ∧
      (∀ p q₀ : ℝ, 0 < p → 0 < q₀ → R₁ < rad2 p q₀ →
        HasFDerivAt (fun pq : ℝ × ℝ => (areaPol g pq.1 pq.2, x_pol pq.1 pq.2))
          (((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (H.dy_dp p q₀) +
            (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (H.dy_dq p q₀)).prod
           ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (H.dx_dp p q₀) +
            (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (H.dx_dq p q₀))) (p, q₀)) := by
  have hR₀_pos : 0 < R₀ := lt_of_lt_of_le zero_lt_one hR₀
  have hopen := isOpen_ext4 R₀
  -- Define `D(Z) = -det(sub3(g Z))` on `Vec4` and show `D - 1 = O_∞(l^{-α})`.
  let sub3 : Vec4 → Matrix (Fin 3) (Fin 3) ℝ := fun Z => Matrix.of fun i j : Fin 3 => g Z (symIdx i) (symIdx j)
  let D : Vec4 → ℝ := fun Z => -(sub3 Z).det
  have hsub3_dec : ∀ i j : Fin 3, DecayInf (fun Z => sub3 Z i j - mink3 i j) R₀ α := fun i j => by
    have hmink : mink5 (symIdx i) (symIdx j) = mink3 i j := by
      fin_cases i <;> fin_cases j <;> simp [symIdx, mink5_apply, mink3]
    simpa [sub3, hmink] using hdec (symIdx i) (symIdx j)
  have hsub3_0 : ∀ i j : Fin 3, DecayInf (fun Z => sub3 Z i j) R₀ 0 := fun i j => by
    have h1 := ((hsub3_dec i j).mono_exp hR₀ hα.le).add (DecayInf.const (mink3 i j) R₀)
    simpa [sub_add_cancel] using h1
  have hD_sub1 : DecayInf (fun Z => D Z - 1) R₀ α := by
    have heq : (fun Z => D Z - 1) = fun Z =>
        -((sub3 Z 0 0 - (-1)) * sub3 Z 1 1 * sub3 Z 2 2 +
          (-1) * (sub3 Z 1 1 - 1) * sub3 Z 2 2 +
          (-1) * 1 * (sub3 Z 2 2 - 1) -
          sub3 Z 0 0 * sub3 Z 1 2 * sub3 Z 2 1 -
          sub3 Z 0 1 * sub3 Z 1 0 * sub3 Z 2 2 +
          sub3 Z 0 1 * sub3 Z 1 2 * sub3 Z 2 0 +
          sub3 Z 0 2 * sub3 Z 1 0 * sub3 Z 2 1 -
          sub3 Z 0 2 * sub3 Z 1 1 * sub3 Z 2 0) := by
      ext Z; simp only [D, Matrix.det_fin_three]; ring
    rw [heq]
    have hd00 : DecayInf (fun Z => sub3 Z 0 0 - (-1)) R₀ α := by simpa [mink3] using hsub3_dec 0 0
    have hd11 : DecayInf (fun Z => sub3 Z 1 1 - 1) R₀ α := by simpa [mink3] using hsub3_dec 1 1
    have hd22 : DecayInf (fun Z => sub3 Z 2 2 - 1) R₀ α := by simpa [mink3] using hsub3_dec 2 2
    have hd01 : DecayInf (fun Z => sub3 Z 0 1) R₀ α := by simpa [mink3] using hsub3_dec 0 1
    have hd02 : DecayInf (fun Z => sub3 Z 0 2) R₀ α := by simpa [mink3] using hsub3_dec 0 2
    have hd12 : DecayInf (fun Z => sub3 Z 1 2) R₀ α := by simpa [mink3] using hsub3_dec 1 2
    have t1 : DecayInf (fun Z => (sub3 Z 0 0 - (-1)) * sub3 Z 1 1 * sub3 Z 2 2) R₀ α := by
      simpa [add_zero] using (hd00.mul hR₀_pos (hsub3_0 1 1)).mul hR₀_pos (hsub3_0 2 2)
    have t2 : DecayInf (fun Z => (-1) * (sub3 Z 1 1 - 1) * sub3 Z 2 2) R₀ α := by
      simpa [add_zero] using (hd11.const_mul (-1)).mul hR₀_pos (hsub3_0 2 2)
    have t3 : DecayInf (fun Z => (-1) * 1 * (sub3 Z 2 2 - 1)) R₀ α := hd22.const_mul _
    have t4 : DecayInf (fun Z => sub3 Z 0 0 * sub3 Z 1 2 * sub3 Z 2 1) R₀ α := by
      simpa [zero_add, add_zero] using ((hsub3_0 0 0).mul hR₀_pos hd12).mul hR₀_pos (hsub3_0 2 1)
    have t5 : DecayInf (fun Z => sub3 Z 0 1 * sub3 Z 1 0 * sub3 Z 2 2) R₀ α := by
      simpa [add_zero] using (hd01.mul hR₀_pos (hsub3_0 1 0)).mul hR₀_pos (hsub3_0 2 2)
    have t6 : DecayInf (fun Z => sub3 Z 0 1 * sub3 Z 1 2 * sub3 Z 2 0) R₀ α := by
      simpa [add_zero] using (hd01.mul hR₀_pos (hsub3_0 1 2)).mul hR₀_pos (hsub3_0 2 0)
    have t7 : DecayInf (fun Z => sub3 Z 0 2 * sub3 Z 1 0 * sub3 Z 2 1) R₀ α := by
      simpa [add_zero] using (hd02.mul hR₀_pos (hsub3_0 1 0)).mul hR₀_pos (hsub3_0 2 1)
    have t8 : DecayInf (fun Z => sub3 Z 0 2 * sub3 Z 1 1 * sub3 Z 2 0) R₀ α := by
      simpa [add_zero] using (hd02.mul hR₀_pos (hsub3_0 1 1)).mul hR₀_pos (hsub3_0 2 0)
    exact (((((((t1.add t2).add t3).sub t4).sub t5).add t6).add t7).sub t8).neg
  -- Extract decay constants for `D - 1`, `D4 0 (D - 1)`, `D4 2 (D - 1)`, `q11 - 1`, `q22 - 1`, `q12`.
  obtain ⟨Cd0, hCd0, hbD0⟩ := hD_sub1.2 []
  obtain ⟨Cd1, hCd1, hbD1⟩ := hD_sub1.2 [0]
  obtain ⟨Cd2, hCd2, hbD2⟩ := hD_sub1.2 [2]
  obtain ⟨Cq11, hCq11, hbq11⟩ := (hdec 1 1).2 []
  obtain ⟨Cq22, hCq22, hbq22⟩ := (hdec 3 3).2 []
  obtain ⟨Cq12, hCq12, hbq12⟩ := baseQ12_axis_decay hR₀ hα (hdec 1 3) hinv
  let C_aux : ℝ := max (max Cd0 1) (max (max Cq11 Cq22) Cq12)
  have hCaux_pos : 0 < C_aux := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) (le_max_left _ _))
  -- Choose `R₁ ≥ √2 * R₀` large enough that `|D Z - 1| ≤ 1/2` and `q11*q22 - q12² ≥ 1/4`.
  let R₁ : ℝ := max (Real.sqrt 2 * R₀) ((4 * C_aux) ^ (1 / α)) + 1
  have hR₁_gt_sq2 : Real.sqrt 2 * R₀ < R₁ :=
    lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)
  have hR₁_ge : R₀ ≤ R₁ := by
    have h1 : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    nlinarith [hR₀, hR₁_gt_sq2]
  have hR₁_ge1 : 1 ≤ R₁ := hR₀.trans hR₁_ge
  have hR₁_pos : 0 < R₁ := lt_of_lt_of_le zero_lt_one hR₁_ge1
  have hsmall_aux : ∀ l : ℝ, R₁ < l → C_aux * l ^ (-α) ≤ 1 / 4 := fun l hl => by
    have hl_pos : 0 < l := lt_trans hR₁_pos hl
    have hl_pow : (4 * C_aux) ^ (1 / α) < l :=
      lt_of_le_of_lt (le_trans (le_max_right _ _) (le_add_of_nonneg_right zero_le_one)) hl
    have hpow : 4 * C_aux ≤ l ^ α := by
      have hp := Real.rpow_le_rpow (by positivity) hl_pow.le hα.le
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα.ne', Real.rpow_one] at hp
      exact hp
    rw [Real.rpow_neg hl_pos.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hl_pos α)]
    linarith only [hpow]
  have hD_ge_half : ∀ Z : Vec4, R₁ < rad4 Z → (1 / 2 : ℝ) ≤ D Z := fun Z hZ => by
    have hZR₀ : R₀ < rad4 Z := lt_of_le_of_lt hR₁_ge hZ
    have h1 := hbD0 Z hZR₀
    simp only [partialIter, List.length_nil, Nat.cast_zero, sub_zero] at h1
    have hCd0_le : Cd0 ≤ C_aux := le_trans (le_max_left _ _) (le_max_left _ _)
    have h2 : |D Z - 1| ≤ 1 / 4 := h1.trans
      ((mul_le_mul_of_nonneg_right hCd0_le (Real.rpow_nonneg (lt_trans hR₁_pos hZ).le _)).trans
        (hsmall_aux (rad4 Z) hZ))
    linarith only [(abs_le.mp h2).1]
  -- Define `r_fn Z = √(D Z) - 1` on `Vec4` and prove `r_pol`, `dr_dp`, `dr_dq`, `dy_dp`, `dy_dq`.
  let r_fn : Vec4 → ℝ := fun Z => Real.sqrt (D Z) - 1
  let r_pol : ℝ → ℝ → ℝ := fun p q₀ => r_fn (sliceVec p q₀)
  let dr_dp : ℝ → ℝ → ℝ := fun p q₀ => D4 0 r_fn (sliceVec p q₀)
  let dr_dq : ℝ → ℝ → ℝ := fun p q₀ => D4 2 r_fn (sliceVec p q₀)
  let dy_dp : ℝ → ℝ → ℝ := fun p q₀ => 2 * q₀ * (1 + r_pol p q₀ + p * dr_dp p q₀)
  let dy_dq : ℝ → ℝ → ℝ := fun p q₀ => 2 * p * (1 + r_pol p q₀ + q₀ * dr_dq p q₀)
  let dx_dp : ℝ → ℝ → ℝ := fun p q₀ =>
    -(baseQ11 g p q₀ * dy_dq p q₀ - baseQ12 g p q₀ * dy_dp p q₀) /
      Real.sqrt (baseQ11 g p q₀ * baseQ22 g p q₀ - (baseQ12 g p q₀) ^ 2)
  let dx_dq : ℝ → ℝ → ℝ := fun p q₀ =>
    (baseQ22 g p q₀ * dy_dp p q₀ - baseQ12 g p q₀ * dy_dq p q₀) /
      Real.sqrt (baseQ11 g p q₀ * baseQ22 g p q₀ - (baseQ12 g p q₀) ^ 2)
  have hD_cd : ContDiffOn ℝ ∞ D (ext4 R₀) := by
    have : D = fun Z => (D Z - 1) + 1 := by ext Z; ring
    rw [this]; exact hD_sub1.1.add contDiffOn_const
  have hr_fn_diff : ∀ Z ∈ ext4 R₁, DifferentiableAt ℝ r_fn Z ∧
      ∀ m : Fin 4, D4 m r_fn Z = D4 m (fun W => D W - 1) Z / (2 * Real.sqrt (D Z)) := by
    intro Z hZ
    have hZ0 : Z ∈ ext4 R₀ := lt_of_le_of_lt hR₁_ge hZ
    have hD_pos : 0 < D Z := lt_of_lt_of_le (by norm_num) (hD_ge_half Z hZ)
    have hD_diff : DifferentiableAt ℝ D Z :=
      (hD_cd.differentiableOn (by simp) Z hZ0).differentiableAt (hopen.mem_nhds hZ0)
    have hsqrt_has : HasFDerivAt r_fn ((1 / (2 * Real.sqrt (D Z))) • fderiv ℝ D Z) Z := by
      have hs := (Real.hasDerivAt_sqrt hD_pos.ne').comp_hasFDerivAt Z hD_diff.hasFDerivAt
      simpa [r_fn] using hs.sub_const (1 : ℝ)
    refine ⟨hsqrt_has.differentiableAt, fun m => ?_⟩
    rw [D4, hsqrt_has.fderiv, _root_.smul_apply, smul_eq_mul, one_div_mul_eq_div]
    congr 1
    have hsub : D4 m (fun W => D W - 1) Z = D4 m D Z := by
      have heq : (fun W => D W - 1) = fun W => D W + (-1 : ℝ) := by ext W; ring
      have h1 := D4_add m hD_diff (differentiableAt_const (-1 : ℝ))
      rw [heq, h1, D4_const, add_zero]
    rw [hsub]; rfl
  have hr_fn_cd : ContDiffOn ℝ ∞ r_fn (ext4 R₁) := by
    have hD_cd1 := hD_cd.mono (fun Z hZ => lt_of_le_of_lt hR₁_ge hZ)
    exact (hD_cd1.sqrt fun Z hZ => (lt_of_lt_of_le (by norm_num) (hD_ge_half Z hZ)).ne').sub contDiffOn_const
  -- Establish `HasDerivAt` for `areaPol g` on `Q(R₁)` matching `dy_dp` and `dy_dq`.
  have hy_eq : ∀ p q₀ : ℝ, 0 < p → 0 < q₀ → R₁ < rad2 p q₀ →
      areaPol g p q₀ = 2 * p * q₀ * (1 + r_pol p q₀) := fun p q₀ hp hq hl => by
    have hZ : sliceVec p q₀ ∈ ext4 R₁ := by show R₁ < rad4 (sliceVec p q₀); rwa [rad4_sliceVec]
    have hD_nn : 0 ≤ -(gramS g p q₀).det := le_trans (by norm_num) (hD_ge_half _ hZ)
    simp only [areaPol, gramPol_det, r_pol, r_fn, D, sub3]
    change 2 * Real.sqrt (-(p ^ 2 * q₀ ^ 2 * (gramS g p q₀).det)) =
      2 * p * q₀ * (1 + (Real.sqrt (-(gramS g p q₀).det) - 1))
    rw [show -(p ^ 2 * q₀ ^ 2 * (gramS g p q₀).det) = (p * q₀) ^ 2 * (-(gramS g p q₀).det) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_pos hp hq).le]
    ring
  have hQ₁_open : IsOpen {pq : ℝ × ℝ | 0 < pq.1 ∧ 0 < pq.2 ∧ R₁ < rad2 pq.1 pq.2} :=
    (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_const continuous_snd).inter
        (isOpen_lt continuous_const (((continuous_fst.pow 2).add (continuous_snd.pow 2)).sqrt)))
  have hy_deriv_p : ∀ p q₀ : ℝ, 0 < p → 0 < q₀ → R₁ < rad2 p q₀ →
      HasDerivAt (fun s => areaPol g s q₀) (dy_dp p q₀) p := fun p q₀ hp hq hl => by
    have hZ : sliceVec p q₀ ∈ ext4 R₁ := by show R₁ < rad4 (sliceVec p q₀); rwa [rad4_sliceVec]
    have hline : HasDerivAt (fun s : ℝ => sliceVec s q₀) (e4 0) p := by
      have h1 : (fun s : ℝ => sliceVec s q₀) = fun s => sliceVec p q₀ + (s - p) • e4 0 := by
        ext s i; fin_cases i <;> simp [sliceVec, e4]
      rw [h1]
      simpa using ((hasDerivAt_id p).sub_const p).smul_const (e4 0) |>.const_add (sliceVec p q₀)
    have hr_der : HasDerivAt (fun s => r_pol s q₀) (dr_dp p q₀) p := by
      simpa [r_pol, dr_dp, D4, Function.comp_def] using
        (hr_fn_diff _ hZ).1.hasFDerivAt.comp_hasDerivAt p hline
    have hprod : HasDerivAt (fun s => 2 * s * q₀ * (1 + r_pol s q₀)) (dy_dp p q₀) p := by
      have h1 : HasDerivAt (fun s => 2 * s * q₀) (2 * q₀) p := by
        simpa using ((hasDerivAt_id p).const_mul (2 : ℝ)).mul_const q₀
      have h2 := h1.mul (hr_der.const_add (1 : ℝ))
      convert h2 using 1; simp only [dy_dp]; ring
    have hev : ∀ᶠ s in 𝓝 p, areaPol g s q₀ = 2 * s * q₀ * (1 + r_pol s q₀) := by
      have hc : ContinuousAt (fun s : ℝ => (s, q₀)) p := continuousAt_id.prodMk continuousAt_const
      filter_upwards [hc.preimage_mem_nhds (hQ₁_open.mem_nhds ⟨hp, hq, hl⟩)] with s hs
      exact hy_eq s q₀ hs.1 hs.2.1 hs.2.2
    exact hprod.congr_of_eventuallyEq hev
  have hy_deriv_q : ∀ p q₀ : ℝ, 0 < p → 0 < q₀ → R₁ < rad2 p q₀ →
      HasDerivAt (fun s => areaPol g p s) (dy_dq p q₀) q₀ := fun p q₀ hp hq hl => by
    have hZ : sliceVec p q₀ ∈ ext4 R₁ := by show R₁ < rad4 (sliceVec p q₀); rwa [rad4_sliceVec]
    have hline : HasDerivAt (fun s : ℝ => sliceVec p s) (e4 2) q₀ := by
      have h1 : (fun s : ℝ => sliceVec p s) = fun s => sliceVec p q₀ + (s - q₀) • e4 2 := by
        ext s i; fin_cases i <;> simp [sliceVec, e4]
      rw [h1]
      simpa using ((hasDerivAt_id q₀).sub_const q₀).smul_const (e4 2) |>.const_add (sliceVec p q₀)
    have hr_der : HasDerivAt (fun s => r_pol p s) (dr_dq p q₀) q₀ := by
      simpa [r_pol, dr_dq, D4, Function.comp_def] using
        (hr_fn_diff _ hZ).1.hasFDerivAt.comp_hasDerivAt q₀ hline
    have hprod : HasDerivAt (fun s => 2 * p * s * (1 + r_pol p s)) (dy_dq p q₀) q₀ := by
      have h1 : HasDerivAt (fun s => 2 * p * s) (2 * p) q₀ := by
        simpa using (hasDerivAt_id q₀).const_mul (2 * p)
      have h2 := h1.mul (hr_der.const_add (1 : ℝ))
      convert h2 using 1; simp only [dy_dq]; ring
    have hev : ∀ᶠ s in 𝓝 q₀, areaPol g p s = 2 * p * s * (1 + r_pol p s) := by
      have hc : ContinuousAt (fun s : ℝ => (p, s)) q₀ := continuousAt_const.prodMk continuousAt_id
      filter_upwards [hc.preimage_mem_nhds (hQ₁_open.mem_nhds ⟨hp, hq, hl⟩)] with s hs
      exact hy_eq p s hs.1 hs.2.1 hs.2.2
    exact hprod.congr_of_eventuallyEq hev
  -- Construct `C` unifying all bounds of `DoubledCoordHyp R₁ α`.
  let C : ℝ := max (max Cd0 (max Cd1 Cd2)) (max (max Cq11 Cq22) Cq12)
  have hC_nn : 0 ≤ C := le_trans hCd0 (le_trans (le_max_left _ _) (le_max_left _ _))
  let hH : DoubledCoordHyp R₁ α :=
    { hR₀ := hR₁_ge1
      hα := hα
      y := areaPol g
      x := x_pol
      r := r_pol
      dy_dp := dy_dp
      dy_dq := dy_dq
      dx_dp := dx_dp
      dx_dq := dx_dq
      dr_dp := dr_dp
      dr_dq := dr_dq
      q11 := baseQ11 g
      q12 := baseQ12 g
      q22 := baseQ22 g
      C := C
      hC := hC_nn
      y_eq := hy_eq
      r_bd := fun p q₀ _ _ hl => by
        have hZ1 : R₁ < rad4 (sliceVec p q₀) := by rwa [rad4_sliceVec]
        have hZ0 : R₀ < rad4 (sliceVec p q₀) := lt_of_le_of_lt hR₁_ge hZ1
        have hD_nn : 0 ≤ D (sliceVec p q₀) := le_trans (by norm_num) (hD_ge_half _ hZ1)
        have hfac : |r_pol p q₀| ≤ |D (sliceVec p q₀) - 1| := by
          have h1 : (Real.sqrt (D (sliceVec p q₀)) - 1) * (Real.sqrt (D (sliceVec p q₀)) + 1) =
              D (sliceVec p q₀) - 1 := by
            nlinarith [Real.sq_sqrt hD_nn]
          have hge1 : (1 : ℝ) ≤ Real.sqrt (D (sliceVec p q₀)) + 1 := by linarith [Real.sqrt_nonneg (D (sliceVec p q₀))]
          have h2 : |Real.sqrt (D (sliceVec p q₀)) - 1| * (Real.sqrt (D (sliceVec p q₀)) + 1) =
              |D (sliceVec p q₀) - 1| := by
            rw [← abs_of_pos (by linarith : (0 : ℝ) < Real.sqrt (D (sliceVec p q₀)) + 1), ← abs_mul, h1]
          nlinarith [abs_nonneg (Real.sqrt (D (sliceVec p q₀)) - 1)]
        have hb := hbD0 (sliceVec p q₀) hZ0
        simp only [partialIter, List.length_nil, Nat.cast_zero, sub_zero, rad4_sliceVec] at hb
        exact hfac.trans (hb.trans (mul_le_mul_of_nonneg_right
          (le_trans (le_max_left _ _) (le_max_left _ _)) (Real.rpow_nonneg (lt_trans hR₁_pos hl).le _)))
      dr_dp_bd := fun p q₀ _ _ hl => by
        have hZ1 : sliceVec p q₀ ∈ ext4 R₁ := by show R₁ < rad4 (sliceVec p q₀); rwa [rad4_sliceVec]
        have hZ0 : R₀ < rad4 (sliceVec p q₀) := lt_of_le_of_lt hR₁_ge hZ1
        rw [show dr_dp p q₀ = D4 0 (fun W => D W - 1) (sliceVec p q₀) /
            (2 * Real.sqrt (D (sliceVec p q₀))) from (hr_fn_diff _ hZ1).2 0, abs_div]
        have hden : (1 : ℝ) ≤ |2 * Real.sqrt (D (sliceVec p q₀))| := by
          have hhalf := hD_ge_half _ hZ1
          have hs : (1 / 2 : ℝ) ≤ Real.sqrt (D (sliceVec p q₀)) := by
            rw [show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by
              rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
            exact Real.sqrt_le_sqrt (by linarith)
          rw [abs_of_pos (by linarith)]; linarith
        have hdiv : |D4 0 (fun W => D W - 1) (sliceVec p q₀)| / |2 * Real.sqrt (D (sliceVec p q₀))| ≤
            |D4 0 (fun W => D W - 1) (sliceVec p q₀)| := div_le_self (abs_nonneg _) hden
        have hb := hbD1 (sliceVec p q₀) hZ0
        simp only [partialIter, List.length_singleton, Nat.cast_one, rad4_sliceVec] at hb
        exact hdiv.trans (hb.trans (mul_le_mul_of_nonneg_right
          (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _))
          (Real.rpow_nonneg (lt_trans hR₁_pos hl).le _)))
      dr_dq_bd := fun p q₀ _ _ hl => by
        have hZ1 : sliceVec p q₀ ∈ ext4 R₁ := by show R₁ < rad4 (sliceVec p q₀); rwa [rad4_sliceVec]
        have hZ0 : R₀ < rad4 (sliceVec p q₀) := lt_of_le_of_lt hR₁_ge hZ1
        rw [show dr_dq p q₀ = D4 2 (fun W => D W - 1) (sliceVec p q₀) /
            (2 * Real.sqrt (D (sliceVec p q₀))) from (hr_fn_diff _ hZ1).2 2, abs_div]
        have hden : (1 : ℝ) ≤ |2 * Real.sqrt (D (sliceVec p q₀))| := by
          have hhalf := hD_ge_half _ hZ1
          have hs : (1 / 2 : ℝ) ≤ Real.sqrt (D (sliceVec p q₀)) := by
            rw [show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by
              rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
            exact Real.sqrt_le_sqrt (by linarith)
          rw [abs_of_pos (by linarith)]; linarith
        have hdiv : |D4 2 (fun W => D W - 1) (sliceVec p q₀)| / |2 * Real.sqrt (D (sliceVec p q₀))| ≤
            |D4 2 (fun W => D W - 1) (sliceVec p q₀)| := div_le_self (abs_nonneg _) hden
        have hb := hbD2 (sliceVec p q₀) hZ0
        simp only [partialIter, List.length_singleton, Nat.cast_one, rad4_sliceVec] at hb
        exact hdiv.trans (hb.trans (mul_le_mul_of_nonneg_right
          (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _))
          (Real.rpow_nonneg (lt_trans hR₁_pos hl).le _)))
      dy_dp_eq := fun _ _ _ _ _ => rfl
      dy_dq_eq := fun _ _ _ _ _ => rfl
      q11_bd := fun p q₀ _ _ hl => by
        have hZ0 : R₀ < rad4 (sliceVec p q₀) := by rw [rad4_sliceVec]; exact lt_of_le_of_lt hR₁_ge hl
        have hb := hbq11 (sliceVec p q₀) hZ0
        simp only [partialIter, List.length_nil, Nat.cast_zero, sub_zero, rad4_sliceVec, mink5_apply] at hb
        exact hb.trans (mul_le_mul_of_nonneg_right
          (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _))
          (Real.rpow_nonneg (lt_trans hR₁_pos hl).le _))
      q22_bd := fun p q₀ _ _ hl => by
        have hZ0 : R₀ < rad4 (sliceVec p q₀) := by rw [rad4_sliceVec]; exact lt_of_le_of_lt hR₁_ge hl
        have hb := hbq22 (sliceVec p q₀) hZ0
        simp only [partialIter, List.length_nil, Nat.cast_zero, sub_zero, rad4_sliceVec, mink5_apply] at hb
        exact hb.trans (mul_le_mul_of_nonneg_right
          (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _))
          (Real.rpow_nonneg (lt_trans hR₁_pos hl).le _))
      q12_bd := fun p q₀ hp hq hl => by
        have hb := hbq12 p q₀ hp hq (lt_trans hR₁_gt_sq2 hl)
        have hle : Cq12 ≤ C := le_trans (le_max_right _ _) (le_max_right _ _)
        exact hb.trans (by
          have hl_pos : 0 < rad2 p q₀ := lt_trans hR₁_pos hl
          have hnn : 0 ≤ p * q₀ * (rad2 p q₀) ^ (-2 - α) := by positivity
          have : Cq12 * (p * q₀ * (rad2 p q₀) ^ (-2 - α)) ≤ C * (p * q₀ * (rad2 p q₀) ^ (-2 - α)) :=
            mul_le_mul_of_nonneg_right hle hnn
          linarith only [this])
      dx_dp_eq := fun _ _ _ _ _ => rfl
      dx_dq_eq := fun _ _ _ _ _ => rfl
      x_deriv_p := fun p q₀ hp hq hl => by
        have h := hx_dp p q₀ hp hq (lt_of_le_of_lt hR₁_ge hl)
        rwa [(hy_deriv_p p q₀ hp hq hl).deriv, (hy_deriv_q p q₀ hp hq hl).deriv] at h
      x_deriv_q := fun p q₀ hp hq hl => by
        have h := hx_dq p q₀ hp hq (lt_of_le_of_lt hR₁_ge hl)
        rwa [(hy_deriv_p p q₀ hp hq hl).deriv, (hy_deriv_q p q₀ hp hq hl).deriv] at h }
  -- Prove `HasFDerivAt` of `(areaPol g, x_pol)` on `Q(R₁)` using `hasFDerivAt_of_continuous_partials`.
  have hQ₁_slice_cont : Continuous (fun pq : ℝ × ℝ => sliceVec pq.1 pq.2) := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact continuous_fst
    · exact continuous_const
    · exact continuous_snd
    · exact continuous_const
  have hQ₁_maps : MapsTo (fun pq : ℝ × ℝ => sliceVec pq.1 pq.2)
      {pq : ℝ × ℝ | 0 < pq.1 ∧ 0 < pq.2 ∧ R₁ < rad2 pq.1 pq.2} (ext4 R₁) := fun pq hpq => by
    show R₁ < rad4 (sliceVec pq.1 pq.2); rw [rad4_sliceVec]; exact hpq.2.2
  have hcd_slice_f : ∀ F : Vec4 → ℝ, ContDiffOn ℝ ∞ F (ext4 R₁) →
      ContinuousOn (fun pq : ℝ × ℝ => F (sliceVec pq.1 pq.2))
        {pq : ℝ × ℝ | 0 < pq.1 ∧ 0 < pq.2 ∧ R₁ < rad2 pq.1 pq.2} := fun F hF =>
    hF.continuousOn.comp hQ₁_slice_cont.continuousOn hQ₁_maps
  have hdy_dp_cont : ContinuousOn (fun pq : ℝ × ℝ => dy_dp pq.1 pq.2)
      {pq : ℝ × ℝ | 0 < pq.1 ∧ 0 < pq.2 ∧ R₁ < rad2 pq.1 pq.2} := by
    have hr_c := hcd_slice_f r_fn hr_fn_cd
    have hdr_c := hcd_slice_f (D4 0 r_fn) (contDiffOn_D4_top (isOpen_ext4 R₁) hr_fn_cd 0)
    exact (continuousOn_const.mul continuousOn_snd).mul
      ((continuousOn_const.add hr_c).add (continuousOn_fst.mul hdr_c))
  have hdy_dq_cont : ContinuousOn (fun pq : ℝ × ℝ => dy_dq pq.1 pq.2)
      {pq : ℝ × ℝ | 0 < pq.1 ∧ 0 < pq.2 ∧ R₁ < rad2 pq.1 pq.2} := by
    have hr_c := hcd_slice_f r_fn hr_fn_cd
    have hdr_c := hcd_slice_f (D4 2 r_fn) (contDiffOn_D4_top (isOpen_ext4 R₁) hr_fn_cd 2)
    exact (continuousOn_const.mul continuousOn_fst).mul
      ((continuousOn_const.add hr_c).add (continuousOn_snd.mul hdr_c))
  have hq_cd : ∀ i j : Fin 5, ContDiffOn ℝ ∞ (fun Z => g Z i j) (ext4 R₁) := fun i j => by
    have : (fun Z => g Z i j) = fun Z => (g Z i j - mink5 i j) + mink5 i j := by ext Z; ring
    rw [this]; exact ((hdec i j).1.mono fun Z hZ => lt_of_le_of_lt hR₁_ge hZ).add contDiffOn_const
  have hqdet_pos : ∀ pq : ℝ × ℝ, 0 < pq.1 → 0 < pq.2 → R₁ < rad2 pq.1 pq.2 →
      0 < baseQ11 g pq.1 pq.2 * baseQ22 g pq.1 pq.2 - (baseQ12 g pq.1 pq.2) ^ 2 := by
    intro pq hp hq hl
    have hl_pos : 0 < rad2 pq.1 pq.2 := lt_trans hR₁_pos hl
    have hq11 : |baseQ11 g pq.1 pq.2 - 1| ≤ 1 / 4 := by
      have hb := hbq11 (sliceVec pq.1 pq.2) (by rw [rad4_sliceVec]; exact lt_of_le_of_lt hR₁_ge hl)
      simp only [partialIter, List.length_nil, Nat.cast_zero, sub_zero, rad4_sliceVec, mink5_apply] at hb
      exact hb.trans ((mul_le_mul_of_nonneg_right
        (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _))
        (Real.rpow_nonneg hl_pos.le _)).trans (hsmall_aux _ hl))
    have hq22 : |baseQ22 g pq.1 pq.2 - 1| ≤ 1 / 4 := by
      have hb := hbq22 (sliceVec pq.1 pq.2) (by rw [rad4_sliceVec]; exact lt_of_le_of_lt hR₁_ge hl)
      simp only [partialIter, List.length_nil, Nat.cast_zero, sub_zero, rad4_sliceVec, mink5_apply] at hb
      exact hb.trans ((mul_le_mul_of_nonneg_right
        (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _))
        (Real.rpow_nonneg hl_pos.le _)).trans (hsmall_aux _ hl))
    have hq12 : |baseQ12 g pq.1 pq.2| ≤ 1 / 4 := by
      have hb := hbq12 pq.1 pq.2 hp hq (lt_trans hR₁_gt_sq2 hl)
      have hpq_le : pq.1 * pq.2 ≤ (rad2 pq.1 pq.2) ^ 2 := by
        rw [rad2, Real.sq_sqrt (by positivity)]; nlinarith [sq_nonneg (pq.1 - pq.2)]
      have hpow : (rad2 pq.1 pq.2) ^ 2 * (rad2 pq.1 pq.2) ^ (-2 - α) = (rad2 pq.1 pq.2) ^ (-α) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_add hl_pos]; congr 1; push_cast; ring
      calc |baseQ12 g pq.1 pq.2| ≤ Cq12 * (pq.1 * pq.2) * (rad2 pq.1 pq.2) ^ (-2 - α) := by
            linarith only [hb]
        _ ≤ C_aux * (rad2 pq.1 pq.2) ^ 2 * (rad2 pq.1 pq.2) ^ (-2 - α) := by
            have h1 : Cq12 * (pq.1 * pq.2) ≤ C_aux * (rad2 pq.1 pq.2) ^ 2 :=
              mul_le_mul (le_trans (le_max_right _ _) (le_max_right _ _)) hpq_le (mul_pos hp hq).le hCaux_pos.le
            exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hl_pos.le _)
        _ = C_aux * (rad2 pq.1 pq.2) ^ (-α) := by rw [mul_assoc, hpow]
        _ ≤ 1 / 4 := hsmall_aux _ hl
    have h11 : 3 / 4 ≤ baseQ11 g pq.1 pq.2 := by linarith only [(abs_le.mp hq11).1]
    have h22 : 3 / 4 ≤ baseQ22 g pq.1 pq.2 := by linarith only [(abs_le.mp hq22).1]
    have h12 : (baseQ12 g pq.1 pq.2) ^ 2 ≤ 1 / 16 := by
      have := abs_le.mp hq12; nlinarith only [this.1, this.2]
    nlinarith only [h11, h22, h12]
  have hdx_dp_cont : ContinuousOn (fun pq : ℝ × ℝ => dx_dp pq.1 pq.2)
      {pq : ℝ × ℝ | 0 < pq.1 ∧ 0 < pq.2 ∧ R₁ < rad2 pq.1 pq.2} := by
    have h11 := hcd_slice_f (fun Z => g Z 1 1) (hq_cd 1 1)
    have h12 := hcd_slice_f (fun Z => g Z 1 3) (hq_cd 1 3)
    have h22 := hcd_slice_f (fun Z => g Z 3 3) (hq_cd 3 3)
    have hnum := ((h11.mul hdy_dq_cont).sub (h12.mul hdy_dp_cont)).neg
    have hden := ((h11.mul h22).sub (h12.pow 2)).sqrt
    exact hnum.div hden fun pq hpq => (Real.sqrt_pos.mpr (hqdet_pos pq hpq.1 hpq.2.1 hpq.2.2)).ne'
  refine ⟨R₁, hR₁_ge, hH, rfl, rfl, fun p q₀ hp hq hl => ?_⟩
  have hmem : (p, q₀) ∈ {pq : ℝ × ℝ | 0 < pq.1 ∧ 0 < pq.2 ∧ R₁ < rad2 pq.1 pq.2} := ⟨hp, hq, hl⟩
  have hfy := hasFDerivAt_of_continuous_partials
    (f := fun pq : ℝ × ℝ => areaPol g pq.1 pq.2)
    (fx := fun pq : ℝ × ℝ => dy_dp pq.1 pq.2)
    (fy := fun pq : ℝ × ℝ => dy_dq pq.1 pq.2)
    hQ₁_open hmem
    (fun z hz => hy_deriv_p z.1 z.2 hz.1 hz.2.1 hz.2.2)
    (hy_deriv_q p q₀ hp hq hl)
    (hdy_dp_cont.continuousAt (hQ₁_open.mem_nhds hmem))
  have hfx := hasFDerivAt_of_continuous_partials
    (f := fun pq : ℝ × ℝ => x_pol pq.1 pq.2)
    (fx := fun pq : ℝ × ℝ => dx_dp pq.1 pq.2)
    (fy := fun pq : ℝ × ℝ => dx_dq pq.1 pq.2)
    hQ₁_open hmem
    (fun z hz => hH.x_deriv_p z.1 z.2 hz.1 hz.2.1 hz.2.2)
    (hH.x_deriv_q p q₀ hp hq hl)
    (hdx_dp_cont.continuousAt (hQ₁_open.mem_nhds hmem))
  exact hfy.prodMk hfx

/-! ## Section 3: Uniform Quantitative Far-Field Inversion via Banach Contraction -/

/-- Explicit `2 × 2` real continuous linear map `(h₁, h₂) ↦ (a h₁ + b h₂, c h₁ + d h₂)`. -/
def lin2 (a b c d : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight a +
   (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight b).prod
  ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight c +
   (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight d)

@[simp]
theorem lin2_apply (a b c d : ℝ) (h : ℝ × ℝ) :
    lin2 a b c d h = (h.1 * a + h.2 * b, h.1 * c + h.2 * d) := by
  simp [lin2, ContinuousLinearMap.smulRight_apply]

theorem lin2_comp (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℝ) :
    (lin2 a₁ b₁ c₁ d₁).comp (lin2 a₂ b₂ c₂ d₂) =
      lin2 (a₁ * a₂ + b₁ * c₂) (a₁ * b₂ + b₁ * d₂)
           (c₁ * a₂ + d₁ * c₂) (c₁ * b₂ + d₁ * d₂) := by
  apply ContinuousLinearMap.ext
  rintro ⟨h₁, h₂⟩
  apply Prod.ext <;> simp [lin2_apply] <;> ring

theorem norm_lin2_le (a b c d : ℝ) :
    ‖lin2 a b c d‖ ≤ max (|a| + |b|) (|c| + |d|) := by
  have hM_nn : 0 ≤ max (|a| + |b|) (|c| + |d|) :=
    le_trans (add_nonneg (abs_nonneg a) (abs_nonneg b)) (le_max_left _ _)
  refine ContinuousLinearMap.opNorm_le_bound _ hM_nn fun h => ?_
  rw [lin2_apply, Prod.norm_def, max_le_iff]
  have h1 : |h.1| ≤ ‖h‖ := by simpa [Real.norm_eq_abs] using norm_fst_le h
  have h2 : |h.2| ≤ ‖h‖ := by simpa [Real.norm_eq_abs] using norm_snd_le h
  constructor
  · rw [Real.norm_eq_abs]
    calc |h.1 * a + h.2 * b| ≤ |h.1 * a| + |h.2 * b| := abs_add_le _ _
      _ = |h.1| * |a| + |h.2| * |b| := by rw [abs_mul, abs_mul]
      _ ≤ ‖h‖ * |a| + ‖h‖ * |b| := add_le_add
          (mul_le_mul_of_nonneg_right h1 (abs_nonneg _))
          (mul_le_mul_of_nonneg_right h2 (abs_nonneg _))
      _ = (|a| + |b|) * ‖h‖ := by ring
      _ ≤ max (|a| + |b|) (|c| + |d|) * ‖h‖ :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg h)
  · rw [Real.norm_eq_abs]
    calc |h.1 * c + h.2 * d| ≤ |h.1 * c| + |h.2 * d| := abs_add_le _ _
      _ = |h.1| * |c| + |h.2| * |d| := by rw [abs_mul, abs_mul]
      _ ≤ ‖h‖ * |c| + ‖h‖ * |d| := add_le_add
          (mul_le_mul_of_nonneg_right h1 (abs_nonneg _))
          (mul_le_mul_of_nonneg_right h2 (abs_nonneg _))
      _ = (|c| + |d|) * ‖h‖ := by ring
      _ ≤ max (|a| + |b|) (|c| + |d|) * ‖h‖ :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg h)

/-- Flat parabolic inverse `(Y, X) ↦ (p, q₀)` of `(p, q₀) ↦ (2 p q₀, q₀² - p²)` on `{Y > 0}`. -/
def flatInv (q : Plane) : ℝ × ℝ :=
  (Real.sqrt ((rad 0 q - q.2) / 2), Real.sqrt ((rad 0 q + q.2) / 2))

theorem flatInv_identities {q : Plane} (hq : 0 < q.1) :
    let R := rad 0 q
    let p := (flatInv q).1
    let q₀ := (flatInv q).2
    0 < R ∧ 0 < p ∧ 0 < q₀ ∧
      p ^ 2 = (R - q.2) / 2 ∧ q₀ ^ 2 = (R + q.2) / 2 ∧
      p ^ 2 + q₀ ^ 2 = R ∧ q₀ ^ 2 - p ^ 2 = q.2 ∧
      2 * p * q₀ = q.1 ∧ rad2 p q₀ = Real.sqrt R := by
  dsimp only
  have hsq_pos : 0 < q.1 ^ 2 + (q.2 - 0) ^ 2 := by positivity
  have hR_pos : 0 < rad 0 q := Real.sqrt_pos.mpr hsq_pos
  have hR_sq : (rad 0 q) ^ 2 = q.1 ^ 2 + q.2 ^ 2 := by
    rw [rad, Real.sq_sqrt hsq_pos.le]; ring
  have hsub_pos : 0 < (rad 0 q - q.2) / 2 := by
    have : q.2 ^ 2 < (rad 0 q) ^ 2 := by nlinarith only [hR_sq, hq]
    have hlt : |q.2| < rad 0 q := by
      have h1 : |q.2| < |rad 0 q| := sq_lt_sq.mp this
      rwa [abs_of_pos hR_pos] at h1
    have := (abs_lt.mp hlt).2
    linarith only [this]
  have hadd_pos : 0 < (rad 0 q + q.2) / 2 := by
    have : q.2 ^ 2 < (rad 0 q) ^ 2 := by nlinarith only [hR_sq, hq]
    have hlt : |q.2| < rad 0 q := by
      have h1 : |q.2| < |rad 0 q| := sq_lt_sq.mp this
      rwa [abs_of_pos hR_pos] at h1
    have := (abs_lt.mp hlt).1
    linarith only [this]
  have hp_pos : 0 < (flatInv q).1 := Real.sqrt_pos.mpr hsub_pos
  have hq0_pos : 0 < (flatInv q).2 := Real.sqrt_pos.mpr hadd_pos
  have hp_sq : (flatInv q).1 ^ 2 = (rad 0 q - q.2) / 2 := Real.sq_sqrt hsub_pos.le
  have hq0_sq : (flatInv q).2 ^ 2 = (rad 0 q + q.2) / 2 := Real.sq_sqrt hadd_pos.le
  have hsum : (flatInv q).1 ^ 2 + (flatInv q).2 ^ 2 = rad 0 q := by linarith only [hp_sq, hq0_sq]
  have hdiff : (flatInv q).2 ^ 2 - (flatInv q).1 ^ 2 = q.2 := by linarith only [hp_sq, hq0_sq]
  have hprod : 2 * (flatInv q).1 * (flatInv q).2 = q.1 := by
    have hsq : (2 * (flatInv q).1 * (flatInv q).2) ^ 2 = q.1 ^ 2 := by
      calc (2 * (flatInv q).1 * (flatInv q).2) ^ 2
          = 4 * ((flatInv q).1 ^ 2 * (flatInv q).2 ^ 2) := by ring
        _ = 4 * (((rad 0 q - q.2) / 2) * ((rad 0 q + q.2) / 2)) := by rw [hp_sq, hq0_sq]
        _ = (rad 0 q) ^ 2 - q.2 ^ 2 := by ring
        _ = q.1 ^ 2 := by linarith only [hR_sq]
    have h2pq : 0 < 2 * (flatInv q).1 * (flatInv q).2 := by positivity
    nlinarith only [hsq, h2pq, hq]
  have hrad : rad2 (flatInv q).1 (flatInv q).2 = Real.sqrt (rad 0 q) := by
    rw [rad2, hsum]
  exact ⟨hR_pos, hp_pos, hq0_pos, hp_sq, hq0_sq, hsum, hdiff, hprod, hrad⟩

theorem flatInv_hasFDerivAt {q : Plane} (hq : 0 < q.1) :
    let R := rad 0 q
    let p := (flatInv q).1
    let q₀ := (flatInv q).2
    HasFDerivAt flatInv (lin2 (q₀ / (2 * R)) (-p / (2 * R)) (p / (2 * R)) (q₀ / (2 * R))) q := by
  dsimp only
  obtain ⟨hR_pos, hp_pos, hq0_pos, hp_sq, hq0_sq, hsum, hdiff, hprod, _⟩ := flatInv_identities hq
  have hsq_pos : 0 < q.1 ^ 2 + (q.2 - 0) ^ 2 := by positivity
  have hf1 : HasFDerivAt (fun z : Plane => z.1 ^ 2 + (z.2 - 0) ^ 2)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (2 * q.1) +
       (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (2 * q.2)) q := by
    have ha := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := q)).pow 2
    have hb := (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := q)).sub_const (0 : ℝ)).pow 2
    convert ha.add hb using 1
    · ext z; rfl
    · apply ContinuousLinearMap.ext; rintro ⟨v₁, v₂⟩; simp; ring
  have hR_fd : HasFDerivAt (fun z : Plane => rad 0 z)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (q.1 / rad 0 q) +
       (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (q.2 / rad 0 q)) q := by
    convert (Real.hasDerivAt_sqrt hsq_pos.ne').comp_hasFDerivAt q hf1 using 1
    · ext z; rfl
    · apply ContinuousLinearMap.ext; rintro ⟨v₁, v₂⟩
      simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, rad]
      field_simp [hR_pos.ne']
  have hsub_fd : HasFDerivAt (fun z : Plane => (rad 0 z - z.2) / 2)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (q.1 / (2 * rad 0 q)) +
       (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight ((q.2 - rad 0 q) / (2 * rad 0 q))) q := by
    convert (hR_fd.sub (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt).mul_const (2⁻¹ : ℝ) using 1
    · ext z; exact div_eq_mul_inv (rad 0 z - z.2) 2
    · apply ContinuousLinearMap.ext; rintro ⟨v₁, v₂⟩
      simp only [_root_.add_apply, _root_.sub_apply, _root_.smul_apply,
        ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', smul_eq_mul]
      field_simp [hR_pos.ne']; ring
  have hadd_fd : HasFDerivAt (fun z : Plane => (rad 0 z + z.2) / 2)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (q.1 / (2 * rad 0 q)) +
       (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight ((q.2 + rad 0 q) / (2 * rad 0 q))) q := by
    convert (hR_fd.add (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt).mul_const (2⁻¹ : ℝ) using 1
    · ext z; exact div_eq_mul_inv (rad 0 z + z.2) 2
    · apply ContinuousLinearMap.ext; rintro ⟨v₁, v₂⟩
      simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
      field_simp [hR_pos.ne']; ring
  have hsub_pos : 0 < (rad 0 q - q.2) / 2 := by nlinarith only [hp_sq, hp_pos]
  have hadd_pos : 0 < (rad 0 q + q.2) / 2 := by nlinarith only [hq0_sq, hq0_pos]
  have hp_fd : HasFDerivAt (fun z : Plane => (flatInv z).1)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight ((flatInv q).2 / (2 * rad 0 q)) +
       (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (-(flatInv q).1 / (2 * rad 0 q))) q := by
    convert (Real.hasDerivAt_sqrt hsub_pos.ne').comp_hasFDerivAt q hsub_fd using 1
    · ext z; rfl
    · apply ContinuousLinearMap.ext; rintro ⟨v₁, v₂⟩
      simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
      change v₁ * ((flatInv q).2 / (2 * rad 0 q)) + v₂ * (-(flatInv q).1 / (2 * rad 0 q)) =
        1 / (2 * (flatInv q).1) * (v₁ * (q.1 / (2 * rad 0 q)) + v₂ * ((q.2 - rad 0 q) / (2 * rad 0 q)))
      have hq2_sub : q.2 - rad 0 q = -2 * (flatInv q).1 ^ 2 := by linarith only [hp_sq]
      rw [← hprod, hq2_sub]
      field_simp [hR_pos.ne', hp_pos.ne']
  have hq0_fd : HasFDerivAt (fun z : Plane => (flatInv z).2)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight ((flatInv q).1 / (2 * rad 0 q)) +
       (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight ((flatInv q).2 / (2 * rad 0 q))) q := by
    convert (Real.hasDerivAt_sqrt hadd_pos.ne').comp_hasFDerivAt q hadd_fd using 1
    · ext z; rfl
    · apply ContinuousLinearMap.ext; rintro ⟨v₁, v₂⟩
      simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
      change v₁ * ((flatInv q).1 / (2 * rad 0 q)) + v₂ * ((flatInv q).2 / (2 * rad 0 q)) =
        1 / (2 * (flatInv q).2) * (v₁ * (q.1 / (2 * rad 0 q)) + v₂ * ((q.2 + rad 0 q) / (2 * rad 0 q)))
      have hq2_add : q.2 + rad 0 q = 2 * (flatInv q).2 ^ 2 := by linarith only [hq0_sq]
      rw [← hprod, hq2_add]
      field_simp [hR_pos.ne', hq0_pos.ne']
  exact hp_fd.prodMk hq0_fd

/-- **Quantitative Uniform Far-Field Surjectivity / Inversion of `(y, x)` (Banach Contraction)**:
For any `H : DoubledCoordHyp R₀ α` (any `α > 0`) whose coordinate map `(H.y, H.x)` is totally
Fréchet differentiable on `{0 < p, 0 < q₀, R₀ < rad2 p q₀}`, and any threshold `R_min`, there
exists `R_W ≥ 1` such that every Weyl point `q = (y*, x*)` in the open far half-plane
`{0 < q.1, R_W < rad 0 q}` has an exact polar preimage `(p, q₀)` with `0 < p`, `0 < q₀`,
`R_min < rad2 p q₀`, `H.y p q₀ = q.1`, and `H.x p q₀ = q.2`. -/
theorem DoubledCoordHyp.exists_far_inverse {R₀ α : ℝ} (H : DoubledCoordHyp R₀ α)
    (hF_diff : ∀ p q₀ : ℝ, 0 < p → 0 < q₀ → R₀ < rad2 p q₀ →
      HasFDerivAt (fun pq : ℝ × ℝ => (H.y pq.1 pq.2, H.x pq.1 pq.2))
        (lin2 (H.dy_dp p q₀) (H.dy_dq p q₀) (H.dx_dp p q₀) (H.dx_dq p q₀)) (p, q₀))
    (R_min : ℝ) :
    ∃ R_W : ℝ, 1 ≤ R_W ∧
      ∀ q : Plane, 0 < q.1 → R_W < rad 0 q →
        ∃ p q₀ : ℝ, 0 < p ∧ 0 < q₀ ∧ max R_min R₀ < rad2 p q₀ ∧
          H.y p q₀ = q.1 ∧ H.x p q₀ = q.2 := by
  obtain ⟨R₁, hR₁_ge, C₁, hC₁, C₂, hC₂, hjac⟩ := H.jacobian_and_coord_asymptotic
  let γ : ℝ := min α (1 / 2)
  have hγ_pos : 0 < γ := lt_min H.hα (by norm_num)
  have hγ_le_α : γ ≤ α := min_le_left _ _
  let K_box : ℝ := max (max (5 * H.C) (8 * C₂)) (max (12 * C₁) 1)
  have hK_pos : 0 < K_box := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) (le_max_right _ _))
  have h5C_le : 5 * H.C ≤ K_box := le_trans (le_max_left _ _) (le_max_left _ _)
  have h8C2_le : 8 * C₂ ≤ K_box := le_trans (le_max_right _ _) (le_max_left _ _)
  have h12C1_le : 12 * C₁ ≤ K_box := le_trans (le_max_left _ _) (le_max_right _ _)
  let L_req : ℝ := max (max R_min R₁) ((2 * K_box) ^ (1 / γ)) + 2
  have hL_req_gt_max : max R_min R₁ < L_req := by
    have h1 : max R_min R₁ ≤ max (max R_min R₁) ((2 * K_box) ^ (1 / γ)) := le_max_left _ _
    linarith only [h1]
  have hL_req_gt_R1 : R₁ < L_req := lt_of_le_of_lt (le_max_right _ _) hL_req_gt_max
  have hL_req_gt_R0 : R₀ < L_req := lt_of_le_of_lt hR₁_ge hL_req_gt_R1
  have hL_req_gt_1 : 1 < L_req := lt_of_le_of_lt H.hR₀ hL_req_gt_R0
  have hL_req_pos : 0 < L_req := lt_trans zero_lt_one hL_req_gt_1
  have hL_req_gt_pow : (2 * K_box) ^ (1 / γ) < L_req := by
    have h1 : (2 * K_box) ^ (1 / γ) ≤ max (max R_min R₁) ((2 * K_box) ^ (1 / γ)) := le_max_right _ _
    linarith only [h1]
  have hK_small : ∀ l : ℝ, L_req < l → K_box * l ^ (-γ) ≤ 1 / 2 := fun l hl => by
    have hl_pos : 0 < l := lt_trans hL_req_pos hl
    have hpow_le : (2 * K_box) ^ (1 / γ) ≤ l := (lt_trans hL_req_gt_pow hl).le
    have h1 : 2 * K_box ≤ l ^ γ := by
      have h2 := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) hpow_le hγ_pos.le
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hγ_pos.ne', Real.rpow_one] at h2
      exact h2
    rw [Real.rpow_neg hl_pos.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hl_pos γ)]
    linarith only [h1]
  let R_W : ℝ := max (4 * L_req ^ 2) 1
  have hRW_ge1 : 1 ≤ R_W := le_max_right _ _
  have hRW_ge4L : 4 * L_req ^ 2 ≤ R_W := le_max_left _ _
  refine ⟨R_W, hRW_ge1, fun q hq_pos hq_far => ?_⟩
  set R_star := rad 0 q
  have hRs_pos : 0 < R_star := lt_trans (lt_of_lt_of_le zero_lt_one hRW_ge1) hq_far
  have hRs_sq : R_star ^ 2 = q.1 ^ 2 + q.2 ^ 2 := by
    change (rad 0 q) ^ 2 = q.1 ^ 2 + q.2 ^ 2
    rw [rad, Real.sq_sqrt (by positivity : 0 ≤ q.1 ^ 2 + (q.2 - 0) ^ 2)]; ring
  have hq1_le_Rs : q.1 ≤ R_star := by
    nlinarith only [hRs_sq, hq_pos, hRs_pos, sq_nonneg q.2]
  have hq2_le_Rs : |q.2| ≤ R_star := by
    have hsq : |q.2| ^ 2 ≤ R_star ^ 2 := by rw [sq_abs]; nlinarith only [hRs_sq, sq_nonneg q.1]
    nlinarith only [hsq, abs_nonneg q.2, hRs_pos]
  -- Contraction box `K = [3/4, 5/4] × [-1/4, 1/4]` and scaled affine map `A(u, v) = (q.1 * u, q.2 + R* * v)`.
  let K : Set (ℝ × ℝ) := Icc (3 / 4 : ℝ) (5 / 4) ×ˢ Icc (-(1 / 4) : ℝ) (1 / 4)
  let A : ℝ × ℝ → Plane := fun uv => (q.1 * uv.1, q.2 + R_star * uv.2)
  let G : ℝ × ℝ → ℝ × ℝ := fun uv => flatInv (A uv)
  let Ψ : ℝ × ℝ → ℝ × ℝ := fun uv =>
    (1 + uv.1 - H.y (G uv).1 (G uv).2 / q.1,
     uv.2 + (q.2 - H.x (G uv).1 (G uv).2) / R_star)
  -- Uniform geometry bounds for every `uv ∈ K`.
  have hbox_geom : ∀ uv ∈ K,
      let R := rad 0 (A uv)
      let p := (G uv).1
      let q₀ := (G uv).2
      let l := rad2 p q₀
      0 < (A uv).1 ∧ (1 / 4 : ℝ) * R_star ≤ R ∧ R ≤ 2 * R_star ∧
      0 < p ∧ 0 < q₀ ∧ L_req < l ∧ R₁ < l ∧ R₀ < l ∧ 1 ≤ l ∧
      l ^ 2 = R ∧ q₀ ^ 2 - p ^ 2 = (A uv).2 ∧ 2 * p * q₀ = q.1 * uv.1 := by
    intro uv huv
    rcases huv with ⟨⟨hu1, hu2⟩, ⟨hv1, hv2⟩⟩
    have hu_pos : 0 < uv.1 := by linarith only [hu1]
    have hA1_pos : 0 < (A uv).1 := mul_pos hq_pos hu_pos
    obtain ⟨hR_pos, hp_pos, hq0_pos, _, _, hsum, hdiff, hprod, hrad⟩ := flatInv_identities hA1_pos
    have hR_sq : (rad 0 (A uv)) ^ 2 = (A uv).1 ^ 2 + (A uv).2 ^ 2 := by
      rw [rad, Real.sq_sqrt (by positivity : 0 ≤ (A uv).1 ^ 2 + ((A uv).2 - 0) ^ 2)]; ring
    have hR_le : rad 0 (A uv) ≤ 2 * R_star := by
      have hA1_bd : (A uv).1 ≤ (5 / 4 : ℝ) * R_star := by
        show q.1 * uv.1 ≤ (5 / 4 : ℝ) * R_star
        nlinarith only [hq1_le_Rs, hu2, hq_pos]
      have hA2_bd : |(A uv).2| ≤ (5 / 4 : ℝ) * R_star := by
        show |q.2 + R_star * uv.2| ≤ (5 / 4 : ℝ) * R_star
        have hv_abs : |uv.2| ≤ 1 / 4 := abs_le.mpr ⟨hv1, hv2⟩
        calc |q.2 + R_star * uv.2| ≤ |q.2| + |R_star * uv.2| := abs_add_le _ _
          _ = |q.2| + R_star * |uv.2| := by rw [abs_mul, abs_of_pos hRs_pos]
          _ ≤ R_star + R_star * (1 / 4) := by nlinarith only [hq2_le_Rs, hv_abs, hRs_pos]
          _ = (5 / 4 : ℝ) * R_star := by ring
      have hA2_sq : (A uv).2 ^ 2 ≤ ((5 / 4 : ℝ) * R_star) ^ 2 := by
        rw [← sq_abs (A uv).2]; nlinarith only [hA2_bd, abs_nonneg (A uv).2, hRs_pos]
      have hsq : (rad 0 (A uv)) ^ 2 ≤ (2 * R_star) ^ 2 := by
        nlinarith only [hR_sq, hA1_bd, hA1_pos, hA2_sq, hRs_pos]
      nlinarith only [hsq, hR_pos, hRs_pos]
    have hR_ge : (1 / 4 : ℝ) * R_star ≤ rad 0 (A uv) := by
      have hsq : ((1 / 4 : ℝ) * R_star) ^ 2 ≤ (rad 0 (A uv)) ^ 2 := by
        by_cases hcase : (1 / 2 : ℝ) * R_star ≤ |q.2|
        · have hv_abs : |uv.2| ≤ 1 / 4 := abs_le.mpr ⟨hv1, hv2⟩
          have hA2_ge : (1 / 4 : ℝ) * R_star ≤ |(A uv).2| := by
            show (1 / 4 : ℝ) * R_star ≤ |q.2 + R_star * uv.2|
            have htri : |q.2| - |R_star * uv.2| ≤ |q.2 + R_star * uv.2| := by
              have h1 := abs_add_le (q.2 + R_star * uv.2) (-(R_star * uv.2))
              rw [add_neg_cancel_right, abs_neg] at h1
              linarith only [h1]
            have hmul : |R_star * uv.2| ≤ (1 / 4 : ℝ) * R_star := by
              rw [abs_mul, abs_of_pos hRs_pos]; nlinarith only [hv_abs, hRs_pos]
            linarith only [hcase, htri, hmul]
          have hA2_sq : ((1 / 4 : ℝ) * R_star) ^ 2 ≤ (A uv).2 ^ 2 := by
            rw [← sq_abs (A uv).2]; nlinarith only [hA2_ge, hRs_pos]
          nlinarith only [hR_sq, hA2_sq, sq_nonneg (A uv).1]
        · push Not at hcase
          have hq2_sq : q.2 ^ 2 ≤ ((1 / 2 : ℝ) * R_star) ^ 2 := by
            rw [← sq_abs q.2]; nlinarith only [hcase, abs_nonneg q.2, hRs_pos]
          have hq1_sq : (3 / 4 : ℝ) * R_star ^ 2 ≤ q.1 ^ 2 := by nlinarith only [hRs_sq, hq2_sq]
          have hA1_sq : ((1 / 4 : ℝ) * R_star) ^ 2 ≤ (A uv).1 ^ 2 := by
            show ((1 / 4 : ℝ) * R_star) ^ 2 ≤ (q.1 * uv.1) ^ 2
            have hu_sq : (9 / 16 : ℝ) ≤ uv.1 ^ 2 := by nlinarith only [hu1]
            have : (q.1 * uv.1) ^ 2 = q.1 ^ 2 * uv.1 ^ 2 := by ring
            rw [this]
            nlinarith only [hq1_sq, hu_sq, hRs_pos]
          nlinarith only [hR_sq, hA1_sq, sq_nonneg (A uv).2]
      nlinarith only [hsq, hR_pos, hRs_pos]
    have hl_sq : (rad2 (G uv).1 (G uv).2) ^ 2 = rad 0 (A uv) := by
      rw [hrad, Real.sq_sqrt hR_pos.le]
    have hl_gt_Lreq : L_req < rad2 (G uv).1 (G uv).2 := by
      have hR_gt : L_req ^ 2 < rad 0 (A uv) := by
        have h1 : 4 * L_req ^ 2 < R_star := lt_of_le_of_lt hRW_ge4L hq_far
        linarith only [hR_ge, h1]
      have hl_pos : 0 < rad2 (G uv).1 (G uv).2 := by rw [hrad]; exact Real.sqrt_pos.mpr hR_pos
      nlinarith only [hl_sq, hR_gt, hL_req_pos, hl_pos]
    have hl_gt_R1 : R₁ < rad2 (G uv).1 (G uv).2 := lt_trans hL_req_gt_R1 hl_gt_Lreq
    have hl_gt_R0 : R₀ < rad2 (G uv).1 (G uv).2 := lt_of_le_of_lt hR₁_ge hl_gt_R1
    have hl_ge1 : 1 ≤ rad2 (G uv).1 (G uv).2 := (lt_trans hL_req_gt_1 hl_gt_Lreq).le
    exact ⟨hA1_pos, hR_ge, hR_le, hp_pos, hq0_pos, hl_gt_Lreq, hl_gt_R1, hl_gt_R0, hl_ge1,
      hl_sq, hdiff, hprod⟩
  -- Self-map `MapsTo Ψ K K`.
  have hmaps : MapsTo Ψ K K := by
    intro uv huv
    obtain ⟨_, _, hR_le, hp_pos, hq0_pos, hl_gt_Lreq, hl_gt_R1, hl_gt_R0, hl_ge1,
      hl_sq, hdiff, hprod⟩ := hbox_geom uv huv
    rcases huv with ⟨⟨hu1, hu2⟩, ⟨hv1, hv2⟩⟩
    set p := (G uv).1
    set q₀ := (G uv).2
    set l := rad2 p q₀
    have hl_pos : 0 < l := lt_of_lt_of_le zero_lt_one hl_ge1
    have hl_rpow_le : l ^ (-α) ≤ l ^ (-γ) := Real.rpow_le_rpow_of_exponent_le hl_ge1 (neg_le_neg hγ_le_α)
    have hKl : K_box * l ^ (-γ) ≤ 1 / 2 := hK_small l hl_gt_Lreq
    have hΨ1_bd : |(Ψ uv).1 - 1| ≤ 1 / 4 := by
      have hy_eq := H.y_eq p q₀ hp_pos hq0_pos hl_gt_R0
      have hr_bd := H.r_bd p q₀ hp_pos hq0_pos hl_gt_R0
      have heq : (Ψ uv).1 - 1 = -uv.1 * H.r p q₀ := by
        show 1 + uv.1 - H.y p q₀ / q.1 - 1 = -uv.1 * H.r p q₀
        rw [hy_eq, hprod]
        field_simp [hq_pos.ne']
        ring
      rw [heq, abs_mul, abs_neg, abs_of_pos (by linarith only [hu1])]
      calc uv.1 * |H.r p q₀| ≤ (5 / 4 : ℝ) * (H.C * l ^ (-α)) :=
            mul_le_mul hu2 hr_bd (abs_nonneg _) (by norm_num)
        _ ≤ (5 / 4 : ℝ) * (H.C * l ^ (-γ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl_rpow_le H.hC) (by norm_num)
        _ = (1 / 4 : ℝ) * ((5 * H.C) * l ^ (-γ)) := by ring
        _ ≤ (1 / 4 : ℝ) * (K_box * l ^ (-γ)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right h5C_le (Real.rpow_nonneg hl_pos.le _)) (by norm_num)
        _ ≤ 1 / 4 := by linarith only [hKl]
    have hΨ2_bd : |(Ψ uv).2| ≤ 1 / 4 := by
      have hx_bd := (hjac p q₀ hp_pos hq0_pos hl_gt_R1).2.2.2.2.2.2.1
      have heq : (Ψ uv).2 = ((q₀ ^ 2 - p ^ 2) - H.x p q₀) / R_star := by
        show uv.2 + (q.2 - H.x p q₀) / R_star = ((q₀ ^ 2 - p ^ 2) - H.x p q₀) / R_star
        have hA2 : q₀ ^ 2 - p ^ 2 = q.2 + R_star * uv.2 := hdiff
        rw [hA2]
        field_simp [hRs_pos.ne']
        ring
      rw [heq, abs_div, abs_of_pos hRs_pos, abs_sub_comm]
      have hpow : l ^ (2 - γ) = l ^ 2 * l ^ (-γ) := by
        rw [show (2 - γ : ℝ) = (2 : ℝ) + (-γ) by ring, Real.rpow_add hl_pos, Real.rpow_two]
      calc |H.x p q₀ - (q₀ ^ 2 - p ^ 2)| / R_star
          ≤ (C₂ * l ^ (2 - γ)) / R_star := div_le_div_of_nonneg_right hx_bd hRs_pos.le
        _ = (l ^ 2 / R_star) * (C₂ * l ^ (-γ)) := by rw [hpow]; ring
        _ ≤ 2 * (C₂ * l ^ (-γ)) := by
            have hdiv : l ^ 2 / R_star ≤ 2 := by
              rw [div_le_iff₀ hRs_pos, hl_sq]; linarith only [hR_le]
            exact mul_le_mul_of_nonneg_right hdiv (mul_nonneg hC₂ (Real.rpow_nonneg hl_pos.le _))
        _ = (1 / 4 : ℝ) * ((8 * C₂) * l ^ (-γ)) := by ring
        _ ≤ (1 / 4 : ℝ) * (K_box * l ^ (-γ)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right h8C2_le (Real.rpow_nonneg hl_pos.le _)) (by norm_num)
        _ ≤ 1 / 4 := by linarith only [hKl]
    have h1 := abs_le.mp hΨ1_bd
    have h2 := abs_le.mp hΨ2_bd
    exact ⟨⟨by linarith only [h1.1], by linarith only [h1.2]⟩, ⟨h2.1, h2.2⟩⟩
  -- Fréchet derivative of `Ψ` and uniform operator-norm bound `‖DΨ‖ ≤ 1/2` on `K`.
  let DΨ : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := fun uv =>
    let R := rad 0 (A uv)
    let p := (G uv).1
    let q₀ := (G uv).2
    let a₁ := H.dy_dp p q₀ / (2 * q₀)
    let a₂ := H.dy_dq p q₀ / (2 * p)
    let a₃ := H.dx_dp p q₀ / (-2 * p)
    let a₄ := H.dx_dq p q₀ / (2 * q₀)
    lin2 ((q₀ ^ 2 * (1 - a₁) + p ^ 2 * (1 - a₂)) / R)
         (-(R_star / (2 * R)) * uv.1 * (a₂ - a₁))
         (-(q.1 / (R_star * R)) * (p * q₀) * (a₄ - a₃))
         ((p ^ 2 * (1 - a₃) + q₀ ^ 2 * (1 - a₄)) / R)
  have hΨ_fderiv : ∀ uv ∈ K, HasFDerivAt Ψ (DΨ uv) uv := by
    intro uv huv
    obtain ⟨hA1_pos, hR_ge, _, hp_pos, hq0_pos, _, _, hl_gt_R0, _,
      hl_sq, _, hprod⟩ := hbox_geom uv huv
    set R := rad 0 (A uv)
    set p := (G uv).1
    set q₀ := (G uv).2
    have hR_pos : 0 < R := lt_of_lt_of_le (by linarith only [hRs_pos]) hR_ge
    have hpq_sum : p ^ 2 + q₀ ^ 2 = R := by
      have h1 : (rad2 p q₀) ^ 2 = p ^ 2 + q₀ ^ 2 := Real.sq_sqrt (by positivity)
      linarith only [hl_sq, h1]
    have hA_fd : HasFDerivAt A (lin2 q.1 0 0 R_star) uv := by
      have h1 : HasFDerivAt (fun z : ℝ × ℝ => q.1 * z.1)
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight q.1 +
           (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight 0) uv := by
        convert ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := uv)).const_mul q.1 using 1
        · ext z; rfl
        · apply ContinuousLinearMap.ext; rintro ⟨v₁, v₂⟩; simp; ring
      have h2 : HasFDerivAt (fun z : ℝ × ℝ => q.2 + R_star * z.2)
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight 0 +
           (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight R_star) uv := by
        convert (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := uv)).const_mul R_star).const_add q.2 using 1
        · ext z; rfl
        · apply ContinuousLinearMap.ext; rintro ⟨v₁, v₂⟩; simp; ring
      exact h1.prodMk h2
    have hG_fd : HasFDerivAt G
        ((lin2 (q₀ / (2 * R)) (-p / (2 * R)) (p / (2 * R)) (q₀ / (2 * R))).comp
          (lin2 q.1 0 0 R_star)) uv :=
      (flatInv_hasFDerivAt hA1_pos).comp uv hA_fd
    have hFG_fd : HasFDerivAt (fun z : ℝ × ℝ => (H.y (G z).1 (G z).2, H.x (G z).1 (G z).2))
        ((lin2 (H.dy_dp p q₀) (H.dy_dq p q₀) (H.dx_dp p q₀) (H.dx_dq p q₀)).comp
          ((lin2 (q₀ / (2 * R)) (-p / (2 * R)) (p / (2 * R)) (q₀ / (2 * R))).comp
            (lin2 q.1 0 0 R_star))) uv :=
      (hF_diff p q₀ hp_pos hq0_pos hl_gt_R0).comp uv hG_fd
    have hΨ_aff : HasFDerivAt Ψ
        ((lin2 1 0 0 1) - (lin2 (q.1⁻¹) 0 0 (R_star⁻¹)).comp
          ((lin2 (H.dy_dp p q₀) (H.dy_dq p q₀) (H.dx_dp p q₀) (H.dx_dq p q₀)).comp
            ((lin2 (q₀ / (2 * R)) (-p / (2 * R)) (p / (2 * R)) (q₀ / (2 * R))).comp
              (lin2 q.1 0 0 R_star)))) uv := by
      have hid : HasFDerivAt (fun z : ℝ × ℝ => (1 + z.1, z.2 + q.2 / R_star)) (lin2 1 0 0 1) uv := by
        have h1 : HasFDerivAt (fun z : ℝ × ℝ => 1 + z.1)
            ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight 1 +
             (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight 0) uv := by
          convert ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := uv)).const_add (1 : ℝ) using 1
          · ext z; rfl
          · apply ContinuousLinearMap.ext; rintro ⟨v₁, v₂⟩; simp
        have h2 : HasFDerivAt (fun z : ℝ × ℝ => z.2 + q.2 / R_star)
            ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight 0 +
             (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight 1) uv := by
          convert ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := uv)).add_const (q.2 / R_star) using 1
          · ext z; rfl
          · apply ContinuousLinearMap.ext; rintro ⟨v₁, v₂⟩; simp
        exact h1.prodMk h2
      have hscale : HasFDerivAt (fun z : ℝ × ℝ => (z.1 * q.1⁻¹, z.2 * R_star⁻¹))
          (lin2 (q.1⁻¹) 0 0 (R_star⁻¹)) (H.y p q₀, H.x p q₀) := by
        have h1 : HasFDerivAt (fun z : ℝ × ℝ => z.1 * q.1⁻¹)
            ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (q.1⁻¹) +
             (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight 0) (H.y p q₀, H.x p q₀) := by
          convert ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := (H.y p q₀, H.x p q₀))).mul_const (q.1⁻¹) using 1
          · ext z; rfl
          · apply ContinuousLinearMap.ext; rintro ⟨v₁, v₂⟩; simp; ring
        have h2 : HasFDerivAt (fun z : ℝ × ℝ => z.2 * R_star⁻¹)
            ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight 0 +
             (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (R_star⁻¹)) (H.y p q₀, H.x p q₀) := by
          convert ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := (H.y p q₀, H.x p q₀))).mul_const (R_star⁻¹) using 1
          · ext z; rfl
          · apply ContinuousLinearMap.ext; rintro ⟨v₁, v₂⟩; simp; ring
        exact h1.prodMk h2
      refine (hid.sub (hscale.comp uv hFG_fd)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => ?_)
      apply Prod.ext
      · show (Ψ z).1 = (1 + z.1) - H.y (G z).1 (G z).2 * q.1⁻¹
        simp only [Ψ, div_eq_mul_inv]
      · show (Ψ z).2 = (z.2 + q.2 / R_star) - H.x (G z).1 (G z).2 * R_star⁻¹
        simp only [Ψ, div_eq_mul_inv]; ring
    convert hΨ_aff using 1
    apply ContinuousLinearMap.ext
    rintro ⟨v₁, v₂⟩
    have hp_def : (G uv).1 = p := rfl
    have hq0_def : (G uv).2 = q₀ := rfl
    have hR_def : rad 0 (A uv) = R := rfl
    apply Prod.ext
    · simp only [DΨ, hp_def, hq0_def, hR_def, _root_.sub_apply, ContinuousLinearMap.comp_apply,
        lin2_apply, Prod.fst_sub]
      have hkey : -(R_star / (2 * R)) * uv.1 = -(R_star * (p * q₀)) / (q.1 * R) := by
        field_simp [hR_pos.ne', hq_pos.ne']; linarith only [hprod]
      rw [hkey]
      field_simp [hR_pos.ne', hq_pos.ne', hp_pos.ne', hq0_pos.ne']
      rw [← hpq_sum]
      ring
    · simp only [DΨ, hp_def, hq0_def, hR_def, _root_.sub_apply, ContinuousLinearMap.comp_apply,
        lin2_apply, Prod.snd_sub]
      field_simp [hR_pos.ne', hRs_pos.ne', hp_pos.ne', hq0_pos.ne']
      rw [← hpq_sum]
      ring
  let K_lip : NNReal := ⟨1 / 2, by norm_num⟩
  have hDΨ_bd : ∀ uv ∈ K, ‖DΨ uv‖₊ ≤ K_lip := by
    intro uv huv
    obtain ⟨_, hR_ge, _, hp_pos, hq0_pos, hl_gt_Lreq, hl_gt_R1, _, hl_ge1,
      hl_sq, _, _⟩ := hbox_geom uv huv
    rcases huv with ⟨⟨hu1, hu2⟩, _⟩
    set R := rad 0 (A uv)
    set p := (G uv).1
    set q₀ := (G uv).2
    set l := rad2 p q₀
    have hl_pos : 0 < l := lt_of_lt_of_le zero_lt_one hl_ge1
    have hR_pos : 0 < R := lt_of_lt_of_le (by linarith only [hRs_pos]) hR_ge
    have hpq_sum : p ^ 2 + q₀ ^ 2 = R := by
      have h1 : (rad2 p q₀) ^ 2 = p ^ 2 + q₀ ^ 2 := Real.sq_sqrt (by positivity)
      linarith only [hl_sq, h1]
    have hj := hjac p q₀ hp_pos hq0_pos hl_gt_R1
    set a₁ := H.dy_dp p q₀ / (2 * q₀)
    set a₂ := H.dy_dq p q₀ / (2 * p)
    set a₃ := H.dx_dp p q₀ / (-2 * p)
    set a₄ := H.dx_dq p q₀ / (2 * q₀)
    have h1 : |1 - a₁| ≤ C₁ * l ^ (-α) := by rw [abs_sub_comm]; exact hj.1
    have h2 : |1 - a₂| ≤ C₁ * l ^ (-α) := by rw [abs_sub_comm]; exact hj.2.1
    have h3 : |1 - a₃| ≤ C₁ * l ^ (-α) := by rw [abs_sub_comm]; exact hj.2.2.1
    have h4 : |1 - a₄| ≤ C₁ * l ^ (-α) := by rw [abs_sub_comm]; exact hj.2.2.2.1
    have h21 : |a₂ - a₁| ≤ 2 * C₁ * l ^ (-α) := by
      calc |a₂ - a₁| = |(a₂ - 1) - (a₁ - 1)| := by ring_nf
        _ ≤ |a₂ - 1| + |a₁ - 1| := abs_sub _ _
        _ ≤ C₁ * l ^ (-α) + C₁ * l ^ (-α) := add_le_add hj.2.1 hj.1
        _ = 2 * C₁ * l ^ (-α) := by ring
    have h43 : |a₄ - a₃| ≤ 2 * C₁ * l ^ (-α) := by
      calc |a₄ - a₃| = |(a₄ - 1) - (a₃ - 1)| := by ring_nf
        _ ≤ |a₄ - 1| + |a₃ - 1| := abs_sub _ _
        _ ≤ C₁ * l ^ (-α) + C₁ * l ^ (-α) := add_le_add hj.2.2.2.1 hj.2.2.1
        _ = 2 * C₁ * l ^ (-α) := by ring
    have he11 : |(q₀ ^ 2 * (1 - a₁) + p ^ 2 * (1 - a₂)) / R| ≤ C₁ * l ^ (-α) := by
      rw [abs_div, abs_of_pos hR_pos, div_le_iff₀ hR_pos]
      calc |q₀ ^ 2 * (1 - a₁) + p ^ 2 * (1 - a₂)|
          ≤ |q₀ ^ 2 * (1 - a₁)| + |p ^ 2 * (1 - a₂)| := abs_add_le _ _
        _ = q₀ ^ 2 * |1 - a₁| + p ^ 2 * |1 - a₂| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg q₀), abs_of_nonneg (sq_nonneg p)]
        _ ≤ q₀ ^ 2 * (C₁ * l ^ (-α)) + p ^ 2 * (C₁ * l ^ (-α)) := add_le_add
            (mul_le_mul_of_nonneg_left h1 (sq_nonneg _))
            (mul_le_mul_of_nonneg_left h2 (sq_nonneg _))
        _ = C₁ * l ^ (-α) * R := by rw [← hpq_sum]; ring
    have he12 : |-(R_star / (2 * R)) * uv.1 * (a₂ - a₁)| ≤ 5 * C₁ * l ^ (-α) := by
      have hfac : R_star / (2 * R) ≤ 2 := by rw [div_le_iff₀ (by linarith only [hR_pos])]; linarith only [hR_ge]
      rw [abs_mul, abs_mul, abs_neg, abs_of_pos (div_pos hRs_pos (by linarith only [hR_pos])),
        abs_of_pos (by linarith only [hu1])]
      calc R_star / (2 * R) * uv.1 * |a₂ - a₁|
          ≤ 2 * (5 / 4 : ℝ) * (2 * C₁ * l ^ (-α)) := by
            have h12 : R_star / (2 * R) * uv.1 ≤ 2 * (5 / 4 : ℝ) :=
              mul_le_mul hfac hu2 (by linarith only [hu1]) (by norm_num)
            exact mul_le_mul h12 h21 (abs_nonneg _) (by norm_num)
        _ = 5 * C₁ * l ^ (-α) := by ring
    have he21 : |-(q.1 / (R_star * R)) * (p * q₀) * (a₄ - a₃)| ≤ C₁ * l ^ (-α) := by
      have hpq_le : p * q₀ / R ≤ 1 / 2 := by
        rw [div_le_iff₀ hR_pos]; nlinarith only [hpq_sum, sq_nonneg (p - q₀)]
      have hqR_le : q.1 / R_star ≤ 1 := (div_le_one hRs_pos).mpr hq1_le_Rs
      have hprod_le : q.1 / (R_star * R) * (p * q₀) ≤ 1 / 2 := by
        have heq : q.1 / (R_star * R) * (p * q₀) = (q.1 / R_star) * (p * q₀ / R) := by ring
        rw [heq]
        calc (q.1 / R_star) * (p * q₀ / R) ≤ 1 * (1 / 2 : ℝ) :=
              mul_le_mul hqR_le hpq_le (by positivity) zero_le_one
          _ = 1 / 2 := by ring
      rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < q.1 / (R_star * R)),
        abs_of_pos (mul_pos hp_pos hq0_pos)]
      calc q.1 / (R_star * R) * (p * q₀) * |a₄ - a₃|
          ≤ (1 / 2 : ℝ) * (2 * C₁ * l ^ (-α)) :=
            mul_le_mul hprod_le h43 (abs_nonneg _) (by norm_num)
        _ = C₁ * l ^ (-α) := by ring
    have he22 : |(p ^ 2 * (1 - a₃) + q₀ ^ 2 * (1 - a₄)) / R| ≤ C₁ * l ^ (-α) := by
      rw [abs_div, abs_of_pos hR_pos, div_le_iff₀ hR_pos]
      calc |p ^ 2 * (1 - a₃) + q₀ ^ 2 * (1 - a₄)|
          ≤ |p ^ 2 * (1 - a₃)| + |q₀ ^ 2 * (1 - a₄)| := abs_add_le _ _
        _ = p ^ 2 * |1 - a₃| + q₀ ^ 2 * |1 - a₄| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg p), abs_of_nonneg (sq_nonneg q₀)]
        _ ≤ p ^ 2 * (C₁ * l ^ (-α)) + q₀ ^ 2 * (C₁ * l ^ (-α)) := add_le_add
            (mul_le_mul_of_nonneg_left h3 (sq_nonneg _))
            (mul_le_mul_of_nonneg_left h4 (sq_nonneg _))
        _ = C₁ * l ^ (-α) * R := by rw [← hpq_sum]; ring
    have h6C1 : 6 * C₁ * l ^ (-α) ≤ 1 / 2 := by
      have hl_rpow : l ^ (-α) ≤ l ^ (-γ) := Real.rpow_le_rpow_of_exponent_le hl_ge1 (neg_le_neg hγ_le_α)
      have hKl := hK_small l hl_gt_Lreq
      calc 6 * C₁ * l ^ (-α) ≤ 6 * C₁ * l ^ (-γ) :=
            mul_le_mul_of_nonneg_left hl_rpow (by linarith only [hC₁])
        _ = (1 / 2 : ℝ) * ((12 * C₁) * l ^ (-γ)) := by ring
        _ ≤ (1 / 2 : ℝ) * (K_box * l ^ (-γ)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right h12C1_le (Real.rpow_nonneg hl_pos.le _)) (by norm_num)
        _ ≤ 1 / 2 := by linarith only [hKl]
    rw [← NNReal.coe_le_coe, coe_nnnorm]
    show ‖DΨ uv‖ ≤ (1 / 2 : ℝ)
    refine (norm_lin2_le _ _ _ _).trans (max_le ?_ ?_)
    · linarith only [he11, he12, h6C1]
    · have hC1_nn : 0 ≤ C₁ * l ^ (-α) := mul_nonneg hC₁ (Real.rpow_nonneg hl_pos.le _)
      linarith only [he21, he22, h6C1, hC1_nn]
  have hK_conv : Convex ℝ K := (convex_Icc _ _).prod (convex_Icc _ _)
  have hK_comp : IsComplete K := (isClosed_Icc.prod isClosed_Icc).isComplete
  have hΨ_lip : LipschitzOnWith K_lip Ψ K :=
    hK_conv.lipschitzOnWith_of_nnnorm_hasFDerivWithin_le
      (fun uv huv => (hΨ_fderiv uv huv).hasFDerivWithinAt) hDΨ_bd
  have hΨ_contr : ContractingWith K_lip (hmaps.restrict Ψ K K) :=
    ⟨Subtype.mk_lt_mk.mpr (by norm_num), fun x y => hΨ_lip x.2 y.2⟩
  have hx₀_mem : ((1 : ℝ), (0 : ℝ)) ∈ K := ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
  obtain ⟨uv_star, huv_star, hfix, _, _⟩ :=
    hΨ_contr.exists_fixedPoint' hK_comp hmaps hx₀_mem (edist_ne_top _ _)
  obtain ⟨_, _, _, hp_pos, hq0_pos, hl_gt_Lreq, _, _, _, _, _, _⟩ := hbox_geom uv_star huv_star
  refine ⟨(G uv_star).1, (G uv_star).2, hp_pos, hq0_pos, ?_, ?_, ?_⟩
  · have hle : max R_min R₀ ≤ max R_min R₁ := max_le_max_left R_min hR₁_ge
    exact lt_of_le_of_lt hle (lt_trans hL_req_gt_max hl_gt_Lreq)
  · have h1 := congrArg Prod.fst hfix
    change 1 + uv_star.1 - H.y (G uv_star).1 (G uv_star).2 / q.1 = uv_star.1 at h1
    have h2 : H.y (G uv_star).1 (G uv_star).2 / q.1 = 1 := by linarith only [h1]
    exact (div_eq_one_iff_eq hq_pos.ne').mp h2
  · have h2 := congrArg Prod.snd hfix
    change uv_star.2 + (q.2 - H.x (G uv_star).1 (G uv_star).2) / R_star = uv_star.2 at h2
    have h3 : (q.2 - H.x (G uv_star).1 (G uv_star).2) / R_star = 0 := by linarith only [h2]
    have h4 : q.2 - H.x (G uv_star).1 (G uv_star).2 = 0 := (div_eq_zero_iff.mp h3).resolve_right hRs_pos.ne'
    linarith only [h4]

/-! ## Section 4: Forward Chain Rule, Cramer's Rule, and Unconditional `PolarAsymptoticBridge w` -/

section
open scoped Matrix.Norms.Frobenius

def mat3Eval (i j : Fin 3) : Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun A => A i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } 1 fun A => by
    rw [one_mul, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
    refine Real.le_sqrt_of_sq_le ?_
    fin_cases i <;> fin_cases j <;>
      simp [Fin.sum_univ_three] <;>
      linarith [sq_nonneg (A 0 0), sq_nonneg (A 0 1), sq_nonneg (A 0 2),
                sq_nonneg (A 1 0), sq_nonneg (A 1 1), sq_nonneg (A 1 2),
                sq_nonneg (A 2 0), sq_nonneg (A 2 1), sq_nonneg (A 2 2)]

/-- **2 × 2 Cramer Inversion of `w.Chart.gram`**: recovers `w.U q` and `w.V q` in the exact
`PolarAsymptoticBridge` factorized form from the polar partial derivatives of `w.g ∘ (y, x)` at a
preimage `(p, q₀)` of `q`. -/
theorem cramer_UV_of_gram_deriv {w : Weyl} {q : Plane} (hq : 0 < q.1)
    (hdet : (w.g q).det = -q.1 ^ 2 / 4)
    (hgram : HasFDerivAt w.g
      (jet (q.1⁻¹ • (w.U q * w.g q)) (q.1⁻¹ • (w.V q * w.g q))) q)
    {y x : ℝ → ℝ → ℝ} {p q₀ dy_p dy_q dx_p dx_q : ℝ}
    (hp : 0 < p) (hq₀ : 0 < q₀)
    (hJ : 0 < dy_p * dx_q - dy_q * dx_p)
    (hy_at : y p q₀ = q.1) (hx_at : x p q₀ = q.2)
    (hy_dp : HasDerivAt (fun s => y s q₀) dy_p p)
    (hy_dq : HasDerivAt (fun t => y p t) dy_q q₀)
    (hx_dp : HasDerivAt (fun s => x s q₀) dx_p p)
    (hx_dq : HasDerivAt (fun t => x p t) dx_q q₀)
    {M dM_p dM_q : Matrix (Fin 3) (Fin 3) ℝ}
    (hg_p : ∀ i j : Fin 3, HasDerivAt (fun s => w.g (y s q₀, x s q₀) i j)
      ((dM_p * diagonal ![1, p ^ 2, q₀ ^ 2] + M * diagonal ![0, 2 * p, 0]) i j) p)
    (hg_q : ∀ i j : Fin 3, HasDerivAt (fun t => w.g (y p t, x p t) i j)
      ((dM_q * diagonal ![1, p ^ 2, q₀ ^ 2] + M * diagonal ![0, 0, 2 * q₀]) i j) q₀) :
    let J := dy_p * dx_q - dy_q * dx_p
    let cu1 := q.1 * (dx_q / J)
    let cu2 := q.1 * (-dx_p / J)
    let cv1 := q.1 * (-dy_q / J)
    let cv2 := q.1 * (dy_p / J)
    w.U q = ((cu1 • dM_p + cu2 • dM_q) * diagonal ![1, p ^ 2, q₀ ^ 2] +
      M * (diagonal ![0, 2 * cu1 / p, 2 * cu2 / q₀] * diagonal ![1, p ^ 2, q₀ ^ 2])) * (w.g q)⁻¹ ∧
    w.V q = ((cv1 • dM_p + cv2 • dM_q) * diagonal ![1, p ^ 2, q₀ ^ 2] +
      M * (diagonal ![0, 2 * cv1 / p, 2 * cv2 / q₀] * diagonal ![1, p ^ 2, q₀ ^ 2])) * (w.g q)⁻¹ := by
  dsimp only
  set J := dy_p * dx_q - dy_q * dx_p
  set cu1 := q.1 * (dx_q / J)
  set cu2 := q.1 * (-dx_p / J)
  set cv1 := q.1 * (-dy_q / J)
  set cv2 := q.1 * (dy_p / J)
  set D : Matrix (Fin 3) (Fin 3) ℝ := diagonal ![1, p ^ 2, q₀ ^ 2]
  set P : Matrix (Fin 3) (Fin 3) ℝ := dM_p * D + M * diagonal ![0, 2 * p, 0]
  set Qm : Matrix (Fin 3) (Fin 3) ℝ := dM_q * D + M * diagonal ![0, 0, 2 * q₀]
  have hpt : (y p q₀, x p q₀) = q := Prod.ext hy_at hx_at
  have hgram_at : HasFDerivAt w.g
      (jet (q.1⁻¹ • (w.U q * w.g q)) (q.1⁻¹ • (w.V q * w.g q))) (y p q₀, x p q₀) := by
    rwa [hpt]
  have hpair_p : HasDerivAt (fun s => (y s q₀, x s q₀)) (dy_p, dx_p) p :=
    hy_dp.prodMk hx_dp
  have hpair_q : HasDerivAt (fun t => (y p t, x p t)) (dy_q, dx_q) q₀ :=
    hy_dq.prodMk hx_dq
  have hcomp_p := hgram_at.comp_hasDerivAt p hpair_p
  have hcomp_q := hgram_at.comp_hasDerivAt q₀ hpair_q
  have heq_p : ∀ i j : Fin 3,
      dy_p * (w.U q * w.g q) i j + dx_p * (w.V q * w.g q) i j = q.1 * P i j := fun i j => by
    have h1 := ((mat3Eval i j).hasFDerivAt.comp_hasDerivAt p hcomp_p).unique (hg_p i j)
    simp [mat3Eval, jet] at h1
    have h2 : q.1 * (dy_p * (q.1⁻¹ * (w.U q * w.g q) i j) + dx_p * (q.1⁻¹ * (w.V q * w.g q) i j)) =
        q.1 * P i j := congrArg (q.1 * ·) h1
    have h3 : q.1 * (dy_p * (q.1⁻¹ * (w.U q * w.g q) i j) + dx_p * (q.1⁻¹ * (w.V q * w.g q) i j)) =
        dy_p * (w.U q * w.g q) i j + dx_p * (w.V q * w.g q) i j := by
      field_simp [hq.ne']
    linarith only [h2, h3]
  have heq_q : ∀ i j : Fin 3,
      dy_q * (w.U q * w.g q) i j + dx_q * (w.V q * w.g q) i j = q.1 * Qm i j := fun i j => by
    have h1 := ((mat3Eval i j).hasFDerivAt.comp_hasDerivAt q₀ hcomp_q).unique (hg_q i j)
    simp [mat3Eval, jet] at h1
    have h2 : q.1 * (dy_q * (q.1⁻¹ * (w.U q * w.g q) i j) + dx_q * (q.1⁻¹ * (w.V q * w.g q) i j)) =
        q.1 * Qm i j := congrArg (q.1 * ·) h1
    have h3 : q.1 * (dy_q * (q.1⁻¹ * (w.U q * w.g q) i j) + dx_q * (q.1⁻¹ * (w.V q * w.g q) i j)) =
        dy_q * (w.U q * w.g q) i j + dx_q * (w.V q * w.g q) i j := by
      field_simp [hq.ne']
    linarith only [h2, h3]
  have hdiag_comb : ∀ a b : ℝ,
      a • diagonal (![0, 2 * p, 0] : Fin 3 → ℝ) + b • diagonal (![0, 0, 2 * q₀] : Fin 3 → ℝ) =
        diagonal ![0, 2 * a / p, 2 * b / q₀] * D := fun a b => by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [D, Matrix.mul_apply, Matrix.diagonal_apply] <;>
      field_simp [hp.ne', hq₀.ne']
  have hUg : w.U q * w.g q =
      (cu1 • dM_p + cu2 • dM_q) * D + M * (diagonal ![0, 2 * cu1 / p, 2 * cu2 / q₀] * D) := by
    rw [← hdiag_comb cu1 cu2, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul]
    ext i j
    have hp_ij := heq_p i j
    have hq_ij := heq_q i j
    have hsol : (w.U q * w.g q) i j = cu1 * P i j + cu2 * Qm i j := by
      have hJeq : J * (w.U q * w.g q) i j = dx_q * (q.1 * P i j) - dx_p * (q.1 * Qm i j) := by
        calc J * (w.U q * w.g q) i j
            = dx_q * (dy_p * (w.U q * w.g q) i j + dx_p * (w.V q * w.g q) i j) -
              dx_p * (dy_q * (w.U q * w.g q) i j + dx_q * (w.V q * w.g q) i j) := by
                simp only [J]; ring
          _ = dx_q * (q.1 * P i j) - dx_p * (q.1 * Qm i j) := by rw [hp_ij, hq_ij]
      have hdiv := congrArg (· / J) hJeq
      have hlhs : J * (w.U q * w.g q) i j / J = (w.U q * w.g q) i j := mul_div_cancel_left₀ _ hJ.ne'
      rw [hlhs] at hdiv
      rw [hdiv]
      simp only [cu1, cu2]
      field_simp [hJ.ne']
      ring
    rw [hsol]
    simp only [P, Qm, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hVg : w.V q * w.g q =
      (cv1 • dM_p + cv2 • dM_q) * D + M * (diagonal ![0, 2 * cv1 / p, 2 * cv2 / q₀] * D) := by
    rw [← hdiag_comb cv1 cv2, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul]
    ext i j
    have hp_ij := heq_p i j
    have hq_ij := heq_q i j
    have hsol : (w.V q * w.g q) i j = cv1 * P i j + cv2 * Qm i j := by
      have hJeq : J * (w.V q * w.g q) i j = -dy_q * (q.1 * P i j) + dy_p * (q.1 * Qm i j) := by
        calc J * (w.V q * w.g q) i j
            = -dy_q * (dy_p * (w.U q * w.g q) i j + dx_p * (w.V q * w.g q) i j) +
              dy_p * (dy_q * (w.U q * w.g q) i j + dx_q * (w.V q * w.g q) i j) := by
                simp only [J]; ring
          _ = -dy_q * (q.1 * P i j) + dy_p * (q.1 * Qm i j) := by rw [hp_ij, hq_ij]
      have hdiv := congrArg (· / J) hJeq
      have hlhs : J * (w.V q * w.g q) i j / J = (w.V q * w.g q) i j := mul_div_cancel_left₀ _ hJ.ne'
      rw [hlhs] at hdiv
      rw [hdiv]
      simp only [cv1, cv2]
      field_simp [hJ.ne']
    rw [hsol]
    simp only [P, Qm, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hdet_ne : (w.g q).det ≠ 0 := by
    rw [hdet]
    have : 0 < q.1 ^ 2 / 4 := by positivity
    linarith only [this]
  have hginv : w.g q * (w.g q)⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet_ne)
  constructor
  · calc w.U q = w.U q * 1 := (Matrix.mul_one _).symm
      _ = w.U q * (w.g q * (w.g q)⁻¹) := by rw [hginv]
      _ = (w.U q * w.g q) * (w.g q)⁻¹ := (Matrix.mul_assoc _ _ _).symm
      _ = _ := by rw [hUg]
  · calc w.V q = w.V q * 1 := (Matrix.mul_one _).symm
      _ = w.V q * (w.g q * (w.g q)⁻¹) := by rw [hginv]
      _ = (w.V q * w.g q) * (w.g q)⁻¹ := (Matrix.mul_assoc _ _ _).symm
      _ = _ := by rw [hVg]

/-- Factor matrix `M_pol(p, q₀)` satisfying `gramPol g p q₀ = M_pol * diag(1, p², q₀²)` with no
division by `p` or `q₀` once expressed in `(f₁, f₂, k)`. -/
def M_pol (g : Vec4 → Mat5) (f₁ f₂ k : ℝ → ℝ → ℝ) (p q₀ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![g (sliceVec p q₀) 0 0, f₁ p q₀, f₂ p q₀],
              ![p ^ 2 * f₁ p q₀, g (sliceVec p q₀) 2 2, p ^ 2 * k p q₀],
              ![q₀ ^ 2 * f₂ p q₀, q₀ ^ 2 * k p q₀, g (sliceVec p q₀) 4 4]]

theorem gramPol_eq_M_pol_mul_diag {g : Vec4 → Mat5} {p q₀ : ℝ}
    (hp : 0 < p) (hq : 0 < q₀) (hsymm : (g (sliceVec p q₀))ᵀ = g (sliceVec p q₀)) :
    let f₁ : ℝ → ℝ → ℝ := fun a b => g (sliceVec a b) 0 2 / a
    let f₂ : ℝ → ℝ → ℝ := fun a b => g (sliceVec a b) 0 4 / b
    let k : ℝ → ℝ → ℝ := fun a b => g (sliceVec a b) 2 4 / (a * b)
    gramPol g p q₀ = M_pol g f₁ f₂ k p q₀ * diagonal ![1, p ^ 2, q₀ ^ 2] := by
  dsimp only
  have h20 : g (sliceVec p q₀) 2 0 = g (sliceVec p q₀) 0 2 := by
    have := congrFun (congrFun hsymm 0) 2; simpa [Matrix.transpose_apply] using this
  have h40 : g (sliceVec p q₀) 4 0 = g (sliceVec p q₀) 0 4 := by
    have := congrFun (congrFun hsymm 0) 4; simpa [Matrix.transpose_apply] using this
  have h42 : g (sliceVec p q₀) 4 2 = g (sliceVec p q₀) 2 4 := by
    have := congrFun (congrFun hsymm 2) 4; simpa [Matrix.transpose_apply] using this
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gramPol, gramS, symIdx, M_pol, Matrix.mul_apply,
      Matrix.diagonal_apply, h20, h40, h42] <;>
    field_simp [hp.ne', hq.ne']

theorem M_pol_mul_diag_hasDerivAt {g : Vec4 → Mat5} {f₁ f₂ k : ℝ → ℝ → ℝ}
    {p q₀ dg00_p dg22_p dg44_p dg00_q dg22_q dg44_q df₁_p df₁_q df₂_p df₂_q dk_p dk_q : ℝ}
    (hg00_p : HasDerivAt (fun s => g (sliceVec s q₀) 0 0) dg00_p p)
    (hg22_p : HasDerivAt (fun s => g (sliceVec s q₀) 2 2) dg22_p p)
    (hg44_p : HasDerivAt (fun s => g (sliceVec s q₀) 4 4) dg44_p p)
    (hg00_q : HasDerivAt (fun t => g (sliceVec p t) 0 0) dg00_q q₀)
    (hg22_q : HasDerivAt (fun t => g (sliceVec p t) 2 2) dg22_q q₀)
    (hg44_q : HasDerivAt (fun t => g (sliceVec p t) 4 4) dg44_q q₀)
    (hf₁_p : HasDerivAt (fun s => f₁ s q₀) df₁_p p)
    (hf₁_q : HasDerivAt (fun t => f₁ p t) df₁_q q₀)
    (hf₂_p : HasDerivAt (fun s => f₂ s q₀) df₂_p p)
    (hf₂_q : HasDerivAt (fun t => f₂ p t) df₂_q q₀)
    (hk_p : HasDerivAt (fun s => k s q₀) dk_p p)
    (hk_q : HasDerivAt (fun t => k p t) dk_q q₀) :
    let dM_p : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of ![![dg00_p, df₁_p, df₂_p],
                  ![2 * p * f₁ p q₀ + p ^ 2 * df₁_p, dg22_p, 2 * p * k p q₀ + p ^ 2 * dk_p],
                  ![q₀ ^ 2 * df₂_p, q₀ ^ 2 * dk_p, dg44_p]]
    let dM_q : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of ![![dg00_q, df₁_q, df₂_q],
                  ![p ^ 2 * df₁_q, dg22_q, p ^ 2 * dk_q],
                  ![2 * q₀ * f₂ p q₀ + q₀ ^ 2 * df₂_q, 2 * q₀ * k p q₀ + q₀ ^ 2 * dk_q, dg44_q]]
    (∀ i j : Fin 3,
      HasDerivAt (fun s => (M_pol g f₁ f₂ k s q₀ * diagonal ![1, s ^ 2, q₀ ^ 2]) i j)
        ((dM_p * diagonal ![1, p ^ 2, q₀ ^ 2] + M_pol g f₁ f₂ k p q₀ * diagonal ![0, 2 * p, 0]) i j) p) ∧
    (∀ i j : Fin 3,
      HasDerivAt (fun t => (M_pol g f₁ f₂ k p t * diagonal ![1, p ^ 2, t ^ 2]) i j)
        ((dM_q * diagonal ![1, p ^ 2, q₀ ^ 2] + M_pol g f₁ f₂ k p q₀ * diagonal ![0, 0, 2 * q₀]) i j) q₀) := by
  dsimp only
  have hp2 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * p) p := by
    simpa using hasDerivAt_pow 2 p
  have hq2 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * q₀) q₀ := by
    simpa using hasDerivAt_pow 2 q₀
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;>
      simp [M_pol, Matrix.mul_diagonal, Matrix.vecMul_diagonal]
    · exact hg00_p
    · convert hf₁_p.mul hp2 using 1
    · convert hf₂_p.mul_const (q₀ ^ 2) using 1
    · convert hp2.mul hf₁_p using 1
    · convert hg22_p.mul hp2 using 1
    · convert (hp2.mul hk_p).mul_const (q₀ ^ 2) using 1
    · convert hf₂_p.const_mul (q₀ ^ 2) using 1
    · convert (hk_p.const_mul (q₀ ^ 2)).mul hp2 using 1
    · convert hg44_p.mul_const (q₀ ^ 2) using 1
  · intro i j
    fin_cases i <;> fin_cases j <;>
      simp [M_pol, Matrix.mul_diagonal, Matrix.vecMul_diagonal]
    · exact hg00_q
    · convert hf₁_q.mul_const (p ^ 2) using 1
    · convert hf₂_q.mul hq2 using 1
    · convert hf₁_q.const_mul (p ^ 2) using 1
    · convert hg22_q.mul_const (p ^ 2) using 1
    · convert (hk_q.const_mul (p ^ 2)).mul hq2 using 1
    · convert hq2.mul hf₂_q using 1
    · convert (hq2.mul hk_q).mul_const (p ^ 2) using 1
    · convert hg44_q.mul hq2 using 1

/-- Generic entrywise bounds for `Lmat = c1 • dMp + c2 • dMq` in the exact `PolarAsymptoticBridge`
scaling whenever `|c1|, |c2| ≤ 2 l` and the `5/2`-order circular-mixed polar bounds hold. -/
theorem Lmat_bounds_of_polar_deriv
    {p q₀ c1 c2 α α_b C_diag1 C_odd C_b : ℝ}
    {dg00_p dg22_p dg44_p dg00_q dg22_q dg44_q : ℝ}
    {fv1 fv2 kv df1p df1q df2p df2q dkp dkq : ℝ}
    (hp : 0 < p) (hq₀ : 0 < q₀)
    (hl_ge1 : 1 ≤ rad2 p q₀)
    (hα_b_le : α_b ≤ α)
    (hC_odd_nn : 0 ≤ C_odd) (hC_b_nn : 0 ≤ C_b)
    (h4Cd1 : 4 * C_diag1 ≤ C_b) (h8Codd : 8 * C_odd ≤ C_b)
    (hc1 : |c1| ≤ 2 * rad2 p q₀) (hc2 : |c2| ≤ 2 * rad2 p q₀)
    (hdg00_p : |dg00_p| ≤ C_diag1 * (rad2 p q₀) ^ (-α - 1))
    (hdg22_p : |dg22_p| ≤ C_diag1 * (rad2 p q₀) ^ (-α - 1))
    (hdg44_p : |dg44_p| ≤ C_diag1 * (rad2 p q₀) ^ (-α - 1))
    (hdg00_q : |dg00_q| ≤ C_diag1 * (rad2 p q₀) ^ (-α - 1))
    (hdg22_q : |dg22_q| ≤ C_diag1 * (rad2 p q₀) ^ (-α - 1))
    (hdg44_q : |dg44_q| ≤ C_diag1 * (rad2 p q₀) ^ (-α - 1))
    (hf1_b : |fv1| ≤ C_odd * (rad2 p q₀) ^ (-(5 / 2 : ℝ) - 1))
    (hdf1p_b : |df1p| ≤ C_odd * (rad2 p q₀) ^ (-(5 / 2 : ℝ) - 2))
    (hdf1q_b : |df1q| ≤ C_odd * (rad2 p q₀) ^ (-(5 / 2 : ℝ) - 2))
    (hf2_b : |fv2| ≤ C_odd * (rad2 p q₀) ^ (-(5 / 2 : ℝ) - 1))
    (hdf2p_b : |df2p| ≤ C_odd * (rad2 p q₀) ^ (-(5 / 2 : ℝ) - 2))
    (hdf2q_b : |df2q| ≤ C_odd * (rad2 p q₀) ^ (-(5 / 2 : ℝ) - 2))
    (hk_b : |kv| ≤ C_odd * (rad2 p q₀) ^ (-(5 / 2 : ℝ) - 2))
    (hdkp_b : |dkp| ≤ C_odd * (rad2 p q₀) ^ (-(5 / 2 : ℝ) - 3))
    (hdkq_b : |dkq| ≤ C_odd * (rad2 p q₀) ^ (-(5 / 2 : ℝ) - 3)) :
    let dMp : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of ![![dg00_p, df1p, df2p],
                  ![2 * p * fv1 + p ^ 2 * df1p, dg22_p, 2 * p * kv + p ^ 2 * dkp],
                  ![q₀ ^ 2 * df2p, q₀ ^ 2 * dkp, dg44_p]]
    let dMq : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of ![![dg00_q, df1q, df2q],
                  ![p ^ 2 * df1q, dg22_q, p ^ 2 * dkq],
                  ![2 * q₀ * fv2 + q₀ ^ 2 * df2q, 2 * q₀ * kv + q₀ ^ 2 * dkq, dg44_q]]
    let l := rad2 p q₀
    let Lmat := c1 • dMp + c2 • dMq
    (∀ i : Fin 3, |Lmat i i| ≤ C_b * l ^ (-α_b)) ∧
    l * |Lmat 0 1| ≤ C_b * l ^ (-2 - (1 / 2 : ℝ)) ∧
    l * |Lmat 0 2| ≤ C_b * l ^ (-2 - (1 / 2 : ℝ)) ∧
    |Lmat 1 0| / l ≤ C_b * l ^ (-2 - (1 / 2 : ℝ)) ∧
    |Lmat 2 0| / l ≤ C_b * l ^ (-2 - (1 / 2 : ℝ)) ∧
    |Lmat 1 2| ≤ C_b * l ^ (-2 - (1 / 2 : ℝ)) ∧
    |Lmat 2 1| ≤ C_b * l ^ (-2 - (1 / 2 : ℝ)) := by
  dsimp only
  set l := rad2 p q₀
  have hl_pos : 0 < l := lt_of_lt_of_le zero_lt_one hl_ge1
  have hl_sq : l ^ 2 = p ^ 2 + q₀ ^ 2 := Real.sq_sqrt (by positivity)
  have hp_le : p ≤ l := by nlinarith only [hl_sq, hp, hl_pos, sq_nonneg q₀]
  have hq_le : q₀ ≤ l := by nlinarith only [hl_sq, hq₀, hl_pos, sq_nonneg p]
  have hf1_bd : |fv1| ≤ C_odd * l ^ (-(7 / 2 : ℝ)) := by
    convert hf1_b using 3; norm_num
  have hdf1p_bd : |df1p| ≤ C_odd * l ^ (-(9 / 2 : ℝ)) := by
    convert hdf1p_b using 3; norm_num
  have hdf1q_bd : |df1q| ≤ C_odd * l ^ (-(9 / 2 : ℝ)) := by
    convert hdf1q_b using 3; norm_num
  have hf2_bd : |fv2| ≤ C_odd * l ^ (-(7 / 2 : ℝ)) := by
    convert hf2_b using 3; norm_num
  have hdf2p_bd : |df2p| ≤ C_odd * l ^ (-(9 / 2 : ℝ)) := by
    convert hdf2p_b using 3; norm_num
  have hdf2q_bd : |df2q| ≤ C_odd * l ^ (-(9 / 2 : ℝ)) := by
    convert hdf2q_b using 3; norm_num
  have hk_bd : |kv| ≤ C_odd * l ^ (-(9 / 2 : ℝ)) := by
    convert hk_b using 3; norm_num
  have hdkp_bd : |dkp| ≤ C_odd * l ^ (-(11 / 2 : ℝ)) := by
    convert hdkp_b using 3; norm_num
  have hdkq_bd : |dkq| ≤ C_odd * l ^ (-(11 / 2 : ℝ)) := by
    convert hdkq_b using 3; norm_num
  have hl_pow_52 : l ^ (-2 - (1 / 2 : ℝ)) = l ^ (-(5 / 2 : ℝ)) := by congr 1; norm_num
  have hpow_l_92 : l * (l * l ^ (-(9 / 2 : ℝ))) = l ^ (-(5 / 2 : ℝ)) := by
    have h1 : l * (l * l ^ (-(9 / 2 : ℝ))) = l ^ (2 : ℝ) * l ^ (-(9 / 2 : ℝ)) := by
      rw [Real.rpow_two]; ring
    rw [h1, ← Real.rpow_add hl_pos]; congr 1; norm_num
  have hpow_l_72 : l * l ^ (-(7 / 2 : ℝ)) = l ^ (-(5 / 2 : ℝ)) := by
    rw [show l * l ^ (-(7 / 2 : ℝ)) = l ^ (1 : ℝ) * l ^ (-(7 / 2 : ℝ)) by rw [Real.rpow_one],
      ← Real.rpow_add hl_pos]
    congr 1; norm_num
  have hpow_l2_92 : l ^ 2 * l ^ (-(9 / 2 : ℝ)) = l ^ (-(5 / 2 : ℝ)) := by
    rw [← Real.rpow_two l, ← Real.rpow_add hl_pos]; congr 1; norm_num
  have hpow_l2_112 : l * (l ^ 2 * l ^ (-(11 / 2 : ℝ))) = l ^ (-(5 / 2 : ℝ)) := by
    have h1 : l * (l ^ 2 * l ^ (-(11 / 2 : ℝ))) = l ^ (3 : ℝ) * l ^ (-(11 / 2 : ℝ)) := by
      rw [show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]; ring
    rw [h1, ← Real.rpow_add hl_pos]; congr 1; norm_num
  have hdiag_aux : ∀ a b : ℝ, |a| ≤ C_diag1 * l ^ (-α - 1) → |b| ≤ C_diag1 * l ^ (-α - 1) →
      |c1 * a + c2 * b| ≤ C_b * l ^ (-α_b) := fun a b ha hb => by
    have hpow_a : l * l ^ (-α - 1) = l ^ (-α) := by
      rw [show l * l ^ (-α - 1) = l ^ (1 : ℝ) * l ^ (-α - 1) by rw [Real.rpow_one],
        ← Real.rpow_add hl_pos]
      congr 1; ring
    have hle_ab : l ^ (-α) ≤ l ^ (-α_b) := Real.rpow_le_rpow_of_exponent_le hl_ge1 (neg_le_neg hα_b_le)
    calc |c1 * a + c2 * b|
        ≤ |c1| * |a| + |c2| * |b| := by simpa [abs_mul] using abs_add_le (c1 * a) (c2 * b)
      _ ≤ (2 * l) * (C_diag1 * l ^ (-α - 1)) + (2 * l) * (C_diag1 * l ^ (-α - 1)) :=
          add_le_add (mul_le_mul hc1 ha (abs_nonneg _) (by positivity))
                     (mul_le_mul hc2 hb (abs_nonneg _) (by positivity))
      _ = (4 * C_diag1) * (l * l ^ (-α - 1)) := by ring
      _ = (4 * C_diag1) * l ^ (-α) := by rw [hpow_a]
      _ ≤ C_b * l ^ (-α_b) := mul_le_mul h4Cd1 hle_ab (Real.rpow_nonneg hl_pos.le _) hC_b_nn
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.isValue, Fin.zero_eta, Fin.mk_one]
    · exact hdiag_aux dg00_p dg00_q hdg00_p hdg00_q
    · exact hdiag_aux dg22_p dg22_q hdg22_p hdg22_q
    · exact hdiag_aux dg44_p dg44_q hdg44_p hdg44_q
  · rw [hl_pow_52]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    calc l * |c1 * df1p + c2 * df1q|
        ≤ l * (|c1| * |df1p| + |c2| * |df1q|) :=
          mul_le_mul_of_nonneg_left (by rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _) hl_pos.le
      _ ≤ l * ((2 * l) * (C_odd * l ^ (-(9 / 2 : ℝ))) + (2 * l) * (C_odd * l ^ (-(9 / 2 : ℝ)))) :=
          mul_le_mul_of_nonneg_left
            (add_le_add (mul_le_mul hc1 hdf1p_bd (abs_nonneg _) (by positivity))
                        (mul_le_mul hc2 hdf1q_bd (abs_nonneg _) (by positivity))) hl_pos.le
      _ = (4 * C_odd) * (l * (l * l ^ (-(9 / 2 : ℝ)))) := by ring
      _ = (4 * C_odd) * l ^ (-(5 / 2 : ℝ)) := by rw [hpow_l_92]
      _ ≤ C_b * l ^ (-(5 / 2 : ℝ)) := mul_le_mul_of_nonneg_right
          (le_trans (by linarith only [hC_odd_nn]) h8Codd) (Real.rpow_nonneg hl_pos.le _)
  · rw [hl_pow_52]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    calc l * |c1 * df2p + c2 * df2q|
        ≤ l * (|c1| * |df2p| + |c2| * |df2q|) :=
          mul_le_mul_of_nonneg_left (by rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _) hl_pos.le
      _ ≤ l * ((2 * l) * (C_odd * l ^ (-(9 / 2 : ℝ))) + (2 * l) * (C_odd * l ^ (-(9 / 2 : ℝ)))) :=
          mul_le_mul_of_nonneg_left
            (add_le_add (mul_le_mul hc1 hdf2p_bd (abs_nonneg _) (by positivity))
                        (mul_le_mul hc2 hdf2q_bd (abs_nonneg _) (by positivity))) hl_pos.le
      _ = (4 * C_odd) * (l * (l * l ^ (-(9 / 2 : ℝ)))) := by ring
      _ = (4 * C_odd) * l ^ (-(5 / 2 : ℝ)) := by rw [hpow_l_92]
      _ ≤ C_b * l ^ (-(5 / 2 : ℝ)) := mul_le_mul_of_nonneg_right
          (le_trans (by linarith only [hC_odd_nn]) h8Codd) (Real.rpow_nonneg hl_pos.le _)
  · rw [hl_pow_52, div_le_iff₀ hl_pos]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hterm1 : |2 * p * fv1 + p ^ 2 * df1p| ≤ 3 * C_odd * l ^ (-(5 / 2 : ℝ)) := by
      calc |2 * p * fv1 + p ^ 2 * df1p|
          ≤ 2 * p * |fv1| + p ^ 2 * |df1p| := by
            have h1 := abs_add_le (2 * p * fv1) (p ^ 2 * df1p)
            rwa [abs_mul (2 * p), abs_mul (p ^ 2), abs_of_pos (by linarith only [hp] : 0 < 2 * p), abs_of_nonneg (sq_nonneg p)] at h1
        _ ≤ 2 * l * (C_odd * l ^ (-(7 / 2 : ℝ))) + l ^ 2 * (C_odd * l ^ (-(9 / 2 : ℝ))) :=
            add_le_add (mul_le_mul (by linarith only [hp_le]) hf1_bd (abs_nonneg _) (by positivity))
                       (mul_le_mul (by nlinarith only [hp_le, hp]) hdf1p_bd (abs_nonneg _) (sq_nonneg l))
        _ = 2 * C_odd * (l * l ^ (-(7 / 2 : ℝ))) + C_odd * (l ^ 2 * l ^ (-(9 / 2 : ℝ))) := by ring
        _ = 3 * C_odd * l ^ (-(5 / 2 : ℝ)) := by rw [hpow_l_72, hpow_l2_92]; ring
    have hterm2 : |p ^ 2 * df1q| ≤ C_odd * l ^ (-(5 / 2 : ℝ)) := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg p)]
      calc p ^ 2 * |df1q| ≤ l ^ 2 * (C_odd * l ^ (-(9 / 2 : ℝ))) :=
            mul_le_mul (by nlinarith only [hp_le, hp]) hdf1q_bd (abs_nonneg _) (sq_nonneg l)
        _ = C_odd * (l ^ 2 * l ^ (-(9 / 2 : ℝ))) := by ring
        _ = C_odd * l ^ (-(5 / 2 : ℝ)) := by rw [hpow_l2_92]
    calc |c1 * (2 * p * fv1 + p ^ 2 * df1p) + c2 * (p ^ 2 * df1q)|
        ≤ |c1| * |2 * p * fv1 + p ^ 2 * df1p| + |c2| * |p ^ 2 * df1q| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ (2 * l) * (3 * C_odd * l ^ (-(5 / 2 : ℝ))) + (2 * l) * (C_odd * l ^ (-(5 / 2 : ℝ))) :=
          add_le_add (mul_le_mul hc1 hterm1 (abs_nonneg _) (by positivity))
                     (mul_le_mul hc2 hterm2 (abs_nonneg _) (by positivity))
      _ = (8 * C_odd) * l ^ (-(5 / 2 : ℝ)) * l := by ring
      _ ≤ C_b * l ^ (-(5 / 2 : ℝ)) * l :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h8Codd (Real.rpow_nonneg hl_pos.le _)) hl_pos.le
  · rw [hl_pow_52, div_le_iff₀ hl_pos]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    have hterm1 : |q₀ ^ 2 * df2p| ≤ C_odd * l ^ (-(5 / 2 : ℝ)) := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg q₀)]
      calc q₀ ^ 2 * |df2p| ≤ l ^ 2 * (C_odd * l ^ (-(9 / 2 : ℝ))) :=
            mul_le_mul (by nlinarith only [hq_le, hq₀]) hdf2p_bd (abs_nonneg _) (sq_nonneg l)
        _ = C_odd * (l ^ 2 * l ^ (-(9 / 2 : ℝ))) := by ring
        _ = C_odd * l ^ (-(5 / 2 : ℝ)) := by rw [hpow_l2_92]
    have hterm2 : |2 * q₀ * fv2 + q₀ ^ 2 * df2q| ≤ 3 * C_odd * l ^ (-(5 / 2 : ℝ)) := by
      calc |2 * q₀ * fv2 + q₀ ^ 2 * df2q|
          ≤ 2 * q₀ * |fv2| + q₀ ^ 2 * |df2q| := by
            have h1 := abs_add_le (2 * q₀ * fv2) (q₀ ^ 2 * df2q)
            rwa [abs_mul (2 * q₀), abs_mul (q₀ ^ 2), abs_of_pos (by linarith only [hq₀] : 0 < 2 * q₀), abs_of_nonneg (sq_nonneg q₀)] at h1
        _ ≤ 2 * l * (C_odd * l ^ (-(7 / 2 : ℝ))) + l ^ 2 * (C_odd * l ^ (-(9 / 2 : ℝ))) :=
            add_le_add (mul_le_mul (by linarith only [hq_le]) hf2_bd (abs_nonneg _) (by positivity))
                       (mul_le_mul (by nlinarith only [hq_le, hq₀]) hdf2q_bd (abs_nonneg _) (sq_nonneg l))
        _ = 2 * C_odd * (l * l ^ (-(7 / 2 : ℝ))) + C_odd * (l ^ 2 * l ^ (-(9 / 2 : ℝ))) := by ring
        _ = 3 * C_odd * l ^ (-(5 / 2 : ℝ)) := by rw [hpow_l_72, hpow_l2_92]; ring
    calc |c1 * (q₀ ^ 2 * df2p) + c2 * (2 * q₀ * fv2 + q₀ ^ 2 * df2q)|
        ≤ |c1| * |q₀ ^ 2 * df2p| + |c2| * |2 * q₀ * fv2 + q₀ ^ 2 * df2q| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ (2 * l) * (C_odd * l ^ (-(5 / 2 : ℝ))) + (2 * l) * (3 * C_odd * l ^ (-(5 / 2 : ℝ))) :=
          add_le_add (mul_le_mul hc1 hterm1 (abs_nonneg _) (by positivity))
                     (mul_le_mul hc2 hterm2 (abs_nonneg _) (by positivity))
      _ = (8 * C_odd) * l ^ (-(5 / 2 : ℝ)) * l := by ring
      _ ≤ C_b * l ^ (-(5 / 2 : ℝ)) * l :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h8Codd (Real.rpow_nonneg hl_pos.le _)) hl_pos.le
  · rw [hl_pow_52]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.of_apply, Matrix.cons_val_one]
    have hterm1 : l * |2 * p * kv + p ^ 2 * dkp| ≤ 3 * C_odd * l ^ (-(5 / 2 : ℝ)) := by
      calc l * |2 * p * kv + p ^ 2 * dkp|
          ≤ l * (2 * p * |kv| + p ^ 2 * |dkp|) := by
            refine mul_le_mul_of_nonneg_left ?_ hl_pos.le
            have h1 := abs_add_le (2 * p * kv) (p ^ 2 * dkp)
            rwa [abs_mul (2 * p), abs_mul (p ^ 2), abs_of_pos (by linarith only [hp] : 0 < 2 * p), abs_of_nonneg (sq_nonneg p)] at h1
        _ ≤ l * (2 * l * (C_odd * l ^ (-(9 / 2 : ℝ))) + l ^ 2 * (C_odd * l ^ (-(11 / 2 : ℝ)))) :=
            mul_le_mul_of_nonneg_left
              (add_le_add (mul_le_mul (by linarith only [hp_le]) hk_bd (abs_nonneg _) (by positivity))
                          (mul_le_mul (by nlinarith only [hp_le, hp]) hdkp_bd (abs_nonneg _) (sq_nonneg l))) hl_pos.le
        _ = 2 * C_odd * (l * (l * l ^ (-(9 / 2 : ℝ)))) + C_odd * (l * (l ^ 2 * l ^ (-(11 / 2 : ℝ)))) := by ring
        _ = 3 * C_odd * l ^ (-(5 / 2 : ℝ)) := by rw [hpow_l_92, hpow_l2_112]; ring
    have hterm2 : l * |p ^ 2 * dkq| ≤ C_odd * l ^ (-(5 / 2 : ℝ)) := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg p)]
      calc l * (p ^ 2 * |dkq|) ≤ l * (l ^ 2 * (C_odd * l ^ (-(11 / 2 : ℝ)))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul (by nlinarith only [hp_le, hp]) hdkq_bd (abs_nonneg _) (sq_nonneg l)) hl_pos.le
        _ = C_odd * (l * (l ^ 2 * l ^ (-(11 / 2 : ℝ)))) := by ring
        _ = C_odd * l ^ (-(5 / 2 : ℝ)) := by rw [hpow_l2_112]
    calc |c1 * (2 * p * kv + p ^ 2 * dkp) + c2 * (p ^ 2 * dkq)|
        ≤ |c1| * |2 * p * kv + p ^ 2 * dkp| + |c2| * |p ^ 2 * dkq| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ 2 * (l * |2 * p * kv + p ^ 2 * dkp|) + 2 * (l * |p ^ 2 * dkq|) := by
          have h1 := mul_le_mul_of_nonneg_right hc1 (abs_nonneg (2 * p * kv + p ^ 2 * dkp))
          have h2 := mul_le_mul_of_nonneg_right hc2 (abs_nonneg (p ^ 2 * dkq))
          linarith only [h1, h2]
      _ ≤ 2 * (3 * C_odd * l ^ (-(5 / 2 : ℝ))) + 2 * (C_odd * l ^ (-(5 / 2 : ℝ))) := by linarith only [hterm1, hterm2]
      _ = (8 * C_odd) * l ^ (-(5 / 2 : ℝ)) := by ring
      _ ≤ C_b * l ^ (-(5 / 2 : ℝ)) := mul_le_mul_of_nonneg_right h8Codd (Real.rpow_nonneg hl_pos.le _)
  · rw [hl_pow_52]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    have hterm1 : l * |q₀ ^ 2 * dkp| ≤ C_odd * l ^ (-(5 / 2 : ℝ)) := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg q₀)]
      calc l * (q₀ ^ 2 * |dkp|) ≤ l * (l ^ 2 * (C_odd * l ^ (-(11 / 2 : ℝ)))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul (by nlinarith only [hq_le, hq₀]) hdkp_bd (abs_nonneg _) (sq_nonneg l)) hl_pos.le
        _ = C_odd * (l * (l ^ 2 * l ^ (-(11 / 2 : ℝ)))) := by ring
        _ = C_odd * l ^ (-(5 / 2 : ℝ)) := by rw [hpow_l2_112]
    have hterm2 : l * |2 * q₀ * kv + q₀ ^ 2 * dkq| ≤ 3 * C_odd * l ^ (-(5 / 2 : ℝ)) := by
      calc l * |2 * q₀ * kv + q₀ ^ 2 * dkq|
          ≤ l * (2 * q₀ * |kv| + q₀ ^ 2 * |dkq|) := by
            refine mul_le_mul_of_nonneg_left ?_ hl_pos.le
            have h1 := abs_add_le (2 * q₀ * kv) (q₀ ^ 2 * dkq)
            rwa [abs_mul (2 * q₀), abs_mul (q₀ ^ 2), abs_of_pos (by linarith only [hq₀] : 0 < 2 * q₀), abs_of_nonneg (sq_nonneg q₀)] at h1
        _ ≤ l * (2 * l * (C_odd * l ^ (-(9 / 2 : ℝ))) + l ^ 2 * (C_odd * l ^ (-(11 / 2 : ℝ)))) :=
            mul_le_mul_of_nonneg_left
              (add_le_add (mul_le_mul (by linarith only [hq_le]) hk_bd (abs_nonneg _) (by positivity))
                          (mul_le_mul (by nlinarith only [hq_le, hq₀]) hdkq_bd (abs_nonneg _) (sq_nonneg l))) hl_pos.le
        _ = 2 * C_odd * (l * (l * l ^ (-(9 / 2 : ℝ)))) + C_odd * (l * (l ^ 2 * l ^ (-(11 / 2 : ℝ)))) := by ring
        _ = 3 * C_odd * l ^ (-(5 / 2 : ℝ)) := by rw [hpow_l_92, hpow_l2_112]; ring
    calc |c1 * (q₀ ^ 2 * dkp) + c2 * (2 * q₀ * kv + q₀ ^ 2 * dkq)|
        ≤ |c1| * |q₀ ^ 2 * dkp| + |c2| * |2 * q₀ * kv + q₀ ^ 2 * dkq| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ 2 * (l * |q₀ ^ 2 * dkp|) + 2 * (l * |2 * q₀ * kv + q₀ ^ 2 * dkq|) := by
          have h1 := mul_le_mul_of_nonneg_right hc1 (abs_nonneg (q₀ ^ 2 * dkp))
          have h2 := mul_le_mul_of_nonneg_right hc2 (abs_nonneg (2 * q₀ * kv + q₀ ^ 2 * dkq))
          linarith only [h1, h2]
      _ ≤ 2 * (C_odd * l ^ (-(5 / 2 : ℝ))) + 2 * (3 * C_odd * l ^ (-(5 / 2 : ℝ))) := by linarith only [hterm1, hterm2]
      _ = (8 * C_odd) * l ^ (-(5 / 2 : ℝ)) := by ring
      _ ≤ C_b * l ^ (-(5 / 2 : ℝ)) := mul_le_mul_of_nonneg_right h8Codd (Real.rpow_nonneg hl_pos.le _)

/-- Generic coefficient bounds `|cu1|, |cu2|, |cv1|, |cv2| ≤ 2 l` from the four `lamU1..lamV2`
asymptotic bounds and `C₁ * l ^ (-α) ≤ 1`. -/
theorem polar_coeff_bounds {p q₀ α C₁ cu1 cu2 cv1 cv2 : ℝ}
    (hp : 0 < p) (hq₀ : 0 < q₀) (hl_pos : 0 < rad2 p q₀)
    (hsmall : C₁ * (rad2 p q₀) ^ (-α) ≤ 1)
    (hlu1 : |2 * cu1 / p - 2 * q₀ ^ 2 / (rad2 p q₀) ^ 2| ≤ C₁ * (rad2 p q₀) ^ (-α))
    (hlu2 : |2 * cu2 / q₀ - 2 * p ^ 2 / (rad2 p q₀) ^ 2| ≤ C₁ * (rad2 p q₀) ^ (-α))
    (hlv1 : |2 * cv1 / p - (-2 * p * q₀ / (rad2 p q₀) ^ 2)| ≤ C₁ * (rad2 p q₀) ^ (-α))
    (hlv2 : |2 * cv2 / q₀ - 2 * p * q₀ / (rad2 p q₀) ^ 2| ≤ C₁ * (rad2 p q₀) ^ (-α)) :
    |cu1| ≤ 2 * rad2 p q₀ ∧ |cu2| ≤ 2 * rad2 p q₀ ∧
    |cv1| ≤ 2 * rad2 p q₀ ∧ |cv2| ≤ 2 * rad2 p q₀ := by
  set l := rad2 p q₀
  have hl_sq : l ^ 2 = p ^ 2 + q₀ ^ 2 := Real.sq_sqrt (by positivity)
  have hp_le_l : p ≤ l := by nlinarith only [hl_sq, hp, hl_pos, sq_nonneg q₀]
  have hq0_le_l : q₀ ≤ l := by nlinarith only [hl_sq, hq₀, hl_pos, sq_nonneg p]
  have h1_le : |2 * cu1 / p| ≤ 3 := by
    have hrat : 2 * q₀ ^ 2 / l ^ 2 ≤ 2 := by
      rw [div_le_iff₀ (sq_pos_of_pos hl_pos)]; nlinarith only [hl_sq, sq_nonneg p]
    have hrat_nn : 0 ≤ 2 * q₀ ^ 2 / l ^ 2 := by positivity
    have habs := abs_le.mp hlu1
    exact abs_le.mpr ⟨by linarith only [habs.1, hsmall, hrat_nn], by linarith only [habs.2, hsmall, hrat]⟩
  have h2_le : |2 * cu2 / q₀| ≤ 3 := by
    have hrat : 2 * p ^ 2 / l ^ 2 ≤ 2 := by
      rw [div_le_iff₀ (sq_pos_of_pos hl_pos)]; nlinarith only [hl_sq, sq_nonneg q₀]
    have hrat_nn : 0 ≤ 2 * p ^ 2 / l ^ 2 := by positivity
    have habs := abs_le.mp hlu2
    exact abs_le.mpr ⟨by linarith only [habs.1, hsmall, hrat_nn], by linarith only [habs.2, hsmall, hrat]⟩
  have h3_le : |2 * cv1 / p| ≤ 2 := by
    have hrat : 2 * p * q₀ / l ^ 2 ≤ 1 := by
      rw [div_le_iff₀ (sq_pos_of_pos hl_pos)]; nlinarith only [hl_sq, sq_nonneg (p - q₀)]
    have hrat_nn : 0 ≤ 2 * p * q₀ / l ^ 2 := by positivity
    have habs := abs_le.mp hlv1
    have hneg : -2 * p * q₀ / l ^ 2 = -(2 * p * q₀ / l ^ 2) := by ring
    rw [hneg] at habs
    exact abs_le.mpr ⟨by linarith only [habs.1, hsmall, hrat], by linarith only [habs.2, hsmall, hrat_nn]⟩
  have h4_le : |2 * cv2 / q₀| ≤ 2 := by
    have hrat : 2 * p * q₀ / l ^ 2 ≤ 1 := by
      rw [div_le_iff₀ (sq_pos_of_pos hl_pos)]; nlinarith only [hl_sq, sq_nonneg (p - q₀)]
    have hrat_nn : 0 ≤ 2 * p * q₀ / l ^ 2 := by positivity
    have habs := abs_le.mp hlv2
    exact abs_le.mpr ⟨by linarith only [habs.1, hsmall, hrat_nn], by linarith only [habs.2, hsmall, hrat]⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h : |cu1| = (p / 2) * |2 * cu1 / p| := by
      conv_rhs => rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hp]
      field_simp [hp.ne']
    rw [h]; nlinarith only [h1_le, hp_le_l, hp, abs_nonneg (2 * cu1 / p)]
  · have h : |cu2| = (q₀ / 2) * |2 * cu2 / q₀| := by
      conv_rhs => rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hq₀]
      field_simp [hq₀.ne']
    rw [h]; nlinarith only [h2_le, hq0_le_l, hq₀, abs_nonneg (2 * cu2 / q₀)]
  · have h : |cv1| = (p / 2) * |2 * cv1 / p| := by
      conv_rhs => rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hp]
      field_simp [hp.ne']
    rw [h]; nlinarith only [h3_le, hp_le_l, hp, abs_nonneg (2 * cv1 / p)]
  · have h : |cv2| = (q₀ / 2) * |2 * cv2 / q₀| := by
      conv_rhs => rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hq₀]
      field_simp [hq₀.ne']
    rw [h]; nlinarith only [h4_le, hq0_le_l, hq₀, abs_nonneg (2 * cv2 / q₀)]

/-- Generic off-diagonal `M_*` and scaled Gram `S_*` bounds in `PolarAsymptoticBridge` from the
`5/2`-order circular-mixed polar bounds on `f₁, f₂, k`. -/
theorem polar_MS_bounds {g : Vec4 → Mat5} {f₁ f₂ k : ℝ → ℝ → ℝ}
    {p q₀ C_odd C_b : ℝ} (hp : 0 < p) (hq₀ : 0 < q₀) (hl_pos : 0 < rad2 p q₀)
    (hC_le : C_odd ≤ C_b)
    (hf1_def : f₁ p q₀ = g (sliceVec p q₀) 0 2 / p)
    (hf2_def : f₂ p q₀ = g (sliceVec p q₀) 0 4 / q₀)
    (hk_def : k p q₀ = g (sliceVec p q₀) 2 4 / (p * q₀))
    (hf1 : |f₁ p q₀| ≤ C_odd * (rad2 p q₀) ^ (-(5 / 2 : ℝ) - 1))
    (hf2 : |f₂ p q₀| ≤ C_odd * (rad2 p q₀) ^ (-(5 / 2 : ℝ) - 1))
    (hk_b : |k p q₀| ≤ C_odd * (rad2 p q₀) ^ (-(5 / 2 : ℝ) - 2)) :
    let l := rad2 p q₀
    let M := M_pol g f₁ f₂ k p q₀
    let G := gramPol g p q₀
    l * |M 0 1| ≤ C_b * l ^ (-2 - (1 / 2 : ℝ)) ∧
    l * |M 0 2| ≤ C_b * l ^ (-2 - (1 / 2 : ℝ)) ∧
    |M 1 0| / l ≤ C_b * l ^ (-2 - (1 / 2 : ℝ)) ∧
    |M 2 0| / l ≤ C_b * l ^ (-2 - (1 / 2 : ℝ)) ∧
    |M 1 2| ≤ C_b * l ^ (-2 - (1 / 2 : ℝ)) ∧
    |M 2 1| ≤ C_b * l ^ (-2 - (1 / 2 : ℝ)) ∧
    |G 0 1| / p ≤ C_b * l ^ (-2 - (1 / 2 : ℝ)) ∧
    |G 0 2| / q₀ ≤ C_b * l ^ (-2 - (1 / 2 : ℝ)) ∧
    |G 1 2| / (p * q₀) ≤ C_b * l ^ (-2 - (1 / 2 : ℝ)) := by
  dsimp only
  set l := rad2 p q₀
  have hl_sq : l ^ 2 = p ^ 2 + q₀ ^ 2 := Real.sq_sqrt (by positivity)
  have hp_le : p ≤ l := by nlinarith only [hl_sq, hp, hl_pos, sq_nonneg q₀]
  have hq_le : q₀ ≤ l := by nlinarith only [hl_sq, hq₀, hl_pos, sq_nonneg p]
  have hp2_le : p ^ 2 ≤ l ^ 2 := by nlinarith only [hl_sq, sq_nonneg q₀]
  have hq2_le : q₀ ^ 2 ≤ l ^ 2 := by nlinarith only [hl_sq, sq_nonneg p]
  have hpq_le : p * q₀ ≤ l ^ 2 := by nlinarith only [hl_sq, sq_nonneg (p - q₀)]
  have hpow1 : l * l ^ (-(5 / 2 : ℝ) - 1) = l ^ (-2 - (1 / 2 : ℝ)) := by
    rw [show l * l ^ (-(5 / 2 : ℝ) - 1) = l ^ (1 : ℝ) * l ^ (-(5 / 2 : ℝ) - 1) by rw [Real.rpow_one],
      ← Real.rpow_add hl_pos]
    congr 1; norm_num
  have hpow2 : l ^ 2 * l ^ (-(5 / 2 : ℝ) - 1) = l ^ (-2 - (1 / 2 : ℝ)) * l := by
    rw [← Real.rpow_two l, ← Real.rpow_add hl_pos,
      show l ^ (-2 - (1 / 2 : ℝ)) * l = l ^ (-2 - (1 / 2 : ℝ)) * l ^ (1 : ℝ) by rw [Real.rpow_one],
      ← Real.rpow_add hl_pos]
    congr 1; norm_num
  have hpow3 : l ^ 2 * l ^ (-(5 / 2 : ℝ) - 2) = l ^ (-2 - (1 / 2 : ℝ)) := by
    rw [← Real.rpow_two l, ← Real.rpow_add hl_pos]; congr 1; norm_num
  have hG01 : gramPol g p q₀ 0 1 = p * (p * f₁ p q₀) := by
    simp [gramPol, gramS, symIdx, hf1_def, Matrix.mul_apply, Matrix.diagonal_apply]
    field_simp [hp.ne']
  have hG02 : gramPol g p q₀ 0 2 = q₀ * (q₀ * f₂ p q₀) := by
    simp [gramPol, gramS, symIdx, hf2_def, Matrix.mul_apply, Matrix.diagonal_apply]
    field_simp [hq₀.ne']
  have hG12 : gramPol g p q₀ 1 2 = (p * q₀) * ((p * q₀) * k p q₀) := by
    simp [gramPol, gramS, symIdx, hk_def, Matrix.mul_apply, Matrix.diagonal_apply]
    field_simp [hp.ne', hq₀.ne']
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change l * |f₁ p q₀| ≤ C_b * l ^ (-2 - (1 / 2 : ℝ))
    calc l * |f₁ p q₀| ≤ l * (C_odd * l ^ (-(5 / 2 : ℝ) - 1)) := mul_le_mul_of_nonneg_left hf1 hl_pos.le
      _ = C_odd * (l * l ^ (-(5 / 2 : ℝ) - 1)) := by ring
      _ = C_odd * l ^ (-2 - (1 / 2 : ℝ)) := by rw [hpow1]
      _ ≤ C_b * l ^ (-2 - (1 / 2 : ℝ)) := mul_le_mul_of_nonneg_right hC_le (Real.rpow_nonneg hl_pos.le _)
  · change l * |f₂ p q₀| ≤ C_b * l ^ (-2 - (1 / 2 : ℝ))
    calc l * |f₂ p q₀| ≤ l * (C_odd * l ^ (-(5 / 2 : ℝ) - 1)) := mul_le_mul_of_nonneg_left hf2 hl_pos.le
      _ = C_odd * (l * l ^ (-(5 / 2 : ℝ) - 1)) := by ring
      _ = C_odd * l ^ (-2 - (1 / 2 : ℝ)) := by rw [hpow1]
      _ ≤ C_b * l ^ (-2 - (1 / 2 : ℝ)) := mul_le_mul_of_nonneg_right hC_le (Real.rpow_nonneg hl_pos.le _)
  · change |p ^ 2 * f₁ p q₀| / l ≤ C_b * l ^ (-2 - (1 / 2 : ℝ))
    rw [abs_mul, abs_of_nonneg (sq_nonneg p), div_le_iff₀ hl_pos]
    calc p ^ 2 * |f₁ p q₀| ≤ l ^ 2 * (C_odd * l ^ (-(5 / 2 : ℝ) - 1)) :=
          mul_le_mul hp2_le hf1 (abs_nonneg _) (sq_nonneg l)
      _ = C_odd * (l ^ 2 * l ^ (-(5 / 2 : ℝ) - 1)) := by ring
      _ = C_odd * l ^ (-2 - (1 / 2 : ℝ)) * l := by rw [hpow2]; ring
      _ ≤ C_b * l ^ (-2 - (1 / 2 : ℝ)) * l :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC_le (Real.rpow_nonneg hl_pos.le _)) hl_pos.le
  · change |q₀ ^ 2 * f₂ p q₀| / l ≤ C_b * l ^ (-2 - (1 / 2 : ℝ))
    rw [abs_mul, abs_of_nonneg (sq_nonneg q₀), div_le_iff₀ hl_pos]
    calc q₀ ^ 2 * |f₂ p q₀| ≤ l ^ 2 * (C_odd * l ^ (-(5 / 2 : ℝ) - 1)) :=
          mul_le_mul hq2_le hf2 (abs_nonneg _) (sq_nonneg l)
      _ = C_odd * (l ^ 2 * l ^ (-(5 / 2 : ℝ) - 1)) := by ring
      _ = C_odd * l ^ (-2 - (1 / 2 : ℝ)) * l := by rw [hpow2]; ring
      _ ≤ C_b * l ^ (-2 - (1 / 2 : ℝ)) * l :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC_le (Real.rpow_nonneg hl_pos.le _)) hl_pos.le
  · change |p ^ 2 * k p q₀| ≤ C_b * l ^ (-2 - (1 / 2 : ℝ))
    rw [abs_mul, abs_of_nonneg (sq_nonneg p)]
    calc p ^ 2 * |k p q₀| ≤ l ^ 2 * (C_odd * l ^ (-(5 / 2 : ℝ) - 2)) :=
          mul_le_mul hp2_le hk_b (abs_nonneg _) (sq_nonneg l)
      _ = C_odd * (l ^ 2 * l ^ (-(5 / 2 : ℝ) - 2)) := by ring
      _ = C_odd * l ^ (-2 - (1 / 2 : ℝ)) := by rw [hpow3]
      _ ≤ C_b * l ^ (-2 - (1 / 2 : ℝ)) := mul_le_mul_of_nonneg_right hC_le (Real.rpow_nonneg hl_pos.le _)
  · change |q₀ ^ 2 * k p q₀| ≤ C_b * l ^ (-2 - (1 / 2 : ℝ))
    rw [abs_mul, abs_of_nonneg (sq_nonneg q₀)]
    calc q₀ ^ 2 * |k p q₀| ≤ l ^ 2 * (C_odd * l ^ (-(5 / 2 : ℝ) - 2)) :=
          mul_le_mul hq2_le hk_b (abs_nonneg _) (sq_nonneg l)
      _ = C_odd * (l ^ 2 * l ^ (-(5 / 2 : ℝ) - 2)) := by ring
      _ = C_odd * l ^ (-2 - (1 / 2 : ℝ)) := by rw [hpow3]
      _ ≤ C_b * l ^ (-2 - (1 / 2 : ℝ)) := mul_le_mul_of_nonneg_right hC_le (Real.rpow_nonneg hl_pos.le _)
  · rw [hG01, abs_mul, abs_mul, abs_of_pos hp, mul_div_cancel_left₀ _ hp.ne']
    calc p * |f₁ p q₀| ≤ l * (C_odd * l ^ (-(5 / 2 : ℝ) - 1)) := mul_le_mul hp_le hf1 (abs_nonneg _) hl_pos.le
      _ = C_odd * l ^ (-2 - (1 / 2 : ℝ)) := by rw [← hpow1]; ring
      _ ≤ C_b * l ^ (-2 - (1 / 2 : ℝ)) := mul_le_mul_of_nonneg_right hC_le (Real.rpow_nonneg hl_pos.le _)
  · rw [hG02, abs_mul, abs_mul, abs_of_pos hq₀, mul_div_cancel_left₀ _ hq₀.ne']
    calc q₀ * |f₂ p q₀| ≤ l * (C_odd * l ^ (-(5 / 2 : ℝ) - 1)) := mul_le_mul hq_le hf2 (abs_nonneg _) hl_pos.le
      _ = C_odd * l ^ (-2 - (1 / 2 : ℝ)) := by rw [← hpow1]; ring
      _ ≤ C_b * l ^ (-2 - (1 / 2 : ℝ)) := mul_le_mul_of_nonneg_right hC_le (Real.rpow_nonneg hl_pos.le _)
  · rw [hG12, abs_mul (p * q₀), abs_mul (p * q₀), abs_of_pos (mul_pos hp hq₀), mul_div_cancel_left₀ _ (mul_pos hp hq₀).ne']
    calc p * q₀ * |k p q₀| ≤ l ^ 2 * (C_odd * l ^ (-(5 / 2 : ℝ) - 2)) :=
          mul_le_mul hpq_le hk_b (abs_nonneg _) (sq_nonneg l)
      _ = C_odd * l ^ (-2 - (1 / 2 : ℝ)) := by rw [← hpow3]; ring
      _ ≤ C_b * l ^ (-2 - (1 / 2 : ℝ)) := mul_le_mul_of_nonneg_right hC_le (Real.rpow_nonneg hl_pos.le _)

/-- **Existence of `PolarAsymptoticBridge w` from 4D Stationary Vacuum Decay (Arbitrary `α > 0`)**:
Wires `metricOdd_eq_circularMixed_of_invariant_circular` → `vacuum_circular_mixed_decay_five_halves`
(`β = 5/2`) → `circularMixed_polar_deriv_bounds` → `doubledCoordHyp_of_decay` →
`DoubledCoordHyp.jacobian_and_coord_asymptotic` → `DoubledCoordHyp.exists_far_inverse` →
`cramer_UV_of_gram_deriv` to prove `Nonempty (PolarAsymptoticBridge w)` with zero remaining
elliptic-regularity or falloff-threshold gap. -/
theorem exists_polarAsymptoticBridge_of_vacuum_vec4
    {w : Weyl} {S : Finset ℝ} (hchart : w.Chart S)
    {g : Vec4 → Mat5} {x_pol : ℝ → ℝ → ℝ} {R₀ α : ℝ}
    (_hR₀ : 0 < R₀) (hα : 0 < α)
    (hdec : ∀ i j : Fin 5, DecayInf (fun Z => g Z i j - mink5 i j) R₀ α)
    (hsymm : ∀ Z ∈ ext4 R₀, (g Z)ᵀ = g Z)
    (hinv : ∀ θ₁ θ₂, ∀ Z ∈ ext4 R₀, orthPull (blockRot θ₁ θ₂) g Z = g Z)
    (hcirc : ∀ p q₀ : ℝ, 0 ≤ p → 0 ≤ q₀ → R₀ < rad2 p q₀ →
      ∀ i ∈ ({0, 2, 4} : Finset (Fin 5)), ∀ j ∈ ({1, 3} : Finset (Fin 5)),
        g (sliceVec p q₀) i j = 0)
    (hvac : ∀ Z ∈ ext4 R₀, ricci5 g Z = 0)
    (hx_dp : ∀ p q₀ : ℝ, 0 < p → 0 < q₀ → R₀ < rad2 p q₀ →
      HasDerivAt (fun s => x_pol s q₀)
        (-(baseQ11 g p q₀ * deriv (fun t => areaPol g p t) q₀ -
            baseQ12 g p q₀ * deriv (fun s => areaPol g s q₀) p) /
          Real.sqrt (baseQ11 g p q₀ * baseQ22 g p q₀ - (baseQ12 g p q₀) ^ 2)) p)
    (hx_dq : ∀ p q₀ : ℝ, 0 < p → 0 < q₀ → R₀ < rad2 p q₀ →
      HasDerivAt (fun t => x_pol p t)
        ((baseQ22 g p q₀ * deriv (fun s => areaPol g s q₀) p -
            baseQ12 g p q₀ * deriv (fun t => areaPol g p t) q₀) /
          Real.sqrt (baseQ11 g p q₀ * baseQ22 g p q₀ - (baseQ12 g p q₀) ^ 2)) q₀)
    (hg_match : ∀ p q₀ : ℝ, 0 < p → 0 < q₀ → R₀ < rad2 p q₀ →
      w.g (areaPol g p q₀, x_pol p q₀) = gramPol g p q₀)
    (haxis_cont : ∀ x : ℝ, (∑ s ∈ S, |s|) < |x| → ContinuousAt w.g (0, x)) :
    Nonempty (PolarAsymptoticBridge w) := by
  let R₀' : ℝ := max R₀ 1
  have hR₀'_ge1 : 1 ≤ R₀' := le_max_right _ _
  have hR₀'_ge : R₀ ≤ R₀' := le_max_left _ _
  have hdec' : ∀ i j : Fin 5, DecayInf (fun Z => g Z i j - mink5 i j) R₀' α :=
    fun i j => (hdec i j).mono_R hR₀'_ge
  have hsymm' : ∀ Z ∈ ext4 R₀', (g Z)ᵀ = g Z := fun Z hZ => hsymm Z (lt_of_le_of_lt hR₀'_ge hZ)
  have hinv' : ∀ θ₁ θ₂, ∀ Z ∈ ext4 R₀', orthPull (blockRot θ₁ θ₂) g Z = g Z :=
    fun θ₁ θ₂ Z hZ => hinv θ₁ θ₂ Z (lt_of_le_of_lt hR₀'_ge hZ)
  have hcirc' : ∀ p q₀ : ℝ, 0 ≤ p → 0 ≤ q₀ → R₀' < rad2 p q₀ →
      ∀ i ∈ ({0, 2, 4} : Finset (Fin 5)), ∀ j ∈ ({1, 3} : Finset (Fin 5)),
        g (sliceVec p q₀) i j = 0 :=
    fun p q₀ hp hq hl => hcirc p q₀ hp hq (lt_of_le_of_lt hR₀'_ge hl)
  have hvac' : ∀ Z ∈ ext4 R₀', ricci5 g Z = 0 := fun Z hZ => hvac Z (lt_of_le_of_lt hR₀'_ge hZ)
  let f₁ : ℝ → ℝ → ℝ := fun p q₀ => g (sliceVec p q₀) 0 2 / p
  let f₂ : ℝ → ℝ → ℝ := fun p q₀ => g (sliceVec p q₀) 0 4 / q₀
  let k : ℝ → ℝ → ℝ := fun p q₀ => g (sliceVec p q₀) 2 4 / (p * q₀)
  have hodd_eq : ∀ Z ∈ ext4 R₀', metricOdd g Z = circularMixed f₁ f₂ k Z :=
    metricOdd_eq_circularMixed_of_invariant_circular hsymm' hinv' hcirc'
  -- Step 1: Unconditional vacuum elliptic bootstrap to `β = 5/2` and polar derivative bounds.
  obtain ⟨R_odd, hR_odd_ge, hodd_dec⟩ :=
    vacuum_circular_mixed_decay_five_halves hR₀'_ge1 hα hdec' hodd_eq hvac'
  have hcm_dec : ∀ i j : Fin 5, DecayInf (fun Z => circularMixed f₁ f₂ k Z i j) R_odd (5 / 2) :=
    fun i j => (hodd_dec i j).congr_open fun Z hZ =>
      congrFun (congrFun (hodd_eq Z (lt_of_le_of_lt hR_odd_ge hZ)) i) j
  obtain ⟨C_odd, hC_odd_nn, hpol_bd⟩ := circularMixed_polar_deriv_bounds hcm_dec
  -- Step 2: Discharge `DoubledCoordHyp`, Jacobian asymptotics, and Banach far-field inversion.
  obtain ⟨R_H, hR_H_ge, H, hHy, hHx, hF_diff0⟩ := doubledCoordHyp_of_decay hR₀'_ge1 hα hdec' hinv'
    (fun p q₀ hp hq hl => hx_dp p q₀ hp hq (lt_of_le_of_lt hR₀'_ge hl))
    (fun p q₀ hp hq hl => hx_dq p q₀ hp hq (lt_of_le_of_lt hR₀'_ge hl))
  have hF_diff : ∀ p q₀ : ℝ, 0 < p → 0 < q₀ → R_H < rad2 p q₀ →
      HasFDerivAt (fun pq : ℝ × ℝ => (H.y pq.1 pq.2, H.x pq.1 pq.2))
        (lin2 (H.dy_dp p q₀) (H.dy_dq p q₀) (H.dx_dp p q₀) (H.dx_dq p q₀)) (p, q₀) := by
    intro p q₀ hp hq hl
    simpa only [hHy, hHx, lin2] using hF_diff0 p q₀ hp hq hl
  obtain ⟨R₁, hR₁_ge, C₁, _, C₂, _, hjac⟩ := H.jacobian_and_coord_asymptotic
  let R_min : ℝ := max (max R_odd R₁) ((max C₁ 1) ^ (1 / α)) + 1
  have hRmin_gt_odd : R_odd < R_min := by
    have h1 : R_odd ≤ max (max R_odd R₁) ((max C₁ 1) ^ (1 / α)) :=
      le_trans (le_max_left _ _) (le_max_left _ _)
    linarith only [h1]
  have hRmin_gt_R1 : R₁ < R_min := by
    have h1 : R₁ ≤ max (max R_odd R₁) ((max C₁ 1) ^ (1 / α)) :=
      le_trans (le_max_right _ _) (le_max_left _ _)
    linarith only [h1]
  have hRmin_gt_pow : (max C₁ 1) ^ (1 / α) < R_min := by
    have h1 : (max C₁ 1) ^ (1 / α) ≤ max (max R_odd R₁) ((max C₁ 1) ^ (1 / α)) := le_max_right _ _
    linarith only [h1]
  have hRmin_ge1 : 1 ≤ R_min := by
    have h1 : 1 ≤ R_odd := le_trans hR₀'_ge1 hR_odd_ge
    linarith only [h1, hRmin_gt_odd]
  have hC1_small : ∀ l : ℝ, R_min < l → C₁ * l ^ (-α) ≤ 1 := fun l hl => by
    have hl_pos : 0 < l := lt_of_lt_of_le zero_lt_one (le_trans hRmin_ge1 hl.le)
    have hC1_max_pos : 0 < max C₁ 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hle : (max C₁ 1) ^ (1 / α) ≤ l := (lt_trans hRmin_gt_pow hl).le
    have hpow : max C₁ 1 ≤ l ^ α := by
      have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hC1_max_pos.le _) hle hα.le
      rw [← Real.rpow_mul hC1_max_pos.le, one_div_mul_cancel hα.ne', Real.rpow_one] at h1
      exact h1
    rw [Real.rpow_neg hl_pos.le, ← div_eq_mul_inv, div_le_one (Real.rpow_pos_of_pos hl_pos α)]
    exact le_trans (le_max_left _ _) hpow
  obtain ⟨R_W0, hRW0_ge1, hinv_far⟩ := H.exists_far_inverse hF_diff R_min
  let R_W : ℝ := max R_W0 ((∑ s ∈ S, |s|) + 1)
  have hRW_ge1 : 1 ≤ R_W := le_trans hRW0_ge1 (le_max_left _ _)
  have hRW_ge0 : R_W0 ≤ R_W := le_max_left _ _
  have hRW_gt_S : ∑ s ∈ S, |s| < R_W := by
    have h1 : (∑ s ∈ S, |s|) + 1 ≤ R_W := le_max_right _ _
    linarith only [h1]
  -- Step 3: Extract 0th and 1st derivative decay constants for diagonal Killing entries `0, 2, 4`.
  obtain ⟨c00_0, _, hc00_0⟩ := (hdec' 0 0).2 []
  obtain ⟨c22_0, _, hc22_0⟩ := (hdec' 2 2).2 []
  obtain ⟨c44_0, _, hc44_0⟩ := (hdec' 4 4).2 []
  obtain ⟨c00_p, _, hc00_p⟩ := (hdec' 0 0).2 [0]
  obtain ⟨c00_q, _, hc00_q⟩ := (hdec' 0 0).2 [2]
  obtain ⟨c22_p, _, hc22_p⟩ := (hdec' 2 2).2 [0]
  obtain ⟨c22_q, _, hc22_q⟩ := (hdec' 2 2).2 [2]
  obtain ⟨c44_p, _, hc44_p⟩ := (hdec' 4 4).2 [0]
  obtain ⟨c44_q, _, hc44_q⟩ := (hdec' 4 4).2 [2]
  let C_diag0 : ℝ := max c00_0 (max c22_0 c44_0)
  let C_diag1 : ℝ := max (max c00_p c00_q) (max (max c22_p c22_q) (max c44_p c44_q))
  have hc00_0_le : c00_0 ≤ C_diag0 := le_max_left _ _
  have hc22_0_le : c22_0 ≤ C_diag0 := le_trans (le_max_left _ _) (le_max_right _ _)
  have hc44_0_le : c44_0 ≤ C_diag0 := le_trans (le_max_right _ _) (le_max_right _ _)
  have hc00_p_le : c00_p ≤ C_diag1 := le_trans (le_max_left _ _) (le_max_left _ _)
  have hc00_q_le : c00_q ≤ C_diag1 := le_trans (le_max_right _ _) (le_max_left _ _)
  have hc22_p_le : c22_p ≤ C_diag1 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)
  have hc22_q_le : c22_q ≤ C_diag1 := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)
  have hc44_p_le : c44_p ≤ C_diag1 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
  have hc44_q_le : c44_q ≤ C_diag1 := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)
  have hdiag0_bd : ∀ i : Fin 3, ∀ Z : Vec4, R₀' < rad4 Z →
      |g Z (symIdx i) (symIdx i) - mink3 i i| ≤ C_diag0 * (rad4 Z) ^ (-α) := by
    intro i Z hZ
    have hrad_nn : 0 ≤ (rad4 Z) ^ (-α) :=
      Real.rpow_nonneg (lt_trans (by linarith only [hR₀'_ge1]) hZ).le _
    fin_cases i
    · have h := hc00_0 Z hZ
      simp only [partialIter, List.length_nil, Nat.cast_zero, sub_zero, mink5_apply] at h
      exact h.trans (mul_le_mul_of_nonneg_right hc00_0_le hrad_nn)
    · have h := hc22_0 Z hZ
      simp only [partialIter, List.length_nil, Nat.cast_zero, sub_zero, mink5_apply] at h
      exact h.trans (mul_le_mul_of_nonneg_right hc22_0_le hrad_nn)
    · have h := hc44_0 Z hZ
      simp only [partialIter, List.length_nil, Nat.cast_zero, sub_zero, mink5_apply] at h
      exact h.trans (mul_le_mul_of_nonneg_right hc44_0_le hrad_nn)
  have hD4_sub_const : ∀ (m : Fin 4) (r : Fin 5) (Z : Vec4), R₀' < rad4 Z →
      D4 m (fun W => g W r r) Z = D4 m (fun W => g W r r - mink5 r r) Z := fun m r Z hZ => by
    have hdiff : DifferentiableAt ℝ (fun W => g W r r - mink5 r r) Z :=
      ((hdec' r r).1.differentiableOn (by simp) Z hZ).differentiableAt ((isOpen_ext4 R₀').mem_nhds hZ)
    have heq : (fun W => g W r r) = fun W => (g W r r - mink5 r r) + mink5 r r := by ext W; ring
    rw [heq, D4_add m hdiff (differentiableAt_const _), D4_const, add_zero]
  have hdiag1_bd : ∀ i : Fin 3, ∀ Z : Vec4, R₀' < rad4 Z →
      |D4 0 (fun W => g W (symIdx i) (symIdx i)) Z| ≤ C_diag1 * (rad4 Z) ^ (-α - 1) ∧
      |D4 2 (fun W => g W (symIdx i) (symIdx i)) Z| ≤ C_diag1 * (rad4 Z) ^ (-α - 1) := by
    intro i Z hZ
    have hrad_nn : 0 ≤ (rad4 Z) ^ (-α - 1) :=
      Real.rpow_nonneg (lt_trans (by linarith only [hR₀'_ge1]) hZ).le _
    rw [hD4_sub_const 0 _ Z hZ, hD4_sub_const 2 _ Z hZ]
    fin_cases i
    · have hp := hc00_p Z hZ; have hq := hc00_q Z hZ
      simp only [partialIter, List.length_singleton, Nat.cast_one] at hp hq
      exact ⟨hp.trans (mul_le_mul_of_nonneg_right hc00_p_le hrad_nn),
             hq.trans (mul_le_mul_of_nonneg_right hc00_q_le hrad_nn)⟩
    · have hp := hc22_p Z hZ; have hq := hc22_q Z hZ
      simp only [partialIter, List.length_singleton, Nat.cast_one] at hp hq
      exact ⟨hp.trans (mul_le_mul_of_nonneg_right hc22_p_le hrad_nn),
             hq.trans (mul_le_mul_of_nonneg_right hc22_q_le hrad_nn)⟩
    · have hp := hc44_p Z hZ; have hq := hc44_q Z hZ
      simp only [partialIter, List.length_singleton, Nat.cast_one] at hp hq
      exact ⟨hp.trans (mul_le_mul_of_nonneg_right hc44_p_le hrad_nn),
             hq.trans (mul_le_mul_of_nonneg_right hc44_q_le hrad_nn)⟩
  -- Step 4: Choose opaque pullback functions `(p_fn, q0_fn)` on `{0 < q.1, R_W < rad 0 q}`.
  have hpre_ex : ∀ q : Plane, ∃ p q₀ : ℝ,
      0 < q.1 → R_W < rad 0 q →
      0 < p ∧ 0 < q₀ ∧ max R_min R_H < rad2 p q₀ ∧ H.y p q₀ = q.1 ∧ H.x p q₀ = q.2 := by
    intro q
    by_cases h : 0 < q.1 ∧ R_W < rad 0 q
    · obtain ⟨p, q₀, hspec⟩ := hinv_far q h.1 (lt_of_le_of_lt hRW_ge0 h.2)
      exact ⟨p, q₀, fun _ _ => hspec⟩
    · exact ⟨1, 1, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose p_fn q0_fn hpre using hpre_ex
  let dMp_fn : Plane → Matrix (Fin 3) (Fin 3) ℝ := fun q =>
    let p := p_fn q; let q₀ := q0_fn q
    let Z'' : Vec4 := ![0, p, 0, q₀]
    let df₁_p := D4 1 (D4 0 (fun W => circularMixed f₁ f₂ k W 0 2)) Z''
    let df₂_p := D4 1 (D4 2 (fun W => circularMixed f₁ f₂ k W 0 4)) Z''
    let dk_p := D4 1 (D4 2 (D4 0 (fun W => circularMixed f₁ f₂ k W 2 4))) Z''
    Matrix.of ![![D4 0 (fun W => g W 0 0) (sliceVec p q₀), df₁_p, df₂_p],
                ![2 * p * f₁ p q₀ + p ^ 2 * df₁_p, D4 0 (fun W => g W 2 2) (sliceVec p q₀),
                  2 * p * k p q₀ + p ^ 2 * dk_p],
                ![q₀ ^ 2 * df₂_p, q₀ ^ 2 * dk_p, D4 0 (fun W => g W 4 4) (sliceVec p q₀)]]
  let dMq_fn : Plane → Matrix (Fin 3) (Fin 3) ℝ := fun q =>
    let p := p_fn q; let q₀ := q0_fn q
    let Z'' : Vec4 := ![0, p, 0, q₀]
    let df₁_q := D4 3 (D4 0 (fun W => circularMixed f₁ f₂ k W 0 2)) Z''
    let df₂_q := D4 3 (D4 2 (fun W => circularMixed f₁ f₂ k W 0 4)) Z''
    let dk_q := D4 3 (D4 2 (D4 0 (fun W => circularMixed f₁ f₂ k W 2 4))) Z''
    Matrix.of ![![D4 2 (fun W => g W 0 0) (sliceVec p q₀), df₁_q, df₂_q],
                ![p ^ 2 * df₁_q, D4 2 (fun W => g W 2 2) (sliceVec p q₀), p ^ 2 * dk_q],
                ![2 * q₀ * f₂ p q₀ + q₀ ^ 2 * df₂_q, 2 * q₀ * k p q₀ + q₀ ^ 2 * dk_q,
                  D4 2 (fun W => g W 4 4) (sliceVec p q₀)]]
  let J_fn : Plane → ℝ := fun q =>
    H.dy_dp (p_fn q) (q0_fn q) * H.dx_dq (p_fn q) (q0_fn q) -
    H.dy_dq (p_fn q) (q0_fn q) * H.dx_dp (p_fn q) (q0_fn q)
  let cu1_fn : Plane → ℝ := fun q => q.1 * (H.dx_dq (p_fn q) (q0_fn q) / J_fn q)
  let cu2_fn : Plane → ℝ := fun q => q.1 * (-H.dx_dp (p_fn q) (q0_fn q) / J_fn q)
  let cv1_fn : Plane → ℝ := fun q => q.1 * (-H.dy_dq (p_fn q) (q0_fn q) / J_fn q)
  let cv2_fn : Plane → ℝ := fun q => q.1 * (H.dy_dp (p_fn q) (q0_fn q) / J_fn q)
  let M_fn : Plane → Matrix (Fin 3) (Fin 3) ℝ := fun q => M_pol g f₁ f₂ k (p_fn q) (q0_fn q)
  let LU_fn : Plane → Matrix (Fin 3) (Fin 3) ℝ := fun q => cu1_fn q • dMp_fn q + cu2_fn q • dMq_fn q
  let LV_fn : Plane → Matrix (Fin 3) (Fin 3) ℝ := fun q => cv1_fn q • dMp_fn q + cv2_fn q • dMq_fn q
  let lamU1_fn : Plane → ℝ := fun q => 2 * cu1_fn q / p_fn q
  let lamU2_fn : Plane → ℝ := fun q => 2 * cu2_fn q / q0_fn q
  let lamV1_fn : Plane → ℝ := fun q => 2 * cv1_fn q / p_fn q
  let lamV2_fn : Plane → ℝ := fun q => 2 * cv2_fn q / q0_fn q
  let α_b : ℝ := min α (1 / 2)
  have hα_b_pos : 0 < α_b := lt_min hα (by norm_num)
  have hα_b_le : α_b ≤ α := min_le_left _ _
  let C_b : ℝ := max (max (max H.C C₂) (max C₁ C_diag0)) (max (4 * C_diag1) (8 * C_odd))
  have hC_b_nn : 0 ≤ C_b := le_trans (by positivity : (0 : ℝ) ≤ 8 * C_odd)
    (le_trans (le_max_right _ _) (le_max_right _ _))
  have h4Cd1_le : 4 * C_diag1 ≤ C_b := le_trans (le_max_left _ _) (le_max_right _ _)
  have h8Codd_le : 8 * C_odd ≤ C_b := le_trans (le_max_right _ _) (le_max_right _ _)
  have hcoeff_bd : ∀ q : Plane, 0 < q.1 → R_W < rad 0 q →
      let l := rad2 (p_fn q) (q0_fn q)
      |cu1_fn q| ≤ 2 * l ∧ |cu2_fn q| ≤ 2 * l ∧ |cv1_fn q| ≤ 2 * l ∧ |cv2_fn q| ≤ 2 * l := by
    intro q hq1 hqfar
    obtain ⟨hp, hq₀, hl_max, hy_eq, _⟩ := hpre q hq1 hqfar
    have hl_gt_min : R_min < rad2 (p_fn q) (q0_fn q) := lt_of_le_of_lt (le_max_left _ _) hl_max
    have hl_gt_R1 : R₁ < rad2 (p_fn q) (q0_fn q) := lt_trans hRmin_gt_R1 hl_gt_min
    have hl_pos : 0 < rad2 (p_fn q) (q0_fn q) := lt_of_lt_of_le zero_lt_one (le_trans hRmin_ge1 hl_gt_min.le)
    obtain ⟨_, _, _, _, _, _, _, hlu1, hlu2, hlv1, hlv2⟩ := hjac (p_fn q) (q0_fn q) hp hq₀ hl_gt_R1
    refine polar_coeff_bounds hp hq₀ hl_pos (hC1_small _ hl_gt_min) ?_ ?_ ?_ ?_
    · convert hlu1 using 2; simp only [cu1_fn, J_fn, hy_eq]; ring
    · convert hlu2 using 2; simp only [cu2_fn, J_fn, hy_eq]; ring
    · convert hlv1 using 2; simp only [cv1_fn, J_fn, hy_eq]; ring
    · convert hlv2 using 2; simp only [cv2_fn, J_fn, hy_eq]; ring
  have hsmooth_far : ∀ q : Plane, 0 ≤ q.1 → R_W < rad 0 q → smoothPoint S q := fun q hq0 hqfar => by
    refine ⟨hq0, fun h0 hmem => ?_⟩
    have hrad_abs : rad 0 q = |q.2| := by simp [rad, h0, Real.sqrt_sq_eq_abs]
    have hle_sum : |q.2| ≤ ∑ s ∈ S, |s| :=
      Finset.single_le_sum (f := fun s => |s|) (fun _ _ => abs_nonneg _) hmem
    linarith only [hqfar, hrad_abs, hle_sum, hRW_gt_S]
  have hUV_eq : ∀ q : Plane, 0 < q.1 → R_W < rad 0 q →
      w.U q = (LU_fn q * diagonal ![1, (p_fn q) ^ 2, (q0_fn q) ^ 2] +
        M_fn q * (diagonal ![0, lamU1_fn q, lamU2_fn q] * diagonal ![1, (p_fn q) ^ 2, (q0_fn q) ^ 2])) * (w.g q)⁻¹ ∧
      w.V q = (LV_fn q * diagonal ![1, (p_fn q) ^ 2, (q0_fn q) ^ 2] +
        M_fn q * (diagonal ![0, lamV1_fn q, lamV2_fn q] * diagonal ![1, (p_fn q) ^ 2, (q0_fn q) ^ 2])) * (w.g q)⁻¹ := by
    intro q hq1 hqfar
    obtain ⟨hp, hq₀, hl_max, hy_at, hx_at⟩ := hpre q hq1 hqfar
    set p := p_fn q; set q₀ := q0_fn q
    have hl_gt_min : R_min < rad2 p q₀ := lt_of_le_of_lt (le_max_left _ _) hl_max
    have hl_gt_odd : R_odd < rad2 p q₀ := lt_trans hRmin_gt_odd hl_gt_min
    have hl_gt_R1 : R₁ < rad2 p q₀ := lt_trans hRmin_gt_R1 hl_gt_min
    have hl_gt_H : R_H < rad2 p q₀ := lt_of_le_of_lt hR₁_ge hl_gt_R1
    have hl_gt_0' : R₀' < rad2 p q₀ := lt_of_le_of_lt hR_H_ge hl_gt_H
    have hZ_mem : sliceVec p q₀ ∈ ext4 R₀' := by show R₀' < rad4 (sliceVec p q₀); rwa [rad4_sliceVec]
    have hJ_pos : 0 < J_fn q := (hjac p q₀ hp hq₀ hl_gt_R1).2.2.2.2.1
    have hF_fd := hF_diff p q₀ hp hq₀ hl_gt_H
    have hline_p : HasDerivAt (fun s : ℝ => (s, q₀)) (1, 0) p :=
      (hasDerivAt_id p).prodMk (hasDerivAt_const p q₀)
    have hline_q : HasDerivAt (fun t : ℝ => (p, t)) (0, 1) q₀ :=
      (hasDerivAt_const q₀ p).prodMk (hasDerivAt_id q₀)
    have hFp := hF_fd.comp_hasDerivAt p hline_p
    have hFq := hF_fd.comp_hasDerivAt q₀ hline_q
    have hy_dp : HasDerivAt (fun s => H.y s q₀) (H.dy_dp p q₀) p := by
      have h := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt p hFp
      simpa [lin2_apply, Function.comp_def] using h
    have hx_dp_d : HasDerivAt (fun s => H.x s q₀) (H.dx_dp p q₀) p := by
      have h := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt p hFp
      simpa [lin2_apply, Function.comp_def] using h
    have hy_dq : HasDerivAt (fun t => H.y p t) (H.dy_dq p q₀) q₀ := by
      have h := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt q₀ hFq
      simpa [lin2_apply, Function.comp_def] using h
    have hx_dq_d : HasDerivAt (fun t => H.x p t) (H.dx_dq p q₀) q₀ := by
      have h := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt q₀ hFq
      simpa [lin2_apply, Function.comp_def] using h
    have hdiag_der : ∀ r : Fin 5,
        HasDerivAt (fun s => g (sliceVec s q₀) r r) (D4 0 (fun W => g W r r) (sliceVec p q₀)) p ∧
        HasDerivAt (fun t => g (sliceVec p t) r r) (D4 2 (fun W => g W r r) (sliceVec p q₀)) q₀ := fun r => by
      have hcd : ContDiffOn ℝ ∞ (fun W => g W r r) (ext4 R₀') := by
        have h1 := (hdec' r r).1.add (contDiffOn_const (c := mink5 r r))
        have heq : (fun W => (g W r r - mink5 r r) + mink5 r r) = fun W => g W r r := by ext W; ring
        rwa [heq] at h1
      have hdiff : DifferentiableAt ℝ (fun W => g W r r) (sliceVec p q₀) :=
        (hcd.differentiableOn (by simp) _ hZ_mem).differentiableAt ((isOpen_ext4 R₀').mem_nhds hZ_mem)
      have hlp : HasDerivAt (fun s : ℝ => sliceVec s q₀) (e4 0) p := by
        have h1 : (fun s : ℝ => sliceVec s q₀) = fun s => sliceVec p q₀ + (s - p) • e4 0 := by
          ext s i; fin_cases i <;> simp [sliceVec, e4]
        rw [h1]; simpa using ((hasDerivAt_id p).sub_const p).smul_const (e4 0) |>.const_add (sliceVec p q₀)
      have hlq : HasDerivAt (fun t : ℝ => sliceVec p t) (e4 2) q₀ := by
        have h1 : (fun t : ℝ => sliceVec p t) = fun t => sliceVec p q₀ + (t - q₀) • e4 2 := by
          ext t i; fin_cases i <;> simp [sliceVec, e4]
        rw [h1]; simpa using ((hasDerivAt_id q₀).sub_const q₀).smul_const (e4 2) |>.const_add (sliceVec p q₀)
      exact ⟨by simpa [D4, Function.comp_def] using hdiff.hasFDerivAt.comp_hasDerivAt p hlp,
             by simpa [D4, Function.comp_def] using hdiff.hasFDerivAt.comp_hasDerivAt q₀ hlq⟩
    obtain ⟨hf1_p, hf1_q, hf2_p, hf2_q, hk_p, hk_q, _⟩ := hpol_bd p q₀ hp hq₀ hl_gt_odd
    have hM_der := M_pol_mul_diag_hasDerivAt
      (hdiag_der 0).1 (hdiag_der 2).1 (hdiag_der 4).1
      (hdiag_der 0).2 (hdiag_der 2).2 (hdiag_der 4).2
      hf1_p hf1_q hf2_p hf2_q hk_p hk_q
    have hopen_p : IsOpen {s : ℝ | 0 < s ∧ R₀' < rad2 s q₀} :=
      (isOpen_lt continuous_const continuous_id).inter
        (isOpen_lt continuous_const (((continuous_id.pow 2).add continuous_const).sqrt))
    have hopen_q : IsOpen {t : ℝ | 0 < t ∧ R₀' < rad2 p t} :=
      (isOpen_lt continuous_const continuous_id).inter
        (isOpen_lt continuous_const ((continuous_const.add (continuous_id.pow 2)).sqrt))
    have hg_p : ∀ i j : Fin 3, HasDerivAt (fun s => w.g (H.y s q₀, H.x s q₀) i j)
        ((dMp_fn q * diagonal ![1, p ^ 2, q₀ ^ 2] + M_fn q * diagonal ![0, 2 * p, 0]) i j) p := fun i j => by
      refine (hM_der.1 i j).congr_of_eventuallyEq ?_
      filter_upwards [hopen_p.mem_nhds ⟨hp, hl_gt_0'⟩] with s hs
      have hs0 : R₀ < rad2 s q₀ := lt_of_le_of_lt hR₀'_ge hs.2
      have hZs : sliceVec s q₀ ∈ ext4 R₀' := by show R₀' < rad4 (sliceVec s q₀); rw [rad4_sliceVec]; exact hs.2
      rw [hHy, hHx, hg_match s q₀ hs.1 hq₀ hs0, gramPol_eq_M_pol_mul_diag hs.1 hq₀ (hsymm' _ hZs)]
    have hg_q : ∀ i j : Fin 3, HasDerivAt (fun t => w.g (H.y p t, H.x p t) i j)
        ((dMq_fn q * diagonal ![1, p ^ 2, q₀ ^ 2] + M_fn q * diagonal ![0, 0, 2 * q₀]) i j) q₀ := fun i j => by
      refine (hM_der.2 i j).congr_of_eventuallyEq ?_
      filter_upwards [hopen_q.mem_nhds ⟨hq₀, hl_gt_0'⟩] with t ht
      have ht0 : R₀ < rad2 p t := lt_of_le_of_lt hR₀'_ge ht.2
      have hZt : sliceVec p t ∈ ext4 R₀' := by show R₀' < rad4 (sliceVec p t); rw [rad4_sliceVec]; exact ht.2
      rw [hHy, hHx, hg_match p t hp ht.1 ht0, gramPol_eq_M_pol_mul_diag hp ht.1 (hsymm' _ hZt)]
    exact cramer_UV_of_gram_deriv hq1 (hchart.area q hq1) (hchart.gram q hq1)
      hp hq₀ hJ_pos hy_at hx_at hy_dp hy_dq hx_dp_d hx_dq_d hg_p hg_q
  have hL_bds : ∀ q : Plane, 0 < q.1 → R_W < rad 0 q →
      ∀ c1 c2 : ℝ, |c1| ≤ 2 * rad2 (p_fn q) (q0_fn q) → |c2| ≤ 2 * rad2 (p_fn q) (q0_fn q) →
      let l := rad2 (p_fn q) (q0_fn q)
      let Lmat := c1 • dMp_fn q + c2 • dMq_fn q
      (∀ i : Fin 3, |Lmat i i| ≤ C_b * l ^ (-α_b)) ∧
      l * |Lmat 0 1| ≤ C_b * l ^ (-2 - (1 / 2 : ℝ)) ∧
      l * |Lmat 0 2| ≤ C_b * l ^ (-2 - (1 / 2 : ℝ)) ∧
      |Lmat 1 0| / l ≤ C_b * l ^ (-2 - (1 / 2 : ℝ)) ∧
      |Lmat 2 0| / l ≤ C_b * l ^ (-2 - (1 / 2 : ℝ)) ∧
      |Lmat 1 2| ≤ C_b * l ^ (-2 - (1 / 2 : ℝ)) ∧
      |Lmat 2 1| ≤ C_b * l ^ (-2 - (1 / 2 : ℝ)) := by
    intro q hq1 hqfar c1 c2 hc1 hc2
    obtain ⟨hp, hq₀, hl_max, _, _⟩ := hpre q hq1 hqfar
    have hl_gt_min : R_min < rad2 (p_fn q) (q0_fn q) := lt_of_le_of_lt (le_max_left _ _) hl_max
    have hl_gt_odd : R_odd < rad2 (p_fn q) (q0_fn q) := lt_trans hRmin_gt_odd hl_gt_min
    have hl_gt_0' : R₀' < rad2 (p_fn q) (q0_fn q) := lt_of_le_of_lt hR_odd_ge hl_gt_odd
    have hl_ge1 : 1 ≤ rad2 (p_fn q) (q0_fn q) := le_trans hRmin_ge1 hl_gt_min.le
    have hZ_gt : R₀' < rad4 (sliceVec (p_fn q) (q0_fn q)) := by rw [rad4_sliceVec]; exact hl_gt_0'
    have hd0 := hdiag1_bd 0 (sliceVec (p_fn q) (q0_fn q)) hZ_gt
    have hd1 := hdiag1_bd 1 (sliceVec (p_fn q) (q0_fn q)) hZ_gt
    have hd2 := hdiag1_bd 2 (sliceVec (p_fn q) (q0_fn q)) hZ_gt
    rw [rad4_sliceVec] at hd0 hd1 hd2
    obtain ⟨_, _, _, _, _, _, hf1_b, hdf1p_b, hdf1q_b, hf2_b, hdf2p_b, hdf2q_b, hk_b, hdkp_b, hdkq_b⟩ :=
      hpol_bd (p_fn q) (q0_fn q) hp hq₀ hl_gt_odd
    exact Lmat_bounds_of_polar_deriv hp hq₀ hl_ge1 hα_b_le hC_odd_nn hC_b_nn h4Cd1_le h8Codd_le
      hc1 hc2 hd0.1 hd1.1 hd2.1 hd0.2 hd1.2 hd2.2
      hf1_b hdf1p_b hdf1q_b hf2_b hdf2p_b hdf2q_b hk_b hdkp_b hdkq_b
  have hMS_bds : ∀ q : Plane, 0 < q.1 → R_W < rad 0 q →
      let l := rad2 (p_fn q) (q0_fn q)
      l * |M_fn q 0 1| ≤ C_b * l ^ (-2 - (1 / 2 : ℝ)) ∧
      l * |M_fn q 0 2| ≤ C_b * l ^ (-2 - (1 / 2 : ℝ)) ∧
      |M_fn q 1 0| / l ≤ C_b * l ^ (-2 - (1 / 2 : ℝ)) ∧
      |M_fn q 2 0| / l ≤ C_b * l ^ (-2 - (1 / 2 : ℝ)) ∧
      |M_fn q 1 2| ≤ C_b * l ^ (-2 - (1 / 2 : ℝ)) ∧
      |M_fn q 2 1| ≤ C_b * l ^ (-2 - (1 / 2 : ℝ)) ∧
      |w.g q 0 1| / p_fn q ≤ C_b * l ^ (-2 - (1 / 2 : ℝ)) ∧
      |w.g q 0 2| / q0_fn q ≤ C_b * l ^ (-2 - (1 / 2 : ℝ)) ∧
      |w.g q 1 2| / (p_fn q * q0_fn q) ≤ C_b * l ^ (-2 - (1 / 2 : ℝ)) := by
    intro q hq1 hqfar
    obtain ⟨hp, hq₀, hl_max, hy_at, hx_at⟩ := hpre q hq1 hqfar
    have hl_gt_odd : R_odd < rad2 (p_fn q) (q0_fn q) := lt_trans hRmin_gt_odd (lt_of_le_of_lt (le_max_left _ _) hl_max)
    have hl_gt_0 : R₀ < rad2 (p_fn q) (q0_fn q) := lt_of_le_of_lt (le_trans hR₀'_ge hR_odd_ge) hl_gt_odd
    have hl_pos : 0 < rad2 (p_fn q) (q0_fn q) := lt_of_lt_of_le zero_lt_one (le_trans (le_trans hR₀'_ge1 hR_odd_ge) hl_gt_odd.le)
    obtain ⟨_, _, _, _, _, _, hf1, _, _, hf2, _, _, hk_b, _⟩ := hpol_bd (p_fn q) (q0_fn q) hp hq₀ hl_gt_odd
    have hC_le : C_odd ≤ C_b := le_trans (by linarith only [hC_odd_nn] : C_odd ≤ 8 * C_odd) h8Codd_le
    have hq_eq : q = (areaPol g (p_fn q) (q0_fn q), x_pol (p_fn q) (q0_fn q)) := by
      apply Prod.ext <;> [exact (hHy ▸ hy_at).symm; exact (hHx ▸ hx_at).symm]
    have hwg : w.g q = gramPol g (p_fn q) (q0_fn q) := by
      conv_lhs => rw [hq_eq]
      exact hg_match (p_fn q) (q0_fn q) hp hq₀ hl_gt_0
    rw [hwg]
    exact polar_MS_bounds hp hq₀ hl_pos hC_le rfl rfl rfl hf1 hf2 hk_b
  exact ⟨
    { R₀ := R_W
      α := α_b
      ε := 1 / 2
      C := C_b
      hR₀ := hRW_ge1
      hα := hα_b_pos
      hε := by norm_num
      hC := hC_b_nn
      g_cont := fun q hq => by
        rcases eq_or_lt_of_le hq.1 with h0 | hpos
        · have hrad : rad 0 q = |q.2| := by simp [rad, ← h0, Real.sqrt_sq_eq_abs]
          have hq_eq : q = (0, q.2) := Prod.ext h0.symm rfl
          rw [hq_eq]
          exact (haxis_cont q.2 (by linarith only [hq.2, hrad, hRW_gt_S])).continuousWithinAt
        · exact (hchart.gram q hpos).continuousAt.continuousWithinAt
      U_cont := fun q hq => (hchart.Ujet q (hsmooth_far q hq.1 hq.2)).continuousAt.continuousWithinAt
      V_cont := fun q hq => (hchart.Vjet q (hsmooth_far q hq.1 hq.2)).continuousAt.continuousWithinAt
      p := p_fn
      q₀ := q0_fn
      p_pos := fun q hq1 hqfar => (hpre q hq1 hqfar).1
      q₀_pos := fun q hq1 hqfar => (hpre q hq1 hqfar).2.1
      l_ge_one := fun q hq1 hqfar =>
        le_trans hRmin_ge1 (lt_of_le_of_lt (le_max_left _ _) (hpre q hq1 hqfar).2.2.1).le
      y_asymp := fun q hq1 hqfar => by
        obtain ⟨hp, hq₀, hl_max, hy_at, _⟩ := hpre q hq1 hqfar
        set p := p_fn q; set q₀ := q0_fn q; set l := rad2 p q₀
        have hl_gt_H : R_H < l := lt_of_le_of_lt (le_max_right _ _) hl_max
        have hl_ge1 : 1 ≤ l := le_trans H.hR₀ hl_gt_H.le
        have hl_pos : 0 < l := lt_of_lt_of_le zero_lt_one hl_ge1
        have hl_sq : l ^ 2 = p ^ 2 + q₀ ^ 2 := Real.sq_sqrt (by positivity)
        have h2pq_le : 2 * p * q₀ ≤ l ^ 2 := by nlinarith only [hl_sq, sq_nonneg (p - q₀)]
        have hy_eq := H.y_eq p q₀ hp hq₀ hl_gt_H
        have hr_bd := H.r_bd p q₀ hp hq₀ hl_gt_H
        have hsub : q.1 - 2 * p * q₀ = 2 * p * q₀ * H.r p q₀ := by linarith only [hy_at, hy_eq]
        rw [hsub, abs_mul, abs_of_pos (by positivity : 0 < 2 * p * q₀)]
        have hpow : l ^ 2 * l ^ (-α) = l ^ (2 - α) := by
          rw [← Real.rpow_two l, ← Real.rpow_add hl_pos, ← sub_eq_add_neg]
        have hle_exp : l ^ (2 - α) ≤ l ^ (2 - α_b) :=
          Real.rpow_le_rpow_of_exponent_le hl_ge1 (by linarith only [hα_b_le])
        have hHC_le : H.C ≤ C_b := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)
        calc 2 * p * q₀ * |H.r p q₀| ≤ l ^ 2 * (H.C * l ^ (-α)) :=
              mul_le_mul h2pq_le hr_bd (abs_nonneg _) (sq_nonneg l)
          _ = H.C * (l ^ 2 * l ^ (-α)) := by ring
          _ = H.C * l ^ (2 - α) := by rw [hpow]
          _ ≤ C_b * l ^ (2 - α_b) := mul_le_mul hHC_le hle_exp (Real.rpow_nonneg hl_pos.le _) hC_b_nn
      x_asymp := fun q hq1 hqfar => by
        obtain ⟨hp, hq₀, hl_max, _, hx_at⟩ := hpre q hq1 hqfar
        have hl_gt_R1 : R₁ < rad2 (p_fn q) (q0_fn q) :=
          lt_trans hRmin_gt_R1 (lt_of_le_of_lt (le_max_left _ _) hl_max)
        have hx_bd := (hjac (p_fn q) (q0_fn q) hp hq₀ hl_gt_R1).2.2.2.2.2.2.1
        rw [← hx_at]
        have hC2_le : C₂ ≤ C_b := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)
        exact hx_bd.trans (mul_le_mul_of_nonneg_right hC2_le
          (Real.rpow_nonneg (lt_of_lt_of_le zero_lt_one (le_trans hRmin_ge1
            (lt_of_le_of_lt (le_max_left _ _) hl_max).le)).le _))
      M := M_fn
      LU_M := LU_fn
      LV_M := LV_fn
      lamU1 := lamU1_fn
      lamU2 := lamU2_fn
      lamV1 := lamV1_fn
      lamV2 := lamV2_fn
      g_eq := fun q hq1 hqfar => by
        obtain ⟨hp, hq₀, hl_max, hy_at, hx_at⟩ := hpre q hq1 hqfar
        have hl_gt_0' : R₀' < rad2 (p_fn q) (q0_fn q) :=
          lt_of_le_of_lt hR_H_ge (lt_of_le_of_lt (le_max_right _ _) hl_max)
        have hZ : sliceVec (p_fn q) (q0_fn q) ∈ ext4 R₀' := by
          show R₀' < rad4 (sliceVec (p_fn q) (q0_fn q)); rwa [rad4_sliceVec]
        have hq_eq : q = (areaPol g (p_fn q) (q0_fn q), x_pol (p_fn q) (q0_fn q)) := by
          apply Prod.ext <;> [exact (hHy ▸ hy_at).symm; exact (hHx ▸ hx_at).symm]
        conv_lhs => rw [hq_eq]
        rw [hg_match (p_fn q) (q0_fn q) hp hq₀ (lt_of_le_of_lt hR₀'_ge hl_gt_0')]
        exact gramPol_eq_M_pol_mul_diag hp hq₀ (hsymm' _ hZ)
      g_symm := fun q hq1 _ => hchart.symmetry q hq1.le
      U_eq := fun q hq1 hqfar => (hUV_eq q hq1 hqfar).1
      V_eq := fun q hq1 hqfar => (hUV_eq q hq1 hqfar).2
      M_diag := fun q hq1 hqfar i => by
        obtain ⟨_, _, hl_max, _, _⟩ := hpre q hq1 hqfar
        set l := rad2 (p_fn q) (q0_fn q)
        have hl_gt_0' : R₀' < l := lt_of_le_of_lt hR_H_ge (lt_of_le_of_lt (le_max_right _ _) hl_max)
        have hl_ge1 : 1 ≤ l := le_trans hR₀'_ge1 hl_gt_0'.le
        have hZ_gt : R₀' < rad4 (sliceVec (p_fn q) (q0_fn q)) := by rw [rad4_sliceVec]; exact hl_gt_0'
        have hb := hdiag0_bd i (sliceVec (p_fn q) (q0_fn q)) hZ_gt
        rw [rad4_sliceVec] at hb
        have hM_ii : M_fn q i i = g (sliceVec (p_fn q) (q0_fn q)) (symIdx i) (symIdx i) := by
          fin_cases i <;> rfl
        rw [hM_ii]
        have hle_C : C_diag0 ≤ C_b := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)
        have hle_r : l ^ (-α) ≤ l ^ (-α_b) := Real.rpow_le_rpow_of_exponent_le hl_ge1 (neg_le_neg hα_b_le)
        exact hb.trans (mul_le_mul hle_C hle_r (Real.rpow_nonneg (lt_of_lt_of_le zero_lt_one hl_ge1).le _) hC_b_nn)
      M_01 := fun q hq1 hqfar => (hMS_bds q hq1 hqfar).1
      M_02 := fun q hq1 hqfar => (hMS_bds q hq1 hqfar).2.1
      M_10 := fun q hq1 hqfar => (hMS_bds q hq1 hqfar).2.2.1
      M_20 := fun q hq1 hqfar => (hMS_bds q hq1 hqfar).2.2.2.1
      M_12 := fun q hq1 hqfar => (hMS_bds q hq1 hqfar).2.2.2.2.1
      M_21 := fun q hq1 hqfar => (hMS_bds q hq1 hqfar).2.2.2.2.2.1
      S_01 := fun q hq1 hqfar => (hMS_bds q hq1 hqfar).2.2.2.2.2.2.1
      S_02 := fun q hq1 hqfar => (hMS_bds q hq1 hqfar).2.2.2.2.2.2.2.1
      S_12 := fun q hq1 hqfar => (hMS_bds q hq1 hqfar).2.2.2.2.2.2.2.2
      LU_diag := fun q hq1 hqfar =>
        (hL_bds q hq1 hqfar _ _ (hcoeff_bd q hq1 hqfar).1 (hcoeff_bd q hq1 hqfar).2.1).1
      LU_01 := fun q hq1 hqfar =>
        (hL_bds q hq1 hqfar _ _ (hcoeff_bd q hq1 hqfar).1 (hcoeff_bd q hq1 hqfar).2.1).2.1
      LU_02 := fun q hq1 hqfar =>
        (hL_bds q hq1 hqfar _ _ (hcoeff_bd q hq1 hqfar).1 (hcoeff_bd q hq1 hqfar).2.1).2.2.1
      LU_10 := fun q hq1 hqfar =>
        (hL_bds q hq1 hqfar _ _ (hcoeff_bd q hq1 hqfar).1 (hcoeff_bd q hq1 hqfar).2.1).2.2.2.1
      LU_20 := fun q hq1 hqfar =>
        (hL_bds q hq1 hqfar _ _ (hcoeff_bd q hq1 hqfar).1 (hcoeff_bd q hq1 hqfar).2.1).2.2.2.2.1
      LU_12 := fun q hq1 hqfar =>
        (hL_bds q hq1 hqfar _ _ (hcoeff_bd q hq1 hqfar).1 (hcoeff_bd q hq1 hqfar).2.1).2.2.2.2.2.1
      LU_21 := fun q hq1 hqfar =>
        (hL_bds q hq1 hqfar _ _ (hcoeff_bd q hq1 hqfar).1 (hcoeff_bd q hq1 hqfar).2.1).2.2.2.2.2.2
      LV_diag := fun q hq1 hqfar =>
        (hL_bds q hq1 hqfar _ _ (hcoeff_bd q hq1 hqfar).2.2.1 (hcoeff_bd q hq1 hqfar).2.2.2).1
      LV_01 := fun q hq1 hqfar =>
        (hL_bds q hq1 hqfar _ _ (hcoeff_bd q hq1 hqfar).2.2.1 (hcoeff_bd q hq1 hqfar).2.2.2).2.1
      LV_02 := fun q hq1 hqfar =>
        (hL_bds q hq1 hqfar _ _ (hcoeff_bd q hq1 hqfar).2.2.1 (hcoeff_bd q hq1 hqfar).2.2.2).2.2.1
      LV_10 := fun q hq1 hqfar =>
        (hL_bds q hq1 hqfar _ _ (hcoeff_bd q hq1 hqfar).2.2.1 (hcoeff_bd q hq1 hqfar).2.2.2).2.2.2.1
      LV_20 := fun q hq1 hqfar =>
        (hL_bds q hq1 hqfar _ _ (hcoeff_bd q hq1 hqfar).2.2.1 (hcoeff_bd q hq1 hqfar).2.2.2).2.2.2.2.1
      LV_12 := fun q hq1 hqfar =>
        (hL_bds q hq1 hqfar _ _ (hcoeff_bd q hq1 hqfar).2.2.1 (hcoeff_bd q hq1 hqfar).2.2.2).2.2.2.2.2.1
      LV_21 := fun q hq1 hqfar =>
        (hL_bds q hq1 hqfar _ _ (hcoeff_bd q hq1 hqfar).2.2.1 (hcoeff_bd q hq1 hqfar).2.2.2).2.2.2.2.2.2
      lamU1_bd := fun q hq1 hqfar => by
        obtain ⟨hp, hq₀, hl_max, hy_at, _⟩ := hpre q hq1 hqfar
        set l := rad2 (p_fn q) (q0_fn q)
        have hl_gt_R1 : R₁ < l := lt_trans hRmin_gt_R1 (lt_of_le_of_lt (le_max_left _ _) hl_max)
        have hl_ge1 : 1 ≤ l := le_trans hRmin_ge1 (lt_of_le_of_lt (le_max_left _ _) hl_max).le
        obtain ⟨_, _, _, _, _, _, _, hb, _⟩ := hjac (p_fn q) (q0_fn q) hp hq₀ hl_gt_R1
        have hsame : 2 * H.y (p_fn q) (q0_fn q) * (H.dx_dq (p_fn q) (q0_fn q) / J_fn q) / p_fn q = lamU1_fn q := by
          simp only [lamU1_fn, cu1_fn, hy_at]; ring
        rw [hsame] at hb
        have hC1_le : C₁ ≤ C_b := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)
        exact hb.trans (mul_le_mul hC1_le (Real.rpow_le_rpow_of_exponent_le hl_ge1 (neg_le_neg hα_b_le))
          (Real.rpow_nonneg (lt_of_lt_of_le zero_lt_one hl_ge1).le _) hC_b_nn)
      lamU2_bd := fun q hq1 hqfar => by
        obtain ⟨hp, hq₀, hl_max, hy_at, _⟩ := hpre q hq1 hqfar
        set l := rad2 (p_fn q) (q0_fn q)
        have hl_gt_R1 : R₁ < l := lt_trans hRmin_gt_R1 (lt_of_le_of_lt (le_max_left _ _) hl_max)
        have hl_ge1 : 1 ≤ l := le_trans hRmin_ge1 (lt_of_le_of_lt (le_max_left _ _) hl_max).le
        obtain ⟨_, _, _, _, _, _, _, _, hb, _⟩ := hjac (p_fn q) (q0_fn q) hp hq₀ hl_gt_R1
        have hsame : 2 * H.y (p_fn q) (q0_fn q) * (-H.dx_dp (p_fn q) (q0_fn q) / J_fn q) / q0_fn q = lamU2_fn q := by
          simp only [lamU2_fn, cu2_fn, hy_at]; ring
        rw [hsame] at hb
        have hC1_le : C₁ ≤ C_b := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)
        exact hb.trans (mul_le_mul hC1_le (Real.rpow_le_rpow_of_exponent_le hl_ge1 (neg_le_neg hα_b_le))
          (Real.rpow_nonneg (lt_of_lt_of_le zero_lt_one hl_ge1).le _) hC_b_nn)
      lamV1_bd := fun q hq1 hqfar => by
        obtain ⟨hp, hq₀, hl_max, hy_at, _⟩ := hpre q hq1 hqfar
        set l := rad2 (p_fn q) (q0_fn q)
        have hl_gt_R1 : R₁ < l := lt_trans hRmin_gt_R1 (lt_of_le_of_lt (le_max_left _ _) hl_max)
        have hl_ge1 : 1 ≤ l := le_trans hRmin_ge1 (lt_of_le_of_lt (le_max_left _ _) hl_max).le
        obtain ⟨_, _, _, _, _, _, _, _, _, hb, _⟩ := hjac (p_fn q) (q0_fn q) hp hq₀ hl_gt_R1
        have hsame : 2 * H.y (p_fn q) (q0_fn q) * (-H.dy_dq (p_fn q) (q0_fn q) / J_fn q) / p_fn q = lamV1_fn q := by
          simp only [lamV1_fn, cv1_fn, hy_at]; ring
        rw [hsame] at hb
        have hC1_le : C₁ ≤ C_b := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)
        exact hb.trans (mul_le_mul hC1_le (Real.rpow_le_rpow_of_exponent_le hl_ge1 (neg_le_neg hα_b_le))
          (Real.rpow_nonneg (lt_of_lt_of_le zero_lt_one hl_ge1).le _) hC_b_nn)
      lamV2_bd := fun q hq1 hqfar => by
        obtain ⟨hp, hq₀, hl_max, hy_at, _⟩ := hpre q hq1 hqfar
        set l := rad2 (p_fn q) (q0_fn q)
        have hl_gt_R1 : R₁ < l := lt_trans hRmin_gt_R1 (lt_of_le_of_lt (le_max_left _ _) hl_max)
        have hl_ge1 : 1 ≤ l := le_trans hRmin_ge1 (lt_of_le_of_lt (le_max_left _ _) hl_max).le
        obtain ⟨_, _, _, _, _, _, _, _, _, _, hb⟩ := hjac (p_fn q) (q0_fn q) hp hq₀ hl_gt_R1
        have hsame : 2 * H.y (p_fn q) (q0_fn q) * (H.dy_dp (p_fn q) (q0_fn q) / J_fn q) / q0_fn q = lamV2_fn q := by
          simp only [lamV2_fn, cv2_fn, hy_at]; ring
        rw [hsame] at hb
        have hC1_le : C₁ ≤ C_b := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)
        exact hb.trans (mul_le_mul hC1_le (Real.rpow_le_rpow_of_exponent_le hl_ge1 (neg_le_neg hα_b_le))
          (Real.rpow_nonneg (lt_of_lt_of_le zero_lt_one hl_ge1).le _) hC_b_nn) }⟩

/-- **Unconditional `PolarAsymptoticBridge w` Construction from 4D Stationary Vacuum Decay
(Arbitrary `α > 0`)**. -/
noncomputable def polarAsymptoticBridge_of_vacuum_vec4
    {w : Weyl} {S : Finset ℝ} (hchart : w.Chart S)
    {g : Vec4 → Mat5} {x_pol : ℝ → ℝ → ℝ} {R₀ α : ℝ}
    (hR₀ : 0 < R₀) (hα : 0 < α)
    (hdec : ∀ i j : Fin 5, DecayInf (fun Z => g Z i j - mink5 i j) R₀ α)
    (hsymm : ∀ Z ∈ ext4 R₀, (g Z)ᵀ = g Z)
    (hinv : ∀ θ₁ θ₂, ∀ Z ∈ ext4 R₀, orthPull (blockRot θ₁ θ₂) g Z = g Z)
    (hcirc : ∀ p q₀ : ℝ, 0 ≤ p → 0 ≤ q₀ → R₀ < rad2 p q₀ →
      ∀ i ∈ ({0, 2, 4} : Finset (Fin 5)), ∀ j ∈ ({1, 3} : Finset (Fin 5)),
        g (sliceVec p q₀) i j = 0)
    (hvac : ∀ Z ∈ ext4 R₀, ricci5 g Z = 0)
    (hx_dp : ∀ p q₀ : ℝ, 0 < p → 0 < q₀ → R₀ < rad2 p q₀ →
      HasDerivAt (fun s => x_pol s q₀)
        (-(baseQ11 g p q₀ * deriv (fun t => areaPol g p t) q₀ -
            baseQ12 g p q₀ * deriv (fun s => areaPol g s q₀) p) /
          Real.sqrt (baseQ11 g p q₀ * baseQ22 g p q₀ - (baseQ12 g p q₀) ^ 2)) p)
    (hx_dq : ∀ p q₀ : ℝ, 0 < p → 0 < q₀ → R₀ < rad2 p q₀ →
      HasDerivAt (fun t => x_pol p t)
        ((baseQ22 g p q₀ * deriv (fun s => areaPol g s q₀) p -
            baseQ12 g p q₀ * deriv (fun t => areaPol g p t) q₀) /
          Real.sqrt (baseQ11 g p q₀ * baseQ22 g p q₀ - (baseQ12 g p q₀) ^ 2)) q₀)
    (hg_match : ∀ p q₀ : ℝ, 0 < p → 0 < q₀ → R₀ < rad2 p q₀ →
      w.g (areaPol g p q₀, x_pol p q₀) = gramPol g p q₀)
    (haxis_cont : ∀ x : ℝ, (∑ s ∈ S, |s|) < |x| → ContinuousAt w.g (0, x)) :
    PolarAsymptoticBridge w :=
  Classical.choice (exists_polarAsymptoticBridge_of_vacuum_vec4 hchart hR₀ hα hdec hsymm hinv hcirc
    hvac hx_dp hx_dq hg_match haxis_cont)

/-! ## Section 5: End-to-End Unconditional Theorems from 5D End Charts & General Torus Actions -/

/-- **Unconditional `PolarAsymptoticBridge w` from a 5D Equivariant Asymptotically Flat Vacuum End
(Track 1 `SmoothAsymptoticDecay α R₀` for ANY `α > 0`)**. -/
noncomputable def polarAsymptoticBridge_of_vacuum_end
    {w : Weyl} {S : Finset ℝ} (hchart : w.Chart S)
    {g5 : Coord5 → Mat5} {x_pol : ℝ → ℝ → ℝ} {R₀ α : ℝ}
    (hR₀ : 0 < R₀) (hα : 0 < α)
    (hsm : ∀ i j : Fin 5, ContDiffOn ℝ ∞ (fun x => g5 x i j) (endDomain R₀))
    (hdec : ∀ i j : Fin 5, SmoothAsymptoticDecay α R₀ (fun x => g5 x i j - mink5 i j))
    (hsymm : ∀ x ∈ endDomain R₀, (g5 x)ᵀ = g5 x)
    (hinv : ∀ θ₁ θ₂, ∀ x ∈ endDomain R₀,
      (liftMat4 (blockRot θ₁ θ₂))ᵀ * g5 (axialRot5 θ₁ θ₂ x) * liftMat4 (blockRot θ₁ θ₂) = g5 x)
    (hcirc : ∀ p q₀ : ℝ, 0 ≤ p → 0 ≤ q₀ → R₀ < rad2 p q₀ →
      ∀ i ∈ ({0, 2, 4} : Finset (Fin 5)), ∀ j ∈ ({1, 3} : Finset (Fin 5)),
        g5 (embed4 (sliceVec p q₀)) i j = 0)
    (hvac : ∀ Z ∈ ext4 R₀, ricci5 (fun W => g5 (embed4 W)) Z = 0)
    (hx_dp : ∀ p q₀ : ℝ, 0 < p → 0 < q₀ → R₀ < rad2 p q₀ →
      HasDerivAt (fun s => x_pol s q₀)
        (-(baseQ11 (fun W => g5 (embed4 W)) p q₀ *
              deriv (fun t => areaPol (fun W => g5 (embed4 W)) p t) q₀ -
            baseQ12 (fun W => g5 (embed4 W)) p q₀ *
              deriv (fun s => areaPol (fun W => g5 (embed4 W)) s q₀) p) /
          Real.sqrt (baseQ11 (fun W => g5 (embed4 W)) p q₀ *
              baseQ22 (fun W => g5 (embed4 W)) p q₀ -
            (baseQ12 (fun W => g5 (embed4 W)) p q₀) ^ 2)) p)
    (hx_dq : ∀ p q₀ : ℝ, 0 < p → 0 < q₀ → R₀ < rad2 p q₀ →
      HasDerivAt (fun t => x_pol p t)
        ((baseQ22 (fun W => g5 (embed4 W)) p q₀ *
              deriv (fun s => areaPol (fun W => g5 (embed4 W)) s q₀) p -
            baseQ12 (fun W => g5 (embed4 W)) p q₀ *
              deriv (fun t => areaPol (fun W => g5 (embed4 W)) p t) q₀) /
          Real.sqrt (baseQ11 (fun W => g5 (embed4 W)) p q₀ *
              baseQ22 (fun W => g5 (embed4 W)) p q₀ -
            (baseQ12 (fun W => g5 (embed4 W)) p q₀) ^ 2)) q₀)
    (hg_match : ∀ p q₀ : ℝ, 0 < p → 0 < q₀ → R₀ < rad2 p q₀ →
      w.g (areaPol (fun W => g5 (embed4 W)) p q₀, x_pol p q₀) =
        gramPol (fun W => g5 (embed4 W)) p q₀)
    (haxis_cont : ∀ x : ℝ, (∑ s ∈ S, |s|) < |x| → ContinuousAt w.g (0, x)) :
    PolarAsymptoticBridge w :=
  polarAsymptoticBridge_of_vacuum_vec4 hchart hR₀ hα
    (fun i j => decayInf_of_smoothAsymptoticDecay hR₀ ((hsm i j).sub contDiffOn_const) (hdec i j))
    (fun Z hZ => hsymm (embed4 Z) (by show R₀ < spatialRadius (embed4 Z); rwa [spatialRadius_embed4]))
    (fun θ₁ θ₂ Z hZ => by
      have hZ5 : embed4 Z ∈ endDomain R₀ := by
        show R₀ < spatialRadius (embed4 Z); rwa [spatialRadius_embed4]
      simpa [orthPull, axialRot5_embed4] using hinv θ₁ θ₂ (embed4 Z) hZ5)
    hcirc hvac hx_dp hx_dq hg_match haxis_cont

/-- **End-to-End Unconditional Asymptotics Closure (`w.Asymptotic` + `Weyl.TimeSlices.far` +
outer `AxialEnd.far`) from a 5D Equivariant Asymptotically Flat Vacuum End (Arbitrary `α > 0`)**:
Directly discharges `TruthMines.Results.WeylBlackLens.Weyl.Asymptotic`, `Weyl.TimeSlices.far`
(for every meridian parameter `h : ℝ`), and the outer-rod normalization
`(e.chain d).rod (e.chain d).tip = d.standard` (`[(0, 1)]` / `[(1, 0)]`) for any `α > 0` without
any `α ≥ 2` restriction or remaining elliptic-regularity assumption. -/
theorem weyl_asymptotics_and_far_of_vacuum_end
    {w : Weyl} {S : Finset ℝ} (hchart : w.Chart S)
    {g5 : Coord5 → Mat5} {x_pol : ℝ → ℝ → ℝ} {R₀ α : ℝ}
    (hR₀ : 0 < R₀) (hα : 0 < α)
    (hsm : ∀ i j : Fin 5, ContDiffOn ℝ ∞ (fun x => g5 x i j) (endDomain R₀))
    (hdec : ∀ i j : Fin 5, SmoothAsymptoticDecay α R₀ (fun x => g5 x i j - mink5 i j))
    (hsymm : ∀ x ∈ endDomain R₀, (g5 x)ᵀ = g5 x)
    (hinv : ∀ θ₁ θ₂, ∀ x ∈ endDomain R₀,
      (liftMat4 (blockRot θ₁ θ₂))ᵀ * g5 (axialRot5 θ₁ θ₂ x) * liftMat4 (blockRot θ₁ θ₂) = g5 x)
    (hcirc : ∀ p q₀ : ℝ, 0 ≤ p → 0 ≤ q₀ → R₀ < rad2 p q₀ →
      ∀ i ∈ ({0, 2, 4} : Finset (Fin 5)), ∀ j ∈ ({1, 3} : Finset (Fin 5)),
        g5 (embed4 (sliceVec p q₀)) i j = 0)
    (hvac : ∀ Z ∈ ext4 R₀, ricci5 (fun W => g5 (embed4 W)) Z = 0)
    (hx_dp : ∀ p q₀ : ℝ, 0 < p → 0 < q₀ → R₀ < rad2 p q₀ →
      HasDerivAt (fun s => x_pol s q₀)
        (-(baseQ11 (fun W => g5 (embed4 W)) p q₀ *
              deriv (fun t => areaPol (fun W => g5 (embed4 W)) p t) q₀ -
            baseQ12 (fun W => g5 (embed4 W)) p q₀ *
              deriv (fun s => areaPol (fun W => g5 (embed4 W)) s q₀) p) /
          Real.sqrt (baseQ11 (fun W => g5 (embed4 W)) p q₀ *
              baseQ22 (fun W => g5 (embed4 W)) p q₀ -
            (baseQ12 (fun W => g5 (embed4 W)) p q₀) ^ 2)) p)
    (hx_dq : ∀ p q₀ : ℝ, 0 < p → 0 < q₀ → R₀ < rad2 p q₀ →
      HasDerivAt (fun t => x_pol p t)
        ((baseQ22 (fun W => g5 (embed4 W)) p q₀ *
              deriv (fun s => areaPol (fun W => g5 (embed4 W)) s q₀) p -
            baseQ12 (fun W => g5 (embed4 W)) p q₀ *
              deriv (fun t => areaPol (fun W => g5 (embed4 W)) p t) q₀) /
          Real.sqrt (baseQ11 (fun W => g5 (embed4 W)) p q₀ *
              baseQ22 (fun W => g5 (embed4 W)) p q₀ -
            (baseQ12 (fun W => g5 (embed4 W)) p q₀) ^ 2)) q₀)
    (hg_match : ∀ p q₀ : ℝ, 0 < p → 0 < q₀ → R₀ < rad2 p q₀ →
      w.g (areaPol (fun W => g5 (embed4 W)) p q₀, x_pol p q₀) =
        gramPol (fun W => g5 (embed4 W)) p q₀)
    (haxis_cont : ∀ x : ℝ, (∑ s ∈ S, |s|) < |x| → ContinuousAt w.g (0, x)) :
    w.Asymptotic ∧
    (∀ h : ℝ, ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ p : Plane, 0 < p.1 → p.2 ∈ Ioo (-1 : ℝ) 1 →
      R ≤ p.1 → w.lapseSq (Weyl.meridian h p) ≤ 1 + ε) ∧
    (∀ (e : Pattern), 0 ≤ e.h →
      (∀ d : End, (e.chain d).tip ∈ (e.chain d).sites) →
      (∀ d : End, ∀ i ∈ (e.chain d).sites, e.h ≤ i ∧ i ≤ (e.chain d).tip) →
      (∀ d : End, let u := (e.chain d).rod (e.chain d).tip
        Int.gcd u.1 u.2 = 1 ∧ (0 < u.1 ∨ u.1 = 0 ∧ 0 < u.2)) →
      (∀ x ∉ e.endpoints, SimpleKernel w (e.n x) x) →
      ∀ d : End, (e.chain d).rod (e.chain d).tip = d.standard) := by
  let B := polarAsymptoticBridge_of_vacuum_end hchart hR₀ hα hsm hdec hsymm hinv hcirc
    hvac hx_dp hx_dq hg_match haxis_cont
  have hasymp : w.Asymptotic := B.weyl_asymptotic
  exact ⟨hasymp, fun h => B.timeSlices_far h,
    fun e hh hlast hbounds hprim hopen d =>
      pattern_outer_rod_standard d hasymp hh (hlast d) (hbounds d) (hprim d) hopen⟩

/-- **Track-4 `ExteriorBridge` Compatibility Theorem**:
For a Weyl chart `w` and rod pattern `e` with `w.Chart e.endpoints` and `SimpleKernel` on open rods
(as produced by `B1WeylChartData`), derives axis continuity automatically from `SimpleKernel` and
discharges all three asymptotic obligations of `ExteriorBridge`:
1. `AsymptoticCornerData.flat : w.Asymptotic`,
2. outer `AxialEnd.far : ∀ d : End, (e.chain d).rod (e.chain d).tip = d.standard`,
3. `B1WeylChartData.lapseFar` (`Weyl.TimeSlices.far` at `h = e.h`). -/
theorem asymptotic_corner_inputs_of_vacuum_end
    {w : Weyl} {e : Pattern} (hchart : w.Chart e.endpoints)
    (hlength : 0 ≤ e.h)
    (hlast : ∀ d : End, (e.chain d).tip ∈ (e.chain d).sites)
    (hbounds : ∀ d : End, ∀ i ∈ (e.chain d).sites, e.h ≤ i ∧ i ≤ (e.chain d).tip)
    (hprim : ∀ d : End, let u := (e.chain d).rod (e.chain d).tip
      Int.gcd u.1 u.2 = 1 ∧ (0 < u.1 ∨ u.1 = 0 ∧ 0 < u.2))
    (hopen : ∀ x ∉ e.endpoints, SimpleKernel w (e.n x) x)
    {g5 : Coord5 → Mat5} {x_pol : ℝ → ℝ → ℝ} {R₀ α : ℝ}
    (hR₀ : 0 < R₀) (hα : 0 < α)
    (hsm : ∀ i j : Fin 5, ContDiffOn ℝ ∞ (fun x => g5 x i j) (endDomain R₀))
    (hdec : ∀ i j : Fin 5, SmoothAsymptoticDecay α R₀ (fun x => g5 x i j - mink5 i j))
    (hsymm : ∀ x ∈ endDomain R₀, (g5 x)ᵀ = g5 x)
    (hinv : ∀ θ₁ θ₂, ∀ x ∈ endDomain R₀,
      (liftMat4 (blockRot θ₁ θ₂))ᵀ * g5 (axialRot5 θ₁ θ₂ x) * liftMat4 (blockRot θ₁ θ₂) = g5 x)
    (hcirc : ∀ p q₀ : ℝ, 0 ≤ p → 0 ≤ q₀ → R₀ < rad2 p q₀ →
      ∀ i ∈ ({0, 2, 4} : Finset (Fin 5)), ∀ j ∈ ({1, 3} : Finset (Fin 5)),
        g5 (embed4 (sliceVec p q₀)) i j = 0)
    (hvac : ∀ Z ∈ ext4 R₀, ricci5 (fun W => g5 (embed4 W)) Z = 0)
    (hx_dp : ∀ p q₀ : ℝ, 0 < p → 0 < q₀ → R₀ < rad2 p q₀ →
      HasDerivAt (fun s => x_pol s q₀)
        (-(baseQ11 (fun W => g5 (embed4 W)) p q₀ *
              deriv (fun t => areaPol (fun W => g5 (embed4 W)) p t) q₀ -
            baseQ12 (fun W => g5 (embed4 W)) p q₀ *
              deriv (fun s => areaPol (fun W => g5 (embed4 W)) s q₀) p) /
          Real.sqrt (baseQ11 (fun W => g5 (embed4 W)) p q₀ *
              baseQ22 (fun W => g5 (embed4 W)) p q₀ -
            (baseQ12 (fun W => g5 (embed4 W)) p q₀) ^ 2)) p)
    (hx_dq : ∀ p q₀ : ℝ, 0 < p → 0 < q₀ → R₀ < rad2 p q₀ →
      HasDerivAt (fun t => x_pol p t)
        ((baseQ22 (fun W => g5 (embed4 W)) p q₀ *
              deriv (fun s => areaPol (fun W => g5 (embed4 W)) s q₀) p -
            baseQ12 (fun W => g5 (embed4 W)) p q₀ *
              deriv (fun t => areaPol (fun W => g5 (embed4 W)) p t) q₀) /
          Real.sqrt (baseQ11 (fun W => g5 (embed4 W)) p q₀ *
              baseQ22 (fun W => g5 (embed4 W)) p q₀ -
            (baseQ12 (fun W => g5 (embed4 W)) p q₀) ^ 2)) q₀)
    (hg_match : ∀ p q₀ : ℝ, 0 < p → 0 < q₀ → R₀ < rad2 p q₀ →
      w.g (areaPol (fun W => g5 (embed4 W)) p q₀, x_pol p q₀) =
        gramPol (fun W => g5 (embed4 W)) p q₀) :
    w.Asymptotic ∧
    (∀ d : End, (e.chain d).rod (e.chain d).tip = d.standard) ∧
    (∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ p : Plane, 0 < p.1 → p.2 ∈ Ioo (-1 : ℝ) 1 →
      R ≤ p.1 → w.lapseSq (Weyl.meridian e.h p) ≤ 1 + ε) := by
  have haxis_cont : ∀ x : ℝ, (∑ s ∈ e.endpoints, |s|) < |x| → ContinuousAt w.g (0, x) := by
    intro x hx
    have hnot : x ∉ e.endpoints := fun hmem => by
      have hle : |x| ≤ ∑ s ∈ e.endpoints, |s| :=
        Finset.single_le_sum (f := fun s => |s|) (fun _ _ => abs_nonneg _) hmem
      linarith only [hx, hle]
    exact (hopen x hnot).continuous
  have hres := weyl_asymptotics_and_far_of_vacuum_end hchart hR₀ hα hsm hdec hsymm hinv hcirc
    hvac hx_dp hx_dq hg_match haxis_cont
  exact ⟨hres.1, hres.2.2 e hlength hlast hbounds hprim hopen, hres.2.1 e.h⟩

/-- **General Faithful Orthogonal `T²`-Action Rebasing into `Weyl.Asymptotic`, `TimeSlices.far`,
and `AxialEnd.far`**:
Wires `RotationPlanes.standard_rotation_planes_rebasing` (`Q ∈ O(4)` and `D ∈ GL(2, ℤ)`) into
`orthPull Q` (`DecayInf.orthPull_sub_mink5`, `ricci5_orthPull`) and `polarAsymptoticBridge_of_vacuum_vec4`,
showing that any faithful smooth orthogonal `T²`-invariant asymptotically flat vacuum end
(with arbitrary `α > 0`) admits an orthogonal rebasing `Q ∈ O(4)` whose rebased metric `orthPull Q g`
satisfies standard `blockRot`-invariance, `DecayInf` of order `α`, and vacuum `ricci5 = 0` on a
far exterior `ext4 R_det`, thereby yielding `w.Asymptotic`, `Weyl.TimeSlices.far`, and outer
`AxialEnd.far` for any matching Weyl chart `w`. -/
theorem weyl_asymptotics_from_general_torus_end
    {A : ℝ → ℝ → Mat4}
    (hA0 : A 0 0 = 1)
    (hA_add : ∀ t₁ t₂ s₁ s₂, A (t₁ + s₁) (t₂ + s₂) = A t₁ t₂ * A s₁ s₂)
    (hA_orth : ∀ t₁ t₂, (A t₁ t₂)ᵀ * A t₁ t₂ = 1)
    (X₁ X₂ : Mat4)
    (hX₁ : ∀ i j : Fin 4, HasDerivAt (fun s => A s 0 i j) (X₁ i j) 0)
    (hX₂ : ∀ i j : Fin 4, HasDerivAt (fun s => A 0 s i j) (X₂ i j) 0)
    (hfaith : ∀ t₁ t₂ : ℝ, A t₁ t₂ = 1 ↔ (∃ m : ℤ, t₁ = m) ∧ (∃ n : ℤ, t₂ = n))
    {g : Vec4 → Mat5} {R₀ α : ℝ} (_hR₀ : 0 < R₀) (hα : 0 < α)
    (hdec : ∀ i j : Fin 5, DecayInf (fun Z => g Z i j - mink5 i j) R₀ α)
    (hsymm : ∀ Z ∈ ext4 R₀, (g Z)ᵀ = g Z)
    (hinvA : ∀ t₁ t₂, ∀ Z ∈ ext4 R₀, orthPull (A t₁ t₂) g Z = g Z)
    (hvac : ∀ Z ∈ ext4 R₀, ricci5 g Z = 0) :
    ∃ (Q : Mat4) (d₁₁ d₁₂ d₂₁ d₂₂ : ℤ) (R_det : ℝ),
      Qᵀ * Q = 1 ∧ |d₁₁ * d₂₂ - d₁₂ * d₂₁| = 1 ∧ R₀ ≤ R_det ∧ 1 ≤ R_det ∧
      (∀ i j : Fin 5, DecayInf (fun Z => orthPull Q g Z i j - mink5 i j) R_det α) ∧
      (∀ Z ∈ ext4 R_det, (orthPull Q g Z)ᵀ = orthPull Q g Z) ∧
      (∀ θ₁ θ₂, ∀ Z ∈ ext4 R_det, orthPull (blockRot θ₁ θ₂) (orthPull Q g) Z = orthPull Q g Z) ∧
      (∀ Z ∈ ext4 R_det, ricci5 (orthPull Q g) Z = 0) ∧
      (∀ {w : Weyl} {S : Finset ℝ} (_hchart : w.Chart S) {x_pol : ℝ → ℝ → ℝ},
        (∀ p q₀ : ℝ, 0 ≤ p → 0 ≤ q₀ → R_det < rad2 p q₀ →
          ∀ i ∈ ({0, 2, 4} : Finset (Fin 5)), ∀ j ∈ ({1, 3} : Finset (Fin 5)),
            orthPull Q g (sliceVec p q₀) i j = 0) →
        (∀ p q₀ : ℝ, 0 < p → 0 < q₀ → R_det < rad2 p q₀ →
          HasDerivAt (fun s => x_pol s q₀)
            (-(baseQ11 (orthPull Q g) p q₀ * deriv (fun t => areaPol (orthPull Q g) p t) q₀ -
                baseQ12 (orthPull Q g) p q₀ * deriv (fun s => areaPol (orthPull Q g) s q₀) p) /
              Real.sqrt (baseQ11 (orthPull Q g) p q₀ * baseQ22 (orthPull Q g) p q₀ -
                (baseQ12 (orthPull Q g) p q₀) ^ 2)) p) →
        (∀ p q₀ : ℝ, 0 < p → 0 < q₀ → R_det < rad2 p q₀ →
          HasDerivAt (fun t => x_pol p t)
            ((baseQ22 (orthPull Q g) p q₀ * deriv (fun s => areaPol (orthPull Q g) s q₀) p -
                baseQ12 (orthPull Q g) p q₀ * deriv (fun t => areaPol (orthPull Q g) p t) q₀) /
              Real.sqrt (baseQ11 (orthPull Q g) p q₀ * baseQ22 (orthPull Q g) p q₀ -
                (baseQ12 (orthPull Q g) p q₀) ^ 2)) q₀) →
        (∀ p q₀ : ℝ, 0 < p → 0 < q₀ → R_det < rad2 p q₀ →
          w.g (areaPol (orthPull Q g) p q₀, x_pol p q₀) = gramPol (orthPull Q g) p q₀) →
        (∀ x : ℝ, (∑ s ∈ S, |s|) < |x| → ContinuousAt w.g (0, x)) →
        w.Asymptotic ∧
        (∀ h : ℝ, ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ p : Plane, 0 < p.1 → p.2 ∈ Ioo (-1 : ℝ) 1 →
          R ≤ p.1 → w.lapseSq (Weyl.meridian h p) ≤ 1 + ε) ∧
        (∀ (e : Pattern), 0 ≤ e.h →
          (∀ d : End, (e.chain d).tip ∈ (e.chain d).sites) →
          (∀ d : End, ∀ i ∈ (e.chain d).sites, e.h ≤ i ∧ i ≤ (e.chain d).tip) →
          (∀ d : End, let u := (e.chain d).rod (e.chain d).tip
            Int.gcd u.1 u.2 = 1 ∧ (0 < u.1 ∨ u.1 = 0 ∧ 0 < u.2)) →
          (∀ x ∉ e.endpoints, SimpleKernel w (e.n x) x) →
          ∀ d : End, (e.chain d).rod (e.chain d).tip = d.standard)) := by
  obtain ⟨Q, d₁₁, d₁₂, d₂₁, d₂₂, hQ, hdetD, hreb⟩ :=
    standard_rotation_planes_rebasing hA0 hA_add hA_orth X₁ X₂ hX₁ hX₂ hfaith
  let R₀' : ℝ := max R₀ 1
  have hR₀'_ge1 : 1 ≤ R₀' := le_max_right _ _
  have hR₀'_ge : R₀ ≤ R₀' := le_max_left _ _
  have hdec' : ∀ i j : Fin 5, DecayInf (fun Z => g Z i j - mink5 i j) R₀' α :=
    fun i j => (hdec i j).mono_R hR₀'_ge
  -- Find `R_det ≥ R₀'` where `det (g Z) ≠ 0` so `ricci5_orthPull` applies unconditionally.
  have hdet_dec : DecayInf (fun Z => (g Z).det + 1) R₀' α :=
    DecayInf.mat5_det_sub_neg_one hR₀'_ge1 hα hdec'
  obtain ⟨C_det, hC_det_nn, hdet_bd⟩ := hdet_dec.2 []
  let R_det : ℝ := max R₀' ((2 * max C_det 1) ^ (1 / α)) + 1
  have hRdet_ge' : R₀' ≤ R_det := by
    have h1 : R₀' ≤ max R₀' ((2 * max C_det 1) ^ (1 / α)) := le_max_left _ _
    linarith only [h1]
  have hRdet_ge : R₀ ≤ R_det := le_trans hR₀'_ge hRdet_ge'
  have hRdet_ge1 : 1 ≤ R_det := le_trans hR₀'_ge1 hRdet_ge'
  have hRdet_gt_pow : (2 * max C_det 1) ^ (1 / α) < R_det := by
    have h1 : (2 * max C_det 1) ^ (1 / α) ≤ max R₀' ((2 * max C_det 1) ^ (1 / α)) := le_max_right _ _
    linarith only [h1]
  have hdet_ne : ∀ Z ∈ ext4 R_det, (g Z).det ≠ 0 := fun Z hZ => by
    have hZ' : R₀' < rad4 Z := lt_of_le_of_lt hRdet_ge' hZ
    have hrad_pos : 0 < rad4 Z := lt_of_lt_of_le zero_lt_one (le_trans hRdet_ge1 hZ.le)
    have hbd := hdet_bd Z hZ'
    simp only [partialIter, List.length_nil, Nat.cast_zero, sub_zero] at hbd
    have hCmax_pos : 0 < max C_det 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hpow : 2 * max C_det 1 ≤ (rad4 Z) ^ α := by
      have h1 := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _)
        (lt_trans hRdet_gt_pow hZ).le hα.le
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα.ne', Real.rpow_one] at h1
      exact h1
    have hle_half : C_det * (rad4 Z) ^ (-α) ≤ 1 / 2 := by
      rw [Real.rpow_neg hrad_pos.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hrad_pos α)]
      have hle : C_det ≤ max C_det 1 := le_max_left _ _
      linarith only [hpow, hle]
    have habs := abs_le.mp (hbd.trans hle_half)
    linarith only [habs.2]
  have hdecQ : ∀ i j : Fin 5, DecayInf (fun Z => orthPull Q g Z i j - mink5 i j) R_det α :=
    fun i j => ((DecayInf.orthPull_sub_mink5 hQ hdec) i j).mono_R hRdet_ge
  have hsymmQ : ∀ Z ∈ ext4 R_det, (orthPull Q g Z)ᵀ = orthPull Q g Z := fun Z hZ => by
    have hQZ : Q *ᵥ Z ∈ ext4 R₀ := by
      show R₀ < rad4 (Q *ᵥ Z); rw [rad4_mulVec_orth hQ]; exact lt_of_le_of_lt hRdet_ge hZ
    simp only [orthPull, Matrix.transpose_mul, Matrix.transpose_transpose, hsymm _ hQZ, Matrix.mul_assoc]
  have hinvQ : ∀ θ₁ θ₂, ∀ Z ∈ ext4 R_det,
      orthPull (blockRot θ₁ θ₂) (orthPull Q g) Z = orthPull Q g Z := fun θ₁ θ₂ Z hZ => by
    let φ₁ : ℝ := θ₁ / (2 * π)
    let φ₂ : ℝ := θ₂ / (2 * π)
    have h2pi_ne : (2 * π : ℝ) ≠ 0 := by positivity
    have hA_eq : Qᵀ * A (d₁₁ * φ₁ + d₁₂ * φ₂) (d₂₁ * φ₁ + d₂₂ * φ₂) * Q = blockRot θ₁ θ₂ := by
      simpa [φ₁, φ₂, mul_div_cancel₀ _ h2pi_ne] using hreb φ₁ φ₂
    have hQA : Q * blockRot θ₁ θ₂ = A (d₁₁ * φ₁ + d₁₂ * φ₂) (d₂₁ * φ₁ + d₂₂ * φ₂) * Q := by
      calc Q * blockRot θ₁ θ₂
          = Q * (Qᵀ * A (d₁₁ * φ₁ + d₁₂ * φ₂) (d₂₁ * φ₁ + d₂₂ * φ₂) * Q) := by rw [← hA_eq]
        _ = (Q * Qᵀ) * A (d₁₁ * φ₁ + d₁₂ * φ₂) (d₂₁ * φ₁ + d₂₂ * φ₂) * Q := by simp only [Matrix.mul_assoc]
        _ = A (d₁₁ * φ₁ + d₁₂ * φ₂) (d₂₁ * φ₁ + d₂₂ * φ₂) * Q := by rw [orth4_mul_transpose hQ, Matrix.one_mul]
    have hQZ : Q *ᵥ Z ∈ ext4 R₀ := by
      show R₀ < rad4 (Q *ᵥ Z); rw [rad4_mulVec_orth hQ]; exact lt_of_le_of_lt hRdet_ge hZ
    have hinv_at := hinvA (d₁₁ * φ₁ + d₁₂ * φ₂) (d₂₁ * φ₁ + d₂₂ * φ₂) (Q *ᵥ Z) hQZ
    simp only [orthPull] at hinv_at ⊢
    rw [Matrix.mulVec_mulVec, hQA, ← Matrix.mulVec_mulVec]
    have hL_comm : liftMat4 Q * liftMat4 (blockRot θ₁ θ₂) =
        liftMat4 (A (d₁₁ * φ₁ + d₁₂ * φ₂) (d₂₁ * φ₁ + d₂₂ * φ₂)) * liftMat4 Q := by
      rw [liftMat4_mul, hQA, ← liftMat4_mul]
    have hLT_comm : (liftMat4 (blockRot θ₁ θ₂))ᵀ * (liftMat4 Q)ᵀ =
        (liftMat4 Q)ᵀ * (liftMat4 (A (d₁₁ * φ₁ + d₁₂ * φ₂) (d₂₁ * φ₁ + d₂₂ * φ₂)))ᵀ := by
      rw [← Matrix.transpose_mul, hL_comm, Matrix.transpose_mul]
    calc (liftMat4 (blockRot θ₁ θ₂))ᵀ *
            ((liftMat4 Q)ᵀ * g (A (d₁₁ * φ₁ + d₁₂ * φ₂) (d₂₁ * φ₁ + d₂₂ * φ₂) *ᵥ (Q *ᵥ Z)) * liftMat4 Q) *
            liftMat4 (blockRot θ₁ θ₂)
        = ((liftMat4 (blockRot θ₁ θ₂))ᵀ * (liftMat4 Q)ᵀ) *
            g (A (d₁₁ * φ₁ + d₁₂ * φ₂) (d₂₁ * φ₁ + d₂₂ * φ₂) *ᵥ (Q *ᵥ Z)) *
            (liftMat4 Q * liftMat4 (blockRot θ₁ θ₂)) := by simp only [Matrix.mul_assoc]
      _ = (liftMat4 Q)ᵀ *
            ((liftMat4 (A (d₁₁ * φ₁ + d₁₂ * φ₂) (d₂₁ * φ₁ + d₂₂ * φ₂)))ᵀ *
              g (A (d₁₁ * φ₁ + d₁₂ * φ₂) (d₂₁ * φ₁ + d₂₂ * φ₂) *ᵥ (Q *ᵥ Z)) *
              liftMat4 (A (d₁₁ * φ₁ + d₁₂ * φ₂) (d₂₁ * φ₁ + d₂₂ * φ₂))) *
            liftMat4 Q := by rw [hLT_comm, hL_comm]; simp only [Matrix.mul_assoc]
      _ = (liftMat4 Q)ᵀ * g (Q *ᵥ Z) * liftMat4 Q := by rw [hinv_at]
  have hsm_det : ∀ i j : Fin 5, ContDiffOn ℝ ∞ (fun Z => g Z i j) (ext4 R_det) := fun i j => by
    have h1 := ((hdec i j).mono_R hRdet_ge).1.add (contDiffOn_const (c := mink5 i j))
    have heq : (fun Z => (g Z i j - mink5 i j) + mink5 i j) = fun Z => g Z i j := by ext Z; ring
    rwa [heq] at h1
  have hvacQ : ∀ Z ∈ ext4 R_det, ricci5 (orthPull Q g) Z = 0 := fun Z hZ => by
    rw [ricci5_orthPull hQ hsm_det hdet_ne hZ]
    have hQZ : Q *ᵥ Z ∈ ext4 R₀ := by
      show R₀ < rad4 (Q *ᵥ Z); rw [rad4_mulVec_orth hQ]; exact lt_of_le_of_lt hRdet_ge hZ
    rw [hvac _ hQZ, Matrix.mul_zero, Matrix.zero_mul]
  refine ⟨Q, d₁₁, d₁₂, d₂₁, d₂₂, R_det, hQ, hdetD, hRdet_ge, hRdet_ge1, hdecQ, hsymmQ, hinvQ, hvacQ, ?_⟩
  intro w S hchart x_pol hcircQ hx_dpQ hx_dqQ hg_matchQ haxis_cont
  let B := polarAsymptoticBridge_of_vacuum_vec4 hchart (lt_of_lt_of_le zero_lt_one hRdet_ge1) hα
    hdecQ hsymmQ hinvQ hcircQ hvacQ hx_dpQ hx_dqQ hg_matchQ haxis_cont
  have hasymp : w.Asymptotic := B.weyl_asymptotic
  exact ⟨hasymp, fun h => B.timeSlices_far h,
    fun e hh hlast hbounds hprim hopen d =>
      pattern_outer_rod_standard d hasymp hh (hlast d) (hbounds d) (hprim d) hopen⟩

end

end

end TruthMines.Results.VacuumBlackLensNonexistence.Asymptotics
