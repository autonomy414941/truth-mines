/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Calculus.MeanValue
public import TruthMines.DegenerateErgoregionKillingExtension.LocalKillingCarleman4
public import TruthMines.DegenerateErgoregionKillingExtension.PeriodicKillingGluing4
public import TruthMines.DegenerateErgoregionKillingExtension.TwistPotentialAndCircularity4
public import TruthMines.Results.NontrappingFreeDegenerateErgoregionExtension.CoreCausalityBridge

/-!
# Transport Bridge to `S`-Free Carleman, Periodic-Flow Gluing, and Twist-Potential Theorems

Transports the `S`-free differential-geometric operators and theorems of
`TruthMines.DegenerateErgoregionKillingExtension` (formulated on `Fin 4 → ℝ` and `Fin 3 → ℝ`, with
zero `orthogonal_nontrapping` dependency) across the canonical continuous linear equivalences
`WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)` and `WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)` to
`Vec4 = EuclideanSpace ℝ (Fin 4)` and `Vec3 = EuclideanSpace ℝ (Fin 3)`.
-/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Filter Finset Matrix Set
open scoped ContDiff Real Topology
open TruthMines.Results.RotatingDegenerateHawkingRigidity

namespace TruthMines.Results.NontrappingFreeDegenerateErgoregionExtension

abbrev LegVec4 : Type := TruthMines.DegenerateErgoregionKillingExtension.Vec4
abbrev LegVec3 : Type := TruthMines.DegenerateErgoregionKillingExtension.Vec3
abbrev LegSym2Field4 : Type := TruthMines.DegenerateErgoregionKillingExtension.Sym2Field4
abbrev LegVecField4 : Type := TruthMines.DegenerateErgoregionKillingExtension.VecField4

/-- Continuous linear equivalence `Vec4 = EuclideanSpace ℝ (Fin 4) ≃L[ℝ] (Fin 4 → ℝ)`. -/
def toLeg4 : Vec4 ≃L[ℝ] LegVec4 :=
  (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).toContinuousLinearEquiv

/-- Continuous linear equivalence `Vec3 = EuclideanSpace ℝ (Fin 3) ≃L[ℝ] (Fin 3 → ℝ)`. -/
def toLeg3 : Vec3 ≃L[ℝ] LegVec3 :=
  (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toContinuousLinearEquiv

@[simp]
lemma toLeg4_apply (x : Vec4) (μ : Fin 4) : toLeg4 x μ = x μ := rfl

@[simp]
lemma toLeg4_symm_apply (y : LegVec4) (μ : Fin 4) : toLeg4.symm y μ = y μ := rfl

@[simp]
lemma toLeg3_apply (q : Vec3) (i : Fin 3) : toLeg3 q i = q i := rfl

@[simp]
lemma toLeg3_symm_apply (u : LegVec3) (i : Fin 3) : toLeg3.symm u i = u i := rfl

lemma toLeg4_basisVec4 (μ : Fin 4) :
    toLeg4 (basisVec4 μ) = TruthMines.DegenerateErgoregionKillingExtension.basisVec4 μ := by
  ext ν
  change (Pi.single μ (1 : ℝ) : Fin 4 → ℝ) ν = if ν = μ then 1 else 0
  simp [Pi.single_apply]

lemma toLeg4_symm_basisVec4 (μ : Fin 4) :
    toLeg4.symm (TruthMines.DegenerateErgoregionKillingExtension.basisVec4 μ) = basisVec4 μ := by
  rw [← toLeg4_basisVec4 μ, ContinuousLinearEquiv.symm_apply_apply]

lemma toLeg3_spatialProj4 (x : Vec4) :
    toLeg3 (spatialProj4 x) =
      TruthMines.DegenerateErgoregionKillingExtension.spatialProj4 (toLeg4 x) := by
  ext i; rfl

lemma spatialProj4_toLeg4_symm (y : LegVec4) :
    spatialProj4 (toLeg4.symm y) =
      toLeg3.symm (TruthMines.DegenerateErgoregionKillingExtension.spatialProj4 y) := by
  ext i; rfl

lemma toLeg4_spacetimePoint4 (t : ℝ) (q : Vec3) :
    toLeg4 (spacetimePoint4 t q) =
      TruthMines.DegenerateErgoregionKillingExtension.spacetimePoint4 t (toLeg3 q) := by
  ext μ; cases μ using Fin.cases <;> rfl

lemma spacetimePoint4_toLeg3_symm (t : ℝ) (u : LegVec3) :
    spacetimePoint4 t (toLeg3.symm u) =
      toLeg4.symm (TruthMines.DegenerateErgoregionKillingExtension.spacetimePoint4 t u) := by
  ext μ; cases μ using Fin.cases <;> rfl

lemma toLeg4_stationaryFlow4 (s : ℝ) (x : Vec4) :
    toLeg4 (stationaryFlow4 s x) =
      TruthMines.DegenerateErgoregionKillingExtension.stationaryFlow4 s (toLeg4 x) := by
  ext μ
  cases μ using Fin.cases with
  | zero =>
    change x 0 + s * (basisVec4 0) 0 = x 0 + s
    have h0 : (basisVec4 0 : Vec4) 0 = 1 := by
      change (Pi.single (0 : Fin 4) (1 : ℝ) : Fin 4 → ℝ) 0 = 1
      simp
    rw [h0, mul_one]
  | succ i =>
    change x i.succ + s * (basisVec4 0) i.succ = x i.succ
    have hi : (basisVec4 0 : Vec4) i.succ = 0 := by
      change (Pi.single (0 : Fin 4) (1 : ℝ) : Fin 4 → ℝ) i.succ = 0
      simp
    rw [hi, mul_zero, add_zero]

lemma stationaryCylinder4_preimage_toLeg4 (W : Set Vec3) :
    toLeg4 ⁻¹' TruthMines.DegenerateErgoregionKillingExtension.stationaryCylinder4 (toLeg3 '' W) =
      stationaryCylinder4 W := by
  ext x
  change TruthMines.DegenerateErgoregionKillingExtension.spatialProj4 (toLeg4 x) ∈ toLeg3 '' W ↔
    spatialProj4 x ∈ W
  rw [← toLeg3_spatialProj4]
  exact toLeg3.injective.mem_set_image

lemma stationaryCylinder4_image_toLeg4 (W : Set Vec3) :
    toLeg4 '' stationaryCylinder4 W =
      TruthMines.DegenerateErgoregionKillingExtension.stationaryCylinder4 (toLeg3 '' W) := by
  rw [← stationaryCylinder4_preimage_toLeg4 W, Set.image_preimage_eq _ toLeg4.surjective]

lemma euclidNormSq3_toLeg3 (q : Vec3) :
    TruthMines.DegenerateErgoregionKillingExtension.euclidNormSq3 (toLeg3 q) = ‖q‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  unfold TruthMines.DegenerateErgoregionKillingExtension.euclidNormSq3
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Real.norm_eq_abs, sq_abs]

lemma exteriorBall3_image_toLeg3 {R : ℝ} (hR : 0 ≤ R) :
    toLeg3 '' exteriorBall3 R =
      TruthMines.DegenerateErgoregionKillingExtension.exteriorBall3 R := by
  ext u
  constructor
  · rintro ⟨q, hq, rfl⟩
    change R ^ 2 < TruthMines.DegenerateErgoregionKillingExtension.euclidNormSq3 (toLeg3 q)
    rw [euclidNormSq3_toLeg3]
    have hlt : R < ‖q‖ := hq
    nlinarith [norm_nonneg q]
  · intro hu
    refine ⟨toLeg3.symm u, ?_, toLeg3.apply_symm_apply u⟩
    change R < ‖toLeg3.symm u‖
    have hsq : R ^ 2 < ‖toLeg3.symm u‖ ^ 2 := by
      rw [← euclidNormSq3_toLeg3 (toLeg3.symm u), toLeg3.apply_symm_apply]
      exact hu
    nlinarith [norm_nonneg (toLeg3.symm u)]

/-! ### 1. Unconditional Derivative and Operator Transport Across `toLeg4` -/

/-- Pushforward of a 4D metric field `g : Sym2Field4` to `LegSym2Field4`. -/
def toLegMetric4 (g : Sym2Field4) : LegSym2Field4 :=
  fun y => g (toLeg4.symm y)

/-- Pushforward of a 4D vector field `X : VecField4` to `LegVecField4`. -/
def toLegVecField4 (X : VecField4) : LegVecField4 :=
  fun y => toLeg4 (X (toLeg4.symm y))

/-- Pullback of a legacy 4D vector field `X : LegVecField4` to `VecField4`. -/
def ofLegVecField4 (X : LegVecField4) : VecField4 :=
  fun x => toLeg4.symm (X (toLeg4 x))

@[simp]
lemma ofLegVecField4_toLegVecField4 (X : VecField4) :
    ofLegVecField4 (toLegVecField4 X) = X := by
  funext x
  simp [ofLegVecField4, toLegVecField4]

@[simp]
lemma toLegVecField4_ofLegVecField4 (X : LegVecField4) :
    toLegVecField4 (ofLegVecField4 X) = X := by
  funext y
  simp [ofLegVecField4, toLegVecField4]

lemma toLegVecField4_stationaryVec4 :
    toLegVecField4 stationaryVec4 =
      TruthMines.DegenerateErgoregionKillingExtension.stationaryVec4 := by
  funext y
  exact toLeg4_basisVec4 0

/-- Unconditional coordinate partial-derivative transport across `toLeg4` (valid whether or not
`f` is differentiable at `x`). -/
lemma leg_pderiv4_comp (μ : Fin 4) (f : Vec4 → ℝ) (x : Vec4) :
    TruthMines.DegenerateErgoregionKillingExtension.pderiv4 μ (fun y => f (toLeg4.symm y))
      (toLeg4 x) = pderiv4 μ f x := by
  unfold TruthMines.DegenerateErgoregionKillingExtension.pderiv4 pderiv4
  by_cases hdf : DifferentiableAt ℝ f x
  · have hcomp : HasFDerivAt (fun y : LegVec4 => f (toLeg4.symm y))
        ((fderiv ℝ f x).comp toLeg4.symm.toContinuousLinearMap) (toLeg4 x) := by
      have h1 : HasFDerivAt f (fderiv ℝ f x) (toLeg4.symm (toLeg4 x)) := by
        simpa using hdf.hasFDerivAt
      exact h1.comp (toLeg4 x) toLeg4.symm.hasFDerivAt
    rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, ← toLeg4_basisVec4 μ]
    simp
  · have hnot : ¬ DifferentiableAt ℝ (fun y : LegVec4 => f (toLeg4.symm y)) (toLeg4 x) := by
      intro hd
      apply hdf
      have h2 := hd.comp x toLeg4.differentiableAt
      convert h2 using 1
      funext z
      simp [Function.comp]
    rw [fderiv_zero_of_not_differentiableAt hdf, fderiv_zero_of_not_differentiableAt hnot]
    simp

lemma leg_bilinForm4_eq (M : Matrix (Fin 4) (Fin 4) ℝ) (u v : Vec4) :
    TruthMines.DegenerateErgoregionKillingExtension.bilinForm4 M (toLeg4 u) (toLeg4 v) =
      bilinForm4 M u v := by
  unfold TruthMines.DegenerateErgoregionKillingExtension.bilinForm4 bilinForm4
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
  simp only [toLeg4_apply]
  ring

lemma leg_quadForm4_eq (M : Matrix (Fin 4) (Fin 4) ℝ) (v : Vec4) :
    TruthMines.DegenerateErgoregionKillingExtension.quadForm4 M (toLeg4 v) = quadForm4 M v :=
  leg_bilinForm4_eq M v v

lemma leg_dirDeriv4_comp (f : Vec4 → ℝ) (x u : Vec4) :
    TruthMines.DegenerateErgoregionKillingExtension.dirDeriv4 (fun y => f (toLeg4.symm y))
      (toLeg4 x) (toLeg4 u) = dirDeriv4 f x u := by
  unfold TruthMines.DegenerateErgoregionKillingExtension.dirDeriv4 dirDeriv4
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [leg_pderiv4_comp, toLeg4_apply]

lemma leg_christoffel4_eq (g : Sym2Field4) (x : Vec4) (σ μ ν : Fin 4) :
    TruthMines.DegenerateErgoregionKillingExtension.christoffel4 (toLegMetric4 g) (toLeg4 x)
      σ μ ν = christoffel4 g x σ μ ν := by
  have hp : ∀ (a b c : Fin 4),
      TruthMines.DegenerateErgoregionKillingExtension.pderiv4 a
        (fun y => toLegMetric4 g y b c) (toLeg4 x) =
      pderiv4 a (fun z => g z b c) x :=
    fun a b c => leg_pderiv4_comp a (fun z => g z b c) x
  have hinv : (toLegMetric4 g (toLeg4 x))⁻¹ = (g x)⁻¹ := by
    dsimp [toLegMetric4]; rw [toLeg4.symm_apply_apply]
  unfold TruthMines.DegenerateErgoregionKillingExtension.christoffel4 christoffel4
  rw [hinv]
  congr 1
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [hp μ ν ρ, hp ν μ ρ, hp ρ μ ν]

lemma leg_riemann4_eq (g : Sym2Field4) (x : Vec4) (σ ρ μ ν : Fin 4) :
    TruthMines.DegenerateErgoregionKillingExtension.riemann4 (toLegMetric4 g) (toLeg4 x)
      σ ρ μ ν = riemann4 g x σ ρ μ ν := by
  have hchr : ∀ (a b c : Fin 4),
      (fun y : LegVec4 =>
        TruthMines.DegenerateErgoregionKillingExtension.christoffel4 (toLegMetric4 g) y a b c) =
      (fun y : LegVec4 => christoffel4 g (toLeg4.symm y) a b c) := by
    intro a b c
    funext y
    simpa using leg_christoffel4_eq g (toLeg4.symm y) a b c
  unfold TruthMines.DegenerateErgoregionKillingExtension.riemann4 riemann4
  rw [hchr σ ν ρ, hchr σ μ ρ,
    leg_pderiv4_comp μ (fun z => christoffel4 g z σ ν ρ) x,
    leg_pderiv4_comp ν (fun z => christoffel4 g z σ μ ρ) x]
  congr 1
  refine Finset.sum_congr rfl fun lam _ => ?_
  rw [leg_christoffel4_eq, leg_christoffel4_eq, leg_christoffel4_eq, leg_christoffel4_eq]

lemma leg_ricci4_eq (g : Sym2Field4) (x : Vec4) (μ ν : Fin 4) :
    TruthMines.DegenerateErgoregionKillingExtension.ricci4 (toLegMetric4 g) (toLeg4 x) μ ν =
      ricci4 g x μ ν := by
  unfold TruthMines.DegenerateErgoregionKillingExtension.ricci4 ricci4
  exact Finset.sum_congr rfl fun σ _ => leg_riemann4_eq g x σ μ σ ν

lemma leg_lieBracket4_eq (X Y : VecField4) (x : Vec4) :
    TruthMines.DegenerateErgoregionKillingExtension.lieBracket4
      (toLegVecField4 X) (toLegVecField4 Y) (toLeg4 x) =
      toLeg4 (lieBracket4 X Y x) := by
  ext σ
  change (∑ μ : Fin 4,
      (toLegVecField4 X (toLeg4 x) μ *
        TruthMines.DegenerateErgoregionKillingExtension.pderiv4 μ
          (fun y => toLegVecField4 Y y σ) (toLeg4 x) -
       toLegVecField4 Y (toLeg4 x) μ *
        TruthMines.DegenerateErgoregionKillingExtension.pderiv4 μ
          (fun y => toLegVecField4 X y σ) (toLeg4 x))) =
    ∑ μ : Fin 4,
      (X x μ * pderiv4 μ (fun z => Y z σ) x - Y x μ * pderiv4 μ (fun z => X z σ) x)
  refine Finset.sum_congr rfl fun μ _ => ?_
  have hxX : toLegVecField4 X (toLeg4 x) μ = X x μ := by
    dsimp [toLegVecField4]; rw [toLeg4.symm_apply_apply]
  have hxY : toLegVecField4 Y (toLeg4 x) μ = Y x μ := by
    dsimp [toLegVecField4]; rw [toLeg4.symm_apply_apply]
  have hdY : TruthMines.DegenerateErgoregionKillingExtension.pderiv4 μ
      (fun y => toLegVecField4 Y y σ) (toLeg4 x) =
      pderiv4 μ (fun z => Y z σ) x :=
    leg_pderiv4_comp μ (fun z => Y z σ) x
  have hdX : TruthMines.DegenerateErgoregionKillingExtension.pderiv4 μ
      (fun y => toLegVecField4 X y σ) (toLeg4 x) =
      pderiv4 μ (fun z => X z σ) x :=
    leg_pderiv4_comp μ (fun z => X z σ) x
  rw [hxX, hxY, hdY, hdX]

lemma leg_lieDerivMetric4_eq (X : VecField4) (g : Sym2Field4) (x : Vec4) (μ ν : Fin 4) :
    TruthMines.DegenerateErgoregionKillingExtension.lieDerivMetric4
      (toLegVecField4 X) (toLegMetric4 g) (toLeg4 x) μ ν =
      lieDerivMetric4 X g x μ ν := by
  have hgx : toLegMetric4 g (toLeg4 x) = g x := by
    dsimp [toLegMetric4]; rw [toLeg4.symm_apply_apply]
  have hxX : ∀ ρ : Fin 4, toLegVecField4 X (toLeg4 x) ρ = X x ρ := by
    intro ρ; dsimp [toLegVecField4]; rw [toLeg4.symm_apply_apply]
  unfold TruthMines.DegenerateErgoregionKillingExtension.lieDerivMetric4 lieDerivMetric4
  rw [hgx]
  congr 1
  · congr 1
    · refine Finset.sum_congr rfl fun ρ _ => ?_
      have hdg : TruthMines.DegenerateErgoregionKillingExtension.pderiv4 ρ
          (fun y => toLegMetric4 g y μ ν) (toLeg4 x) =
          pderiv4 ρ (fun z => g z μ ν) x :=
        leg_pderiv4_comp ρ (fun z => g z μ ν) x
      rw [hxX ρ, hdg]
    · refine Finset.sum_congr rfl fun ρ _ => ?_
      have hdX : TruthMines.DegenerateErgoregionKillingExtension.pderiv4 μ
          (fun y => toLegVecField4 X y ρ) (toLeg4 x) =
          pderiv4 μ (fun z => X z ρ) x :=
        leg_pderiv4_comp μ (fun z => X z ρ) x
      rw [hdX]
  · refine Finset.sum_congr rfl fun ρ _ => ?_
    have hdX : TruthMines.DegenerateErgoregionKillingExtension.pderiv4 ν
        (fun y => toLegVecField4 X y ρ) (toLeg4 x) =
        pderiv4 ν (fun z => X z ρ) x :=
      leg_pderiv4_comp ν (fun z => X z ρ) x
    rw [hdX]

lemma leg_covectorLower4_eq (g : Sym2Field4) (X : VecField4) (x : Vec4) (α : Fin 4) :
    TruthMines.DegenerateErgoregionKillingExtension.covectorLower4
      (toLegMetric4 g) (toLegVecField4 X) (toLeg4 x) α =
      covectorLower4 g X x α := by
  unfold TruthMines.DegenerateErgoregionKillingExtension.covectorLower4
    covectorLower4 toLegMetric4 toLegVecField4
  rw [toLeg4.symm_apply_apply]
  rfl

lemma leg_covDerivCovec4_eq (g : Sym2Field4) (X : VecField4) (x : Vec4) (γ δ : Fin 4) :
    TruthMines.DegenerateErgoregionKillingExtension.covDerivCovec4
      (toLegMetric4 g) (toLegVecField4 X) (toLeg4 x) γ δ =
      covDerivCovec4 g X x γ δ := by
  have hlow : ∀ σ : Fin 4,
      (fun y : LegVec4 =>
        TruthMines.DegenerateErgoregionKillingExtension.covectorLower4
          (toLegMetric4 g) (toLegVecField4 X) y σ) =
      (fun y : LegVec4 => covectorLower4 g X (toLeg4.symm y) σ) := by
    intro σ; funext y; simpa using leg_covectorLower4_eq g X (toLeg4.symm y) σ
  unfold TruthMines.DegenerateErgoregionKillingExtension.covDerivCovec4 covDerivCovec4
  rw [hlow δ, leg_pderiv4_comp γ (fun z => covectorLower4 g X z δ) x]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [leg_christoffel4_eq, leg_covectorLower4_eq]

lemma leg_papapetrouFourForm4_eq (T Z X : VecField4) (g : Sym2Field4) (x : Vec4) :
    TruthMines.DegenerateErgoregionKillingExtension.papapetrouFourForm4
      (toLegVecField4 T) (toLegVecField4 Z) (toLegVecField4 X) (toLegMetric4 g) (toLeg4 x) =
      papapetrouFourForm4 T Z X g x := by
  unfold TruthMines.DegenerateErgoregionKillingExtension.papapetrouFourForm4 papapetrouFourForm4
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [leg_covectorLower4_eq, leg_covectorLower4_eq, leg_covDerivCovec4_eq]

/-- Covariant Hessian `(D²f)_x(u, v)` on `Vec4`. -/
def covHessian4 (g : Sym2Field4) (f : Vec4 → ℝ) (x : Vec4) (u v : Vec4) : ℝ :=
  ∑ μ : Fin 4, ∑ ν : Fin 4,
    (pderiv4 μ (pderiv4 ν f) x -
      ∑ σ : Fin 4, christoffel4 g x σ μ ν * pderiv4 σ f x) * u μ * v ν

/-- Strict `T`-null convexity (Ionescu–Klainerman `T`-conditional pseudoconvexity) on `Vec4`. -/
def IsStrictlyTNullConvexAt4 (g : Sym2Field4) (T : VecField4) (f : Vec4 → ℝ) (x : Vec4) : Prop :=
  dirDeriv4 f x (T x) = 0 ∧
  (∃ μ : Fin 4, pderiv4 μ f x ≠ 0) ∧
  ∀ u : Vec4, u ≠ 0 →
    dirDeriv4 f x u = 0 →
    quadForm4 (g x) u = 0 →
    bilinForm4 (g x) (T x) u = 0 →
    covHessian4 g f x u u < 0

lemma leg_covHessian4_comp (g : Sym2Field4) (f : Vec4 → ℝ) (x u v : Vec4) :
    TruthMines.DegenerateErgoregionKillingExtension.covHessian4
      (toLegMetric4 g) (fun y => f (toLeg4.symm y)) (toLeg4 x) (toLeg4 u) (toLeg4 v) =
      covHessian4 g f x u v := by
  have hpd1 : ∀ ν : Fin 4,
      (fun y : LegVec4 =>
        TruthMines.DegenerateErgoregionKillingExtension.pderiv4 ν
          (fun z => f (toLeg4.symm z)) y) =
      (fun y : LegVec4 => pderiv4 ν f (toLeg4.symm y)) := by
    intro ν; funext y; simpa using leg_pderiv4_comp ν f (toLeg4.symm y)
  unfold TruthMines.DegenerateErgoregionKillingExtension.covHessian4 covHessian4
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
  simp_rw [hpd1, leg_pderiv4_comp, leg_christoffel4_eq, toLeg4_apply]
  rw [toLeg4.symm_apply_apply]

lemma leg_isStrictlyTNullConvexAt4_iff (g : Sym2Field4) (T : VecField4) (f : Vec4 → ℝ) (x : Vec4) :
    TruthMines.DegenerateErgoregionKillingExtension.IsStrictlyTNullConvexAt4
      (toLegMetric4 g) (toLegVecField4 T) (fun y => f (toLeg4.symm y)) (toLeg4 x) ↔
      IsStrictlyTNullConvexAt4 g T f x := by
  unfold TruthMines.DegenerateErgoregionKillingExtension.IsStrictlyTNullConvexAt4
    IsStrictlyTNullConvexAt4
  have hTx : toLegVecField4 T (toLeg4 x) = toLeg4 (T x) := by
    simp [toLegVecField4]
  rw [hTx, leg_dirDeriv4_comp]
  simp_rw [leg_pderiv4_comp, toLegMetric4, ContinuousLinearEquiv.symm_apply_apply]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · intro h u hu hdf hq hb
    have hu' : toLeg4 u ≠ 0 := fun h0 => hu (toLeg4.injective (by simpa using h0))
    have hh := h (toLeg4 u) hu'
      (by rwa [leg_dirDeriv4_comp])
      (by rwa [leg_quadForm4_eq])
      (by rwa [leg_bilinForm4_eq])
    rwa [leg_covHessian4_comp] at hh
  · intro h v hv hdf hq hb
    let u : Vec4 := toLeg4.symm v
    have hv_eq : v = toLeg4 u := (toLeg4.apply_symm_apply v).symm
    rw [hv_eq] at hv hdf hq hb ⊢
    have hu : u ≠ 0 := fun h0 => hv (by simp [h0])
    rw [leg_covHessian4_comp]
    exact h u hu
      (by rwa [← leg_dirDeriv4_comp])
      (by rwa [← leg_quadForm4_eq])
      (by rwa [← leg_bilinForm4_eq])

/-- Ernst twist dual vector `(Dual^X)^α(x) = ∑_{μ,γ,δ} ε_{αμγδ} X_μ D_γ X_δ` on `Vec4`. -/
def twistDualVec4 (g : Sym2Field4) (X : VecField4) (x : Vec4) (α : Fin 4) : ℝ :=
  TruthMines.DegenerateErgoregionKillingExtension.twistDualVec4
    (toLegMetric4 g) (toLegVecField4 X) (toLeg4 x) α

/-- Ernst twist 1-form `ω^X_σ(x) = -(-det g(x))⁻¹/² ∑_α g_{σα}(x) (Dual^X)^α(x)` on `Vec4`. -/
def twistOneForm4 (g : Sym2Field4) (X : VecField4) (x : Vec4) (σ : Fin 4) : ℝ :=
  TruthMines.DegenerateErgoregionKillingExtension.twistOneForm4
    (toLegMetric4 g) (toLegVecField4 X) (toLeg4 x) σ

/-! ### 2. Vacuum, Killing, and `2π`-Periodic Flow Transport Across `toLeg4` -/

lemma toLeg_isLorentzianMatrix4 {M : Matrix (Fin 4) (Fin 4) ℝ}
    (hM : IsLorentzianMatrix4 M) :
    TruthMines.DegenerateErgoregionKillingExtension.IsLorentzianMatrix4 M := by
  obtain ⟨t, htt, hpos⟩ := isLorentzianMatrix4_index_one hM
  refine ⟨hM.isSymm, hM.det_neg, toLeg4 t, ?_, ?_⟩
  · rw [leg_quadForm4_eq]; exact htt
  · intro v htv hv_ne
    let u : Vec4 := toLeg4.symm v
    have hv_eq : v = toLeg4 u := (toLeg4.apply_symm_apply v).symm
    rw [hv_eq] at htv hv_ne ⊢
    rw [leg_quadForm4_eq]
    exact hpos u (by rwa [← leg_bilinForm4_eq]) (fun h0 => hv_ne (by simp [h0]))

lemma toLeg_isSmoothLorentzianMetric4 {g : Sym2Field4} {U : Set Vec4}
    (hOpen : IsOpen U)
    (hSm : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x μ ν) U)
    (hLor : IsLorentzianMetric4 g U) :
    TruthMines.DegenerateErgoregionKillingExtension.IsSmoothLorentzianMetric4
      (toLegMetric4 g) (toLeg4 '' U) where
  open_domain := toLeg4.toHomeomorph.isOpenMap U hOpen
  smooth := fun μ ν => by
    have hpre : toLeg4.symm ⁻¹' U = toLeg4 '' U := by
      ext y
      constructor
      · intro hy
        exact ⟨toLeg4.symm y, hy, toLeg4.apply_symm_apply y⟩
      · rintro ⟨x, hx, rfl⟩
        simpa using hx
    have hcomp : ContDiffOn ℝ (⊤ : ℕ∞) (fun y : LegVec4 => g (toLeg4.symm y) μ ν) (toLeg4 '' U) :=
      (hSm μ ν).comp toLeg4.symm.contDiff.contDiffOn (by intro y hy; rwa [← hpre] at hy)
    exact hcomp
  lorentzian := by
    rintro y ⟨x, hx, rfl⟩
    dsimp [toLegMetric4]
    rw [toLeg4.symm_apply_apply]
    exact toLeg_isLorentzianMatrix4 (hLor x hx)

lemma toLeg_satisfiesEinsteinVacuum4 {g : Sym2Field4} {U : Set Vec4}
    (hvac : SatisfiesEinsteinVacuum4 g U) :
    TruthMines.DegenerateErgoregionKillingExtension.SatisfiesEinsteinVacuum4
      (toLegMetric4 g) (toLeg4 '' U) where
  toIsSmoothLorentzianMetric4 :=
    toLeg_isSmoothLorentzianMetric4 hvac.isOpen_domain hvac.smooth hvac.lorentzian
  ricci_zero := by
    rintro y ⟨x, hx, rfl⟩ μ ν
    rw [leg_ricci4_eq]
    exact hvac.ricci_zero x hx μ ν

lemma toLeg_isKillingField4 {X : VecField4} {g : Sym2Field4} {U : Set Vec4}
    (hSm : ContDiffOn ℝ (⊤ : ℕ∞) X U) (hKill : IsKillingField4 X g U) :
    TruthMines.DegenerateErgoregionKillingExtension.IsKillingField4
      (toLegVecField4 X) (toLegMetric4 g) (toLeg4 '' U) where
  smooth := fun μ => by
    have hproj : ContDiff ℝ (⊤ : ℕ∞) (fun z : Vec4 => z μ) :=
      (EuclideanSpace.proj μ : Vec4 →L[ℝ] ℝ).contDiff
    have hXμ : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : Vec4 => X x μ) U :=
      hproj.comp_contDiffOn hSm
    exact hXμ.comp toLeg4.symm.contDiff.contDiffOn
      (by rintro y ⟨x, hx, rfl⟩; simpa using hx)
  killing := by
    rintro y ⟨x, hx, rfl⟩ μ ν
    rw [leg_lieDerivMetric4_eq]
    exact hKill x hx μ ν

lemma ofLeg_isKillingField4 {X : LegVecField4} {g : Sym2Field4} {U : Set Vec4}
    (hKill : TruthMines.DegenerateErgoregionKillingExtension.IsKillingField4
      X (toLegMetric4 g) (toLeg4 '' U)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (ofLegVecField4 X) U ∧
    IsKillingField4 (ofLegVecField4 X) g U := by
  have hmap : MapsTo toLeg4 U (toLeg4 '' U) := Set.mapsTo_image toLeg4 U
  have hpi : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : Vec4 => X (toLeg4 x)) U :=
    contDiffOn_pi.mpr fun μ =>
      (hKill.smooth μ).comp toLeg4.contDiff.contDiffOn hmap
  refine ⟨toLeg4.symm.contDiff.comp_contDiffOn hpi, ?_⟩
  intro x hx μ ν
  have h1 := hKill.killing (toLeg4 x) ⟨x, hx, rfl⟩ μ ν
  rw [← toLegVecField4_ofLegVecField4 X, leg_lieDerivMetric4_eq] at h1
  exact h1

/-- Complete effective `2π`-periodic stationary Killing flow `(Z, Φ)` on a stationary open cylinder
`U = stationaryCylinder4 W` without reference to a specific horizon slice `H` (used during
intermediate extensions across subregions of `Ω₃`, then upgraded to
`IsEffectivePeriodicKillingFlow4` once `H ⊆ U`). -/
structure IsStationaryEffectivePeriodicFlow4
    (Z : VecField4) (Φ : ℝ → Vec4 → Vec4) (g : Sym2Field4) (U : Set Vec4) : Prop where
  smooth_Z : ContDiffOn ℝ (⊤ : ℕ∞) Z U
  killing_Z : IsKillingField4 Z g U
  commutes_stationary : ∀ x ∈ U, lieBracket4 stationaryVec4 Z x = 0
  smooth_flow : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry Φ) (Set.univ ×ˢ U)
  flow_maps : ∀ θ : ℝ, MapsTo (Φ θ) U U
  flow_zero : ∀ x ∈ U, Φ 0 x = x
  flow_add : ∀ θ₁ θ₂ : ℝ, ∀ x ∈ U, Φ (θ₁ + θ₂) x = Φ θ₁ (Φ θ₂ x)
  flow_stationary : ∀ θ s : ℝ, ∀ x ∈ U, Φ θ (stationaryFlow4 s x) = stationaryFlow4 s (Φ θ x)
  flow_generator : ∀ x ∈ U, ∀ μ : Fin 4, HasDerivAt (fun θ => Φ θ x μ) (Z x μ) 0
  flow_period : ∀ x ∈ U, Φ (2 * Real.pi) x = x
  effective_period : ∀ θ ∈ Ioo (0 : ℝ) (2 * Real.pi), ∃ x ∈ U, Φ θ x ≠ x

lemma toLeg_stationaryEffectivePeriodicFlow4
    {Z : VecField4} {Φ : ℝ → Vec4 → Vec4} {g : Sym2Field4} {U : Set Vec4}
    (h : IsStationaryEffectivePeriodicFlow4 Z Φ g U) :
    TruthMines.DegenerateErgoregionKillingExtension.IsEffectivePeriodicKillingFlow4
      (toLegVecField4 Z)
      (fun θ y => toLeg4 (Φ θ (toLeg4.symm y)))
      (toLegMetric4 g) (toLeg4 '' U) where
  killing := toLeg_isKillingField4 h.smooth_Z h.killing_Z
  commutes_stationary := by
    rintro y ⟨x, hx, rfl⟩
    rw [← toLegVecField4_stationaryVec4, leg_lieBracket4_eq, h.commutes_stationary x hx]
    simp
  flow_smooth := fun μ => by
    have hmap : MapsTo (fun p : ℝ × LegVec4 => (p.1, toLeg4.symm p.2))
        (Set.univ ×ˢ (toLeg4 '' U)) (Set.univ ×ˢ U) := by
      rintro ⟨θ, y⟩ ⟨_, x, hx, rfl⟩
      exact ⟨trivial, by simpa using hx⟩
    have harg : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × LegVec4 => (p.1, toLeg4.symm p.2)) :=
      contDiff_fst.prodMk (toLeg4.symm.contDiff.comp contDiff_snd)
    have hproj : ContDiff ℝ (⊤ : ℕ∞) (fun z : Vec4 => z μ) :=
      (EuclideanSpace.proj μ : Vec4 →L[ℝ] ℝ).contDiff
    exact hproj.comp_contDiffOn (h.smooth_flow.comp harg.contDiffOn hmap)
  flow_maps := by
    rintro θ y ⟨x, hx, rfl⟩
    refine ⟨Φ θ x, h.flow_maps θ hx, ?_⟩
    simp
  flow_zero := by
    rintro y ⟨x, hx, rfl⟩
    simp [h.flow_zero x hx]
  flow_add := by
    rintro θ₁ θ₂ y ⟨x, hx, rfl⟩
    simp [h.flow_add θ₁ θ₂ x hx]
  flow_stationary := by
    rintro θ s y ⟨x, hx, rfl⟩
    rw [← toLeg4_stationaryFlow4, toLeg4.symm_apply_apply, toLeg4.symm_apply_apply,
      h.flow_stationary θ s x hx, toLeg4_stationaryFlow4]
  flow_generator := by
    rintro y ⟨x, hx, rfl⟩ μ
    have hhd := h.flow_generator x hx μ
    simpa [toLegVecField4] using hhd.deriv
  flow_period := by
    rintro y ⟨x, hx, rfl⟩
    simp [h.flow_period x hx]
  effective_period := by
    intro θ h0 h2pi
    obtain ⟨x, hx, hne⟩ := h.effective_period θ ⟨h0, h2pi⟩
    refine ⟨toLeg4 x, ⟨x, hx, rfl⟩, ?_⟩
    intro heq
    apply hne
    apply toLeg4.injective
    simpa using heq

lemma ofLeg_stationaryEffectivePeriodicFlow4
    {Z : LegVecField4} {Φ : ℝ → LegVec4 → LegVec4} {g : Sym2Field4} {U : Set Vec4}
    (hOpen : IsOpen U)
    (h : TruthMines.DegenerateErgoregionKillingExtension.IsEffectivePeriodicKillingFlow4
      Z Φ (toLegMetric4 g) (toLeg4 '' U)) :
    IsStationaryEffectivePeriodicFlow4
      (ofLegVecField4 Z)
      (fun θ x => toLeg4.symm (Φ θ (toLeg4 x)))
      g U := by
  obtain ⟨hZ_sm, hZ_kill⟩ := ofLeg_isKillingField4 h.killing
  have hmap_prod : MapsTo (fun p : ℝ × Vec4 => (p.1, toLeg4 p.2))
      (Set.univ ×ˢ U) (Set.univ ×ˢ (toLeg4 '' U)) := by
    rintro ⟨θ, x⟩ ⟨_, hx⟩
    exact ⟨trivial, x, hx, rfl⟩
  have harg : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec4 => (p.1, toLeg4 p.2)) :=
    contDiff_fst.prodMk (toLeg4.contDiff.comp contDiff_snd)
  have hΦ_pi : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec4 => Φ p.1 (toLeg4 p.2))
      (Set.univ ×ˢ U) :=
    contDiffOn_pi.mpr fun μ => (h.flow_smooth μ).comp harg.contDiffOn hmap_prod
  refine
    { smooth_Z := hZ_sm
      killing_Z := hZ_kill
      commutes_stationary := fun x hx => by
        apply toLeg4.injective
        rw [← leg_lieBracket4_eq, toLegVecField4_stationaryVec4, toLegVecField4_ofLegVecField4,
          h.commutes_stationary (toLeg4 x) ⟨x, hx, rfl⟩]
        simp
      smooth_flow := toLeg4.symm.contDiff.comp_contDiffOn hΦ_pi
      flow_maps := fun θ x hx => by
        dsimp only
        obtain ⟨x', hx', hEq⟩ := h.flow_maps θ (toLeg4 x) ⟨x, hx, rfl⟩
        have : toLeg4.symm (Φ θ (toLeg4 x)) = x' := by
          rw [← hEq, toLeg4.symm_apply_apply]
        rwa [this]
      flow_zero := fun x hx => by
        rw [h.flow_zero (toLeg4 x) ⟨x, hx, rfl⟩, toLeg4.symm_apply_apply]
      flow_add := fun θ₁ θ₂ x hx => by
        simp [h.flow_add θ₁ θ₂ (toLeg4 x) ⟨x, hx, rfl⟩]
      flow_stationary := fun θ s x hx => by
        rw [toLeg4_stationaryFlow4, h.flow_stationary θ s (toLeg4 x) ⟨x, hx, rfl⟩]
        apply toLeg4.injective
        rw [toLeg4.apply_symm_apply, toLeg4_stationaryFlow4, toLeg4.apply_symm_apply]
      flow_generator := fun x hx μ => by
        have hOpen_prod : IsOpen (Set.univ ×ˢ (toLeg4 '' U) : Set (ℝ × LegVec4)) :=
          isOpen_univ.prod (toLeg4.toHomeomorph.isOpenMap U hOpen)
        have hmem : ((0 : ℝ), toLeg4 x) ∈ (Set.univ ×ˢ (toLeg4 '' U) : Set (ℝ × LegVec4)) :=
          ⟨trivial, x, hx, rfl⟩
        have hcd : ContDiffAt ℝ (⊤ : ℕ∞) (fun θ : ℝ => Φ θ (toLeg4 x) μ) 0 :=
          ((h.flow_smooth μ).contDiffAt (hOpen_prod.mem_nhds hmem)).comp 0
            (contDiffAt_id.prodMk contDiffAt_const)
        have hdiff : DifferentiableAt ℝ (fun θ : ℝ => Φ θ (toLeg4 x) μ) 0 :=
          (hcd.of_le (by simp)).differentiableAt one_ne_zero
        have hhd := hdiff.hasDerivAt
        rw [h.flow_generator (toLeg4 x) ⟨x, hx, rfl⟩ μ] at hhd
        exact hhd
      flow_period := fun x hx => by
        rw [h.flow_period (toLeg4 x) ⟨x, hx, rfl⟩, toLeg4.symm_apply_apply]
      effective_period := fun θ hθ => by
        obtain ⟨y, ⟨x, hx, rfl⟩, hne⟩ := h.effective_period θ hθ.1 hθ.2
        refine ⟨x, hx, ?_⟩
        intro heq
        apply hne
        have := congrArg toLeg4 heq
        simpa using this }

/-! ### 3. Pullback Isometry of Periodic Killing Flows and Wrapped `S`-Free Theorems -/

lemma leg_pullbackSym2_4_eq (Φ : Vec4 → Vec4) (g : Sym2Field4) (x : Vec4) :
    TruthMines.DegenerateErgoregionKillingExtension.pullbackSym2_4
      (fun y => toLeg4 (Φ (toLeg4.symm y))) (toLegMetric4 g) (toLeg4 x) =
      pullbackSym2_4 Φ g x := by
  have hjac :
      TruthMines.DegenerateErgoregionKillingExtension.jacobianMat4
        (fun y => toLeg4 (Φ (toLeg4.symm y))) (toLeg4 x) =
        jacobianMat4 Φ x := by
    ext m a
    exact leg_pderiv4_comp a (fun z => Φ z m) x
  ext a b
  unfold TruthMines.DegenerateErgoregionKillingExtension.pullbackSym2_4
    pullbackSym2_4 toLegMetric4
  rw [hjac, toLeg4.symm_apply_apply, toLeg4.symm_apply_apply]

lemma stationaryEffectivePeriodicFlow4_time_indep
    {W : Set Vec3} (hW : IsOpen W)
    {Z : VecField4} {Φ : ℝ → Vec4 → Vec4} {g : Sym2Field4}
    (h : IsStationaryEffectivePeriodicFlow4 Z Φ g (stationaryCylinder4 W)) :
    ∀ q ∈ W, ∀ t : ℝ, Z (spacetimePoint4 t q) = Z (spacetimePoint4 0 q) := by
  intro q hq t
  have hOpenU : IsOpen (stationaryCylinder4 W) :=
    hW.preimage ((WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv.continuous.comp
      (continuous_pi fun i => (EuclideanSpace.proj i.succ).continuous))
  ext μ
  let γ : ℝ → ℝ := fun s => Z (spacetimePoint4 s q) μ
  have hderiv0 : ∀ s : ℝ, HasDerivAt γ 0 s := by
    intro s
    have hxs : spacetimePoint4 s q ∈ stationaryCylinder4 W := by
      change spatialProj4 (spacetimePoint4 s q) ∈ W
      have : spatialProj4 (spacetimePoint4 s q) = q := by
        ext i; simp [spatialProj4, spacetimePoint4]
      rw [this]; exact hq
    have hZμ : ContDiffAt ℝ (⊤ : ℕ∞) (fun x : Vec4 => Z x μ) (spacetimePoint4 s q) :=
      ((EuclideanSpace.proj μ : Vec4 →L[ℝ] ℝ).contDiff.comp_contDiffOn h.smooth_Z).contDiffAt
        (hOpenU.mem_nhds hxs)
    have hdiff : DifferentiableAt ℝ (fun x : Vec4 => Z x μ) (spacetimePoint4 s q) :=
      (hZμ.of_le (by simp)).differentiableAt one_ne_zero
    have hline : HasDerivAt (fun τ : ℝ => spacetimePoint4 τ q) (basisVec4 0) s := by
      have hlin : (fun τ : ℝ => spacetimePoint4 τ q) =
          (fun τ : ℝ => spacetimePoint4 0 q + τ • basisVec4 0) := by
        funext τ
        ext ν
        cases ν using Fin.cases with
        | zero =>
          change τ = 0 + τ * (basisVec4 0) 0
          have : (basisVec4 0 : Vec4) 0 = 1 := by
            change (Pi.single (0 : Fin 4) (1 : ℝ) : Fin 4 → ℝ) 0 = 1; simp
          rw [this]; ring
        | succ i =>
          change q i = q i + τ * (basisVec4 0) i.succ
          have : (basisVec4 0 : Vec4) i.succ = 0 := by
            change (Pi.single (0 : Fin 4) (1 : ℝ) : Fin 4 → ℝ) i.succ = 0; simp
          rw [this]; ring
      rw [hlin]
      simpa using ((hasDerivAt_id s).smul_const (basisVec4 0)).const_add (spacetimePoint4 0 q)
    have hcomp := hdiff.hasFDerivAt.comp_hasDerivAt s hline
    have hbr := congrArg (fun v : Vec4 => v μ) (h.commutes_stationary (spacetimePoint4 s q) hxs)
    have hp0 : pderiv4 0 (fun x => Z x μ) (spacetimePoint4 s q) = 0 := by
      unfold lieBracket4 stationaryVec4 at hbr
      change (∑ ν : Fin 4,
          ((basisVec4 0) ν * pderiv4 ν (fun z => Z z μ) (spacetimePoint4 s q) -
           Z (spacetimePoint4 s q) ν * pderiv4 ν (fun _ => (basisVec4 0) μ) (spacetimePoint4 s q))) = 0
        at hbr
      have hconst : ∀ ν : Fin 4, pderiv4 ν (fun _ : Vec4 => (basisVec4 0) μ) (spacetimePoint4 s q) = 0 := by
        intro ν; unfold pderiv4; simp
      simp_rw [hconst, mul_zero, sub_zero] at hbr
      have hb0 : ∀ ν : Fin 4, (basisVec4 0 : Vec4) ν = if ν = 0 then 1 else 0 := by
        intro ν; change (Pi.single (0 : Fin 4) (1 : ℝ) : Fin 4 → ℝ) ν = _; simp [Pi.single_apply]
      simp_rw [hb0] at hbr
      simpa using hbr
    rw [show fderiv ℝ (fun x : Vec4 => Z x μ) (spacetimePoint4 s q) (basisVec4 0) =
        pderiv4 0 (fun x => Z x μ) (spacetimePoint4 s q) from rfl, hp0] at hcomp
    exact hcomp
  exact is_const_of_deriv_eq_zero (fun s => (hderiv0 s).differentiableAt)
    (fun s => (hderiv0 s).deriv) t 0

/-- Every smooth `2π`-periodic Killing flow `(Z, Φ)` on `stationaryCylinder4 W` acts by exact
metric pullbacks `(Φ θ)^* g = g` for all `θ ∈ ℝ`. -/
lemma pullbackSym2_4_eq_of_stationaryEffectivePeriodicFlow4
    {W : Set Vec3} (hW : IsOpen W)
    {g : Sym2Field4}
    (hSm : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x μ ν) (stationaryCylinder4 W))
    (hLor : IsLorentzianMetric4 g (stationaryCylinder4 W))
    {Z : VecField4} {Φ : ℝ → Vec4 → Vec4}
    (hFlow : IsStationaryEffectivePeriodicFlow4 Z Φ g (stationaryCylinder4 W)) :
    ∀ θ : ℝ, ∀ x ∈ stationaryCylinder4 W, pullbackSym2_4 (Φ θ) g x = g x := by
  intro θ x₀ hx₀
  let W_leg : Set LegVec3 := toLeg3 '' W
  have hW_leg : IsOpen W_leg := toLeg3.toHomeomorph.isOpenMap W hW
  have hU_eq : toLeg4 '' stationaryCylinder4 W =
      TruthMines.DegenerateErgoregionKillingExtension.stationaryCylinder4 W_leg :=
    stationaryCylinder4_image_toLeg4 W
  have hOpenU : IsOpen (stationaryCylinder4 W) :=
    hW.preimage ((WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv.continuous.comp
      (continuous_pi fun i => (EuclideanSpace.proj i.succ).continuous))
  have hg_leg : TruthMines.DegenerateErgoregionKillingExtension.IsSmoothLorentzianMetric4
      (toLegMetric4 g) (TruthMines.DegenerateErgoregionKillingExtension.stationaryCylinder4 W_leg) := by
    rw [← hU_eq]
    exact toLeg_isSmoothLorentzianMetric4 hOpenU hSm hLor
  have hFlow_leg : TruthMines.DegenerateErgoregionKillingExtension.IsEffectivePeriodicKillingFlow4
      (toLegVecField4 Z) (fun τ y => toLeg4 (Φ τ (toLeg4.symm y))) (toLegMetric4 g)
      (TruthMines.DegenerateErgoregionKillingExtension.stationaryCylinder4 W_leg) := by
    rw [← hU_eq]
    exact toLeg_stationaryEffectivePeriodicFlow4 hFlow
  let Φ_leg : ℝ → LegVec4 → LegVec4 := fun τ y => toLeg4 (Φ τ (toLeg4.symm y))
  let y₀ : LegVec4 := toLeg4 x₀
  have hy₀ : y₀ ∈ TruthMines.DegenerateErgoregionKillingExtension.stationaryCylinder4 W_leg := by
    rw [← hU_eq]; exact ⟨x₀, hx₀, rfl⟩
  have hZ_time := stationaryEffectivePeriodicFlow4_time_indep hW hFlow
  have hZ_leg_time : ∀ u ∈ W_leg, ∀ t : ℝ,
      toLegVecField4 Z (TruthMines.DegenerateErgoregionKillingExtension.spacetimePoint4 t u) =
        toLegVecField4 Z (TruthMines.DegenerateErgoregionKillingExtension.spacetimePoint4 0 u) := by
    rintro u ⟨q, hq, rfl⟩ t
    simp only [toLegVecField4, ← toLeg4_spacetimePoint4, toLeg4.symm_apply_apply]
    rw [hZ_time q hq t]
  -- Reduce `θ` modulo `2π` to `r ∈ [0, 2π]`
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  let k : ℤ := ⌊θ / (2 * Real.pi)⌋
  let r : ℝ := θ - (k : ℝ) * (2 * Real.pi)
  have hr_mem : r ∈ Icc (0 : ℝ) (2 * Real.pi) := by
    refine ⟨?_, ?_⟩
    · have hle : (k : ℝ) ≤ θ / (2 * Real.pi) := Int.floor_le _
      have := (le_div_iff₀ h2pi_pos).mp hle
      dsimp [r]; linarith
    · have hlt : θ / (2 * Real.pi) < (k : ℝ) + 1 := Int.lt_floor_add_one _
      have := (div_lt_iff₀ h2pi_pos).mp hlt
      dsimp [r]; linarith
  have hΦ_per_int : ∀ (m : ℤ) (y : LegVec4),
      y ∈ TruthMines.DegenerateErgoregionKillingExtension.stationaryCylinder4 W_leg →
      Φ_leg (r + (m : ℝ) * (2 * Real.pi)) y = Φ_leg r y := by
    intro m
    induction m using Int.induction_on with
    | zero =>
      intro y _; simp
    | succ n ih =>
      intro y hy
      push_cast
      have hih : Φ_leg (r + (n : ℝ) * (2 * Real.pi)) y = Φ_leg r y := by
        simpa using ih y hy
      have hadd := hFlow_leg.flow_add (2 * Real.pi) (r + (n : ℝ) * (2 * Real.pi)) y hy
      change Φ_leg (2 * Real.pi + (r + (n : ℝ) * (2 * Real.pi))) y =
        Φ_leg (2 * Real.pi) (Φ_leg (r + (n : ℝ) * (2 * Real.pi)) y) at hadd
      have hper := hFlow_leg.flow_period (Φ_leg r y) (hFlow_leg.flow_maps r y hy)
      change Φ_leg (2 * Real.pi) (Φ_leg r y) = Φ_leg r y at hper
      rw [show r + ((n : ℝ) + 1) * (2 * Real.pi) =
          2 * Real.pi + (r + (n : ℝ) * (2 * Real.pi)) by ring,
        hadd, hih, hper]
    | pred n ih =>
      intro y hy
      push_cast
      have hprev : Φ_leg (r + (-(n : ℝ)) * (2 * Real.pi)) y = Φ_leg r y := by
        simpa using ih y hy
      have hstep : Φ_leg (2 * Real.pi + (r + (-(n : ℝ) - 1) * (2 * Real.pi))) y =
          Φ_leg (r + (-(n : ℝ)) * (2 * Real.pi)) y := by
        congr 1; ring
      have hadd := hFlow_leg.flow_add (2 * Real.pi) (r + (-(n : ℝ) - 1) * (2 * Real.pi)) y hy
      change Φ_leg (2 * Real.pi + (r + (-(n : ℝ) - 1) * (2 * Real.pi))) y =
        Φ_leg (2 * Real.pi) (Φ_leg (r + (-(n : ℝ) - 1) * (2 * Real.pi)) y) at hadd
      have hper := hFlow_leg.flow_period (Φ_leg (r + (-(n : ℝ) - 1) * (2 * Real.pi)) y)
        (hFlow_leg.flow_maps _ y hy)
      change Φ_leg (2 * Real.pi) (Φ_leg (r + (-(n : ℝ) - 1) * (2 * Real.pi)) y) =
        Φ_leg (r + (-(n : ℝ) - 1) * (2 * Real.pi)) y at hper
      rw [hadd, hper] at hstep
      rw [hstep, hprev]
  -- Compact orbit slice of `y₀`
  have hΦ_cont_orb : ContinuousOn (fun τ : ℝ =>
      TruthMines.DegenerateErgoregionKillingExtension.spatialProj4 (Φ_leg τ y₀))
      (Icc (0 : ℝ) (2 * Real.pi)) := by
    have hOpen_prod : IsOpen ((Set.univ : Set ℝ) ×ˢ
        TruthMines.DegenerateErgoregionKillingExtension.stationaryCylinder4 W_leg) :=
      isOpen_univ.prod hg_leg.open_domain
    refine continuousOn_pi.mpr fun i τ hτ => ?_
    have hmem : (τ, y₀) ∈ (Set.univ : Set ℝ) ×ˢ
        TruthMines.DegenerateErgoregionKillingExtension.stationaryCylinder4 W_leg := ⟨trivial, hy₀⟩
    have hcont_at : ContinuousAt (fun p : ℝ × LegVec4 => Φ_leg p.1 p.2 i.succ) (τ, y₀) :=
      (hFlow_leg.flow_smooth i.succ).continuousOn.continuousAt (hOpen_prod.mem_nhds hmem)
    have hpair : ContinuousAt (fun s : ℝ => (s, y₀)) τ :=
      continuousAt_id.prodMk continuousAt_const
    exact (ContinuousAt.comp (g := fun p : ℝ × LegVec4 => Φ_leg p.1 p.2 i.succ)
      (f := fun s : ℝ => (s, y₀)) hcont_at hpair).continuousWithinAt
  let C_orb : Set LegVec3 :=
    (fun τ : ℝ => TruthMines.DegenerateErgoregionKillingExtension.spatialProj4 (Φ_leg τ y₀)) ''
      Icc (0 : ℝ) (2 * Real.pi)
  have hC_cpt : IsCompact C_orb := isCompact_Icc.image_of_continuousOn hΦ_cont_orb
  have hC_sub : C_orb ⊆ W_leg := by
    rintro u ⟨τ, _, rfl⟩
    exact hFlow_leg.flow_maps τ y₀ hy₀
  obtain ⟨V₁, Z_cut, Φ_cut, hV₁_open, hC_V₁, hV₁_sub,
    hZ_cut_cd, _, hZ_cut_V₁, hΦ_cut_cd, hΦ_zero, hΦ_add, _, hΦ_ode⟩ :=
    TruthMines.DegenerateErgoregionKillingExtension.exists_global_stationary_cutoff_flow4
      hW_leg hC_cpt hC_sub hFlow_leg.killing.smooth hZ_leg_time
  -- Find an open neighborhood `O₀ ⊆ cyl(V₁)` of `y₀` kept inside `cyl(V₁)` throughout `[0, 2π]`
  let U₁ : Set LegVec4 := TruthMines.DegenerateErgoregionKillingExtension.stationaryCylinder4 V₁
  have hU₁_open : IsOpen U₁ :=
    TruthMines.DegenerateErgoregionKillingExtension.isOpen_stationaryCylinder4 hV₁_open
  have hU₁_sub : U₁ ⊆ TruthMines.DegenerateErgoregionKillingExtension.stationaryCylinder4 W_leg :=
    fun _ hy => hV₁_sub hy
  have hy₀_U₁ : y₀ ∈ U₁ := by
    have h0_eq : Φ_leg 0 y₀ = y₀ := hFlow_leg.flow_zero y₀ hy₀
    have hmem : TruthMines.DegenerateErgoregionKillingExtension.spatialProj4 (Φ_leg 0 y₀) ∈ V₁ :=
      hC_V₁ ⟨0, ⟨le_rfl, le_of_lt h2pi_pos⟩, rfl⟩
    rwa [h0_eq] at hmem
  have hΦ_joint_cont : ContinuousOn (fun p : ℝ × LegVec4 => Φ_leg p.1 p.2)
      (Set.univ ×ˢ TruthMines.DegenerateErgoregionKillingExtension.stationaryCylinder4 W_leg) :=
    continuousOn_pi.mpr fun μ => (hFlow_leg.flow_smooth μ).continuousOn
  classical
  have hex_nbhd : ∀ τ : ℝ,
      ∃ (A : Set ℝ) (B : Set LegVec4),
        IsOpen A ∧ τ ∈ A ∧ IsOpen B ∧ y₀ ∈ B ∧
        B ⊆ U₁ ∧
        (τ ∈ Icc (0 : ℝ) (2 * Real.pi) → ∀ s ∈ A, ∀ y ∈ B, Φ_leg s y ∈ U₁) := by
    intro τ
    by_cases hτ : τ ∈ Icc (0 : ℝ) (2 * Real.pi)
    · have hmem_U₁ : Φ_leg τ y₀ ∈ U₁ := hC_V₁ ⟨τ, hτ, rfl⟩
      have hOpen_prod : IsOpen ((Set.univ : Set ℝ) ×ˢ
          TruthMines.DegenerateErgoregionKillingExtension.stationaryCylinder4 W_leg) :=
        isOpen_univ.prod hg_leg.open_domain
      have hcat : ContinuousAt (fun p : ℝ × LegVec4 => Φ_leg p.1 p.2) (τ, y₀) :=
        hΦ_joint_cont.continuousAt (hOpen_prod.mem_nhds ⟨trivial, hy₀⟩)
      have hpre : (fun p : ℝ × LegVec4 => Φ_leg p.1 p.2) ⁻¹' U₁ ∈ 𝓝 (τ, y₀) :=
        hcat.preimage_mem_nhds (hU₁_open.mem_nhds hmem_U₁)
      rw [nhds_prod_eq, Filter.mem_prod_iff] at hpre
      obtain ⟨A₀, hA₀, B₀, hB₀, hsub⟩ := hpre
      obtain ⟨A, hA_sub, hA_open, hτA⟩ := mem_nhds_iff.mp hA₀
      obtain ⟨B', hB'_sub, hB'_open, hyB'⟩ := mem_nhds_iff.mp hB₀
      exact ⟨A, B' ∩ U₁, hA_open, hτA, hB'_open.inter hU₁_open, ⟨hyB', hy₀_U₁⟩,
        inter_subset_right, fun _ s hs y hy =>
          hsub (show (s, y) ∈ A₀ ×ˢ B₀ from ⟨hA_sub hs, hB'_sub hy.1⟩)⟩
    · exact ⟨Set.univ, U₁, isOpen_univ, trivial, hU₁_open, hy₀_U₁, Subset.rfl,
        fun hcontra => False.elim (hτ hcontra)⟩
  choose A_fn B_fn hA_open hτA hB_open hyB hB_U₁ hAB_maps using hex_nbhd
  obtain ⟨F_cov, hF_sub, hF_cov⟩ :=
    isCompact_Icc.elim_nhds_subcover A_fn (fun τ _ => (hA_open τ).mem_nhds (hτA τ))
  let O₀ : Set LegVec4 := U₁ ∩ ⋂ τ ∈ F_cov, B_fn τ
  have hO₀_open : IsOpen O₀ :=
    hU₁_open.inter (isOpen_biInter_finset fun τ _ => hB_open τ)
  have hy₀_O₀ : y₀ ∈ O₀ :=
    ⟨hy₀_U₁, Set.mem_iInter₂.mpr fun τ _ => hyB τ⟩
  have hO₀_traj : ∀ y ∈ O₀, ∀ s ∈ Icc (0 : ℝ) (2 * Real.pi), Φ_leg s y ∈ U₁ := by
    intro y hy s hs
    obtain ⟨τ, hτF, hsA⟩ := Set.mem_iUnion₂.mp (hF_cov hs)
    exact hAB_maps τ (hF_sub τ hτF) s hsA y (Set.mem_iInter₂.mp hy.2 τ hτF)
  -- By ODE uniqueness on `[0, 2π]`, `Φ_leg s y = Φ_cut s y` for all `y ∈ O₀` and `s ∈ [0, 2π]`
  have hFlow_p := hFlow_leg.toIsPeriodicKillingFlow4
  have heq_on_O₀ : ∀ y ∈ O₀, ∀ s ∈ Icc (0 : ℝ) (2 * Real.pi), Φ_leg s y = Φ_cut s y := by
    intro y hy
    exact TruthMines.DegenerateErgoregionKillingExtension.ode_unique_on_Icc
      isOpen_univ (hZ_cut_cd.contDiffOn.of_le (by simp))
      (⟨le_rfl, le_of_lt h2pi_pos⟩ : (0 : ℝ) ∈ Icc 0 (2 * Real.pi))
      (fun _ _ => trivial) (fun _ _ => trivial)
      (fun s hs μ => by
        rw [hZ_cut_V₁ (Φ_leg s y) (hO₀_traj y hy s hs)]
        exact hFlow_p.hasDerivAt_flow hg_leg.open_domain (hU₁_sub hy.1) s μ)
      (fun s _ μ => hΦ_ode s y μ)
      (by
        have h0 : Φ_leg 0 y = y := hFlow_leg.flow_zero y (hU₁_sub hy.1)
        rw [h0, hΦ_zero y])
  -- Hence `Φ_leg θ =ᶠ[𝓝 y₀] Φ_cut r`
  have hev_θ : Φ_leg θ =ᶠ[𝓝 y₀] Φ_cut r := by
    filter_upwards [hO₀_open.mem_nhds hy₀_O₀] with y hy
    have hθ_eq : θ = r + (k : ℝ) * (2 * Real.pi) := by dsimp [r]; ring
    rw [hθ_eq, hΦ_per_int k y (hU₁_sub hy.1)]
    exact heq_on_O₀ y hy r hr_mem
  have hZ_cut_kill_U₁ : ∀ y ∈ U₁, ∀ μ ν : Fin 4,
      TruthMines.DegenerateErgoregionKillingExtension.lieDerivMetric4
        Z_cut (toLegMetric4 g) y μ ν = 0 := by
    intro y hy μ ν
    have hevZ : Z_cut =ᶠ[𝓝 y] toLegVecField4 Z := by
      filter_upwards [hU₁_open.mem_nhds hy] with z hz
      exact hZ_cut_V₁ z hz
    have hpZ : ∀ a b : Fin 4,
        TruthMines.DegenerateErgoregionKillingExtension.pderiv4 a (fun z => Z_cut z b) y =
          TruthMines.DegenerateErgoregionKillingExtension.pderiv4 a
            (fun z => toLegVecField4 Z z b) y := by
      intro a b
      unfold TruthMines.DegenerateErgoregionKillingExtension.pderiv4
      have hevb : (fun z : LegVec4 => Z_cut z b) =ᶠ[𝓝 y] (fun z : LegVec4 => toLegVecField4 Z z b) :=
        hevZ.mono fun z hz => congr_fun hz b
      rw [hevb.fderiv_eq]
    unfold TruthMines.DegenerateErgoregionKillingExtension.lieDerivMetric4
    simp_rw [hZ_cut_V₁ y hy, hpZ]
    exact hFlow_leg.killing.killing y (hU₁_sub hy) μ ν
  have hiso_cut :
      TruthMines.DegenerateErgoregionKillingExtension.pullbackSym2_4
        (Φ_cut r) (toLegMetric4 g) y₀ = toLegMetric4 g y₀ :=
    TruthMines.DegenerateErgoregionKillingExtension.pullbackSym2_4_eq_of_killing_trajectory4
      hg_leg hU₁_sub hΦ_cut_cd hΦ_zero hΦ_add hΦ_ode hZ_cut_kill_U₁ hr_mem.1
      (fun t ht => by
        have ht' : t ∈ Icc (0 : ℝ) (2 * Real.pi) := ⟨ht.1, ht.2.trans hr_mem.2⟩
        rw [← heq_on_O₀ y₀ hy₀_O₀ t ht']
        exact hO₀_traj y₀ hy₀_O₀ t ht')
  have hjac_eq :
      TruthMines.DegenerateErgoregionKillingExtension.jacobianMat4 (Φ_leg θ) y₀ =
        TruthMines.DegenerateErgoregionKillingExtension.jacobianMat4 (Φ_cut r) y₀ := by
    ext m a
    change TruthMines.DegenerateErgoregionKillingExtension.pderiv4 a (fun z => Φ_leg θ z m) y₀ =
      TruthMines.DegenerateErgoregionKillingExtension.pderiv4 a (fun z => Φ_cut r z m) y₀
    unfold TruthMines.DegenerateErgoregionKillingExtension.pderiv4
    have hevm : (fun z : LegVec4 => Φ_leg θ z m) =ᶠ[𝓝 y₀] (fun z : LegVec4 => Φ_cut r z m) :=
      hev_θ.mono fun z hz => congr_fun hz m
    rw [hevm.fderiv_eq]
  have hpb_leg :
      TruthMines.DegenerateErgoregionKillingExtension.pullbackSym2_4
        (Φ_leg θ) (toLegMetric4 g) y₀ = toLegMetric4 g y₀ := by
    unfold TruthMines.DegenerateErgoregionKillingExtension.pullbackSym2_4
    rw [hjac_eq, hev_θ.self_of_nhds]
    exact hiso_cut
  rw [← leg_pullbackSym2_4_eq (Φ θ) g x₀]
  simpa [y₀, toLegMetric4] using hpb_leg

/-- Upgrades `IsStationaryEffectivePeriodicFlow4` on `stationaryCylinder4 W` to
`Statement.lean`'s `IsEffectivePeriodicKillingFlow4` whenever `H ⊆ stationaryCylinder4 W` is
preserved and acted on effectively by `Φ`. -/
lemma IsStationaryEffectivePeriodicFlow4.toEffectivePeriodicKillingFlow4
    {W : Set Vec3} (hW : IsOpen W)
    {g : Sym2Field4}
    (hSm : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x μ ν) (stationaryCylinder4 W))
    (hLor : IsLorentzianMetric4 g (stationaryCylinder4 W))
    {Z : VecField4} {Φ : ℝ → Vec4 → Vec4} {H : Set Vec4}
    (hFlow : IsStationaryEffectivePeriodicFlow4 Z Φ g (stationaryCylinder4 W))
    (hH_sub : H ⊆ stationaryCylinder4 W)
    (hH_maps : ∀ θ : ℝ, MapsTo (Φ θ) H H)
    (hH_eff : ∀ θ ∈ Ioo (0 : ℝ) (2 * Real.pi), ∃ x ∈ H, Φ θ x ≠ x) :
    IsEffectivePeriodicKillingFlow4 g stationaryVec4 stationaryFlow4 Z Φ
      (stationaryCylinder4 W) H where
  isOpen_domain :=
    hW.preimage ((WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv.continuous.comp
      (continuous_pi fun i => (EuclideanSpace.proj i.succ).continuous))
  horizon_subset := hH_sub
  stationary_invariant := fun s x hx => by
    change spatialProj4 (stationaryFlow4 s x) ∈ W
    have : spatialProj4 (stationaryFlow4 s x) = spatialProj4 x := by
      ext i
      change (x + s • basisVec4 0) i.succ = x i.succ
      have hb : (basisVec4 0 : Vec4) i.succ = 0 := by
        change (Pi.single (0 : Fin 4) (1 : ℝ) : Fin 4 → ℝ) i.succ = 0; simp
      simp [hb]
    rwa [this]
  smooth_Z := hFlow.smooth_Z
  killing_Z := hFlow.killing_Z
  smooth_flow_Z := hFlow.smooth_flow
  flow_mapsTo := hFlow.flow_maps
  horizon_mapsTo := hH_maps
  flow_zero := hFlow.flow_zero
  flow_add := hFlow.flow_add
  flow_period_two_pi := hFlow.flow_period
  flow_effective_on_horizon := hH_eff
  flow_isometry := pullbackSym2_4_eq_of_stationaryEffectivePeriodicFlow4 hW hSm hLor hFlow
  flow_generator := hFlow.flow_generator
  commutes_with_T := hFlow.commutes_stationary
  flows_commute := fun s θ x hx => (hFlow.flow_stationary θ s x hx).symm

/-! ### 4. Wrapped `S`-Free Theorems on `Vec4` and `Vec3` -/

/-- Local Carleman unique continuation of stationary-commuting Killing vector fields across a
strictly `T`-null convex boundary on `Vec4` (`LocalKillingCarleman4.lean:4186`). -/
theorem local_killing_extension_of_strict_T_null_convex_e4
    {W_amb V_f W_neg : Set Vec3}
    (hW_amb : IsOpen W_amb) (hV_f : IsOpen V_f) (hW_neg : IsOpen W_neg)
    (hV_f_sub : V_f ⊆ W_amb) (hW_neg_sub : W_neg ⊆ V_f)
    {g : Sym2Field4}
    (hg_vac : SatisfiesEinsteinVacuum4 g (stationaryCylinder4 W_amb))
    (hT_kill : IsKillingField4 stationaryVec4 g (stationaryCylinder4 W_amb))
    {q₀ : Vec3} (hq₀ : q₀ ∈ V_f)
    {f : Vec4 → ℝ}
    (hf_cd : ContDiffOn ℝ (⊤ : ℕ∞) f (stationaryCylinder4 V_f))
    (hf_stat : ∀ x ∈ stationaryCylinder4 V_f, dirDeriv4 f x (stationaryVec4 x) = 0)
    (hf_convex : IsStrictlyTNullConvexAt4 g stationaryVec4 f (spacetimePoint4 0 q₀))
    (hsub_neg : ∀ q ∈ V_f, f (spacetimePoint4 0 q) < f (spacetimePoint4 0 q₀) → q ∈ W_neg)
    {Z_neg : VecField4}
    (hZ_sm : ContDiffOn ℝ (⊤ : ℕ∞) Z_neg (stationaryCylinder4 W_neg))
    (hZ_kill : IsKillingField4 Z_neg g (stationaryCylinder4 W_neg))
    (hZ_comm : ∀ x ∈ stationaryCylinder4 W_neg, lieBracket4 stationaryVec4 Z_neg x = 0) :
    ∃ (W_ext : Set Vec3) (Z_ext : VecField4),
      IsOpen W_ext ∧ q₀ ∈ W_ext ∧ W_ext ⊆ V_f ∧
      ContDiffOn ℝ (⊤ : ℕ∞) Z_ext (stationaryCylinder4 W_ext) ∧
      IsKillingField4 Z_ext g (stationaryCylinder4 W_ext) ∧
      (∀ q ∈ W_ext, ∀ t : ℝ, Z_ext (spacetimePoint4 t q) = Z_ext (spacetimePoint4 0 q)) ∧
      (∀ x ∈ stationaryCylinder4 W_ext, lieBracket4 stationaryVec4 Z_ext x = 0) ∧
      (∀ x ∈ stationaryCylinder4 W_ext,
        f x < f (spacetimePoint4 0 q₀) → Z_ext x = Z_neg x) := by
  have hvac_leg : TruthMines.DegenerateErgoregionKillingExtension.SatisfiesEinsteinVacuum4
      (toLegMetric4 g)
      (TruthMines.DegenerateErgoregionKillingExtension.stationaryCylinder4 (toLeg3 '' W_amb)) := by
    rw [← stationaryCylinder4_image_toLeg4 W_amb]
    exact toLeg_satisfiesEinsteinVacuum4 hg_vac
  have hT_leg : TruthMines.DegenerateErgoregionKillingExtension.IsKillingField4
      TruthMines.DegenerateErgoregionKillingExtension.stationaryVec4
      (toLegMetric4 g)
      (TruthMines.DegenerateErgoregionKillingExtension.stationaryCylinder4 (toLeg3 '' W_amb)) := by
    rw [← toLegVecField4_stationaryVec4, ← stationaryCylinder4_image_toLeg4 W_amb]
    exact toLeg_isKillingField4 contDiffOn_const hT_kill
  have hf_cd_leg : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => f (toLeg4.symm y))
      (TruthMines.DegenerateErgoregionKillingExtension.stationaryCylinder4 (toLeg3 '' V_f)) := by
    rw [← stationaryCylinder4_image_toLeg4 V_f]
    exact hf_cd.comp toLeg4.symm.contDiff.contDiffOn
      (by rintro y ⟨x, hx, rfl⟩; simpa using hx)
  have hf_stat_leg : ∀ y ∈
      TruthMines.DegenerateErgoregionKillingExtension.stationaryCylinder4 (toLeg3 '' V_f),
      TruthMines.DegenerateErgoregionKillingExtension.dirDeriv4 (fun z => f (toLeg4.symm z)) y
        (TruthMines.DegenerateErgoregionKillingExtension.stationaryVec4 y) = 0 := by
    rw [← stationaryCylinder4_image_toLeg4 V_f]
    rintro y ⟨x, hx, rfl⟩
    rw [← toLegVecField4_stationaryVec4]
    change TruthMines.DegenerateErgoregionKillingExtension.dirDeriv4
      (fun z => f (toLeg4.symm z)) (toLeg4 x) (toLeg4 (stationaryVec4 x)) = 0
    rw [leg_dirDeriv4_comp]
    exact hf_stat x hx
  have hf_conv_leg :
      TruthMines.DegenerateErgoregionKillingExtension.IsStrictlyTNullConvexAt4
        (toLegMetric4 g) TruthMines.DegenerateErgoregionKillingExtension.stationaryVec4
        (fun z => f (toLeg4.symm z))
        (TruthMines.DegenerateErgoregionKillingExtension.spacetimePoint4 0 (toLeg3 q₀)) := by
    rw [← toLegVecField4_stationaryVec4, ← toLeg4_spacetimePoint4]
    exact (leg_isStrictlyTNullConvexAt4_iff g stationaryVec4 f (spacetimePoint4 0 q₀)).mpr hf_convex
  have hsub_leg : ∀ u ∈ toLeg3 '' V_f,
      f (toLeg4.symm (TruthMines.DegenerateErgoregionKillingExtension.spacetimePoint4 0 u)) <
        f (toLeg4.symm (TruthMines.DegenerateErgoregionKillingExtension.spacetimePoint4 0 (toLeg3 q₀))) →
      u ∈ toLeg3 '' W_neg := by
    rintro u ⟨q, hq, rfl⟩ hlt
    simp only [← toLeg4_spacetimePoint4, toLeg4.symm_apply_apply] at hlt
    exact ⟨q, hsub_neg q hq hlt, rfl⟩
  have hZ_leg : TruthMines.DegenerateErgoregionKillingExtension.IsKillingField4
      (toLegVecField4 Z_neg) (toLegMetric4 g)
      (TruthMines.DegenerateErgoregionKillingExtension.stationaryCylinder4 (toLeg3 '' W_neg)) := by
    rw [← stationaryCylinder4_image_toLeg4 W_neg]
    exact toLeg_isKillingField4 hZ_sm hZ_kill
  have hZ_comm_leg : ∀ y ∈
      TruthMines.DegenerateErgoregionKillingExtension.stationaryCylinder4 (toLeg3 '' W_neg),
      TruthMines.DegenerateErgoregionKillingExtension.lieBracket4
        TruthMines.DegenerateErgoregionKillingExtension.stationaryVec4
        (toLegVecField4 Z_neg) y = 0 := by
    rw [← stationaryCylinder4_image_toLeg4 W_neg]
    rintro y ⟨x, hx, rfl⟩
    rw [← toLegVecField4_stationaryVec4, leg_lieBracket4_eq, hZ_comm x hx]
    simp
  obtain ⟨W_ext_leg, Z_ext_leg, hW_ext_open, hq₀_ext, hW_ext_sub, hZ_ext_kill,
    hZ_ext_time, hZ_ext_comm, hZ_ext_ag⟩ :=
    TruthMines.DegenerateErgoregionKillingExtension.local_killing_extension_of_strict_T_null_convex
      (toLeg3.toHomeomorph.isOpenMap W_amb hW_amb)
      (toLeg3.toHomeomorph.isOpenMap V_f hV_f)
      (toLeg3.toHomeomorph.isOpenMap W_neg hW_neg)
      (Set.image_mono hV_f_sub)
      (Set.image_mono hW_neg_sub)
      hvac_leg hT_leg ⟨q₀, hq₀, rfl⟩ hf_cd_leg hf_stat_leg hf_conv_leg hsub_leg
      hZ_leg hZ_comm_leg
  let W_ext : Set Vec3 := toLeg3 ⁻¹' W_ext_leg
  have hW_img : toLeg3 '' W_ext = W_ext_leg := Set.image_preimage_eq _ toLeg3.surjective
  have hU_img : toLeg4 '' stationaryCylinder4 W_ext =
      TruthMines.DegenerateErgoregionKillingExtension.stationaryCylinder4 W_ext_leg := by
    rw [stationaryCylinder4_image_toLeg4, hW_img]
  obtain ⟨hZ_sm', hZ_kill'⟩ := ofLeg_isKillingField4 (by rwa [hU_img])
  refine ⟨W_ext, ofLegVecField4 Z_ext_leg, hW_ext_open.preimage toLeg3.continuous,
    hq₀_ext, ?_, hZ_sm', hZ_kill', ?_, ?_, ?_⟩
  · intro q hq
    obtain ⟨q', hq', hEq⟩ := hW_ext_sub hq
    rwa [← toLeg3.injective hEq]
  · intro q hq t
    dsimp [ofLegVecField4]
    rw [toLeg4_spacetimePoint4, toLeg4_spacetimePoint4, hZ_ext_time (toLeg3 q) hq t]
  · intro x hx
    apply toLeg4.injective
    rw [← leg_lieBracket4_eq, toLegVecField4_stationaryVec4, toLegVecField4_ofLegVecField4]
    have hy : toLeg4 x ∈
        TruthMines.DegenerateErgoregionKillingExtension.stationaryCylinder4 W_ext_leg := by
      rw [← hU_img]; exact ⟨x, hx, rfl⟩
    rw [hZ_ext_comm (toLeg4 x) hy]
    simp
  · intro x hx hlt
    have hy : toLeg4 x ∈
        TruthMines.DegenerateErgoregionKillingExtension.stationaryCylinder4 W_ext_leg := by
      rw [← hU_img]; exact ⟨x, hx, rfl⟩
    have hlt' :
        f (toLeg4.symm (toLeg4 x)) <
          f (toLeg4.symm
            (TruthMines.DegenerateErgoregionKillingExtension.spacetimePoint4 0 (toLeg3 q₀))) := by
      simpa [← toLeg4_spacetimePoint4] using hlt
    have hEq := hZ_ext_ag (toLeg4 x) hy hlt'
    dsimp [ofLegVecField4, toLegVecField4] at hEq ⊢
    rw [hEq, toLeg4.symm_apply_apply, toLeg4.symm_apply_apply]

/-- Compact invariant spatial slice periodic Killing flow gluing on `Vec3` / `Vec4`
(`PeriodicKillingGluing4.lean:2605`). -/
theorem compact_slice_periodic_killing_extension_e4
    {W_amb W_orig U_target C_slice : Set Vec3}
    (hW_amb : IsOpen W_amb) (hW_orig : IsOpen W_orig) (hW_orig_sub : W_orig ⊆ W_amb)
    (hU_target : IsOpen U_target) (hU_target_sub : U_target ⊆ W_amb)
    (hC_cpt : IsCompact C_slice) (hC_target : C_slice ⊆ U_target)
    (hC_cl : C_slice ⊆ closure W_orig)
    {g : Sym2Field4}
    (hg_sm : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x μ ν) (stationaryCylinder4 W_amb))
    (hg_lor : IsLorentzianMetric4 g (stationaryCylinder4 W_amb))
    {Z_orig : VecField4} {Φ_orig : ℝ → Vec4 → Vec4}
    (horig_flow : IsStationaryEffectivePeriodicFlow4 Z_orig Φ_orig g (stationaryCylinder4 W_orig))
    (h_loc : ∀ q ∈ C_slice, ∃ (W_q : Set Vec3) (Z_q : VecField4),
      IsOpen W_q ∧ q ∈ W_q ∧ W_q ⊆ W_amb ∧
      ContDiffOn ℝ (⊤ : ℕ∞) Z_q (stationaryCylinder4 W_q) ∧
      IsKillingField4 Z_q g (stationaryCylinder4 W_q) ∧
      (∀ y ∈ W_q, ∀ t : ℝ, Z_q (spacetimePoint4 t y) = Z_q (spacetimePoint4 0 y)) ∧
      (∀ x ∈ stationaryCylinder4 (W_q ∩ W_orig), Z_q x = Z_orig x))
    (h_inv : ∀ (V : Set Vec3) (Z_loc : VecField4),
      IsOpen V → V ⊆ U_target → C_slice ⊆ V →
      ContDiffOn ℝ (⊤ : ℕ∞) Z_loc (stationaryCylinder4 V) →
      IsKillingField4 Z_loc g (stationaryCylinder4 V) →
      (∀ q ∈ V, ∀ t : ℝ, Z_loc (spacetimePoint4 t q) = Z_loc (spacetimePoint4 0 q)) →
      (∀ x ∈ stationaryCylinder4 (V ∩ W_orig), Z_loc x = Z_orig x) →
      ∀ (η : ℝ → Vec3) (T : ℝ), 0 ≤ T →
        η 0 ∈ C_slice →
        (∀ s ∈ Icc 0 T, η s ∈ V) →
        (∀ s ∈ Icc 0 T, ∀ i : Fin 3,
          HasDerivAt (fun u => η u i) (spatialProj4 (Z_loc (spacetimePoint4 0 (η s))) i) s) →
        ∀ s ∈ Icc 0 T, η s ∈ C_slice) :
    ∃ (W_tube : Set Vec3) (Z_ext : VecField4) (Φ_ext : ℝ → Vec4 → Vec4),
      IsOpen W_tube ∧ C_slice ⊆ W_tube ∧ W_tube ⊆ U_target ∧
      IsStationaryEffectivePeriodicFlow4 Z_ext Φ_ext g (stationaryCylinder4 (W_orig ∪ W_tube)) ∧
      (∀ θ : ℝ, ∀ x ∈ stationaryCylinder4 W_tube, Φ_ext θ x ∈ stationaryCylinder4 W_tube) ∧
      (∀ x ∈ stationaryCylinder4 W_orig, Z_ext x = Z_orig x ∧ ∀ θ : ℝ, Φ_ext θ x = Φ_orig θ x) ∧
      (IsConnected W_orig → IsConnected (W_orig ∪ W_tube)) ∧
      (IsConnected C_slice → IsConnected W_tube) := by
  have hOpenAmb4 : IsOpen (stationaryCylinder4 W_amb) :=
    hW_amb.preimage ((WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv.continuous.comp
      (continuous_pi fun i => (EuclideanSpace.proj i.succ).continuous))
  have hg_leg : TruthMines.DegenerateErgoregionKillingExtension.IsSmoothLorentzianMetric4
      (toLegMetric4 g)
      (TruthMines.DegenerateErgoregionKillingExtension.stationaryCylinder4 (toLeg3 '' W_amb)) := by
    rw [← stationaryCylinder4_image_toLeg4 W_amb]
    exact toLeg_isSmoothLorentzianMetric4 hOpenAmb4 hg_sm hg_lor
  have horig_leg :
      TruthMines.DegenerateErgoregionKillingExtension.IsEffectivePeriodicKillingFlow4
        (toLegVecField4 Z_orig)
        (fun θ y => toLeg4 (Φ_orig θ (toLeg4.symm y)))
        (toLegMetric4 g)
        (TruthMines.DegenerateErgoregionKillingExtension.stationaryCylinder4 (toLeg3 '' W_orig)) := by
    rw [← stationaryCylinder4_image_toLeg4 W_orig]
    exact toLeg_stationaryEffectivePeriodicFlow4 horig_flow
  have hOpenMap3 : IsOpenMap toLeg3 := toLeg3.toHomeomorph.isOpenMap
  have hC_cl_leg : toLeg3 '' C_slice ⊆ closure (toLeg3 '' W_orig) :=
    (Set.image_mono hC_cl).trans (image_closure_subset_closure_image toLeg3.continuous)
  have h_loc_leg : ∀ u ∈ toLeg3 '' C_slice, ∃ (W_u : Set LegVec3) (Z_u : LegVecField4),
      IsOpen W_u ∧ u ∈ W_u ∧ W_u ⊆ toLeg3 '' W_amb ∧
      TruthMines.DegenerateErgoregionKillingExtension.IsKillingField4 Z_u (toLegMetric4 g)
        (TruthMines.DegenerateErgoregionKillingExtension.stationaryCylinder4 W_u) ∧
      (∀ w ∈ W_u, ∀ t : ℝ,
        Z_u (TruthMines.DegenerateErgoregionKillingExtension.spacetimePoint4 t w) =
          Z_u (TruthMines.DegenerateErgoregionKillingExtension.spacetimePoint4 0 w)) ∧
      (∀ y ∈ TruthMines.DegenerateErgoregionKillingExtension.stationaryCylinder4
          (W_u ∩ (toLeg3 '' W_orig)),
        Z_u y = toLegVecField4 Z_orig y) := by
    rintro u ⟨q, hq, rfl⟩
    obtain ⟨W_q, Z_q, hWq_open, hq_Wq, hWq_sub, hZq_sm, hZq_kill, hZq_time, hZq_ag⟩ := h_loc q hq
    refine ⟨toLeg3 '' W_q, toLegVecField4 Z_q,
      hOpenMap3 W_q hWq_open, ⟨q, hq_Wq, rfl⟩, Set.image_mono hWq_sub,
      ?_, ?_, ?_⟩
    · rw [← stationaryCylinder4_image_toLeg4 W_q]
      exact toLeg_isKillingField4 hZq_sm hZq_kill
    · rintro w ⟨y, hy, rfl⟩ t
      simp only [toLegVecField4, ← toLeg4_spacetimePoint4, toLeg4.symm_apply_apply]
      rw [hZq_time y hy t]
    · intro y hy
      have hinter : toLeg3 '' (W_q ∩ W_orig) = (toLeg3 '' W_q) ∩ (toLeg3 '' W_orig) :=
        Set.image_inter toLeg3.injective
      rw [← hinter, ← stationaryCylinder4_image_toLeg4] at hy
      rcases hy with ⟨x, hx, rfl⟩
      simp only [toLegVecField4, toLeg4.symm_apply_apply, hZq_ag x hx]
  have h_inv_leg : ∀ (V_leg : Set LegVec3) (Z_loc_leg : LegVecField4),
      IsOpen V_leg → V_leg ⊆ toLeg3 '' U_target → toLeg3 '' C_slice ⊆ V_leg →
      TruthMines.DegenerateErgoregionKillingExtension.IsKillingField4 Z_loc_leg (toLegMetric4 g)
        (TruthMines.DegenerateErgoregionKillingExtension.stationaryCylinder4 V_leg) →
      (∀ w ∈ V_leg, ∀ t : ℝ,
        Z_loc_leg (TruthMines.DegenerateErgoregionKillingExtension.spacetimePoint4 t w) =
          Z_loc_leg (TruthMines.DegenerateErgoregionKillingExtension.spacetimePoint4 0 w)) →
      (∀ y ∈ TruthMines.DegenerateErgoregionKillingExtension.stationaryCylinder4
          (V_leg ∩ (toLeg3 '' W_orig)),
        Z_loc_leg y = toLegVecField4 Z_orig y) →
      ∀ (η : ℝ → LegVec3) (T : ℝ), 0 ≤ T →
        η 0 ∈ toLeg3 '' C_slice →
        (∀ s ∈ Icc 0 T, η s ∈ V_leg) →
        (∀ s ∈ Icc 0 T, ∀ i : Fin 3,
          HasDerivAt (fun u => η u i)
            (TruthMines.DegenerateErgoregionKillingExtension.spatialProj4
              (Z_loc_leg (TruthMines.DegenerateErgoregionKillingExtension.spacetimePoint4 0 (η s))) i)
            s) →
        ∀ s ∈ Icc 0 T, η s ∈ toLeg3 '' C_slice := by
    intro V_leg Z_loc_leg hVl_open hVl_sub hC_Vl hZl_kill hZl_time hZl_ag η T hT hη0 hηV hη_hd s hs
    let V : Set Vec3 := toLeg3 ⁻¹' V_leg
    have hV_img : toLeg3 '' V = V_leg := Set.image_preimage_eq _ toLeg3.surjective
    have hUV_img : toLeg4 '' stationaryCylinder4 V =
        TruthMines.DegenerateErgoregionKillingExtension.stationaryCylinder4 V_leg := by
      rw [stationaryCylinder4_image_toLeg4, hV_img]
    obtain ⟨hZl_sm', hZl_kill'⟩ := ofLeg_isKillingField4 (by rwa [hUV_img])
    have hV_sub : V ⊆ U_target := by
      intro q hq
      obtain ⟨q', hq', hEq⟩ := hVl_sub hq
      rwa [← toLeg3.injective hEq]
    have hC_V : C_slice ⊆ V := fun q hq => hC_Vl ⟨q, hq, rfl⟩
    have hZl_time' : ∀ q ∈ V, ∀ t : ℝ,
        ofLegVecField4 Z_loc_leg (spacetimePoint4 t q) =
          ofLegVecField4 Z_loc_leg (spacetimePoint4 0 q) := by
      intro q hq t
      dsimp [ofLegVecField4]
      rw [toLeg4_spacetimePoint4, toLeg4_spacetimePoint4, hZl_time (toLeg3 q) hq t]
    have hZl_ag' : ∀ x ∈ stationaryCylinder4 (V ∩ W_orig),
        ofLegVecField4 Z_loc_leg x = Z_orig x := by
      intro x hx
      have hy : toLeg4 x ∈
          TruthMines.DegenerateErgoregionKillingExtension.stationaryCylinder4
            (V_leg ∩ (toLeg3 '' W_orig)) := by
        have hinter : toLeg3 '' (V ∩ W_orig) = V_leg ∩ (toLeg3 '' W_orig) := by
          rw [Set.image_inter toLeg3.injective, hV_img]
        rw [← hinter, ← stationaryCylinder4_image_toLeg4]
        exact ⟨x, hx, rfl⟩
      have hEq := hZl_ag (toLeg4 x) hy
      dsimp [ofLegVecField4, toLegVecField4] at hEq ⊢
      rw [hEq, toLeg4.symm_apply_apply, toLeg4.symm_apply_apply]
    let η₃ : ℝ → Vec3 := fun τ => toLeg3.symm (η τ)
    obtain ⟨q₀, hq₀, hEq0⟩ := hη0
    have hη3_0 : η₃ 0 ∈ C_slice := by
      dsimp [η₃]; rw [← hEq0, toLeg3.symm_apply_apply]; exact hq₀
    have hη3_V : ∀ τ ∈ Icc 0 T, η₃ τ ∈ V := by
      intro τ hτ
      change toLeg3 (toLeg3.symm (η τ)) ∈ V_leg
      rw [toLeg3.apply_symm_apply]
      exact hηV τ hτ
    have hη3_hd : ∀ τ ∈ Icc 0 T, ∀ i : Fin 3,
        HasDerivAt (fun u => η₃ u i)
          (spatialProj4 (ofLegVecField4 Z_loc_leg (spacetimePoint4 0 (η₃ τ))) i) τ := by
      intro τ hτ i
      have h1 := hη_hd τ hτ i
      have hrhs :
          TruthMines.DegenerateErgoregionKillingExtension.spatialProj4
            (Z_loc_leg (TruthMines.DegenerateErgoregionKillingExtension.spacetimePoint4 0 (η τ))) i =
          spatialProj4 (ofLegVecField4 Z_loc_leg (spacetimePoint4 0 (η₃ τ))) i := by
        dsimp [η₃, ofLegVecField4, spatialProj4,
          TruthMines.DegenerateErgoregionKillingExtension.spatialProj4]
        rw [toLeg4_spacetimePoint4, toLeg3.apply_symm_apply]
      rw [← hrhs]
      exact h1
    have hmem := h_inv V (ofLegVecField4 Z_loc_leg)
      (hVl_open.preimage toLeg3.continuous) hV_sub hC_V hZl_sm' hZl_kill' hZl_time' hZl_ag'
      η₃ T hT hη3_0 hη3_V hη3_hd s hs
    exact ⟨η₃ s, hmem, toLeg3.apply_symm_apply (η s)⟩
  obtain ⟨W_tube_leg, Z_ext_leg, Φ_ext_leg, hWt_open, hC_Wt, hWt_sub,
    hFlow_ext_leg, hWt_inv_leg, hOrig_ag_leg, hConn_union, hConn_tube⟩ :=
    TruthMines.DegenerateErgoregionKillingExtension.compact_slice_periodic_killing_extension
      (hOpenMap3 W_amb hW_amb)
      (hOpenMap3 W_orig hW_orig)
      (Set.image_mono hW_orig_sub)
      (hOpenMap3 U_target hU_target)
      (Set.image_mono hU_target_sub)
      (hC_cpt.image toLeg3.continuous)
      (Set.image_mono hC_target)
      hC_cl_leg hg_leg horig_leg h_loc_leg h_inv_leg
  let W_tube : Set Vec3 := toLeg3 ⁻¹' W_tube_leg
  have hWt_img : toLeg3 '' W_tube = W_tube_leg := Set.image_preimage_eq _ toLeg3.surjective
  have hUnion_img : toLeg3 '' (W_orig ∪ W_tube) = (toLeg3 '' W_orig) ∪ W_tube_leg := by
    rw [Set.image_union, hWt_img]
  have hU_union_open : IsOpen (stationaryCylinder4 (W_orig ∪ W_tube)) :=
    (hW_orig.union (hWt_open.preimage toLeg3.continuous)).preimage
      ((WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv.continuous.comp
        (continuous_pi fun i => (EuclideanSpace.proj i.succ).continuous))
  have hU_union_img : toLeg4 '' stationaryCylinder4 (W_orig ∪ W_tube) =
      TruthMines.DegenerateErgoregionKillingExtension.stationaryCylinder4
        ((toLeg3 '' W_orig) ∪ W_tube_leg) := by
    rw [stationaryCylinder4_image_toLeg4, hUnion_img]
  refine ⟨W_tube, ofLegVecField4 Z_ext_leg, fun θ x => toLeg4.symm (Φ_ext_leg θ (toLeg4 x)),
    hWt_open.preimage toLeg3.continuous,
    fun q hq => hC_Wt ⟨q, hq, rfl⟩,
    fun q hq => by
      obtain ⟨q', hq', hEq⟩ := hWt_sub hq
      rwa [← toLeg3.injective hEq],
    ofLeg_stationaryEffectivePeriodicFlow4 hU_union_open (by rwa [hU_union_img]),
    ?_, ?_, ?_, ?_⟩
  · intro θ x hx
    have hy : toLeg4 x ∈
        TruthMines.DegenerateErgoregionKillingExtension.stationaryCylinder4 W_tube_leg := by
      rw [← hWt_img, ← stationaryCylinder4_image_toLeg4]
      exact ⟨x, hx, rfl⟩
    have hmem : TruthMines.DegenerateErgoregionKillingExtension.spatialProj4
        (Φ_ext_leg θ (toLeg4 x)) ∈ W_tube_leg := hWt_inv_leg θ (toLeg4 x) hy
    change spatialProj4 (toLeg4.symm (Φ_ext_leg θ (toLeg4 x))) ∈ W_tube
    rw [spatialProj4_toLeg4_symm]
    change toLeg3 (toLeg3.symm _) ∈ W_tube_leg
    rwa [toLeg3.apply_symm_apply]
  · intro x hx
    have hy : toLeg4 x ∈
        TruthMines.DegenerateErgoregionKillingExtension.stationaryCylinder4 (toLeg3 '' W_orig) := by
      rw [← stationaryCylinder4_image_toLeg4]
      exact ⟨x, hx, rfl⟩
    obtain ⟨hZ_eq, hΦ_eq⟩ := hOrig_ag_leg (toLeg4 x) hy
    refine ⟨?_, fun θ => ?_⟩
    · dsimp [ofLegVecField4, toLegVecField4] at hZ_eq ⊢
      rw [hZ_eq, toLeg4.symm_apply_apply, toLeg4.symm_apply_apply]
    · dsimp only
      rw [hΦ_eq θ, toLeg4.symm_apply_apply, toLeg4.symm_apply_apply]
  · intro hConn
    have h1 := hConn_union (hConn.image _ toLeg3.continuous.continuousOn)
    rw [← hUnion_img] at h1
    have h2 := h1.image toLeg3.symm toLeg3.symm.continuous.continuousOn
    convert h2 using 1
    ext q; simp
  · intro hConn
    have h1 := hConn_tube (hConn.image _ toLeg3.continuous.continuousOn)
    have h2 := h1.image toLeg3.symm toLeg3.symm.continuous.continuousOn
    convert h2 using 1
    rw [← hWt_img]
    ext q; simp

/-- Gluing of two `2π`-periodic stationary Killing flows agreeing on the overlap
(`PeriodicKillingGluing4.lean:1164`). -/
theorem periodic_killing_flow_union_e4
    {W₁ W₂ : Set Vec3} (hW₁ : IsOpen W₁) (hW₂ : IsOpen W₂)
    {Z₁ Z₂ : VecField4} {Φ₁ Φ₂ : ℝ → Vec4 → Vec4} {g : Sym2Field4}
    (h₁ : IsStationaryEffectivePeriodicFlow4 Z₁ Φ₁ g (stationaryCylinder4 W₁))
    (h₂ : IsStationaryEffectivePeriodicFlow4 Z₂ Φ₂ g (stationaryCylinder4 W₂))
    (hagree : ∀ x ∈ stationaryCylinder4 (W₁ ∩ W₂), Z₁ x = Z₂ x) :
    ∃ (Z : VecField4) (Φ : ℝ → Vec4 → Vec4),
      IsStationaryEffectivePeriodicFlow4 Z Φ g (stationaryCylinder4 (W₁ ∪ W₂)) ∧
      (∀ x ∈ stationaryCylinder4 W₁, Z x = Z₁ x ∧ ∀ θ : ℝ, Φ θ x = Φ₁ θ x) ∧
      (∀ x ∈ stationaryCylinder4 W₂, Z x = Z₂ x ∧ ∀ θ : ℝ, Φ θ x = Φ₂ θ x) := by
  have h₁_leg : TruthMines.DegenerateErgoregionKillingExtension.IsEffectivePeriodicKillingFlow4
      (toLegVecField4 Z₁) (fun θ y => toLeg4 (Φ₁ θ (toLeg4.symm y))) (toLegMetric4 g)
      (TruthMines.DegenerateErgoregionKillingExtension.stationaryCylinder4 (toLeg3 '' W₁)) := by
    rw [← stationaryCylinder4_image_toLeg4 W₁]
    exact toLeg_stationaryEffectivePeriodicFlow4 h₁
  have h₂_leg : TruthMines.DegenerateErgoregionKillingExtension.IsEffectivePeriodicKillingFlow4
      (toLegVecField4 Z₂) (fun θ y => toLeg4 (Φ₂ θ (toLeg4.symm y))) (toLegMetric4 g)
      (TruthMines.DegenerateErgoregionKillingExtension.stationaryCylinder4 (toLeg3 '' W₂)) := by
    rw [← stationaryCylinder4_image_toLeg4 W₂]
    exact toLeg_stationaryEffectivePeriodicFlow4 h₂
  have hag_leg : ∀ y ∈
      TruthMines.DegenerateErgoregionKillingExtension.stationaryCylinder4
        ((toLeg3 '' W₁) ∩ (toLeg3 '' W₂)),
      toLegVecField4 Z₁ y = toLegVecField4 Z₂ y := by
    intro y hy
    rw [← Set.image_inter toLeg3.injective, ← stationaryCylinder4_image_toLeg4] at hy
    rcases hy with ⟨x, hx, rfl⟩
    simp [toLegVecField4, hagree x hx]
  obtain ⟨Z_leg, Φ_leg, hFlow_leg, hag₁, hag₂⟩ :=
    TruthMines.DegenerateErgoregionKillingExtension.periodic_killing_flow_union4
      (toLeg3.toHomeomorph.isOpenMap W₁ hW₁)
      (toLeg3.toHomeomorph.isOpenMap W₂ hW₂)
      h₁_leg h₂_leg.toIsPeriodicKillingFlow4 hag_leg
  have hOpen12 : IsOpen (stationaryCylinder4 (W₁ ∪ W₂)) :=
    (hW₁.union hW₂).preimage
      ((WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv.continuous.comp
        (continuous_pi fun i => (EuclideanSpace.proj i.succ).continuous))
  have hImg12 : toLeg4 '' stationaryCylinder4 (W₁ ∪ W₂) =
      TruthMines.DegenerateErgoregionKillingExtension.stationaryCylinder4
        ((toLeg3 '' W₁) ∪ (toLeg3 '' W₂)) := by
    rw [stationaryCylinder4_image_toLeg4, Set.image_union]
  refine ⟨ofLegVecField4 Z_leg, fun θ x => toLeg4.symm (Φ_leg θ (toLeg4 x)),
    ofLeg_stationaryEffectivePeriodicFlow4 hOpen12 (by rwa [hImg12]), ?_, ?_⟩
  · intro x hx
    have hy : toLeg4 x ∈
        TruthMines.DegenerateErgoregionKillingExtension.stationaryCylinder4 (toLeg3 '' W₁) := by
      rw [← stationaryCylinder4_image_toLeg4]; exact ⟨x, hx, rfl⟩
    obtain ⟨hZ, hΦ⟩ := hag₁ (toLeg4 x) hy
    refine ⟨?_, fun θ => ?_⟩
    · dsimp [ofLegVecField4, toLegVecField4] at hZ ⊢
      rw [hZ, toLeg4.symm_apply_apply, toLeg4.symm_apply_apply]
    · dsimp only
      rw [hΦ θ, toLeg4.symm_apply_apply, toLeg4.symm_apply_apply]
  · intro x hx
    have hy : toLeg4 x ∈
        TruthMines.DegenerateErgoregionKillingExtension.stationaryCylinder4 (toLeg3 '' W₂) := by
      rw [← stationaryCylinder4_image_toLeg4]; exact ⟨x, hx, rfl⟩
    obtain ⟨hZ, hΦ⟩ := hag₂ (toLeg4 x) hy
    refine ⟨?_, fun θ => ?_⟩
    · dsimp [ofLegVecField4, toLegVecField4] at hZ ⊢
      rw [hZ, toLeg4.symm_apply_apply, toLeg4.symm_apply_apply]
    · dsimp only
      rw [hΦ θ, toLeg4.symm_apply_apply, toLeg4.symm_apply_apply]

/-- Gronwall 1-jet Killing uniqueness on connected open domains (`TwistPotentialAndCircularity4.lean:1076`). -/
theorem killing_eq_on_connected_of_jet_eq_e4
    {g : Sym2Field4} {Z₁ Z₂ : VecField4} {U : Set Vec4}
    (hOpen : IsOpen U)
    (hg_sm : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x μ ν) U)
    (hg_lor : IsLorentzianMetric4 g U)
    (hU_conn : IsPreconnected U)
    (hZ₁_sm : ContDiffOn ℝ (⊤ : ℕ∞) Z₁ U) (hZ₁_kill : IsKillingField4 Z₁ g U)
    (hZ₂_sm : ContDiffOn ℝ (⊤ : ℕ∞) Z₂ U) (hZ₂_kill : IsKillingField4 Z₂ g U)
    {p₀ : Vec4} (hp₀ : p₀ ∈ U)
    (hval : Z₁ p₀ = Z₂ p₀)
    (hcov : ∀ a b : Fin 4, covDerivCovec4 g Z₁ p₀ a b = covDerivCovec4 g Z₂ p₀ a b) :
    ∀ x ∈ U, Z₁ x = Z₂ x := by
  intro x hx
  have hEq := TruthMines.DegenerateErgoregionKillingExtension.killing_eq_on_connected_of_jet_eq
    (toLeg_isSmoothLorentzianMetric4 hOpen hg_sm hg_lor)
    (hU_conn.image _ toLeg4.continuous.continuousOn)
    (toLeg_isKillingField4 hZ₁_sm hZ₁_kill)
    (toLeg_isKillingField4 hZ₂_sm hZ₂_kill)
    ⟨p₀, hp₀, rfl⟩
    (by simp [toLegVecField4, hval])
    (fun a b => by rw [leg_covDerivCovec4_eq, leg_covDerivCovec4_eq, hcov a b])
    (toLeg4 x) ⟨x, hx, rfl⟩
  apply toLeg4.injective
  simpa [toLegVecField4] using hEq

/-- Closedness `∂_u ω^X_v = ∂_v ω^X_u` of the Ernst twist 1-form in 4D pure vacuum
(`TwistPotentialAndCircularity4.lean:2707`). -/
theorem pderiv4_twistOneForm4_comm_of_vacuum_e4
    {g : Sym2Field4} {X : VecField4} {U : Set Vec4}
    (hvac : SatisfiesEinsteinVacuum4 g U)
    (hX_sm : ContDiffOn ℝ (⊤ : ℕ∞) X U) (hX_kill : IsKillingField4 X g U)
    {x : Vec4} (hx : x ∈ U) (u v : Fin 4) :
    pderiv4 u (fun z => twistOneForm4 g X z v) x =
      pderiv4 v (fun z => twistOneForm4 g X z u) x := by
  have h1 := TruthMines.DegenerateErgoregionKillingExtension.pderiv4_twistOneForm4_comm_of_vacuum
    (toLeg_satisfiesEinsteinVacuum4 hvac)
    (toLeg_isKillingField4 hX_sm hX_kill)
    ⟨x, hx, rfl⟩ u v
  have hfn : ∀ w : Fin 4,
      (fun y : LegVec4 =>
        TruthMines.DegenerateErgoregionKillingExtension.twistOneForm4
          (toLegMetric4 g) (toLegVecField4 X) y w) =
      (fun y : LegVec4 => twistOneForm4 g X (toLeg4.symm y) w) := by
    intro w; funext y; unfold twistOneForm4; simp
  rw [hfn v, hfn u] at h1
  rw [← leg_pderiv4_comp u (fun z => twistOneForm4 g X z v) x,
      ← leg_pderiv4_comp v (fun z => twistOneForm4 g X z u) x]
  exact h1

/-- Smoothness of `twistOneForm4 g X` on open domains. -/
lemma contDiffOn_twistOneForm4_e4
    {g : Sym2Field4} {X : VecField4} {U : Set Vec4}
    (hOpen : IsOpen U)
    (hg_sm : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x μ ν) U)
    (hg_lor : IsLorentzianMetric4 g U)
    (hX_sm : ContDiffOn ℝ (⊤ : ℕ∞) X U) (hX_kill : IsKillingField4 X g U)
    (σ : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => twistOneForm4 g X x σ) U := by
  have hleg := TruthMines.DegenerateErgoregionKillingExtension.contDiffOn_twistOneForm4
    (toLeg_isSmoothLorentzianMetric4 hOpen hg_sm hg_lor)
    (toLeg_isKillingField4 hX_sm hX_kill) σ
  exact hleg.comp toLeg4.contDiff.contDiffOn (Set.mapsTo_image toLeg4 U)

/-- Constancy of the twist contraction `∑_u Y^u ω^X_u` for commuting Killing vector fields on a
connected 4D pure-vacuum domain (`TwistPotentialAndCircularity4.lean:3410`). -/
theorem twist_contraction_const_of_commuting_killing_vacuum_e4
    {g : Sym2Field4} {X Y : VecField4} {U : Set Vec4}
    (hvac : SatisfiesEinsteinVacuum4 g U) (hU_conn : IsPreconnected U)
    (hX_sm : ContDiffOn ℝ (⊤ : ℕ∞) X U) (hX_kill : IsKillingField4 X g U)
    (hY_sm : ContDiffOn ℝ (⊤ : ℕ∞) Y U) (hY_kill : IsKillingField4 Y g U)
    (hcomm : ∀ z ∈ U, lieBracket4 Y X z = 0)
    {x y : Vec4} (hx : x ∈ U) (hy : y ∈ U) :
    (∑ u : Fin 4, Y y u * twistOneForm4 g X y u) =
      (∑ u : Fin 4, Y x u * twistOneForm4 g X x u) := by
  have hcomm_leg : ∀ w ∈ toLeg4 '' U,
      TruthMines.DegenerateErgoregionKillingExtension.lieBracket4
        (toLegVecField4 Y) (toLegVecField4 X) w = 0 := by
    rintro w ⟨z, hz, rfl⟩
    rw [leg_lieBracket4_eq, hcomm z hz]
    simp
  have h := TruthMines.DegenerateErgoregionKillingExtension.twist_contraction_const_of_commuting_killing_vacuum
    (toLeg_satisfiesEinsteinVacuum4 hvac)
    (hU_conn.image _ toLeg4.continuous.continuousOn)
    (toLeg_isKillingField4 hX_sm hX_kill)
    (toLeg_isKillingField4 hY_sm hY_kill)
    hcomm_leg ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
  simpa [twistOneForm4, toLegVecField4] using h

/-- Relation between Papapetrou 4-forms and Ernst twist contractions (`TwistPotentialAndCircularity4.lean:3455`). -/
lemma papapetrouFourForm4_eq_twist_contractions_e4
    {g : Sym2Field4} {T Z : VecField4} {x : Vec4}
    (hlor : IsLorentzianMatrix4 (g x)) :
    papapetrouFourForm4 T Z T g x =
      Real.sqrt (-(g x).det) * (∑ σ : Fin 4, Z x σ * twistOneForm4 g T x σ) ∧
    papapetrouFourForm4 T Z Z g x =
      -Real.sqrt (-(g x).det) * (∑ σ : Fin 4, T x σ * twistOneForm4 g Z x σ) := by
  have hlor_leg : TruthMines.DegenerateErgoregionKillingExtension.IsLorentzianMatrix4
      (toLegMetric4 g (toLeg4 x)) := by
    dsimp [toLegMetric4]; rw [toLeg4.symm_apply_apply]; exact toLeg_isLorentzianMatrix4 hlor
  obtain ⟨h1, h2⟩ :=
    TruthMines.DegenerateErgoregionKillingExtension.papapetrouFourForm4_eq_twist_contractions
      (T := toLegVecField4 T) (Z := toLegVecField4 Z) hlor_leg
  rw [leg_papapetrouFourForm4_eq] at h1 h2
  refine ⟨?_, ?_⟩
  · simpa [twistOneForm4, toLegVecField4, toLegMetric4] using h1
  · simpa [twistOneForm4, toLegVecField4, toLegMetric4] using h2

/-- Self-orthogonality `∑_σ X^σ ω^X_σ = 0` of any Ernst twist 1-form. -/
lemma twistOneForm4_self_contraction_eq_zero_e4
    {g : Sym2Field4} (X : VecField4) {x : Vec4} (hsymm : (g x).IsSymm) :
    (∑ σ : Fin 4, X x σ * twistOneForm4 g X x σ) = 0 := by
  have hsymm_leg : (toLegMetric4 g (toLeg4 x)).IsSymm := by
    dsimp [toLegMetric4]; rw [toLeg4.symm_apply_apply]; exact hsymm
  have h := TruthMines.DegenerateErgoregionKillingExtension.twistOneForm4_self_contraction_eq_zero
    (g := toLegMetric4 g) (toLegVecField4 X) hsymm_leg
  simpa [twistOneForm4, toLegVecField4] using h

/-- Global smooth primitive on `exteriorBall3 R` (`R > 0`) for any smooth closed 1-form `β` on
`Vec3` (`TwistPotentialAndCircularity4.lean:4540`). -/
theorem exists_smooth_potential_on_exteriorBall3_e3
    {R : ℝ} (hR : 0 < R) {β : Vec3 → Vec3 →L[ℝ] ℝ}
    (hβ_cd : ContDiffOn ℝ (⊤ : ℕ∞) β (exteriorBall3 R))
    (hβ_symm : ∀ q ∈ exteriorBall3 R, ∀ v w : Vec3,
      fderiv ℝ β q v w = fderiv ℝ β q w v) :
    ∃ Φ : Vec3 → ℝ,
      ContDiffOn ℝ (⊤ : ℕ∞) Φ (exteriorBall3 R) ∧
      ∀ q ∈ exteriorBall3 R, HasFDerivAt Φ (β q) q := by
  let postCLM : (Vec3 →L[ℝ] ℝ) →L[ℝ] (LegVec3 →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ LegVec3 Vec3 ℝ).flip toLeg3.symm.toContinuousLinearMap
  let β_leg : LegVec3 → LegVec3 →L[ℝ] ℝ :=
    fun u => postCLM (β (toLeg3.symm u))
  have hball_eq : toLeg3 '' exteriorBall3 R =
      TruthMines.DegenerateErgoregionKillingExtension.exteriorBall3 R :=
    exteriorBall3_image_toLeg3 (le_of_lt hR)
  have hmap_symm : MapsTo toLeg3.symm
      (TruthMines.DegenerateErgoregionKillingExtension.exteriorBall3 R) (exteriorBall3 R) := by
    rw [← hball_eq]
    rintro u ⟨q, hq, rfl⟩
    simpa using hq
  have hβ_leg_cd : ContDiffOn ℝ (⊤ : ℕ∞) β_leg
      (TruthMines.DegenerateErgoregionKillingExtension.exteriorBall3 R) :=
    postCLM.contDiff.comp_contDiffOn (hβ_cd.comp toLeg3.symm.contDiff.contDiffOn hmap_symm)
  have hOpen_ball : IsOpen (exteriorBall3 R) :=
    isOpen_lt continuous_const continuous_norm
  have hβ_leg_symm : ∀ u ∈ TruthMines.DegenerateErgoregionKillingExtension.exteriorBall3 R,
      ∀ x y : LegVec3, fderiv ℝ β_leg u x y = fderiv ℝ β_leg u y x := by
    intro u hu x y
    let q : Vec3 := toLeg3.symm u
    have hq : q ∈ exteriorBall3 R := hmap_symm hu
    have hdiff_β : DifferentiableAt ℝ β q :=
      ((hβ_cd.contDiffAt (hOpen_ball.mem_nhds hq)).of_le (by simp)).differentiableAt one_ne_zero
    have hhd_leg : HasFDerivAt β_leg
        (postCLM.comp ((fderiv ℝ β q).comp toLeg3.symm.toContinuousLinearMap)) u := by
      have hinner : HasFDerivAt (fun w : LegVec3 => β (toLeg3.symm w))
          ((fderiv ℝ β q).comp toLeg3.symm.toContinuousLinearMap) u :=
        hdiff_β.hasFDerivAt.comp u toLeg3.symm.hasFDerivAt
      exact postCLM.hasFDerivAt.comp u hinner
    rw [hhd_leg.fderiv]
    simpa [postCLM] using hβ_symm q hq (toLeg3.symm x) (toLeg3.symm y)
  obtain ⟨Φ_leg, hΦ_cd, hΦ_hd⟩ :=
    TruthMines.DegenerateErgoregionKillingExtension.exists_smooth_potential_on_exteriorBall3
      hR hβ_leg_cd hβ_leg_symm
  have hmap_fwd : MapsTo toLeg3 (exteriorBall3 R)
      (TruthMines.DegenerateErgoregionKillingExtension.exteriorBall3 R) := by
    rw [← hball_eq]; exact Set.mapsTo_image toLeg3 _
  refine ⟨fun q => Φ_leg (toLeg3 q),
    hΦ_cd.comp toLeg3.contDiff.contDiffOn hmap_fwd, ?_⟩
  intro q hq
  have hhd := (hΦ_hd (toLeg3 q) (hmap_fwd hq)).comp q toLeg3.hasFDerivAt
  have hclm : (β_leg (toLeg3 q)).comp toLeg3.toContinuousLinearMap = β q := by
    ext v
    dsimp [β_leg, postCLM]
    simp
  rwa [hclm] at hhd

/-- Elementary level-set perturbation lemma on `Vec3` (`TwistPotentialAndCircularity4.lean:4756`). -/
lemma exists_level_zero_gt_of_linIndep_fderiv3_e3
    {f ψ : Vec3 → ℝ} {q₀ : Vec3} {Lf Lψ : Vec3 →L[ℝ] ℝ} {W : Set Vec3}
    (hW : IsOpen W) (hq₀ : q₀ ∈ W) (hf0 : f q₀ = 0)
    (hf_cont : ContinuousOn f W)
    (hf_d : HasFDerivAt f Lf q₀) (hψ_d : HasFDerivAt ψ Lψ q₀)
    (hindep : ∀ c₁ c₂ : ℝ, c₁ • Lf + c₂ • Lψ = 0 → c₁ = 0 ∧ c₂ = 0) :
    ∃ q' ∈ W, f q' = 0 ∧ ψ q₀ < ψ q' := by
  let Lf_leg : LegVec3 →L[ℝ] ℝ := Lf.comp toLeg3.symm.toContinuousLinearMap
  let Lψ_leg : LegVec3 →L[ℝ] ℝ := Lψ.comp toLeg3.symm.toContinuousLinearMap
  have hW_leg : IsOpen (toLeg3 '' W) := toLeg3.toHomeomorph.isOpenMap W hW
  have hf_cont_leg : ContinuousOn (fun u => f (toLeg3.symm u)) (toLeg3 '' W) :=
    hf_cont.comp toLeg3.symm.continuous.continuousOn
      (by rintro u ⟨q, hq, rfl⟩; simpa using hq)
  have hf_d_leg : HasFDerivAt (fun u => f (toLeg3.symm u)) Lf_leg (toLeg3 q₀) := by
    have h1 : HasFDerivAt f Lf (toLeg3.symm (toLeg3 q₀)) := by simpa using hf_d
    exact h1.comp (toLeg3 q₀) toLeg3.symm.hasFDerivAt
  have hψ_d_leg : HasFDerivAt (fun u => ψ (toLeg3.symm u)) Lψ_leg (toLeg3 q₀) := by
    have h1 : HasFDerivAt ψ Lψ (toLeg3.symm (toLeg3 q₀)) := by simpa using hψ_d
    exact h1.comp (toLeg3 q₀) toLeg3.symm.hasFDerivAt
  have hindep_leg : ∀ c₁ c₂ : ℝ, c₁ • Lf_leg + c₂ • Lψ_leg = 0 → c₁ = 0 ∧ c₂ = 0 := by
    intro c₁ c₂ h0
    apply hindep c₁ c₂
    ext v
    have hv := congrArg (fun L : LegVec3 →L[ℝ] ℝ => L (toLeg3 v)) h0
    simpa [Lf_leg, Lψ_leg] using hv
  obtain ⟨u', ⟨q', hq', rfl⟩, hfu', hψu'⟩ :=
    TruthMines.DegenerateErgoregionKillingExtension.exists_level_zero_gt_of_linIndep_fderiv3
      hW_leg ⟨q₀, hq₀, rfl⟩ (by simpa using hf0) hf_cont_leg hf_d_leg hψ_d_leg hindep_leg
  refine ⟨q', hq', ?_, ?_⟩
  · simpa using hfu'
  · simpa using hψu'

end TruthMines.Results.NontrappingFreeDegenerateErgoregionExtension
