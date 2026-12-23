module

public import TruthMines.Core.Geometry.Hodge.ComplexTori.AppellHumbert
public import TruthMines.Core.Geometry.Hodge.ComplexTori.ChernWeilDeRham
public import TruthMines.Core.Geometry.Hodge.ChernWeil.HolomorphicFirstChernType
public import Mathlib.LinearAlgebra.Matrix.Unique

/-!
# The first Chern class of an Appell–Humbert line bundle

For an integral form `E` of Hodge type `(1,1)` on a full lattice `L ⊂ V`, the
Chern–Weil first Chern character component of the native Appell–Humbert
line bundle `L(H, α)` on the actual compact torus `V ⧸ L` is the de Rham class
of the constant form `E`:

`ch₁ (L(H, α)) = [E]`.

The bundle is the one glued in `AppellHumbert.lean` from the factor of automorphy
`exp (π H v λ + π/2 H λ λ + π i B λ λ)`. The class on the left is the existing
`bundleChernCharacterComponent` of the shared Chern–Weil development: it is
computed from an arbitrary finite weighted chart presentation, whose Hermitian
metric is unrelated to the Appell–Humbert metric `exp (-π H v v)`. The two
metrics differ by a positive function on the torus; its logarithmic
`(1,0)`-derivative is a global smooth one-form whose exterior derivative is the
difference of the two curvature forms. The Appell–Humbert metric has constant
curvature `π (H u v - H v u) = 2 π i E u v`, and the Karoubi normalization
`1/(2πi)` turns it into `E`.

As a consequence every integral translation-invariant `(1,1)` class on a compact
complex torus is the first Chern class of a holomorphic line bundle (the
Lefschetz `(1,1)` theorem for tori, existence part).

Reference: Birkenhake–Lange, *Complex Abelian Varieties*, §2.1–2.2.
-/

namespace TruthMines.Core.Geometry.Hodge.AppellHumbert

open Bundle Filter Set Complex WeightedBundleCharts
open scoped Manifold Topology ContDiff ComplexConjugate Matrix Matrix.Norms.Operator

@[expose] public section

noncomputable section

/-! ### Local curvature algebra -/

section Curvature

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
  [IsScalarTower ℝ ℂ V]

/-- The local Chern curvature only depends on the germs of the Hermitian
matrix and of its inverse. -/
theorem chernLocalCurvature_congr {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    {H H' Hi Hi' : V → A} {x : V} (hH : H =ᶠ[𝓝 x] H') (hHi : Hi =ᶠ[𝓝 x] Hi') (u v : V) :
    chernLocalCurvature H Hi x u v = chernLocalCurvature H' Hi' x u v := by
  have hc (w : V) : (fun y => chernConnectionCoeff H Hi y w) =ᶠ[𝓝 x]
      (fun y => chernConnectionCoeff H' Hi' y w) := by
    filter_upwards [hH.eventuallyEq_nhds, hHi] with y hy hy'
    simp only [chernConnectionCoeff, partialFDeriv, hy.fderiv_eq, hy']
  have hc0 (w : V) : chernConnectionCoeff H Hi x w = chernConnectionCoeff H' Hi' x w :=
    (hc w).eq_of_nhds
  simp only [chernLocalCurvature, (hc v).fderiv_eq, (hc u).fderiv_eq, hc0]

/-- A continuous isomorphism of complex Banach algebras transports the local
Chern curvature. -/
theorem chernLocalCurvature_map {A B : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [NormedRing B] [NormedAlgebra ℂ B] (φ : A ≃L[ℂ] B) (hφ : ∀ a b, φ (a * b) = φ a * φ b)
    (H Hi : V → A) (x u v : V) :
    φ (chernLocalCurvature H Hi x u v) =
      chernLocalCurvature (fun y => φ (H y)) (fun y => φ (Hi y)) x u v := by
  let φR : A ≃L[ℝ] B :=
    { toLinearEquiv := φ.toLinearEquiv.restrictScalars ℝ
      continuous_toFun := φ.continuous
      continuous_invFun := φ.symm.continuous }
  have hD (f : V → A) (y w : V) : fderiv ℝ (fun y => φ (f y)) y w = φ (fderiv ℝ f y w) := by
    have h : fderiv ℝ (φR ∘ f) y = (φR : A →L[ℝ] B).comp (fderiv ℝ f y) := φR.comp_fderiv
    exact congrArg (fun T : V →L[ℝ] B => T w) h
  have hP (f : V → A) (y w : V) :
      partialFDeriv (fun y => φ (f y)) y w = φ (partialFDeriv f y w) := by
    simp only [partialFDeriv_formula, hD, map_smul, map_sub]
  have hC (w : V) : (fun y => chernConnectionCoeff (fun y => φ (H y)) (fun y => φ (Hi y)) y w) =
      fun y => φ (chernConnectionCoeff H Hi y w) := by
    funext y
    simp only [chernConnectionCoeff, hP, hφ]
  have hC0 (w : V) : chernConnectionCoeff (fun y => φ (H y)) (fun y => φ (Hi y)) x w =
      φ (chernConnectionCoeff H Hi x w) := congrFun (hC w) x
  simp only [chernLocalCurvature, hC, hC0, hD, map_add, map_sub, hφ]

/-- The entry of a `1 × 1` complex matrix, as a continuous algebra isomorphism. -/
def unitEntry : Matrix Unit Unit ℂ ≃L[ℂ] ℂ :=
  (Matrix.uniqueAlgEquiv (m := Unit) (R := ℂ) (A := ℂ)).toLinearEquiv.toContinuousLinearEquiv

theorem unitEntry_apply (M : Matrix Unit Unit ℂ) : unitEntry M = M () () := rfl

theorem unitEntry_mul (M N : Matrix Unit Unit ℂ) :
    unitEntry (M * N) = unitEntry M * unitEntry N :=
  (Matrix.uniqueAlgEquiv (m := Unit) (R := ℂ) (A := ℂ)).map_mul M N

theorem unitEntry_smul (c : ℂ) (M : Matrix Unit Unit ℂ) :
    unitEntry (c • M) = c * unitEntry M := by
  rw [map_smul, smul_eq_mul]

theorem trace_unit (M : Matrix Unit Unit ℂ) : Matrix.trace M = unitEntry M := by
  simp [Matrix.trace, unitEntry_apply]

theorem unitEntry_inv (M : Matrix Unit Unit ℂ) : unitEntry M⁻¹ = (unitEntry M)⁻¹ := by
  by_cases h : M () () = 0
  · have hM : M = 0 := by
      ext i j
      cases i
      cases j
      exact h
    simp [hM, unitEntry_apply]
  · have hinv : M⁻¹ = Matrix.of (fun _ _ => (M () ())⁻¹) := by
      apply Matrix.inv_eq_left_inv
      ext i j
      cases i
      cases j
      simp [Matrix.mul_apply, h]
    rw [hinv]
    rfl

/-- The Leibniz rule for the `(1,0)`-derivative of complex functions. -/
theorem partialFDeriv_mul_complex {f g : V → ℂ} {x : V} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (u : V) :
    partialFDeriv (fun y => f y * g y) x u =
      partialFDeriv f x u * g x + f x * partialFDeriv g x u := by
  have h (w : V) : fderiv ℝ (fun y => f y * g y) x w =
      f x * fderiv ℝ g x w + fderiv ℝ f x w * g x := by
    rw [fderiv_fun_mul' hf hg]
    rfl
  simp only [partialFDeriv_formula, h, smul_eq_mul]
  ring

/-- For a product of two nowhere vanishing scalar metrics the Chern curvature
is the sum of the two curvatures. -/
theorem chernLocalCurvature_mul_complex {f g : V → ℂ} {x : V}
    (hf : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y ∧ f y ≠ 0)
    (hg : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ g y ∧ g y ≠ 0)
    (hcf : ∀ w, DifferentiableAt ℝ (fun y => (f y)⁻¹ * partialFDeriv f y w) x)
    (hcg : ∀ w, DifferentiableAt ℝ (fun y => (g y)⁻¹ * partialFDeriv g y w) x) (u v : V) :
    chernLocalCurvature (fun y => f y * g y) (fun y => (f y * g y)⁻¹) x u v =
      (fderiv ℝ (fun y => (f y)⁻¹ * partialFDeriv f y v) x u -
        fderiv ℝ (fun y => (f y)⁻¹ * partialFDeriv f y u) x v) +
      (fderiv ℝ (fun y => (g y)⁻¹ * partialFDeriv g y v) x u -
        fderiv ℝ (fun y => (g y)⁻¹ * partialFDeriv g y u) x v) := by
  have hc (w : V) : (fun y => chernConnectionCoeff (fun y => f y * g y)
      (fun y => (f y * g y)⁻¹) y w) =ᶠ[𝓝 x]
      fun y => (f y)⁻¹ * partialFDeriv f y w + (g y)⁻¹ * partialFDeriv g y w := by
    filter_upwards [hf, hg] with y hy hy'
    simp only [chernConnectionCoeff]
    rw [partialFDeriv_mul_complex hy.1 hy'.1]
    field_simp [hy.2, hy'.2]
  have hcomm (a b : ℂ) : a * b - b * a = 0 := by ring
  simp only [chernLocalCurvature, (hc v).fderiv_eq, (hc u).fderiv_eq, hcomm, add_zero]
  rw [fderiv_fun_add (hcf v) (hcg v), fderiv_fun_add (hcf u) (hcg u)]
  simp only [add_apply]
  ring

end Curvature

/-! ### Curvature of the Appell–Humbert metric -/

section MetricCurvature

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
  {L : Submodule ℤ V} (Ω : IntegralHodgeForm L)

namespace IntegralHodgeForm

theorem herm_I_right (u v : V) : Ω.herm u (I • v) = -I * Ω.herm u v := by
  rw [Ω.herm_swap (I • v) u, Ω.herm_I_left, map_mul, Complex.conj_I, ← Ω.herm_swap v u]

variable [FiniteDimensional ℝ V]

/-- The Hermitian form as a continuous real bilinear map. -/
def hermCLM : V →L[ℝ] V →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap : (V →ₗ[ℝ] ℂ) ≃ₗ[ℝ] (V →L[ℝ] ℂ)).toLinearMap ∘ₗ
      LinearMap.mk₂ ℝ Ω.herm Ω.herm_add_left
        (fun r u v => by rw [Ω.herm_real_smul_left, Complex.real_smul])
        Ω.herm_add_right
        (fun r u v => by rw [Ω.herm_real_smul_right, Complex.real_smul]))

@[simp] theorem hermCLM_apply (u v : V) : Ω.hermCLM u v = Ω.herm u v := rfl

/-- The real alternating form, complexified, as a continuous real bilinear map. -/
def formCLM : V →L[ℝ] V →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap : (V →ₗ[ℝ] ℂ) ≃ₗ[ℝ] (V →L[ℝ] ℂ)).toLinearMap ∘ₗ
      Ω.form.compr₂ Complex.ofRealCLM.toLinearMap)

end IntegralHodgeForm

variable [FiniteDimensional ℝ V]

/-- The Appell–Humbert metric as a complex exponential. -/
theorem metric_eq_cexp (v : V) :
    (metric Ω v : ℂ) = Complex.exp (-(Real.pi : ℂ) * Ω.hermCLM v v) := by
  rw [metric, Complex.ofReal_exp, IntegralHodgeForm.hermCLM_apply]
  congr 1
  push_cast
  rw [Ω.herm_self_ofReal]
  ring

omit [FiniteDimensional ℝ V] in
theorem metric_ne_zero (v : V) : (metric Ω v : ℂ) ≠ 0 := by
  exact_mod_cast (metric_pos Ω v).ne'

theorem hasFDerivAt_metric (x : V) :
    HasFDerivAt (fun q => (metric Ω q : ℂ))
      (Complex.exp (-(Real.pi : ℂ) * Ω.hermCLM x x) •
        ((-(Real.pi : ℂ)) • ((Ω.hermCLM x).comp (ContinuousLinearMap.id ℝ V) +
          Ω.hermCLM.flip x))) x := by
  have hfun : (fun q => (metric Ω q : ℂ)) =
      fun q => Complex.exp (-(Real.pi : ℂ) * Ω.hermCLM q q) := funext (metric_eq_cexp Ω)
  rw [hfun]
  exact ((Ω.hermCLM.hasFDerivAt.clm_apply (hasFDerivAt_id x)).const_mul _).cexp

theorem contDiff_metric : ContDiff ℝ ∞ (fun q => (metric Ω q : ℂ)) := by
  have hfun : (fun q => (metric Ω q : ℂ)) =
      fun q => Complex.exp (-(Real.pi : ℂ) * Ω.hermCLM q q) := funext (metric_eq_cexp Ω)
  rw [hfun]
  exact Complex.contDiff_exp.comp (contDiff_const.mul
    (Ω.hermCLM.contDiff.clm_apply contDiff_id))

/-- The `(1,0)`-derivative of the metric `exp (-π H q q)`. -/
theorem partialFDeriv_metric (x w : V) :
    partialFDeriv (fun q => (metric Ω q : ℂ)) x w =
      -(Real.pi : ℂ) * (metric Ω x : ℂ) * Ω.herm w x := by
  rw [partialFDeriv_formula, (hasFDerivAt_metric Ω x).fderiv, metric_eq_cexp Ω x]
  simp only [smul_apply, add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.id_apply, IntegralHodgeForm.hermCLM_apply, smul_eq_mul,
    Ω.herm_I_left, Ω.herm_I_right]
  linear_combination (1 / 2 : ℂ) * (Real.pi : ℂ) *
    Complex.exp (-(Real.pi : ℂ) * Ω.herm x x) * (Ω.herm w x - Ω.herm x w) * Complex.I_sq

/-- The connection coefficient of the Appell–Humbert metric. -/
theorem metric_connectionCoeff (w : V) :
    (fun q => (metric Ω q : ℂ)⁻¹ * partialFDeriv (fun q => (metric Ω q : ℂ)) q w) =
      fun q => -(Real.pi : ℂ) * Ω.hermCLM w q := by
  funext q
  rw [partialFDeriv_metric, IntegralHodgeForm.hermCLM_apply]
  have h : (metric Ω q : ℂ)⁻¹ * (metric Ω q : ℂ) = 1 := inv_mul_cancel₀ (metric_ne_zero Ω q)
  linear_combination (-(Real.pi : ℂ) * Ω.herm w q) * h

theorem differentiableAt_metric_connectionCoeff (w x : V) :
    DifferentiableAt ℝ
      (fun q => (metric Ω q : ℂ)⁻¹ * partialFDeriv (fun q => (metric Ω q : ℂ)) q w) x := by
  rw [metric_connectionCoeff]
  exact ((Ω.hermCLM w).differentiableAt).const_mul _

/-- The Appell–Humbert metric has constant curvature `2 π i E`. -/
theorem metric_curvature (x u v : V) :
    fderiv ℝ (fun q => (metric Ω q : ℂ)⁻¹ * partialFDeriv (fun q => (metric Ω q : ℂ)) q v) x u -
      fderiv ℝ (fun q => (metric Ω q : ℂ)⁻¹ * partialFDeriv (fun q => (metric Ω q : ℂ)) q u) x v =
    2 * (Real.pi : ℂ) * I * (Ω.form u v : ℂ) := by
  rw [metric_connectionCoeff, metric_connectionCoeff,
    (((Ω.hermCLM v).hasFDerivAt).const_mul _).fderiv,
    (((Ω.hermCLM u).hasFDerivAt).const_mul _).fderiv]
  simp only [smul_apply, IntegralHodgeForm.hermCLM_apply, smul_eq_mul]
  linear_combination (Real.pi : ℂ) * Ω.herm_sub_swap u v

end MetricCurvature

/-! ### The Chern–Weil class of the Appell–Humbert line -/

section Chern

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V]
  {L : Submodule ℤ V} [DiscreteTopology L] (Ω : IntegralHodgeForm L) (s : Splitting Ω)

attribute [local instance] torusChartedSpace

/-- The analytic torus atlas as a smooth complex manifold. -/
local instance torusComplexManifold : IsManifold 𝓘(ℂ, V) ∞ (ComplexTorus L) :=
  haveI : IsManifold 𝓘(ℂ, V) ω (ComplexTorus L) := torus_isManifold L
  IsManifold.of_le le_top

/-- The same atlas as a smooth real manifold. -/
local instance torusRealManifold : IsManifold 𝓘(ℝ, V) ∞ (ComplexTorus L) :=
  torus_isRealManifold L

local instance lineFiberModuleReal (x : ComplexTorus L) : Module ℝ (LineFiber Ω s x) :=
  Module.restrictScalars ℝ ℂ (LineFiber Ω s x)

local instance lineFiberTower (x : ComplexTorus L) : IsScalarTower ℝ ℂ (LineFiber Ω s x) :=
  IsScalarTower.restrictScalars ℝ ℂ (LineFiber Ω s x)

local instance lineRealBundle : VectorBundle ℝ (Unit → ℂ) (LineFiber Ω s) :=
  nativeVectorBundleRealification

local instance lineHolomorphicBundle :
    ContMDiffVectorBundle ∞ (Unit → ℂ) (LineFiber Ω s) 𝓘(ℂ, V) :=
  haveI := line_isHolomorphic Ω s
  ContMDiffVectorBundle.of_le le_top

local instance lineSmoothBundle : ContMDiffVectorBundle ∞ (Unit → ℂ) (LineFiber Ω s) 𝓘(ℝ, V) :=
  nativeSmoothBundleRealification

/-- The complexified form `E` as a constant degree-two covector. -/
def IntegralHodgeForm.covector : V [⋀^Fin 2]→L[ℝ] ℂ :=
  ContinuousAlternatingMap.alternatizeUncurryFin
    ((2⁻¹ : ℝ) • ((oneCovector (E := V)).toContinuousLinearEquiv.toContinuousLinearMap.comp
      Ω.formCLM))

omit [DiscreteTopology L] in
theorem IntegralHodgeForm.covector_apply (u v : V) : Ω.covector ![u, v] = (Ω.form u v : ℂ) := by
  have h : Ω.covector ![u, v] = (2⁻¹ : ℝ) • (Ω.form u v : ℂ) - (2⁻¹ : ℝ) • (Ω.form v u : ℂ) := by
    rw [IntegralHodgeForm.covector, ContinuousAlternatingMap.alternatizeUncurryFin_apply,
      Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_one_smul,
      Matrix.cons_val_zero, Matrix.cons_val_one, sub_eq_add_neg]
    rfl
  rw [h, Ω.form_antisymm v u, Complex.real_smul, Complex.real_smul]
  push_cast
  ring

/-- The constant closed form `E` in the Chern–Weil de Rham complex of the torus. -/
def formClosed : ↥(closedForms (E := V) (M := ComplexTorus L) 2) :=
  constantClosedForm L Ω.covector

theorem formClosed_field (x : ComplexTorus L) (u v : V) :
    (formClosed Ω).val.field x ![u, v] = (Ω.form u v : ℂ) := by
  change ((constantClosedForm L Ω.covector).val.field x : V [⋀^Fin 2]→L[ℝ] ℂ) ![u, v] = _
  rw [constantClosedForm_field]
  exact Ω.covector_apply u v

variable {ι : Type*} [Fintype ι]
  (c : WeightedBundleCharts (E := V) (κ := Unit) (LineFiber Ω s) ι)

/-- The weighted Gram function of the Appell–Humbert line in a frame. -/
def gramEntry (e : Trivialization (Unit → ℂ) (π (Unit → ℂ) (LineFiber Ω s)))
    [MemTrivializationAtlas e] (p : ComplexTorus L) : ℂ :=
  unitEntry ((c.frameInclusion e p)ᴴ * c.frameInclusion e p)

omit [Fintype ι] in
theorem frameInclusion_trivializationAt (i p : ComplexTorus L) (hp : p ∈ (chart L i).source) :
    c.frameInclusion (trivializationAt (Unit → ℂ) (LineFiber Ω s) i) p =
      factor Ω s (displacement L i p p) (chart L i p) •
        c.frameInclusion (trivializationAt (Unit → ℂ) (LineFiber Ω s) p) p := by
  have hpp : p ∈ (trivializationAt (Unit → ℂ) (LineFiber Ω s) p).baseSet :=
    mem_baseSet_trivializationAt _ _ p
  have hpi : p ∈ (trivializationAt (Unit → ℂ) (LineFiber Ω s) i).baseSet := hp
  rw [c.frameInclusion_change _ _ hpp, frameChange_eq_coordChangeL _ _ ⟨hpi, hpp⟩]
  have hM : LinearMap.toMatrix' ((trivializationAt (Unit → ℂ) (LineFiber Ω s) i).coordChangeL ℂ
      (trivializationAt (Unit → ℂ) (LineFiber Ω s) p) p).toLinearMap =
      factor Ω s (displacement L i p p) (chart L i p) • (1 : Matrix Unit Unit ℂ) := by
    ext a b
    rw [LinearMap.toMatrix'_apply]
    change ((trivializationAt (Unit → ℂ) (LineFiber Ω s) i).coordChangeL ℂ
      (trivializationAt (Unit → ℂ) (LineFiber Ω s) p) p) (Pi.single b 1) a = _
    rw [VectorBundleCore.trivializationAt_coordChange_eq (bundleCore Ω s (Unit → ℂ)) ⟨hpi, hpp⟩]
    change ((bundleCore Ω s (Unit → ℂ)).coordChange i p p) (Pi.single b 1) a = _
    rw [bundleCore_coordChange]
    cases a
    cases b
    simp
  rw [hM, Matrix.mul_smul, Matrix.mul_one]

theorem gramEntry_trivializationAt (i p : ComplexTorus L) (hp : p ∈ (chart L i).source) :
    gramEntry Ω s c (trivializationAt (Unit → ℂ) (LineFiber Ω s) i) p =
      (‖factor Ω s (displacement L i p p) (chart L i p)‖ : ℂ) ^ 2 *
        gramEntry Ω s c (trivializationAt (Unit → ℂ) (LineFiber Ω s) p) p := by
  rw [gramEntry, gramEntry, frameInclusion_trivializationAt Ω s c i p hp,
    Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, unitEntry_smul]
  congr 1
  rw [Complex.star_def, Complex.conj_mul']

/-- The weighted Gram function divided by the Appell–Humbert metric: a
frame-independent function on the torus. -/
def ratio (p : ComplexTorus L) : ℂ :=
  gramEntry Ω s c (trivializationAt (Unit → ℂ) (LineFiber Ω s) p) p / (chartMetric Ω p p : ℂ)

theorem gramEntry_eq_ratio_mul (i p : ComplexTorus L) (hp : p ∈ (chart L i).source) :
    gramEntry Ω s c (trivializationAt (Unit → ℂ) (LineFiber Ω s) i) p =
      ratio Ω s c p * (chartMetric Ω i p : ℂ) := by
  have hcm : (chartMetric Ω p p : ℂ) ≠ 0 := metric_ne_zero Ω _
  rw [gramEntry_trivializationAt Ω s c i p hp, ratio,
    ← chartMetric_change Ω s i p p ⟨hp, in_chart L p⟩]
  push_cast
  field_simp

theorem gramEntry_ne_zero (p : ComplexTorus L) :
    gramEntry Ω s c (trivializationAt (Unit → ℂ) (LineFiber Ω s) p) p ≠ 0 := by
  classical
  have he : p ∈ (trivializationAt (Unit → ℂ) (LineFiber Ω s) p).baseSet :=
    mem_baseSet_trivializationAt _ _ p
  have hu := gram_isUnit_of_leftInverse _ _ (c.frameRetraction_mul_frameInclusion _ he)
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_unique] at hu
  exact hu.ne_zero

theorem ratio_ne_zero (p : ComplexTorus L) : ratio Ω s c p ≠ 0 :=
  div_ne_zero (gramEntry_ne_zero Ω s c p) (metric_ne_zero Ω _)

/-- In the chart of `x`, the Chern–Weil Gram function is the ratio times the
Appell–Humbert metric. -/
theorem unitEntry_chartGram (x : ComplexTorus L) {q : V} (hq : q ∈ (chartAt V x).target) :
    unitEntry (c.chartGram (trivializationAt (Unit → ℂ) (LineFiber Ω s) x) x q) =
      ratio Ω s c (QuotientAddGroup.mk q) * (metric Ω q : ℂ) := by
  have hsymm : (chartAt V x).symm q = QuotientAddGroup.mk q :=
    congrFun (torus_chartAt_symm L x) q
  have hsrc : (QuotientAddGroup.mk q : ComplexTorus L) ∈ (chart L x).source := by
    rw [← hsymm]
    exact (chartAt V x).map_target hq
  have hch : chart L x (QuotientAddGroup.mk q) = q := by
    rw [← hsymm]
    exact (chartAt V x).right_inv hq
  have h := gramEntry_eq_ratio_mul Ω s c x _ hsrc
  rw [chartMetric, hch] at h
  rw [← h, gramEntry]
  simp only [WeightedBundleCharts.chartGram, hsymm]

/-- The ratio on the covering space. -/
def ratioLift (q : V) : ℂ := ratio Ω s c (QuotientAddGroup.mk q)

theorem ratioLift_ne_zero (q : V) : ratioLift Ω s c q ≠ 0 := ratio_ne_zero Ω s c _

theorem ratioLift_add (q : V) {l : V} (hl : l ∈ L) :
    ratioLift Ω s c (q + l) = ratioLift Ω s c q := by
  unfold ratioLift
  congr 1
  apply QuotientAddGroup.eq_iff_sub_mem.2
  simpa using hl

theorem contDiffAt_ratioLift_chart (x : ComplexTorus L) {q : V}
    (hq : q ∈ (chartAt V x).target) : ContDiffAt ℝ ∞ (ratioLift Ω s c) q := by
  let e := trivializationAt (Unit → ℂ) (LineFiber Ω s) x
  have hloc : (fun y => unitEntry (c.chartGram e x y) * ((metric Ω y : ℂ))⁻¹) =ᶠ[𝓝 q]
      ratioLift Ω s c := by
    filter_upwards [(chartAt V x).open_target.mem_nhds hq] with y hy
    rw [unitEntry_chartGram Ω s c x hy, mul_assoc, mul_inv_cancel₀ (metric_ne_zero Ω y),
      mul_one]
    rfl
  have hsrc : (chartAt V x).symm q ∈ e.baseSet := (chartAt V x).map_target hq
  have hG : ContDiffAt ℝ ∞ (c.chartGram e x) q :=
    contDiffAt_gram (c.contDiffAt_chartFrameInclusion e hq hsrc)
  have hG' : ContDiffAt ℝ ∞ (fun y => unitEntry (c.chartGram e x y)) q :=
    ((unitEntry.contDiff (n := ∞)).restrict_scalars ℝ).contDiffAt.comp q hG
  exact (hG'.mul ((contDiff_metric Ω).contDiffAt.inv (metric_ne_zero Ω q))).congr_of_eventuallyEq
    hloc.symm

theorem contDiff_ratioLift : ContDiff ℝ ∞ (ratioLift Ω s c) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  let x : ComplexTorus L := QuotientAddGroup.mk y
  let y1 := chartAt V x x
  have hy1 : y1 ∈ (chartAt V x).target := (chartAt V x).map_source (mem_chart_source V x)
  have hd : y1 - y ∈ L := QuotientAddGroup.eq_iff_sub_mem.1 (torus_mk_chartAt_self L x)
  have h1 : ContDiffAt ℝ ∞ (ratioLift Ω s c) (y + (y1 - y)) := by
    rw [show y + (y1 - y) = y1 by abel]
    exact contDiffAt_ratioLift_chart Ω s c x hy1
  have h2 := ContDiffAt.comp (g := ratioLift Ω s c) (f := fun z : V => z + (y1 - y)) y h1
    (contDiffAt_id.add contDiffAt_const)
  have hper : ratioLift Ω s c ∘ (fun z : V => z + (y1 - y)) = ratioLift Ω s c :=
    funext fun z => ratioLift_add Ω s c z hd
  rwa [hper] at h2

/-- The logarithmic `(1,0)`-derivative of the ratio, on the covering space. -/
def ratioLog (q : V) : V →L[ℝ] ℂ :=
  (ratioLift Ω s c q)⁻¹ • DerivativeTypes.plusPart (fderiv ℝ (ratioLift Ω s c) q)

theorem ratioLog_apply (q w : V) :
    ratioLog Ω s c q w = (ratioLift Ω s c q)⁻¹ * partialFDeriv (ratioLift Ω s c) q w := rfl

theorem contDiff_ratioLog : ContDiff ℝ ∞ (ratioLog Ω s c) := by
  have h := contDiff_ratioLift Ω s c
  have hinv : ContDiff ℝ ∞ (fun q => (ratioLift Ω s c q)⁻¹) := h.inv (ratioLift_ne_zero Ω s c)
  have hD : ContDiff ℝ ∞ (fderiv ℝ (ratioLift Ω s c)) := h.fderiv_right (by simp)
  have hP : ContDiff ℝ ∞ (fun q => DerivativeTypes.plusPart (fderiv ℝ (ratioLift Ω s c) q)) := by
    simp only [DerivativeTypes.plusPart]
    exact (hD.sub ((hD.clm_comp contDiff_const).const_smul Complex.I)).const_smul (1 / 2 : ℂ)
  exact hinv.smul hP

theorem differentiableAt_ratioLog_apply (w y : V) :
    DifferentiableAt ℝ (fun q => ratioLog Ω s c q w) y :=
  ((ContinuousLinearMap.apply ℝ ℂ w).contDiff.comp (contDiff_ratioLog Ω s c)).differentiable
    (by simp) y

theorem ratioLog_add (q : V) {l : V} (hl : l ∈ L) :
    ratioLog Ω s c (q + l) = ratioLog Ω s c q := by
  have hf : (fun z => ratioLift Ω s c (z + l)) = ratioLift Ω s c :=
    funext fun z => ratioLift_add Ω s c z hl
  have hD : fderiv ℝ (ratioLift Ω s c) (q + l) = fderiv ℝ (ratioLift Ω s c) q := by
    rw [← fderiv_comp_add_right, hf]
  rw [ratioLog, ratioLog, hD, ratioLift_add Ω s c q hl]

theorem contDiff_correctionLift : ContDiff ℝ ∞
    (fun q => oneCovector (SmoothFormMatrix.chernNormalization 1 • ratioLog Ω s c q)) := by
  have h := (oneCovector (E := V)).contDiff.comp
    ((contDiff_ratioLog Ω s c).const_smul (SmoothFormMatrix.chernNormalization 1))
  simpa only [Function.comp_def] using h

/-- The global correction one-form `(2πi)⁻¹ ∂ log (ratio)` on the torus. -/
def correctionForm : SmoothForm V (ComplexTorus L) 1 :=
  toChernWeilForm L (TorusSmoothForm.ofPeriodic
    (fun q => oneCovector (SmoothFormMatrix.chernNormalization 1 • ratioLog Ω s c q))
    (contDiff_correctionLift Ω s c)
    (fun l hl q => by simp only [ratioLog_add Ω s c q hl]))

omit [NormedSpace ℂ V] [FiniteDimensional ℝ V] in
private theorem extDeriv_oneCovector' {Λ : V → V →L[ℝ] ℂ} {x u v : V}
    (hΛ : DifferentiableAt ℝ Λ x) :
    extDeriv (fun y => oneCovector (Λ y)) x ![u, v] =
      fderiv ℝ (fun y => Λ y v) x u - fderiv ℝ (fun y => Λ y u) x v := by
  let A := (oneCovector (E := V)).toContinuousLinearEquiv
  have hA : DifferentiableAt ℝ (fun y => A (Λ y)) x := A.differentiableAt.comp x hΛ
  change extDeriv (fun y => A (Λ y)) x ![u, v] = _
  rw [extDeriv_apply hA, Fin.sum_univ_two]
  have h0 : (fun y => A (Λ y) ((0 : Fin 2).removeNth (![u, v]))) = fun y => Λ y v := rfl
  have h1 : (fun y => A (Λ y) ((1 : Fin 2).removeNth (![u, v]))) = fun y => Λ y u := rfl
  rw [h0, h1]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_one_smul,
    Matrix.cons_val_zero, Matrix.cons_val_one, sub_eq_add_neg]

theorem correctionForm_exteriorDerivative_field (x : ComplexTorus L) (u v : V) :
    (correctionForm Ω s c).exteriorDerivative.field x ![u, v] =
      SmoothFormMatrix.chernNormalization 1 *
        (fderiv ℝ (fun q => ratioLog Ω s c q v) (chartAt V x x) u -
          fderiv ℝ (fun q => ratioLog Ω s c q u) (chartAt V x x) v) := by
  rw [correctionForm, toChernWeilForm_exteriorDerivative, toChernWeilForm_field_eq_lift,
    TorusSmoothForm.lift_exteriorD, TorusSmoothForm.lift_ofPeriodic]
  refine (extDeriv_oneCovector'
    (Λ := fun q => SmoothFormMatrix.chernNormalization 1 • ratioLog Ω s c q)
    (((contDiff_ratioLog Ω s c).const_smul _).differentiable (by simp) _)).trans ?_
  have hf (w : V) : (fun q => (SmoothFormMatrix.chernNormalization 1 • ratioLog Ω s c q) w) =
      fun q => SmoothFormMatrix.chernNormalization 1 * ratioLog Ω s c q w := rfl
  rw [hf, hf, fderiv_const_mul (differentiableAt_ratioLog_apply Ω s c v _),
    fderiv_const_mul (differentiableAt_ratioLog_apply Ω s c u _)]
  simp only [smul_apply, smul_eq_mul]
  ring

variable [DecidableEq ι]

private theorem holomorphicFirstChernClosedForm_field' (x : ComplexTorus L) (w : Fin 2 → V) :
    c.holomorphicFirstChernClosedForm.val.field x w =
      SmoothFormMatrix.chernNormalization 1 * c.correctedFirstChernTrace.val.field x w := by
  rw [holomorphicFirstChernClosedForm, closedWedge_val, closedConstantZeroForm_val]
  have hw : w ∘ finCongr (Nat.zero_add 2) = w := by
    funext i
    rfl
  have h := wedge_degreeZero_field (constantZeroForm (SmoothFormMatrix.chernNormalization 1))
    c.correctedFirstChernTrace.val x w
  erw [hw] at h
  simpa only [constantZeroForm_apply] using h

theorem chernNormalization_one_mul : SmoothFormMatrix.chernNormalization 1 *
    (2 * (Real.pi : ℂ) * I) = 1 := by
  rw [SmoothFormMatrix.chernNormalization_eq, Nat.factorial_one, Nat.cast_one, one_mul, pow_one]
  apply inv_mul_cancel₀
  exact mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero

/-- The Chern–Weil first Chern form of any weighted chart presentation of the
Appell–Humbert line is the constant form `E` plus an exact form. -/
theorem holomorphicFirstChernClosedForm_eq :
    c.holomorphicFirstChernClosedForm =
      formClosed Ω + exteriorDerivativeToClosed 1 (correctionForm Ω s c) := by
  apply Subtype.ext
  apply SmoothForm.ext
  funext x
  ext w
  obtain ⟨u, v, rfl⟩ : ∃ u v : V, w = ![u, v] :=
    ⟨w 0, w 1, by ext i; fin_cases i <;> rfl⟩
  let e := trivializationAt (Unit → ℂ) (LineFiber Ω s) x
  have he : x ∈ e.baseSet := mem_baseSet_trivializationAt _ _ x
  let y := chartAt V x x
  have hy : y ∈ (chartAt V x).target := (chartAt V x).map_source (mem_chart_source V x)
  have hG : (fun q => unitEntry (c.chartGram e x q)) =ᶠ[𝓝 y]
      fun q => ratioLift Ω s c q * (metric Ω q : ℂ) := by
    filter_upwards [(chartAt V x).open_target.mem_nhds hy] with q hq
    exact unitEntry_chartGram Ω s c x hq
  have hGi : (fun q => unitEntry ((c.chartGram e x q)⁻¹)) =ᶠ[𝓝 y]
      fun q => (ratioLift Ω s c q * (metric Ω q : ℂ))⁻¹ := by
    filter_upwards [(chartAt V x).open_target.mem_nhds hy] with q hq
    rw [unitEntry_inv, unitEntry_chartGram Ω s c x hq]
    rfl
  have hcurv : chernLocalCurvature (fun q => unitEntry (c.chartGram e x q))
      (fun q => unitEntry ((c.chartGram e x q)⁻¹)) y u v =
      (fderiv ℝ (fun q => ratioLog Ω s c q v) y u -
        fderiv ℝ (fun q => ratioLog Ω s c q u) y v) +
        2 * (Real.pi : ℂ) * I * (Ω.form u v : ℂ) := by
    simp only [ratioLog_apply]
    rw [chernLocalCurvature_congr hG hGi,
      chernLocalCurvature_mul_complex
        (Eventually.of_forall fun q => ⟨(contDiff_ratioLift Ω s c).differentiable (by simp) q,
          ratioLift_ne_zero Ω s c q⟩)
        (Eventually.of_forall fun q => ⟨(contDiff_metric Ω).differentiable (by simp) q,
          metric_ne_zero Ω q⟩)
        (fun w => differentiableAt_ratioLog_apply Ω s c w y)
        (fun w => differentiableAt_metric_connectionCoeff Ω w y),
      metric_curvature]
  have hL : c.holomorphicFirstChernClosedForm.val.field x ![u, v] =
      SmoothFormMatrix.chernNormalization 1 *
        ((fderiv ℝ (fun q => ratioLog Ω s c q v) y u -
          fderiv ℝ (fun q => ratioLog Ω s c q u) y v) +
          2 * (Real.pi : ℂ) * I * (Ω.form u v : ℂ)) := by
    calc c.holomorphicFirstChernClosedForm.val.field x ![u, v]
        = SmoothFormMatrix.chernNormalization 1 *
            c.correctedFirstChernTrace.val.field x ![u, v] :=
          holomorphicFirstChernClosedForm_field' Ω s c x ![u, v]
      _ = SmoothFormMatrix.chernNormalization 1 * Matrix.trace (chernLocalCurvature
            (c.chartGram e x) (fun q => (c.chartGram e x q)⁻¹) y u v) :=
          congrArg (SmoothFormMatrix.chernNormalization 1 * ·) (c.firstChern_corrected_field e he u v)
      _ = SmoothFormMatrix.chernNormalization 1 * chernLocalCurvature
            (fun q => unitEntry (c.chartGram e x q))
            (fun q => unitEntry ((c.chartGram e x q)⁻¹)) y u v := by
          rw [trace_unit]
          exact congrArg (SmoothFormMatrix.chernNormalization 1 * ·)
            (chernLocalCurvature_map unitEntry unitEntry_mul _ _ _ _ _)
      _ = _ := by rw [hcurv]
  have hR : (formClosed Ω + exteriorDerivativeToClosed 1 (correctionForm Ω s c)).val.field x
      ![u, v] = (Ω.form u v : ℂ) + SmoothFormMatrix.chernNormalization 1 *
        (fderiv ℝ (fun q => ratioLog Ω s c q v) y u -
          fderiv ℝ (fun q => ratioLog Ω s c q u) y v) :=
    congrArg₂ (· + ·) (formClosed_field Ω x u v) (correctionForm_exteriorDerivative_field Ω s c x u v)
  refine hL.trans (Eq.trans ?_ hR.symm)
  linear_combination (Ω.form u v : ℂ) * chernNormalization_one_mul

omit [NormedSpace ℂ V] [FiniteDimensional ℝ V] in
private theorem deRhamClass_exteriorDerivativeToClosed' (β : SmoothForm V (ComplexTorus L) 1) :
    deRhamClass (exteriorDerivativeToClosed 1 β) = 0 := by
  let _ : AddCommGroup ↥(closedForms (E := V) (M := ComplexTorus L) 2) :=
    Submodule.addCommGroup (R := ℝ) (M := SmoothForm V (ComplexTorus L) 2) (closedForms 2)
  rw [← deRhamClass_zero 2, deRhamClass_eq_iff]
  have he : exteriorDerivativeToClosed 1 β -
      (0 : ↥(closedForms (E := V) (M := ComplexTorus L) 2)) = exteriorDerivativeToClosed 1 β := by
    apply Subtype.ext
    change (exteriorDerivativeToClosed 1 β).val - (0 : SmoothForm V (ComplexTorus L) 2) =
      (exteriorDerivativeToClosed 1 β).val
    exact sub_zero (exteriorDerivativeToClosed 1 β).val
  erw [he]
  exact ⟨β, rfl⟩

local instance torusCompact [IsZLattice ℝ L] : CompactSpace (ComplexTorus L) := torus_compact L

/-- **Appell–Humbert / Lefschetz (1,1) on complex tori.** The Chern–Weil first
Chern character component of the native Appell–Humbert line bundle `L(H, α)`
is the de Rham class of the constant form `E`. -/
theorem appellHumbert_firstChern [IsZLattice ℝ L] :
    bundleChernCharacterComponent (E := V) (κ := Unit) (V := LineFiber Ω s) 1 =
      deRhamClass (formClosed Ω) := by
  classical
  obtain ⟨t, ⟨c⟩⟩ := exists_weightedBundleCharts (E := V) (κ := Unit) (V := LineFiber Ω s)
  rw [bundleChernCharacterComponent_eq c 1, ← c.holomorphicFirstChernClosedForm_class,
    holomorphicFirstChernClosedForm_eq Ω s c, deRhamClass_add,
    deRhamClass_exteriorDerivativeToClosed', add_zero]

end Chern

/-! ### Lefschetz `(1,1)` for complex tori -/

section Lefschetz

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V]
  {L : Submodule ℤ V} [DiscreteTopology L]

attribute [local instance] torusChartedSpace torusComplexManifold torusRealManifold
  lineFiberModuleReal lineFiberTower lineRealBundle lineHolomorphicBundle lineSmoothBundle

private theorem vec2_update_zero {W : Type*} (u v x : W) :
    Function.update ![u, v] 0 x = ![x, v] := by
  ext i
  fin_cases i <;> rfl

private theorem vec2_update_one {W : Type*} (u v x : W) :
    Function.update ![u, v] 1 x = ![u, x] := by
  ext i
  fin_cases i <;> rfl

omit [NormedSpace ℂ V] [FiniteDimensional ℝ V] in
/-- An alternating two-covector as a complex-valued real bilinear form. -/
def covectorBilin (c : V [⋀^Fin 2]→L[ℝ] ℂ) : V →ₗ[ℝ] V →ₗ[ℝ] ℂ :=
  LinearMap.mk₂ ℝ (fun u v => c ![u, v])
    (fun u u' v => by
      have h := c.map_update_add ![u, v] 0 u u'
      rwa [vec2_update_zero, vec2_update_zero, vec2_update_zero] at h)
    (fun r u v => by
      have h := c.map_update_smul ![u, v] 0 r u
      rwa [vec2_update_zero, vec2_update_zero] at h)
    (fun u v v' => by
      have h := c.map_update_add ![u, v] 1 v v'
      rwa [vec2_update_one, vec2_update_one, vec2_update_one] at h)
    (fun r u v => by
      have h := c.map_update_smul ![u, v] 1 r v
      rwa [vec2_update_one, vec2_update_one] at h)

omit [NormedSpace ℂ V] [FiniteDimensional ℝ V] in
theorem covectorBilin_apply (c : V [⋀^Fin 2]→L[ℝ] ℂ) (u v : V) :
    covectorBilin c u v = c ![u, v] := rfl

omit [NormedSpace ℂ V] [FiniteDimensional ℝ V] in
/-- The integral form of Hodge type `(1,1)` determined by a real constant
two-covector, integral on the lattice and invariant under the complex structure. -/
def IntegralHodgeForm.ofCovector (c : V [⋀^Fin 2]→L[ℝ] ℂ)
    (hI : ∀ u v, c ![I • u, I • v] = c ![u, v])
    (hint : ∀ u ∈ L, ∀ v ∈ L, ∃ n : ℤ, c ![u, v] = n) : IntegralHodgeForm L where
  form := (covectorBilin c).compr₂ Complex.reLm
  form_self u := by
    change (c ![u, u]).re = 0
    rw [c.map_eq_zero_of_eq ![u, u] (i := 0) (j := 1) rfl (by decide), Complex.zero_re]
  form_I u v := by
    change (c ![I • u, I • v]).re = (c ![u, v]).re
    rw [hI]
  form_int u hu v hv := by
    obtain ⟨n, hn⟩ := hint u hu v hv
    refine ⟨n, ?_⟩
    change (c ![u, v]).re = n
    rw [hn, Complex.intCast_re]

omit [DiscreteTopology L] in
theorem IntegralHodgeForm.covector_ofCovector (c : V [⋀^Fin 2]→L[ℝ] ℂ)
    (hre : ∀ u v, (c ![u, v]).im = 0) (hI : ∀ u v, c ![I • u, I • v] = c ![u, v])
    (hint : ∀ u ∈ L, ∀ v ∈ L, ∃ n : ℤ, c ![u, v] = n) :
    (IntegralHodgeForm.ofCovector c hI hint).covector = c := by
  ext w
  obtain ⟨u, v, rfl⟩ : ∃ u v : V, w = ![u, v] :=
    ⟨w 0, w 1, by ext i; fin_cases i <;> rfl⟩
  rw [IntegralHodgeForm.covector_apply]
  change ((c ![u, v]).re : ℂ) = c ![u, v]
  exact Complex.ext (by simp) (by simp [hre u v])

variable [IsZLattice ℝ L]

attribute [local instance] torusCompact

/-- **Lefschetz `(1,1)` for complex tori, constant forms.** If a constant
two-form `c` on a compact complex torus `V ⧸ L` is real, of Hodge type `(1,1)`,
and takes integer values on the lattice, then its de Rham class is the first
Chern class of a holomorphic line bundle, namely an Appell–Humbert bundle
`L(H, α)` with `Im H = c`. -/
theorem exists_appellHumbert_firstChern_eq (c : V [⋀^Fin 2]→L[ℝ] ℂ)
    (hre : ∀ u v, (c ![u, v]).im = 0) (hI : ∀ u v, c ![I • u, I • v] = c ![u, v])
    (hint : ∀ u ∈ L, ∀ v ∈ L, ∃ n : ℤ, c ![u, v] = n) :
    ∃ (Ω : IntegralHodgeForm L) (s : Splitting Ω),
      bundleChernCharacterComponent (E := V) (κ := Unit) (V := LineFiber Ω s) 1 =
        torusSmoothDeRhamClass L 2 c := by
  let Ω := IntegralHodgeForm.ofCovector c hI hint
  obtain ⟨s⟩ := exists_splitting Ω
  refine ⟨Ω, s, ?_⟩
  rw [appellHumbert_firstChern, torusSmoothDeRhamClass_apply]
  change deRhamClass (constantClosedForm L Ω.covector) = deRhamClass (constantClosedForm L c)
  rw [IntegralHodgeForm.covector_ofCovector c hre hI hint]

/-- **Lefschetz `(1,1)` for complex tori.** A class in the smooth de Rham
cohomology `H²` of a compact complex torus whose invariant representative is
real, of Hodge type `(1,1)`, and integral on the lattice is the first Chern
class of a holomorphic line bundle. -/
theorem lefschetz_oneOne (γ : SmoothDeRhamCohomology (E := V) (M := ComplexTorus L) 2)
    (hre : ∀ u v, ((torusSmoothDeRhamEquiv L 2).symm γ ![u, v]).im = 0)
    (hI : ∀ u v, (torusSmoothDeRhamEquiv L 2).symm γ ![I • u, I • v] =
      (torusSmoothDeRhamEquiv L 2).symm γ ![u, v])
    (hint : ∀ u ∈ L, ∀ v ∈ L, ∃ n : ℤ, (torusSmoothDeRhamEquiv L 2).symm γ ![u, v] = n) :
    ∃ (Ω : IntegralHodgeForm L) (s : Splitting Ω),
      bundleChernCharacterComponent (E := V) (κ := Unit) (V := LineFiber Ω s) 1 = γ := by
  obtain ⟨Ω, s, h⟩ := exists_appellHumbert_firstChern_eq _ hre hI hint
  refine ⟨Ω, s, h.trans ?_⟩
  exact (torusSmoothDeRhamEquiv L 2).apply_symm_apply γ

end Lefschetz

section Rational

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V]
  {L : Submodule ℤ V} [DiscreteTopology L]

attribute [local instance] torusChartedSpace torusComplexManifold torusRealManifold
  lineFiberModuleReal lineFiberTower lineRealBundle lineHolomorphicBundle lineSmoothBundle

omit [NormedSpace ℂ V] [FiniteDimensional ℝ V] [DiscreteTopology L] in
/-- A real bilinear form that is integral on a lattice basis is integral on the lattice. -/
private theorem bilin_int_of_basis {ι : Type*} [Fintype ι] (B : V →ₗ[ℝ] V →ₗ[ℝ] ℂ)
    (b : Module.Basis ι ℤ L) (h : ∀ i j, B (b i) (b j) ∈ (Int.castAddHom ℂ).range) (l m : L) :
    B l m ∈ (Int.castAddHom ℂ).range := by
  have hz (a a' : ℤ) (x y : V) : B (a • x) (a' • y) = a • a' • B x y := by
    rw [map_zsmul (B (a • x)) a' y]
    have h1 : B (a • x) y = a • B x y := by
      change B.flip y (a • x) = a • B.flip y x
      exact map_zsmul (B.flip y) a x
    rw [h1, smul_comm]
  rw [← b.sum_repr l, ← b.sum_repr m, Submodule.coe_sum, Submodule.coe_sum, map_sum B,
    LinearMap.sum_apply]
  refine AddSubgroup.sum_mem _ fun i _ => ?_
  rw [map_sum]
  refine AddSubgroup.sum_mem _ fun j _ => ?_
  rw [Submodule.coe_smul, Submodule.coe_smul, hz]
  exact AddSubgroup.zsmul_mem _ (AddSubgroup.zsmul_mem _ (h i j) _) _

variable [IsZLattice ℝ L]

attribute [local instance] torusCompact

/-- **Rational Lefschetz `(1,1)` for complex tori.** If a constant two-form `c`
on a compact complex torus is real, of Hodge type `(1,1)`, and rational on the
lattice, then a positive integer multiple of its de Rham class is the first
Chern class of a holomorphic line bundle. -/
theorem exists_appellHumbert_firstChern_eq_nsmul (c : V [⋀^Fin 2]→L[ℝ] ℂ)
    (hre : ∀ u v, (c ![u, v]).im = 0) (hI : ∀ u v, c ![I • u, I • v] = c ![u, v])
    (hrat : ∀ u ∈ L, ∀ v ∈ L, ∃ q : ℚ, c ![u, v] = q) :
    ∃ n : ℕ, 0 < n ∧ ∃ (Ω : IntegralHodgeForm L) (s : Splitting Ω),
      bundleChernCharacterComponent (E := V) (κ := Unit) (V := LineFiber Ω s) 1 =
        (n : ℝ) • torusSmoothDeRhamClass L 2 c := by
  classical
  have := ZLattice.module_free ℝ L
  have := ZLattice.module_finite ℝ L
  let b := Module.Free.chooseBasis ℤ L
  have hq := fun i j => hrat (b i : V) (b i).2 (b j : V) (b j).2
  choose q hq using hq
  let n : ℕ := ∏ i, ∏ j, (q i j).den
  have hn : 0 < n := Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => (q i j).den_pos
  have hsmul (z : ℂ) : (n : ℝ) • z = (n : ℂ) * z := by
    rw [Complex.real_smul, Complex.ofReal_natCast]
  have hbase (i j) : covectorBilin ((n : ℝ) • c) (b i) (b j) ∈ (Int.castAddHom ℂ).range := by
    have hd : (q i j).den ∣ n :=
      (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)).trans
        (Finset.dvd_prod_of_mem (fun i => ∏ j, (q i j).den) (Finset.mem_univ i))
    obtain ⟨k, hk⟩ := hd
    refine ⟨k * (q i j).num, ?_⟩
    rw [covectorBilin_apply, ContinuousAlternatingMap.smul_apply, hq, hsmul,
      show (n : ℂ) = ((q i j).den * k : ℕ) from congrArg _ hk]
    have h1 : ((q i j).den : ℚ) * q i j = (q i j).num := by
      rw [mul_comm]
      exact Rat.mul_den_eq_num _
    have h2 : (((q i j).den * k : ℕ) : ℚ) * q i j = ((k * (q i j).num : ℤ) : ℚ) := by
      push_cast
      linear_combination (k : ℚ) * h1
    have h3 := congrArg (fun t : ℚ => (t : ℂ)) h2
    simp only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] at h3
    rw [Int.coe_castAddHom]
    exact h3.symm
  have hint : ∀ u ∈ L, ∀ v ∈ L, ∃ z : ℤ, ((n : ℝ) • c) ![u, v] = z := by
    intro u hu v hv
    obtain ⟨z, hz⟩ := bilin_int_of_basis (covectorBilin ((n : ℝ) • c)) b hbase ⟨u, hu⟩ ⟨v, hv⟩
    exact ⟨z, hz.symm⟩
  have hre' : ∀ u v, (((n : ℝ) • c) ![u, v]).im = 0 := by
    intro u v
    rw [ContinuousAlternatingMap.smul_apply, Complex.smul_im, hre, smul_zero]
  have hI' : ∀ u v, ((n : ℝ) • c) ![I • u, I • v] = ((n : ℝ) • c) ![u, v] := by
    intro u v
    rw [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.smul_apply, hI]
  obtain ⟨Ω, s, h⟩ := exists_appellHumbert_firstChern_eq _ hre' hI' hint
  exact ⟨n, hn, Ω, s, h.trans (map_smul _ _ _)⟩

end Rational

end
end

end TruthMines.Core.Geometry.Hodge.AppellHumbert
