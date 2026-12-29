module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.Fourier.FourierTransformDeriv
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Shared vocabulary for `TruthMines.Results.VacuumTrappedSurfaces`

Verbatim definitions extracted from `Defs` and `DiffeoPullback` (also imported by
`TruthMines.Results.VacuumApparentHorizonPenrose.Statement` and
`TruthMines.Results.VacuumShrinkingEndContinuation.Statement`).
-/

@[expose] public noncomputable section

open Finset Filter FourierTransform MeasureTheory Matrix Set
open scoped ContDiff ENNReal Real SchwartzMap LineDeriv

namespace TruthMines.VacuumTrappedSurfaces

/-- Three-dimensional Euclidean space `ℝ³` equipped with its standard `L²` inner product and norm. -/
abbrev Vec3 : Type := EuclideanSpace ℝ (Fin 3)


/-- Standard `i`-th Cartesian basis vector `eᵢ` in `ℝ³`. -/
def basisVec3 (i : Fin 3) : Vec3 :=
  EuclideanSpace.single i (1 : ℝ)


/-- `i`-th Cartesian partial derivative `∂ᵢ f (x)` on `ℝ³`. -/
def pderiv3 (i : Fin 3) (f : Vec3 → ℝ) (x : Vec3) : ℝ :=
  fderiv ℝ f x (basisVec3 i)


/-- Covariant `(0, 2)` tensor field on `ℝ³` represented by its `3 × 3` Cartesian matrix components. -/
abbrev Sym2Field3 : Type := Vec3 → Matrix (Fin 3) (Fin 3) ℝ


/-- Standard flat Euclidean metric `e_{ij} = δ_{ij}` on `ℝ³`. -/
def euclidMetric3 : Sym2Field3 :=
  fun _ => (1 : Matrix (Fin 3) (Fin 3) ℝ)


/-- A matrix field `g` is a Riemannian metric on `Ω ⊆ ℝ³` if `g(x)` is symmetric and strictly
positive-definite at every `x ∈ Ω`. -/
def IsRiemannianMetric3 (g : Sym2Field3) (Ω : Set Vec3) : Prop :=
  ∀ x ∈ Ω, (g x).PosDef


/-- A matrix field `k` is a symmetric covariant `2`-tensor on `Ω ⊆ ℝ³`. -/
def IsSym2Tensor3 (k : Sym2Field3) (Ω : Set Vec3) : Prop :=
  ∀ x ∈ Ω, (k x).IsSymm


/-- Levi-Civita Christoffel symbols `Γ^c_{ab}(x)` of `g` in Cartesian coordinates on `ℝ³`. -/
def christoffel3 (g : Sym2Field3) (x : Vec3) (c a b : Fin 3) : ℝ :=
  (1 / 2 : ℝ) * ∑ d : Fin 3, (g x)⁻¹ c d *
    (pderiv3 a (fun y => g y b d) x +
     pderiv3 b (fun y => g y a d) x -
     pderiv3 d (fun y => g y a b) x)


/-- Ricci curvature tensor `Ric_{ij}(x)` of `g` in Cartesian coordinates on `ℝ³`. -/
def ricci3 (g : Sym2Field3) (x : Vec3) (i j : Fin 3) : ℝ :=
  (∑ m : Fin 3,
    (pderiv3 m (fun y => christoffel3 g y m i j) x -
     pderiv3 j (fun y => christoffel3 g y m i m) x)) +
  (∑ m : Fin 3, ∑ l : Fin 3,
    (christoffel3 g x m m l * christoffel3 g x l i j -
     christoffel3 g x m j l * christoffel3 g x l i m))


/-- Scalar curvature `R(g)(x) = g^{ij}(x) Ric_{ij}(x)` on `ℝ³`. -/
def scalarCurvature3 (g : Sym2Field3) (x : Vec3) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, (g x)⁻¹ i j * ricci3 g x i j


/-- Metric trace `tr_g k (x) = g^{ij}(x) k_{ij}(x)`. -/
def covTrace3 (g k : Sym2Field3) (x : Vec3) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, (g x)⁻¹ i j * k x i j


/-- Squared `g`-norm `|k|_g²(x) = g^{ia}(x) g^{jb}(x) k_{ij}(x) k_{ab}(x)`. -/
def covNormSq3 (g k : Sym2Field3) (x : Vec3) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3,
    (g x)⁻¹ i a * (g x)⁻¹ j b * k x i j * k x a b


/-- Covariant divergence `(div_g k)_i(x) = g^{ab}(x) (∇_a k)_{bi}(x)`. -/
def covDiv3 (g k : Sym2Field3) (x : Vec3) (i : Fin 3) : ℝ :=
  ∑ a : Fin 3, ∑ b : Fin 3, (g x)⁻¹ a b *
    (pderiv3 a (fun y => k y b i) x -
     (∑ c : Fin 3, christoffel3 g x c a b * k x c i) -
     (∑ c : Fin 3, christoffel3 g x c a i * k x b c))


/-- Exact nonlinear 3D Einstein vacuum constraint equations on an open domain `Ω ⊆ ℝ³`:
`R(g) + (tr_g k)² - |k|_g² = 0` and `(div_g k)_i - ∂_i (tr_g k) = 0`. -/
structure SatisfiesVacuumConstraints3 (g k : Sym2Field3) (Ω : Set Vec3) : Prop where
  riemannian : IsRiemannianMetric3 g Ω
  symExtrinsic : IsSym2Tensor3 k Ω
  hamiltonian : ∀ x ∈ Ω,
    scalarCurvature3 g x + (covTrace3 g k x) ^ 2 - covNormSq3 g k x = 0
  momentum : ∀ x ∈ Ω, ∀ i : Fin 3,
    covDiv3 g k x i - pderiv3 i (covTrace3 g k) x = 0


/-- Compact embedded `C²` closed `2`-surface `S = {x ∈ ℝ³ | definingFn x = 0}` in `ℝ³`,
encoded as the regular zero level set of a global `C²` function `definingFn : ℝ³ → ℝ` and
oriented by the unit normal `unitNormal3` pointing toward `{x | 0 < definingFn x}`. Note that
`IsTrappedSurface3` requires both signs `tr_{S,g} k ± H_g < 0` and is therefore independent of
whether `{0 < definingFn}` is the unbounded exterior component `K_ext`; for our explicit witness
`roundSphere3 r hr` (`definingFn x = ‖x‖² - r²` in `DiffeoPullback.lean`), `{0 < definingFn}` is
`{‖x‖ > r} = K_ext` (matching Definition 3.2 of `arXiv:2204.09855v3`), `definingFn` is `C^∞`
smooth, and `{x ∈ ℝ³ | ‖x‖ = r}` is a connected round `2`-sphere. -/
structure ClosedSurface3 where
  definingFn : Vec3 → ℝ
  contDiff_definingFn : ContDiff ℝ 2 definingFn
  compact_carrier : IsCompact {x : Vec3 | definingFn x = 0}
  nonempty_carrier : {x : Vec3 | definingFn x = 0}.Nonempty
  regular_carrier : ∀ x, definingFn x = 0 →
    ∑ i : Fin 3, (pderiv3 i definingFn x) ^ 2 ≠ 0


/-- Point-set carrier `{x ∈ ℝ³ | S.definingFn x = 0}` of a `ClosedSurface3`. -/
def ClosedSurface3.carrier (S : ClosedSurface3) : Set Vec3 :=
  {x : Vec3 | S.definingFn x = 0}


/-- `g`-norm `√(g^{ab} ∂_a F ∂_b F)` of the differential `dF` at `x`. -/
def gradNorm3 (g : Sym2Field3) (F : Vec3 → ℝ) (x : Vec3) : ℝ :=
  Real.sqrt (∑ a : Fin 3, ∑ b : Fin 3, (g x)⁻¹ a b * pderiv3 a F x * pderiv3 b F x)


/-- Outward `g`-unit normal vector `N_g^a(x) = g^{ab} ∂_b F / |dF|_g`. -/
def unitNormal3 (g : Sym2Field3) (F : Vec3 → ℝ) (x : Vec3) (a : Fin 3) : ℝ :=
  (∑ b : Fin 3, (g x)⁻¹ a b * pderiv3 b F x) / gradNorm3 g F x


/-- Contravariant tangential projector `P_g^{ab}(x) = g^{ab}(x) - N_g^a(x) N_g^b(x)` onto `T_x S`. -/
def tangentialProj3 (g : Sym2Field3) (F : Vec3 → ℝ) (x : Vec3) (a b : Fin 3) : ℝ :=
  (g x)⁻¹ a b - unitNormal3 g F x a * unitNormal3 g F x b


/-- Induced tangential trace `tr_{S,g} k (x) = P_g^{ab}(x) k_{ab}(x)` of `k` along `S`. -/
def surfaceTrace3 (g k : Sym2Field3) (F : Vec3 → ℝ) (x : Vec3) : ℝ :=
  ∑ a : Fin 3, ∑ b : Fin 3, tangentialProj3 g F x a b * k x a b


/-- Induced Riemannian mean curvature `H_g(x) = tr_{S,g} h_g (x)` of `S = {F = 0}` with respect
to the outward `g`-unit normal `N_g`. -/
def meanCurvature3 (g : Sym2Field3) (F : Vec3 → ℝ) (x : Vec3) : ℝ :=
  (gradNorm3 g F x)⁻¹ *
    ∑ a : Fin 3, ∑ b : Fin 3, tangentialProj3 g F x a b *
      (pderiv3 a (pderiv3 b F) x - ∑ c : Fin 3, christoffel3 g x c a b * pderiv3 c F x)


/-- Luk–Moschidis Definition 3.3 (`arXiv:2204.09855v3`, Section 3.3, p. 5): a compact embedded closed
`2`-surface `S ⊆ Ω` is a **trapped surface** in `(Ω, g, k)` if both outgoing and ingoing null
expansions are strictly negative everywhere on `S`:
`tr_{S,g} k + H_g < 0` and `tr_{S,g} k - H_g < 0`. -/
def IsTrappedSurface3 (g k : Sym2Field3) (S : ClosedSurface3) (Ω : Set Vec3) : Prop :=
  S.carrier ⊆ Ω ∧
  ∀ x ∈ S.carrier,
    surfaceTrace3 g k S.definingFn x + meanCurvature3 g S.definingFn x < 0 ∧
    surfaceTrace3 g k S.definingFn x - meanCurvature3 g S.definingFn x < 0


/-- Complex `L²(ℝ³)` space used by the Plancherel Fourier isometry on `Vec3`. -/
abbrev L2Vec3C : Type := Lp ℂ 2 (volume : Measure Vec3)


/-- `L²`-Plancherel Fourier transform `𝓕 f` of a real-valued function `f : ℝ³ → ℝ`
(vanishing outside `L²(ℝ³)`). -/
def l2Fourier3 (f : Vec3 → ℝ) : Vec3 → ℂ :=
  open Classical in
  if hf : MemLp f 2 (volume : Measure Vec3) then
    (((𝓕 ((Complex.ofRealCLM.comp_memLp' hf).toLp (fun x : Vec3 => (f x : ℂ))) : L2Vec3C) :
      Vec3 →ₘ[volume] ℂ) : Vec3 → ℂ)
  else 0


/-- Inhomogeneous Bessel-potential `H^{1/2}(ℝ³)` membership
(`f ∈ L²(ℝ³)` with `∫ (1 + ‖ξ‖²)^{1/2} |𝓕 f(ξ)|² dξ < ∞`). -/
def MemH12_3 (f : Vec3 → ℝ) : Prop :=
  MemLp f 2 (volume : Measure Vec3) ∧
  Integrable (fun ξ : Vec3 => (1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) * ‖l2Fourier3 f ξ‖ ^ 2)


/-- Squared inhomogeneous `H^{1/2}(ℝ³)` norm `∫ (1 + ‖ξ‖²)^{1/2} |𝓕 f(ξ)|² dξ`. -/
def h12NormSq3 (f : Vec3 → ℝ) : ℝ :=
  ∫ ξ : Vec3, (1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) * ‖l2Fourier3 f ξ‖ ^ 2


/-- Inhomogeneous `H^{1/2}(ℝ³)` norm `(∫ (1 + ‖ξ‖²)^{1/2} |𝓕 f(ξ)|² dξ)^{1/2}`. -/
def h12Norm3 (f : Vec3 → ℝ) : ℝ :=
  Real.sqrt (h12NormSq3 f)


/-- Inhomogeneous Bessel-potential `H^{3/2}(ℝ³)` membership
(`f ∈ L²(ℝ³)` with `∫ (1 + ‖ξ‖²)^{3/2} |𝓕 f(ξ)|² dξ < ∞`). -/
def MemH32_3 (f : Vec3 → ℝ) : Prop :=
  MemLp f 2 (volume : Measure Vec3) ∧
  Integrable (fun ξ : Vec3 => (1 + ‖ξ‖ ^ 2) ^ (3 / 2 : ℝ) * ‖l2Fourier3 f ξ‖ ^ 2)


/-- Squared inhomogeneous `H^{3/2}(ℝ³)` norm `∫ (1 + ‖ξ‖²)^{3/2} |𝓕 f(ξ)|² dξ`. -/
def h32NormSq3 (f : Vec3 → ℝ) : ℝ :=
  ∫ ξ : Vec3, (1 + ‖ξ‖ ^ 2) ^ (3 / 2 : ℝ) * ‖l2Fourier3 f ξ‖ ^ 2


/-- Inhomogeneous `H^{3/2}(ℝ³)` norm `(∫ (1 + ‖ξ‖²)^{3/2} |𝓕 f(ξ)|² dξ)^{1/2}`. -/
def h32Norm3 (f : Vec3 → ℝ) : ℝ :=
  Real.sqrt (h32NormSq3 f)


/-- Luk–Moschidis Definition 3.9 (`arXiv:2204.09855v3`, p. 7): `f ∈ H^{1/2}(Ω)` if `f` admits
an extension `ũ ∈ H^{1/2}(ℝ³)` satisfying `ũ|_Ω = f|_Ω`. -/
def MemH12Restrict3 (Ω : Set Vec3) (f : Vec3 → ℝ) : Prop :=
  ∃ u : Vec3 → ℝ, MemH12_3 u ∧ Set.EqOn u f Ω


/-- Luk–Moschidis Definition 3.9 (`arXiv:2204.09855v3`, p. 7): open-domain restriction norm
`‖f‖_{H^{1/2}(Ω)} = inf { ‖ũ‖_{H^{1/2}(ℝ³)} : ũ ∈ H^{1/2}(ℝ³), ũ|_Ω = f|_Ω }`. -/
def h12RestrictNorm3 (Ω : Set Vec3) (f : Vec3 → ℝ) : ℝ :=
  sInf {r : ℝ | ∃ u : Vec3 → ℝ, MemH12_3 u ∧ Set.EqOn u f Ω ∧ r = h12Norm3 u}


/-- Luk–Moschidis Definition 3.9 (`arXiv:2204.09855v3`, p. 7): `f ∈ H^{3/2}(Ω)` if `f` admits
an extension `ũ ∈ H^{3/2}(ℝ³)` satisfying `ũ|_Ω = f|_Ω`. -/
def MemH32Restrict3 (Ω : Set Vec3) (f : Vec3 → ℝ) : Prop :=
  ∃ u : Vec3 → ℝ, MemH32_3 u ∧ Set.EqOn u f Ω


/-- Luk–Moschidis Definition 3.9 (`arXiv:2204.09855v3`, p. 7): open-domain restriction norm
`‖f‖_{H^{3/2}(Ω)} = inf { ‖ũ‖_{H^{3/2}(ℝ³)} : ũ ∈ H^{3/2}(ℝ³), ũ|_Ω = f|_Ω }`. -/
def h32RestrictNorm3 (Ω : Set Vec3) (f : Vec3 → ℝ) : ℝ :=
  sInf {r : ℝ | ∃ u : Vec3 → ℝ, MemH32_3 u ∧ Set.EqOn u f Ω ∧ r = h32Norm3 u}


/-- Cartesian component sum `∑_{i,j=1}^3 ‖T_{ij}‖_{H^{3/2}(Ω)}` (Luk–Moschidis Section 3.5, Definitions 3.8–3.9, p. 7). -/
def sym2H32RestrictNorm3 (Ω : Set Vec3) (T : Sym2Field3) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, h32RestrictNorm3 Ω (fun x => T x i j)


/-- Cartesian component sum `∑_{i,j=1}^3 ‖T_{ij}‖_{H^{1/2}(Ω)}` (Luk–Moschidis Section 3.5, Definitions 3.8–3.9, p. 7). -/
def sym2H12RestrictNorm3 (Ω : Set Vec3) (T : Sym2Field3) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, h12RestrictNorm3 Ω (fun x => T x i j)


lemma norm_sq_eq_sum_fin3 (x : Vec3) :
    ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]


def coordCLM3 (i : Fin 3) : Vec3 →L[ℝ] ℝ :=
  EuclideanSpace.proj i


lemma hasFDerivAt_coord3 (i : Fin 3) (x : Vec3) :
    HasFDerivAt (fun y : Vec3 => y i) (coordCLM3 i) x :=
  (coordCLM3 i).hasFDerivAt


lemma basisVec3_apply (i j : Fin 3) :
    basisVec3 i j = if j = i then (1 : ℝ) else 0 := by
  simp [basisVec3, PiLp.single_apply, eq_comm]


lemma pderiv3_norm_sq_sub (i : Fin 3) (c : ℝ) (x : Vec3) :
    pderiv3 i (fun y : Vec3 => ‖y‖ ^ 2 - c) x = 2 * x i := by
  have hfn : (fun y : Vec3 => ‖y‖ ^ 2 - c) =
      fun y : Vec3 => ((y 0) ^ 2 + (y 1) ^ 2 + (y 2) ^ 2) - c := by
    ext y; rw [norm_sq_eq_sum_fin3]
  rw [hfn]
  have hd0 : HasFDerivAt (fun y : Vec3 => (y 0) ^ 2) ((2 * x 0) • coordCLM3 0) x := by
    simpa [two_mul, smul_smul, mul_comm] using (hasFDerivAt_coord3 0 x).pow 2
  have hd1 : HasFDerivAt (fun y : Vec3 => (y 1) ^ 2) ((2 * x 1) • coordCLM3 1) x := by
    simpa [two_mul, smul_smul, mul_comm] using (hasFDerivAt_coord3 1 x).pow 2
  have hd2 : HasFDerivAt (fun y : Vec3 => (y 2) ^ 2) ((2 * x 2) • coordCLM3 2) x := by
    simpa [two_mul, smul_smul, mul_comm] using (hasFDerivAt_coord3 2 x).pow 2
  have hd : HasFDerivAt (fun y : Vec3 => ((y 0) ^ 2 + (y 1) ^ 2 + (y 2) ^ 2) - c)
      (((2 * x 0) • coordCLM3 0 + (2 * x 1) • coordCLM3 1 +
        (2 * x 2) • coordCLM3 2) - 0) x :=
    ((hd0.add hd1).add hd2).sub (hasFDerivAt_const c x)
  unfold pderiv3
  rw [hd.fderiv]
  change 2 * x 0 * basisVec3 i 0 + 2 * x 1 * basisVec3 i 1 + 2 * x 2 * basisVec3 i 2 - 0 = 2 * x i
  fin_cases i <;> simp [basisVec3_apply]


/-- Smooth defining function `F_r(x) = ‖x‖² - r²` of the round `2`-sphere of radius `r > 0`. -/
def roundSphereDefiningFn3 (r : ℝ) (x : Vec3) : ℝ :=
  ‖x‖ ^ 2 - r ^ 2

lemma contDiff_roundSphereDefiningFn3 (r : ℝ) :
    ContDiff ℝ ∞ (roundSphereDefiningFn3 r) := by
  have hfn : roundSphereDefiningFn3 r =
      fun x : Vec3 => ((x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2) - r ^ 2 := by
    ext x; simp [roundSphereDefiningFn3, norm_sq_eq_sum_fin3]
  rw [hfn]
  have hc (i : Fin 3) : ContDiff ℝ ∞ (fun x : Vec3 => (x i) ^ 2) :=
    (coordCLM3 i).contDiff.pow 2
  exact (((hc 0).add (hc 1)).add (hc 2)).sub contDiff_const

/-- The round `2`-sphere `{x ∈ ℝ³ | ‖x‖² - r² = 0}` of radius `r > 0` as a `ClosedSurface3`. -/
def roundSphere3 (r : ℝ) (hr : 0 < r) : ClosedSurface3 where
  definingFn := roundSphereDefiningFn3 r
  contDiff_definingFn := (contDiff_roundSphereDefiningFn3 r).of_le (by decide)
  compact_carrier := by
    have hcar : {x : Vec3 | roundSphereDefiningFn3 r x = 0} = Metric.sphere (0 : Vec3) r := by
      ext x
      simp only [Set.mem_ofPred, roundSphereDefiningFn3, Metric.mem_sphere, dist_zero_right]
      constructor
      · intro h
        have hsq : ‖x‖ ^ 2 = r ^ 2 := by linarith
        nlinarith [norm_nonneg x, hr]
      · intro h
        rw [h, sub_self]
    rw [hcar]
    exact isCompact_sphere (0 : Vec3) r
  nonempty_carrier := by
    refine ⟨r • basisVec3 0, ?_⟩
    change roundSphereDefiningFn3 r (r • basisVec3 0) = 0
    unfold roundSphereDefiningFn3
    rw [norm_sq_eq_sum_fin3]
    simp [basisVec3_apply]
  regular_carrier := by
    intro x hx
    have hnorm : ‖x‖ ^ 2 = r ^ 2 := by
      unfold roundSphereDefiningFn3 at hx; linarith
    have hsum : ∑ i : Fin 3, (pderiv3 i (roundSphereDefiningFn3 r) x) ^ 2 = 4 * r ^ 2 := by
      unfold roundSphereDefiningFn3
      simp only [pderiv3_norm_sq_sub, Fin.sum_univ_three]
      have hxyz := norm_sq_eq_sum_fin3 x
      linarith
    rw [hsum]
    positivity

end TruthMines.VacuumTrappedSurfaces
