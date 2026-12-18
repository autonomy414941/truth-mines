module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.Fourier.FourierTransformDeriv
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Three-dimensional Einstein vacuum initial data, trapped 2-surfaces, and `H^{3/2} × H^{1/2}` norms

Core coordinate-geometric and functional-analytic definitions on `ℝ³`
(`Vec3 := EuclideanSpace ℝ (Fin 3)`) for the unconditional negative resolution of the open
question of Jonathan Luk and Georgios Moschidis (*Pure Appl. Math. Q.* **20** (2024), no. 4,
1463–1504, `arXiv:2204.09855v3`, Section 1, p. 2):

* Exact nonlinear 3D Einstein vacuum constraint equations (`SatisfiesVacuumConstraints3`):
  `R(g) + (tr_g k)² - |k|_g² = 0` and `(div_g k)_i - ∂_i (tr_g k) = 0`.
* Compact embedded closed `2`-surfaces (`ClosedSurface3`) and Penrose / Luk–Moschidis
  trapped-surface condition (`IsTrappedSurface3`, Definition 3.3 of `arXiv:2204.09855v3`):
  `tr_{S,g} k + H_g < 0` and `tr_{S,g} k - H_g < 0` everywhere on `S`.
* Inhomogeneous Bessel-potential spaces `H^{3/2}(ℝ³)` (`MemH32_3`, `h32Norm3`) and `H^{1/2}(ℝ³)`
  (`MemH12_3`, `h12Norm3`) via Mathlib's `L²`-Plancherel Fourier transform
  `𝓕 u (ξ) = ∫ e^{-2πi ⟨x, ξ⟩} u(x) dx` with weight `(1 + ‖ξ‖²)^s` (equivalent up to fixed
  `s`-dependent constants, including `2π` frequency-scaling factors, to the Littlewood–Paley
  `B^s_{2,2}(ℝ³)` norm of Definition 3.8), together with Luk–Moschidis's open-domain restriction
  norms `‖·‖_{H^s(Ω)} = inf { ‖ũ‖_{H^s(ℝ³)} : ũ|_Ω = u }` (`h32RestrictNorm3`,
  `h12RestrictNorm3`, `sym2H32RestrictNorm3`, `sym2H12RestrictNorm3`, Definitions 3.8–3.9, p. 7
  of `arXiv:2204.09855v3`).
-/

@[expose] public section

noncomputable section

open Finset Filter FourierTransform MeasureTheory Matrix Set
open scoped ContDiff ENNReal Real SchwartzMap LineDeriv

namespace TruthMines.VacuumTrappedSurfaces

/-! ### 1. Coordinate differential geometry and 3D Einstein vacuum constraints on `ℝ³` -/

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

lemma SatisfiesVacuumConstraints3.mono {g k : Sym2Field3} {Ω₁ Ω₂ : Set Vec3}
    (h : SatisfiesVacuumConstraints3 g k Ω₂) (hsub : Ω₁ ⊆ Ω₂) :
    SatisfiesVacuumConstraints3 g k Ω₁ where
  riemannian x hx := h.riemannian x (hsub hx)
  symExtrinsic x hx := h.symExtrinsic x (hsub hx)
  hamiltonian x hx := h.hamiltonian x (hsub hx)
  momentum x hx := h.momentum x (hsub hx)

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

/-! ### 2. `L²` Plancherel Fourier transform and `H^{3/2} × H^{1/2}` restriction norms on `Ω ⊆ ℝ³` -/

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

lemma l2Fourier3_eq_of_memLp {f : Vec3 → ℝ} (hf : MemLp f 2 (volume : Measure Vec3)) :
    l2Fourier3 f =
      (((𝓕 ((Complex.ofRealCLM.comp_memLp' hf).toLp (fun x : Vec3 => (f x : ℂ))) : L2Vec3C) :
        Vec3 →ₘ[volume] ℂ) : Vec3 → ℂ) := by
  simp only [l2Fourier3, hf, ↓reduceDIte]

lemma memLp_l2Fourier3 (f : Vec3 → ℝ) :
    MemLp (l2Fourier3 f) 2 (volume : Measure Vec3) := by
  by_cases hf : MemLp f 2 (volume : Measure Vec3)
  · rw [l2Fourier3_eq_of_memLp hf]
    exact Lp.memLp _
  · have h0 : l2Fourier3 f = 0 := by
      simp only [l2Fourier3, hf, ↓reduceDIte]
    rw [h0]
    exact MemLp.zero

lemma integrable_norm_sq_l2Fourier3 (f : Vec3 → ℝ) :
    Integrable (fun ξ : Vec3 => ‖l2Fourier3 f ξ‖ ^ 2) (volume : Measure Vec3) :=
  (memLp_l2Fourier3 f).integrable_norm_pow (by norm_num)

lemma norm_sq_L2Vec3C (w : L2Vec3C) :
    ‖w‖ ^ 2 = ∫ x : Vec3, ‖w x‖ ^ 2 := by
  have hintw : Integrable (fun x : Vec3 => ‖w x‖ ^ 2) volume :=
    (Lp.memLp w).integrable_norm_pow (by norm_num)
  rw [Lp.norm_def,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) (Lp.aestronglyMeasurable w)]
  simp only [ENNReal.toReal_ofNat]
  rw [← Real.rpow_natCast _ 2, ← ENNReal.toReal_rpow, ← Real.rpow_mul ENNReal.toReal_nonneg]
  norm_num
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => sq_nonneg _)
    hintw.aestronglyMeasurable]
  congr 1
  refine lintegral_congr fun x => ?_
  rw [← ofReal_norm]
  exact (ENNReal.ofReal_pow (norm_nonneg _) 2).symm

/-- Plancherel identity on `L²(ℝ³)`: `∫ ‖𝓕 f (ξ)‖² dξ = ∫ f(x)² dx`. -/
theorem integral_norm_sq_l2Fourier3 {f : Vec3 → ℝ}
    (hf : MemLp f 2 (volume : Measure Vec3)) :
    (∫ ξ : Vec3, ‖l2Fourier3 f ξ‖ ^ 2) = ∫ x : Vec3, (f x) ^ 2 := by
  rw [l2Fourier3_eq_of_memLp hf]
  let hfC : MemLp (fun x : Vec3 => (f x : ℂ)) 2 (volume : Measure Vec3) :=
    Complex.ofRealCLM.comp_memLp' hf
  obtain ⟨u, hu⟩ : ∃ u : L2Vec3C, u = hfC.toLp (fun x : Vec3 => (f x : ℂ)) := ⟨_, rfl⟩
  rw [← hu]
  have hnorm : ‖(𝓕 u : L2Vec3C)‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [Lp.norm_fourier_eq]
  rw [← norm_sq_L2Vec3C (𝓕 u), hnorm, norm_sq_L2Vec3C u, hu]
  refine integral_congr_ae ?_
  filter_upwards [hfC.coeFn_toLp] with x hx
  rw [hx, Complex.norm_real, Real.norm_eq_abs, sq_abs]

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

lemma h12Norm3_nonneg (f : Vec3 → ℝ) : 0 ≤ h12Norm3 f :=
  Real.sqrt_nonneg _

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

lemma h32Norm3_nonneg (f : Vec3 → ℝ) : 0 ≤ h32Norm3 f :=
  Real.sqrt_nonneg _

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

lemma h12RestrictNorm3_le_of_eqOn {Ω : Set Vec3} {f u : Vec3 → ℝ}
    (hu : MemH12_3 u) (heq : Set.EqOn u f Ω) :
    h12RestrictNorm3 Ω f ≤ h12Norm3 u := by
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro r ⟨v, -, -, rfl⟩
    exact h12Norm3_nonneg v
  · exact ⟨u, hu, heq, rfl⟩

lemma h32RestrictNorm3_le_of_eqOn {Ω : Set Vec3} {f u : Vec3 → ℝ}
    (hu : MemH32_3 u) (heq : Set.EqOn u f Ω) :
    h32RestrictNorm3 Ω f ≤ h32Norm3 u := by
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro r ⟨v, -, -, rfl⟩
    exact h32Norm3_nonneg v
  · exact ⟨u, hu, heq, rfl⟩

end TruthMines.VacuumTrappedSurfaces
