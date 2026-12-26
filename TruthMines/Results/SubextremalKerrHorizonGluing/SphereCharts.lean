module

public import TruthMines.BlackHoleUniqueness.PolarCharts4
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Analysis.Fourier.AddCircle

@[expose] public section

noncomputable section

open Filter Finset Function Matrix MeasureTheory Real Set Topology
open scoped BoundedContinuousFunction ContDiff Topology

namespace TruthMines.SubextremalKerrHorizonGluing

open TruthMines.BlackHoleUniqueness

set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

/-! ### 1. Fredholm Index-0, Neumann Series, Gårding Compactness, and Method of Continuity -/

/-- Upgrade a bijective bounded linear operator `L : E →L[ℝ] F` between Banach spaces to a
`ContinuousLinearEquiv` via the Banach open mapping theorem. -/
def continuousLinearEquivOfBijective
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (L : E →L[ℝ] F) (hbij : Function.Bijective L) :
    E ≃L[ℝ] F :=
  LinearEquiv.toContinuousLinearEquivOfContinuous
    (LinearEquiv.ofBijective L.toLinearMap hbij) L.continuous

@[simp] lemma coe_continuousLinearEquivOfBijective
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (L : E →L[ℝ] F) (hbij : Function.Bijective L) :
    (continuousLinearEquivOfBijective L hbij : E → F) = L :=
  rfl

@[simp] lemma toContinuousLinearMap_continuousLinearEquivOfBijective
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (L : E →L[ℝ] F) (hbij : Function.Bijective L) :
    (continuousLinearEquivOfBijective L hbij).toContinuousLinearMap = L := by
  ext x; rfl

/-- **Fredholm Index-0 Compact-Perturbation Isomorphism**:
If `L : E →L[ℝ] F` between Banach spaces decomposes as `L = L₀ + K` where `L₀ : E ≃L[ℝ] F` is a
continuous linear equivalence and `K : E →L[ℝ] F` is a compact operator (`IsCompactOperator K`),
and `L` has trivial kernel (`∀ x, L x = 0 → x = 0`), then `L` upgrades to a `ContinuousLinearEquiv`
`E ≃L[ℝ] F` whose underlying continuous linear map is `L`. -/
def continuousLinearEquivOfCompactPerturbation
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (L₀ : E ≃L[ℝ] F) {L K : E →L[ℝ] F}
    (hLK : L = L₀.toContinuousLinearMap + K)
    (hK : IsCompactOperator K)
    (hinj : ∀ x : E, L x = 0 → x = 0) :
    E ≃L[ℝ] F := by
  let T : E →L[ℝ] E := -(L₀.symm.toContinuousLinearMap.comp K)
  have hT_comp : IsCompactOperator T := (hK.clm_comp L₀.symm.toContinuousLinearMap).neg
  have hsub : (1 : E →L[ℝ] E) - T = L₀.symm.toContinuousLinearMap.comp L := by
    ext x
    simp [T, hLK]
  have hno_eig : ¬ Module.End.HasEigenvalue (T : Module.End ℝ E) (1 : ℝ) := by
    intro heig
    rw [Module.End.hasEigenvalue_iff] at heig
    have hne : ∃ x : E, x ∈ Module.End.genEigenspace (T : Module.End ℝ E) 1 1 ∧ x ≠ 0 := by
      by_contra h
      apply heig
      rw [Submodule.eq_bot_iff]
      intro x hx
      by_contra hx0
      exact h ⟨x, hx, hx0⟩
    obtain ⟨x, hx_mem, hx_ne⟩ := hne
    rw [Module.End.mem_genEigenspace_one] at hx_mem
    have hLx0 : (L₀.symm.toContinuousLinearMap.comp L) x = 0 := by
      have h1 : ((1 : E →L[ℝ] E) - T) x = 0 := by
        change x - T x = 0
        have hTx : T x = x := by simpa using hx_mem
        simp [hTx]
      rwa [hsub] at h1
    have hLx : L x = 0 := L₀.symm.injective (by simpa using hLx0)
    exact hx_ne (hinj x hLx)
  have hres : (1 : ℝ) ∈ resolventSet ℝ T :=
    (hT_comp.hasEigenvalue_or_mem_resolventSet one_ne_zero).resolve_left hno_eig
  have hunit : IsUnit ((1 : E →L[ℝ] E) - T) := by
    simpa [spectrum.mem_resolventSet_iff, Algebra.algebraMap_eq_smul_one] using hres
  have hbij_comp : Function.Bijective (L₀.symm.toContinuousLinearMap.comp L) := by
    rw [← hsub]
    exact ContinuousLinearMap.isUnit_iff_bijective.mp hunit
  have hbij_L : Function.Bijective L := by
    have hL_eq : (L : E → F) = L₀ ∘ (L₀.symm.toContinuousLinearMap.comp L) := by
      ext x; simp
    rw [hL_eq]
    exact L₀.bijective.comp hbij_comp
  exact continuousLinearEquivOfBijective L hbij_L

@[simp] lemma coe_continuousLinearEquivOfCompactPerturbation
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (L₀ : E ≃L[ℝ] F) {L K : E →L[ℝ] F}
    (hLK : L = L₀.toContinuousLinearMap + K)
    (hK : IsCompactOperator K)
    (hinj : ∀ x : E, L x = 0 → x = 0) :
    (continuousLinearEquivOfCompactPerturbation L₀ hLK hK hinj : E → F) = L :=
  rfl

/-- **Block Lower-Triangular `ContinuousLinearEquiv`**:
Given `A : E₁ ≃L[ℝ] F₁`, `D : E₂ ≃L[ℝ] F₂`, and `C : E₁ →L[ℝ] F₂`, the block lower-triangular
operator `(x₁, x₂) ↦ (A x₁, C x₁ + D x₂)` is a `ContinuousLinearEquiv` `(E₁ × E₂) ≃L[ℝ] (F₁ × F₂)`
with explicit inverse `(y₁, y₂) ↦ (A⁻¹ y₁, D⁻¹ (y₂ - C (A⁻¹ y₁)))`. -/
def blockLowerTriangularEquiv
    {E₁ E₂ F₁ F₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    (A : E₁ ≃L[ℝ] F₁) (D : E₂ ≃L[ℝ] F₂) (C : E₁ →L[ℝ] F₂) :
    (E₁ × E₂) ≃L[ℝ] (F₁ × F₂) :=
  let fwd : (E₁ × E₂) →L[ℝ] (F₁ × F₂) :=
    (A.toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ E₁ E₂)).prod
      (C.comp (ContinuousLinearMap.fst ℝ E₁ E₂) +
        D.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ E₁ E₂))
  let inv : (F₁ × F₂) →L[ℝ] (E₁ × E₂) :=
    (A.symm.toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ F₁ F₂)).prod
      (D.symm.toContinuousLinearMap.comp
        ((ContinuousLinearMap.snd ℝ F₁ F₂) -
          C.comp (A.symm.toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ F₁ F₂))))
  ContinuousLinearEquiv.equivOfInverse fwd inv
    (fun ⟨x₁, x₂⟩ => by simp [fwd, inv])
    (fun ⟨y₁, y₂⟩ => by simp [fwd, inv])

@[simp] lemma blockLowerTriangularEquiv_apply
    {E₁ E₂ F₁ F₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    (A : E₁ ≃L[ℝ] F₁) (D : E₂ ≃L[ℝ] F₂) (C : E₁ →L[ℝ] F₂)
    (x : E₁ × E₂) :
    blockLowerTriangularEquiv A D C x = (A x.1, C x.1 + D x.2) :=
  rfl

@[simp] lemma blockLowerTriangularEquiv_symm_apply
    {E₁ E₂ F₁ F₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    (A : E₁ ≃L[ℝ] F₁) (D : E₂ ≃L[ℝ] F₂) (C : E₁ →L[ℝ] F₂)
    (y : F₁ × F₂) :
    (blockLowerTriangularEquiv A D C).symm y = (A.symm y.1, D.symm (y.2 - C (A.symm y.1))) :=
  rfl


/-! ### 2. Global Smooth Functions on `S²`, `SO(3)` Killing Derivations, and `L²(S²)` Skew-Symmetry -/

/-- Stereographic planar coordinate pair `(X, Y) ∈ ℝ × ℝ`. -/
abbrev Pt2 : Type := ℝ × ℝ

/-- `C^∞` smoothness order `((⊤ : ℕ∞) : WithTop ℕ∞)` (excluding `ω`, so compactly supported
`Real.smoothTransition` cutoffs are included). -/
abbrev smoothOrder : WithTop ℕ∞ := ((⊤ : ℕ∞) : WithTop ℕ∞)

/-- Squared Euclidean radius `X² + Y²` on `Pt2`. -/
def normSq2 (p : Pt2) : ℝ := p.1 ^ 2 + p.2 ^ 2

/-- Stereographic transition `τ(X, Y) = (X / (X² + Y²), Y / (X² + Y²))` on `Pt2 \ {0}`. -/
def stereoTransition2 (p : Pt2) : Pt2 :=
  (p.1 / normSq2 p, p.2 / normSq2 p)

/-- Half-turn rotation `R_π(X, Y) = (-X, -Y)` on `Pt2`. -/
def halfTurn2 (p : Pt2) : Pt2 := (-p.1, -p.2)

/-- Open stereographic disk `{p ∈ ℝ² | X² + Y² < R2}`. -/
def stereoDisk2 (R2 : ℝ) : Set Pt2 := {p : Pt2 | normSq2 p < R2}

/-- Open equatorial annulus `{p ∈ ℝ² | 1/3 < X² + Y² < 3}`. -/
def annulusPt2 : Set Pt2 := {p : Pt2 | (1 / 3 : ℝ) < normSq2 p ∧ normSq2 p < 3}

/-- Planar partial derivative `∂_X f(p) = Df(p)(1, 0)`. -/
def pderivX (f : Pt2 → ℝ) (p : Pt2) : ℝ := fderiv ℝ f p (1, 0)

/-- Planar partial derivative `∂_Y f(p) = Df(p)(0, 1)`. -/
def pderivY (f : Pt2 → ℝ) (p : Pt2) : ℝ := fderiv ℝ f p (0, 1)

lemma fderiv_pt2_apply (f : Pt2 → ℝ) (p v : Pt2) :
    fderiv ℝ f p v = v.1 * pderivX f p + v.2 * pderivY f p := by
  have hv : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  conv_lhs => rw [hv]
  rw [map_add, map_smul, map_smul]
  rfl

lemma contDiff_pderivX {n : ℕ∞} {f : Pt2 → ℝ}
    (hf : ContDiff ℝ ((n + 1 : ℕ∞) : WithTop ℕ∞) f) :
    ContDiff ℝ ((n : ℕ∞) : WithTop ℕ∞) (pderivX f) :=
  (hf.fderiv_right (m := n) le_rfl).clm_apply contDiff_const

lemma contDiff_pderivY {n : ℕ∞} {f : Pt2 → ℝ}
    (hf : ContDiff ℝ ((n + 1 : ℕ∞) : WithTop ℕ∞) f) :
    ContDiff ℝ ((n : ℕ∞) : WithTop ℕ∞) (pderivY f) :=
  (hf.fderiv_right (m := n) le_rfl).clm_apply contDiff_const

lemma contDiff_smooth_pderivX {f : Pt2 → ℝ} (hf : ContDiff ℝ smoothOrder f) :
    ContDiff ℝ smoothOrder (pderivX f) := by
  have htop : (((⊤ : ℕ∞) + 1 : ℕ∞) : WithTop ℕ∞) = smoothOrder := by simp [smoothOrder]
  exact contDiff_pderivX (n := ⊤) (by rwa [htop])

lemma contDiff_smooth_pderivY {f : Pt2 → ℝ} (hf : ContDiff ℝ smoothOrder f) :
    ContDiff ℝ smoothOrder (pderivY f) := by
  have htop : (((⊤ : ℕ∞) + 1 : ℕ∞) : WithTop ℕ∞) = smoothOrder := by simp [smoothOrder]
  exact contDiff_pderivY (n := ⊤) (by rwa [htop])

lemma hasDerivAt_pderivX {f : Pt2 → ℝ} {x y : ℝ} (hf : DifferentiableAt ℝ f (x, y)) :
    HasDerivAt (fun t : ℝ => f (t, y)) (pderivX f (x, y)) x := by
  have hpair : HasDerivAt (fun t : ℝ => (t, y)) ((1 : ℝ), (0 : ℝ)) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x y)
  exact hf.hasFDerivAt.comp_hasDerivAt x hpair

lemma hasDerivAt_pderivY {f : Pt2 → ℝ} {x y : ℝ} (hf : DifferentiableAt ℝ f (x, y)) :
    HasDerivAt (fun t : ℝ => f (x, t)) (pderivY f (x, y)) y := by
  have hpair : HasDerivAt (fun t : ℝ => (x, t)) ((0 : ℝ), (1 : ℝ)) y :=
    (hasDerivAt_const y x).prodMk (hasDerivAt_id y)
  exact hf.hasFDerivAt.comp_hasDerivAt y hpair

@[simp] lemma pderivX_const (c : ℝ) (p : Pt2) : pderivX (fun _ => c) p = 0 := by
  simp [pderivX]

@[simp] lemma pderivY_const (c : ℝ) (p : Pt2) : pderivY (fun _ => c) p = 0 := by
  simp [pderivY]

@[simp] lemma pderivX_fst (p : Pt2) : pderivX (fun q : Pt2 => q.1) p = 1 :=
  (hasDerivAt_pderivX (x := p.1) (y := p.2) differentiableAt_fst).unique (hasDerivAt_id' p.1)

@[simp] lemma pderivY_fst (p : Pt2) : pderivY (fun q : Pt2 => q.1) p = 0 :=
  (hasDerivAt_pderivY (x := p.1) (y := p.2) differentiableAt_fst).unique
    (hasDerivAt_const p.2 p.1)

@[simp] lemma pderivX_snd (p : Pt2) : pderivX (fun q : Pt2 => q.2) p = 0 :=
  (hasDerivAt_pderivX (x := p.1) (y := p.2) differentiableAt_snd).unique
    (hasDerivAt_const p.1 p.2)

@[simp] lemma pderivY_snd (p : Pt2) : pderivY (fun q : Pt2 => q.2) p = 1 :=
  (hasDerivAt_pderivY (x := p.1) (y := p.2) differentiableAt_snd).unique (hasDerivAt_id' p.2)

lemma pderivX_add {f g : Pt2 → ℝ} {p : Pt2}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    pderivX (fun q => f q + g q) p = pderivX f p + pderivX g p :=
  (hasDerivAt_pderivX (x := p.1) (y := p.2) (hf.fun_add hg)).unique
    ((hasDerivAt_pderivX (x := p.1) (y := p.2) hf).add
      (hasDerivAt_pderivX (x := p.1) (y := p.2) hg))

lemma pderivY_add {f g : Pt2 → ℝ} {p : Pt2}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    pderivY (fun q => f q + g q) p = pderivY f p + pderivY g p :=
  (hasDerivAt_pderivY (x := p.1) (y := p.2) (hf.fun_add hg)).unique
    ((hasDerivAt_pderivY (x := p.1) (y := p.2) hf).add
      (hasDerivAt_pderivY (x := p.1) (y := p.2) hg))

lemma pderivX_sub {f g : Pt2 → ℝ} {p : Pt2}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    pderivX (fun q => f q - g q) p = pderivX f p - pderivX g p :=
  (hasDerivAt_pderivX (x := p.1) (y := p.2) (hf.fun_sub hg)).unique
    ((hasDerivAt_pderivX (x := p.1) (y := p.2) hf).sub
      (hasDerivAt_pderivX (x := p.1) (y := p.2) hg))

lemma pderivY_sub {f g : Pt2 → ℝ} {p : Pt2}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    pderivY (fun q => f q - g q) p = pderivY f p - pderivY g p :=
  (hasDerivAt_pderivY (x := p.1) (y := p.2) (hf.fun_sub hg)).unique
    ((hasDerivAt_pderivY (x := p.1) (y := p.2) hf).sub
      (hasDerivAt_pderivY (x := p.1) (y := p.2) hg))

lemma pderivX_mul {f g : Pt2 → ℝ} {p : Pt2}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    pderivX (fun q => f q * g q) p = pderivX f p * g p + f p * pderivX g p :=
  (hasDerivAt_pderivX (x := p.1) (y := p.2) (hf.fun_mul hg)).unique
    ((hasDerivAt_pderivX (x := p.1) (y := p.2) hf).mul
      (hasDerivAt_pderivX (x := p.1) (y := p.2) hg))

lemma pderivY_mul {f g : Pt2 → ℝ} {p : Pt2}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    pderivY (fun q => f q * g q) p = pderivY f p * g p + f p * pderivY g p :=
  (hasDerivAt_pderivY (x := p.1) (y := p.2) (hf.fun_mul hg)).unique
    ((hasDerivAt_pderivY (x := p.1) (y := p.2) hf).mul
      (hasDerivAt_pderivY (x := p.1) (y := p.2) hg))

lemma differentiableAt_div_pt2 {f g : Pt2 → ℝ} {p : Pt2}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) (hgp : g p ≠ 0) :
    DifferentiableAt ℝ (fun q => f q / g q) p := by
  have hinv : DifferentiableAt ℝ (fun q => (g q)⁻¹) p :=
    ((hasDerivAt_inv hgp).comp_hasFDerivAt p hg.hasFDerivAt).differentiableAt
  simpa only [div_eq_mul_inv] using hf.fun_mul hinv

lemma pderivX_div {f g : Pt2 → ℝ} {p : Pt2}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) (hgp : g p ≠ 0) :
    pderivX (fun q => f q / g q) p =
      (pderivX f p * g p - f p * pderivX g p) / (g p) ^ 2 :=
  (hasDerivAt_pderivX (x := p.1) (y := p.2) (differentiableAt_div_pt2 hf hg hgp)).unique
    ((hasDerivAt_pderivX (x := p.1) (y := p.2) hf).div
      (hasDerivAt_pderivX (x := p.1) (y := p.2) hg) hgp)

lemma pderivY_div {f g : Pt2 → ℝ} {p : Pt2}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) (hgp : g p ≠ 0) :
    pderivY (fun q => f q / g q) p =
      (pderivY f p * g p - f p * pderivY g p) / (g p) ^ 2 :=
  (hasDerivAt_pderivY (x := p.1) (y := p.2) (differentiableAt_div_pt2 hf hg hgp)).unique
    ((hasDerivAt_pderivY (x := p.1) (y := p.2) hf).div
      (hasDerivAt_pderivY (x := p.1) (y := p.2) hg) hgp)

lemma differentiable_normSq2 : Differentiable ℝ normSq2 := by
  unfold normSq2
  exact (differentiable_fst.pow 2).add (differentiable_snd.pow 2)

@[simp] lemma pderivX_normSq2 (p : Pt2) : pderivX normSq2 p = 2 * p.1 := by
  have hrew : normSq2 = fun q : Pt2 => q.1 * q.1 + q.2 * q.2 := by
    ext q; simp [normSq2, sq]
  rw [hrew, pderivX_add (differentiableAt_fst.fun_mul differentiableAt_fst)
        (differentiableAt_snd.fun_mul differentiableAt_snd),
      pderivX_mul differentiableAt_fst differentiableAt_fst,
      pderivX_mul differentiableAt_snd differentiableAt_snd]
  simp; ring

@[simp] lemma pderivY_normSq2 (p : Pt2) : pderivY normSq2 p = 2 * p.2 := by
  have hrew : normSq2 = fun q : Pt2 => q.1 * q.1 + q.2 * q.2 := by
    ext q; simp [normSq2, sq]
  rw [hrew, pderivY_add (differentiableAt_fst.fun_mul differentiableAt_fst)
        (differentiableAt_snd.fun_mul differentiableAt_snd),
      pderivY_mul differentiableAt_fst differentiableAt_fst,
      pderivY_mul differentiableAt_snd differentiableAt_snd]
  simp; ring

lemma normSq2_nonneg (p : Pt2) : 0 ≤ normSq2 p := by
  unfold normSq2; positivity

lemma one_add_normSq2_pos (p : Pt2) : 0 < 1 + normSq2 p := by
  linarith [normSq2_nonneg p]

lemma one_add_normSq2_ne_zero (p : Pt2) : 1 + normSq2 p ≠ 0 :=
  ne_of_gt (one_add_normSq2_pos p)

lemma normSq2_stereoTransition2 {p : Pt2} (hp : normSq2 p ≠ 0) :
    normSq2 (stereoTransition2 p) = 1 / normSq2 p := by
  unfold stereoTransition2
  unfold normSq2 at hp ⊢
  dsimp
  rw [div_pow, div_pow, ← add_div, div_eq_div_iff (pow_ne_zero 2 hp) hp]
  ring

lemma stereoTransition2_involutive {p : Pt2} (hp : normSq2 p ≠ 0) :
    stereoTransition2 (stereoTransition2 p) = p := by
  have hnorm : normSq2 (stereoTransition2 p) = 1 / normSq2 p := normSq2_stereoTransition2 hp
  calc stereoTransition2 (stereoTransition2 p)
      = ((stereoTransition2 p).1 / normSq2 (stereoTransition2 p),
         (stereoTransition2 p).2 / normSq2 (stereoTransition2 p)) := rfl
    _ = ((p.1 / normSq2 p) / (1 / normSq2 p), (p.2 / normSq2 p) / (1 / normSq2 p)) := by
        rw [hnorm]; rfl
    _ = p := by
        ext <;> dsimp <;> rw [div_div_div_cancel_right₀ hp, div_one]

@[simp] lemma stereoTransition2_halfTurn2 (p : Pt2) :
    stereoTransition2 (halfTurn2 p) = halfTurn2 (stereoTransition2 p) := by
  unfold stereoTransition2 halfTurn2 normSq2
  ext <;> dsimp <;> ring

/-- Explicit `2 × 2` linear map `(x, y) ↦ (a x + b y, c x + d y)` on `Pt2 = ℝ × ℝ`. -/
def mat2CLM (a b c d : ℝ) : Pt2 →L[ℝ] Pt2 :=
  ((a • ContinuousLinearMap.fst ℝ ℝ ℝ) + (b • ContinuousLinearMap.snd ℝ ℝ ℝ)).prod
  ((c • ContinuousLinearMap.fst ℝ ℝ ℝ) + (d • ContinuousLinearMap.snd ℝ ℝ ℝ))

@[simp] lemma mat2CLM_apply (a b c d : ℝ) (v : Pt2) :
    mat2CLM a b c d v = (a * v.1 + b * v.2, c * v.1 + d * v.2) := by
  ext <;> simp [mat2CLM]

lemma det_mat2CLM (a b c d : ℝ) :
    LinearMap.det (mat2CLM a b c d).toLinearMap = a * d - b * c := by
  let e : (Fin 2 → ℝ) ≃ₗ[ℝ] Pt2 :=
    { toFun := fun v => (v 0, v 1)
      invFun := fun p => ![p.1, p.2]
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun v => by ext i; fin_cases i <;> rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  rw [← LinearMap.det_conj (mat2CLM a b c d).toLinearMap e.symm, ← LinearMap.det_toMatrix']
  rw [Matrix.det_fin_two]
  simp [LinearMap.toMatrix'_apply, e, mat2CLM]

/-- Explicit Fréchet derivative of `stereoTransition2` at `p ≠ 0`. -/
def stereoTransition2CLM (p : Pt2) : Pt2 →L[ℝ] Pt2 :=
  let ρ2 := normSq2 p
  mat2CLM ((p.2 ^ 2 - p.1 ^ 2) / ρ2 ^ 2) (-2 * p.1 * p.2 / ρ2 ^ 2)
          (-2 * p.1 * p.2 / ρ2 ^ 2) ((p.1 ^ 2 - p.2 ^ 2) / ρ2 ^ 2)

lemma hasFDerivAt_stereoTransition2 {p : Pt2} (hp : normSq2 p ≠ 0) :
    HasFDerivAt stereoTransition2 (stereoTransition2CLM p) p := by
  have hfst : HasFDerivAt (fun q : Pt2 => q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  have hsnd : HasFDerivAt (fun q : Pt2 => q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  have hρ : HasFDerivAt normSq2
      ((2 * p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
       (2 * p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    have h1 : HasFDerivAt (fun q : Pt2 => q.1 * q.1)
        ((2 * p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
      (hfst.fun_mul hfst).congr_fderiv <| ContinuousLinearMap.ext_iff.mpr fun ⟨dx, dy⟩ => by
        simp; ring
    have h2 : HasFDerivAt (fun q : Pt2 => q.2 * q.2)
        ((2 * p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
      (hsnd.fun_mul hsnd).congr_fderiv <| ContinuousLinearMap.ext_iff.mpr fun ⟨dx, dy⟩ => by
        simp; ring
    have hrew : (fun q : Pt2 => q.1 * q.1 + q.2 * q.2) = normSq2 := by
      ext q; simp [normSq2, sq]
    rw [← hrew]
    exact h1.fun_add h2
  have hinv : HasFDerivAt (fun q : Pt2 => (normSq2 q)⁻¹)
      ((-(normSq2 p ^ 2)⁻¹) •
        ((2 * p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
         (2 * p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
    (hasDerivAt_inv hp).comp_hasFDerivAt p hρ
  have h1 := (hfst.fun_mul hinv).prodMk (hsnd.fun_mul hinv)
  have hrew : (fun q : Pt2 => (q.1 * (normSq2 q)⁻¹, q.2 * (normSq2 q)⁻¹)) = stereoTransition2 := by
    ext q <;> simp [stereoTransition2, div_eq_mul_inv]
  rw [hrew] at h1
  refine h1.congr_fderiv <| ContinuousLinearMap.ext_iff.mpr fun ⟨v1, v2⟩ => ?_
  have hp2 : (normSq2 p) ^ 2 ≠ 0 := pow_ne_zero 2 hp
  apply Prod.ext
  · simp [stereoTransition2CLM, mat2CLM]
    apply eq_of_sub_eq_zero; field_simp [hp, hp2]; unfold normSq2; ring
  · simp [stereoTransition2CLM, mat2CLM]
    apply eq_of_sub_eq_zero; field_simp [hp, hp2]; unfold normSq2; ring

lemma abs_det_stereoTransition2CLM {p : Pt2} (hp : normSq2 p ≠ 0) :
    |LinearMap.det (stereoTransition2CLM p).toLinearMap| = 1 / (normSq2 p) ^ 2 := by
  have hp_pos : 0 < normSq2 p := lt_of_le_of_ne (normSq2_nonneg p) (Ne.symm hp)
  unfold stereoTransition2CLM
  rw [det_mat2CLM]
  have hdet :
      ((p.2 ^ 2 - p.1 ^ 2) / (normSq2 p) ^ 2) * ((p.1 ^ 2 - p.2 ^ 2) / (normSq2 p) ^ 2) -
        (-2 * p.1 * p.2 / (normSq2 p) ^ 2) * (-2 * p.1 * p.2 / (normSq2 p) ^ 2) =
      (-1) / (normSq2 p) ^ 2 := by
    have hp4 : (normSq2 p) ^ 2 * (normSq2 p) ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 hp) (pow_ne_zero 2 hp)
    have hp2 : (normSq2 p) ^ 2 ≠ 0 := pow_ne_zero 2 hp
    rw [div_mul_div_comm, div_mul_div_comm, ← sub_div, div_eq_div_iff hp4 hp2]
    unfold normSq2
    ring
  rw [hdet, neg_div, abs_neg, abs_of_pos (by positivity)]

lemma contDiffOn_stereoTransition2 {s : Set Pt2} (hs : ∀ p ∈ s, normSq2 p ≠ 0) :
    ContDiffOn ℝ smoothOrder stereoTransition2 s := by
  have hnorm : ContDiff ℝ smoothOrder normSq2 := by
    unfold normSq2
    exact (contDiff_fst.pow 2).add (contDiff_snd.pow 2)
  exact (contDiffOn_fst.div hnorm.contDiffOn hs).prodMk
    (contDiffOn_snd.div hnorm.contDiffOn hs)

/-- Smooth radial partition-of-unity function on `S²`:
`psiStereo2(X, Y) = Real.smoothTransition ((1 + 3 * ((1 - (X² + Y²)) / (1 + X² + Y²))) / 2)`,
satisfying `psiStereo2(p) + psiStereo2(τ(p)) = 1` for all `p ≠ 0`, `psiStereo2(p) = 1` for
`X² + Y² ≤ 1/2`, `psiStereo2(p) = 0` for `X² + Y² ≥ 2`, and `psiStereo2(p) > 0` for `X² + Y² < 2`. -/
def psiStereo2 (p : Pt2) : ℝ :=
  Real.smoothTransition ((1 + 3 * ((1 - normSq2 p) / (1 + normSq2 p))) / 2)

lemma contDiff_psiStereo2 : ContDiff ℝ smoothOrder psiStereo2 := by
  unfold psiStereo2
  have hnorm : ContDiff ℝ smoothOrder normSq2 :=
    (contDiff_fst.pow 2).add (contDiff_snd.pow 2)
  have hquot : ContDiff ℝ smoothOrder (fun p : Pt2 => (1 - normSq2 p) / (1 + normSq2 p)) :=
    (contDiff_const.sub hnorm).div (contDiff_const.add hnorm) one_add_normSq2_ne_zero
  exact Real.smoothTransition.contDiff.comp
    ((contDiff_const.add (contDiff_const.mul hquot)).div_const 2)

lemma psiStereo2_nonneg (p : Pt2) : 0 ≤ psiStereo2 p :=
  Real.smoothTransition.nonneg _

lemma psiStereo2_le_one (p : Pt2) : psiStereo2 p ≤ 1 :=
  Real.smoothTransition.le_one _

@[simp] lemma psiStereo2_halfTurn2 (p : Pt2) : psiStereo2 (halfTurn2 p) = psiStereo2 p := by
  unfold psiStereo2 normSq2 halfTurn2
  dsimp; ring_nf

lemma psiStereo2_eq_one_of_le {p : Pt2} (hp : normSq2 p ≤ 1 / 2) :
    psiStereo2 p = 1 := by
  unfold psiStereo2
  apply Real.smoothTransition.one_of_one_le
  have hpos : 0 < 1 + normSq2 p := one_add_normSq2_pos p
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
  have h1 : (1 : ℝ) ≤ 3 * ((1 - normSq2 p) / (1 + normSq2 p)) := by
    rw [mul_div_assoc', le_div_iff₀ hpos]; linarith
  linarith

lemma psiStereo2_eq_zero_of_ge {p : Pt2} (hp : 2 ≤ normSq2 p) :
    psiStereo2 p = 0 := by
  unfold psiStereo2
  apply Real.smoothTransition.zero_of_nonpos
  have hpos : 0 < 1 + normSq2 p := one_add_normSq2_pos p
  apply div_nonpos_of_nonpos_of_nonneg _ (by norm_num)
  have h1 : 3 * ((1 - normSq2 p) / (1 + normSq2 p)) ≤ -1 := by
    rw [mul_div_assoc', div_le_iff₀ hpos]; linarith
  linarith

lemma psiStereo2_pos_of_lt {p : Pt2} (hp : normSq2 p < 2) :
    0 < psiStereo2 p := by
  unfold psiStereo2
  apply Real.smoothTransition.pos_of_pos
  have hpos : 0 < 1 + normSq2 p := one_add_normSq2_pos p
  apply div_pos _ (by norm_num)
  have h1 : -1 < 3 * ((1 - normSq2 p) / (1 + normSq2 p)) := by
    rw [mul_div_assoc', lt_div_iff₀ hpos]; linarith
  linarith

lemma smoothTransition_add_symm (t : ℝ) :
    Real.smoothTransition t + Real.smoothTransition (1 - t) = 1 := by
  unfold Real.smoothTransition
  have hd : expNegInvGlue t + expNegInvGlue (1 - t) ≠ 0 :=
    ne_of_gt (Real.smoothTransition.pos_denom t)
  have h1 : 1 - (1 - t) = t := by ring
  rw [h1, add_comm (expNegInvGlue (1 - t)) (expNegInvGlue t), ← add_div, div_self hd]

lemma psiStereo2_partition {p : Pt2} (hp : normSq2 p ≠ 0) :
    psiStereo2 p + psiStereo2 (stereoTransition2 p) = 1 := by
  unfold psiStereo2
  rw [normSq2_stereoTransition2 hp]
  have hpos : 1 + normSq2 p ≠ 0 := one_add_normSq2_ne_zero p
  have hpos' : 1 + 1 / normSq2 p ≠ 0 := by
    have hp_pos : 0 < normSq2 p := lt_of_le_of_ne (normSq2_nonneg p) (Ne.symm hp)
    positivity
  have hquot : (1 - 1 / normSq2 p) / (1 + 1 / normSq2 p) =
      -((1 - normSq2 p) / (1 + normSq2 p)) := by
    rw [← neg_div, div_eq_div_iff hpos' hpos]
    have hmul1 : (1 - 1 / normSq2 p) * (1 + normSq2 p) = normSq2 p - 1 / normSq2 p := by
      calc (1 - 1 / normSq2 p) * (1 + normSq2 p)
          = 1 + normSq2 p - 1 / normSq2 p - (1 / normSq2 p) * normSq2 p := by ring
        _ = normSq2 p - 1 / normSq2 p := by rw [one_div_mul_cancel hp]; ring
    have hmul2 : -(1 - normSq2 p) * (1 + 1 / normSq2 p) = normSq2 p - 1 / normSq2 p := by
      calc -(1 - normSq2 p) * (1 + 1 / normSq2 p)
          = normSq2 p - 1 - 1 / normSq2 p + normSq2 p * (1 / normSq2 p) := by ring
        _ = normSq2 p - 1 / normSq2 p := by rw [mul_one_div_cancel hp]; ring
    rw [hmul1, hmul2]
  have harg :
      (1 + 3 * ((1 - 1 / normSq2 p) / (1 + 1 / normSq2 p))) / 2 =
      1 - (1 + 3 * ((1 - normSq2 p) / (1 + normSq2 p))) / 2 := by
    rw [hquot]; ring
  rw [harg]
  exact smoothTransition_add_symm _

lemma hasCompactSupport_of_vanish_ge_two {G : Pt2 → ℝ}
    (hG : ∀ p : Pt2, 2 ≤ normSq2 p → G p = 0) :
    HasCompactSupport G := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2)) ?_
  intro p hp
  rw [Function.mem_support] at hp
  have hlt : normSq2 p < 2 := by
    by_contra hge
    exact hp (hG p (not_lt.mp hge))
  unfold normSq2 at hlt
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> nlinarith [sq_nonneg p.1, sq_nonneg p.2]

/-- A globally `C^∞` real-valued function on `S²` represented by its North (`true`) and South
(`false`) stereographic chart pullbacks on `ℝ²`, compatible under `stereoTransition2`. -/
@[ext]
structure SmoothSphereFn where
  chart : Bool → Pt2 → ℝ
  smooth : ∀ b : Bool, ContDiff ℝ smoothOrder (chart b)
  transition : ∀ p : Pt2, normSq2 p ≠ 0 →
    chart false (stereoTransition2 p) = chart true p

namespace SmoothSphereFn

lemma transition_symm (f : SmoothSphereFn) {p : Pt2} (hp : normSq2 p ≠ 0) :
    f.chart true (stereoTransition2 p) = f.chart false p := by
  have hτ_ne : normSq2 (stereoTransition2 p) ≠ 0 := by
    rw [normSq2_stereoTransition2 hp]; exact one_div_ne_zero hp
  have h := f.transition (stereoTransition2 p) hτ_ne
  rw [stereoTransition2_involutive hp] at h
  exact h.symm

lemma transition_bool (f : SmoothSphereFn) (b : Bool) {p : Pt2} (hp : normSq2 p ≠ 0) :
    f.chart (!b) (stereoTransition2 p) = f.chart b p := by
  cases b
  · exact f.transition_symm hp
  · exact f.transition p hp

lemma continuous_chart (f : SmoothSphereFn) (b : Bool) : Continuous (f.chart b) :=
  (f.smooth b).continuous

lemma differentiable_chart (f : SmoothSphereFn) (b : Bool) : Differentiable ℝ (f.chart b) :=
  (f.smooth b).differentiable (by simp [smoothOrder])

instance : Zero SmoothSphereFn :=
  ⟨⟨fun _ _ => 0, fun _ => contDiff_const, fun _ _ => rfl⟩⟩

instance : One SmoothSphereFn :=
  ⟨⟨fun _ _ => 1, fun _ => contDiff_const, fun _ _ => rfl⟩⟩

instance : Add SmoothSphereFn :=
  ⟨fun f g =>
    ⟨fun b p => f.chart b p + g.chart b p,
     fun b => (f.smooth b).add (g.smooth b),
     fun p hp => by simp [f.transition p hp, g.transition p hp]⟩⟩

instance : Neg SmoothSphereFn :=
  ⟨fun f =>
    ⟨fun b p => -f.chart b p,
     fun b => (f.smooth b).neg,
     fun p hp => by simp [f.transition p hp]⟩⟩

instance : Sub SmoothSphereFn :=
  ⟨fun f g =>
    ⟨fun b p => f.chart b p - g.chart b p,
     fun b => (f.smooth b).sub (g.smooth b),
     fun p hp => by simp [f.transition p hp, g.transition p hp]⟩⟩

instance : Mul SmoothSphereFn :=
  ⟨fun f g =>
    ⟨fun b p => f.chart b p * g.chart b p,
     fun b => (f.smooth b).mul (g.smooth b),
     fun p hp => by simp [f.transition p hp, g.transition p hp]⟩⟩

instance : SMul ℝ SmoothSphereFn :=
  ⟨fun c f =>
    ⟨fun b p => c * f.chart b p,
     fun b => contDiff_const.mul (f.smooth b),
     fun p hp => by simp [f.transition p hp]⟩⟩

@[simp] lemma zero_chart (b : Bool) (p : Pt2) : (0 : SmoothSphereFn).chart b p = 0 := rfl
@[simp] lemma one_chart (b : Bool) (p : Pt2) : (1 : SmoothSphereFn).chart b p = 1 := rfl
@[simp] lemma add_chart (f g : SmoothSphereFn) (b : Bool) (p : Pt2) :
    (f + g).chart b p = f.chart b p + g.chart b p := rfl
@[simp] lemma neg_chart (f : SmoothSphereFn) (b : Bool) (p : Pt2) :
    (-f).chart b p = -f.chart b p := rfl
@[simp] lemma sub_chart (f g : SmoothSphereFn) (b : Bool) (p : Pt2) :
    (f - g).chart b p = f.chart b p - g.chart b p := rfl
@[simp] lemma mul_chart (f g : SmoothSphereFn) (b : Bool) (p : Pt2) :
    (f * g).chart b p = f.chart b p * g.chart b p := rfl
@[simp] lemma smul_chart (c : ℝ) (f : SmoothSphereFn) (b : Bool) (p : Pt2) :
    (c • f).chart b p = c * f.chart b p := rfl

instance : CommRing SmoothSphereFn where
  add := (· + ·)
  add_assoc _ _ _ := by ext b p; exact add_assoc _ _ _
  zero := 0
  zero_add _ := by ext b p; exact zero_add _
  add_zero _ := by ext b p; exact add_zero _
  nsmul := nsmulRec
  neg := Neg.neg
  sub := Sub.sub
  sub_eq_add_neg _ _ := by ext b p; exact sub_eq_add_neg _ _
  zsmul := zsmulRec
  neg_add_cancel _ := by ext b p; exact neg_add_cancel _
  add_comm _ _ := by ext b p; exact add_comm _ _
  mul := (· * ·)
  left_distrib _ _ _ := by ext b p; exact mul_add _ _ _
  right_distrib _ _ _ := by ext b p; exact add_mul _ _ _
  zero_mul _ := by ext b p; exact zero_mul _
  mul_zero _ := by ext b p; exact mul_zero _
  mul_assoc _ _ _ := by ext b p; exact mul_assoc _ _ _
  one := 1
  one_mul _ := by ext b p; exact one_mul _
  mul_one _ := by ext b p; exact mul_one _
  natCast n := ⟨fun _ _ => (n : ℝ), fun _ => contDiff_const, fun _ _ => rfl⟩
  natCast_zero := by ext b p; simp
  natCast_succ n := by ext b p; dsimp; exact Nat.cast_succ n
  intCast n := ⟨fun _ _ => (n : ℝ), fun _ => contDiff_const, fun _ _ => rfl⟩
  intCast_ofNat n := by ext b p; rfl
  intCast_negSucc n := by
    ext b p
    change (((Int.negSucc n : ℤ) : ℝ)) = -(((n + 1 : ℕ) : ℝ))
    rw [Int.cast_negSucc]
  mul_comm _ _ := by ext b p; exact mul_comm _ _

instance : Module ℝ SmoothSphereFn where
  one_smul _ := by ext b p; exact one_mul _
  mul_smul _ _ _ := by ext b p; exact mul_assoc _ _ _
  smul_zero _ := by ext b p; exact mul_zero _
  smul_add _ _ _ := by ext b p; exact mul_add _ _ _
  add_smul _ _ _ := by ext b p; exact add_mul _ _ _
  zero_smul _ := by ext b p; exact zero_mul _

/-- Constant function `c` on `S²`. -/
def const (c : ℝ) : SmoothSphereFn := c • (1 : SmoothSphereFn)

@[simp] lemma const_chart (c : ℝ) (b : Bool) (p : Pt2) :
    (const c).chart b p = c := by simp [const]

/-- Half-turn involution `R_π : (X, Y) ↦ (-X, -Y)` on `SmoothSphereFn`. -/
def halfTurnLinear : SmoothSphereFn →ₗ[ℝ] SmoothSphereFn where
  toFun f :=
    ⟨fun b p => f.chart b (halfTurn2 p),
     fun b => (f.smooth b).comp (contDiff_fst.neg.prodMk contDiff_snd.neg),
     fun p hp => by
       have hp' : normSq2 (halfTurn2 p) ≠ 0 := by
         simpa [normSq2, halfTurn2] using hp
       rw [← stereoTransition2_halfTurn2 p]
       exact f.transition (halfTurn2 p) hp'⟩
  map_add' _ _ := by ext b p; rfl
  map_smul' _ _ := by ext b p; rfl

@[simp] lemma halfTurnLinear_chart (f : SmoothSphereFn) (b : Bool) (p : Pt2) :
    (halfTurnLinear f).chart b p = f.chart b (halfTurn2 p) := rfl

@[simp] lemma halfTurnLinear_involutive (f : SmoothSphereFn) :
    halfTurnLinear (halfTurnLinear f) = f := by
  ext b ⟨x, y⟩; simp [halfTurn2]

/-- Canonical extension of a two-chart `C^∞` function defined on `stereoDisk2 4` (`X² + Y² < 4`)
and compatible across the overlap `{1/4 < X² + Y² < 4}` to a global `SmoothSphereFn` agreeing with
the input on all of `stereoDisk2 4`. -/
def ofDiskSmooth (f : Bool → Pt2 → ℝ)
    (hf_smooth : ∀ b : Bool, ContDiffOn ℝ smoothOrder (f b) (stereoDisk2 4))
    (_hf_trans : ∀ p : Pt2, (1 / 4 : ℝ) < normSq2 p → normSq2 p < 4 →
      f false (stereoTransition2 p) = f true p) :
    SmoothSphereFn where
  chart b p :=
    psiStereo2 p * f b p +
      (1 - psiStereo2 p) * (if normSq2 p = 0 then 0 else f (!b) (stereoTransition2 p))
  smooth b := by
    have hcont_norm : Continuous normSq2 := differentiable_normSq2.continuous
    have hopen4 : IsOpen (stereoDisk2 4) := isOpen_lt hcont_norm continuous_const
    rw [contDiff_iff_contDiffAt]
    intro p₀
    by_cases hp₀ : normSq2 p₀ < 3
    · by_cases hp_in : normSq2 p₀ < 1 / 2
      · have hopen2 : IsOpen (stereoDisk2 (1 / 2)) := isOpen_lt hcont_norm continuous_const
        have hev :
            (fun p : Pt2 =>
              psiStereo2 p * f b p +
                (1 - psiStereo2 p) * (if normSq2 p = 0 then 0 else f (!b) (stereoTransition2 p)))
              =ᶠ[𝓝 p₀] f b := by
          filter_upwards [hopen2.mem_nhds hp_in] with p hp
          have hpsi : psiStereo2 p = 1 := psiStereo2_eq_one_of_le (le_of_lt hp)
          simp [hpsi]
        have hf_at : ContDiffAt ℝ smoothOrder (f b) p₀ :=
          (hf_smooth b).contDiffAt (hopen4.mem_nhds (by linarith : normSq2 p₀ < 4))
        exact hf_at.congr_of_eventuallyEq hev
      · have hgt : (1 / 3 : ℝ) < normSq2 p₀ := by linarith [not_lt.mp hp_in]
        have hopen_ann : IsOpen annulusPt2 :=
          (isOpen_lt continuous_const hcont_norm).inter (isOpen_lt hcont_norm continuous_const)
        have hev :
            (fun p : Pt2 =>
              psiStereo2 p * f b p +
                (1 - psiStereo2 p) * (if normSq2 p = 0 then 0 else f (!b) (stereoTransition2 p)))
              =ᶠ[𝓝 p₀]
            (fun p : Pt2 =>
              psiStereo2 p * f b p + (1 - psiStereo2 p) * f (!b) (stereoTransition2 p)) := by
          filter_upwards [hopen_ann.mem_nhds ⟨hgt, hp₀⟩] with p hp
          have hne : normSq2 p ≠ 0 := ne_of_gt (by linarith [hp.1])
          simp [hne]
        have hfb_at : ContDiffAt ℝ smoothOrder (f b) p₀ :=
          (hf_smooth b).contDiffAt (hopen4.mem_nhds (by linarith : normSq2 p₀ < 4))
        have hτ_mem : stereoTransition2 p₀ ∈ stereoDisk2 4 := by
          change normSq2 (stereoTransition2 p₀) < 4
          have hne₀ : normSq2 p₀ ≠ 0 := ne_of_gt (by linarith)
          rw [normSq2_stereoTransition2 hne₀, div_lt_iff₀ (by linarith : 0 < normSq2 p₀)]
          linarith
        have hτ_at : ContDiffAt ℝ smoothOrder stereoTransition2 p₀ :=
          (contDiffOn_stereoTransition2 (s := annulusPt2)
            (fun q hq => ne_of_gt (by linarith [hq.1]))).contDiffAt
            (hopen_ann.mem_nhds ⟨hgt, hp₀⟩)
        have hf_opp_at : ContDiffAt ℝ smoothOrder (fun p => f (!b) (stereoTransition2 p)) p₀ :=
          ((hf_smooth (!b)).contDiffAt (hopen4.mem_nhds hτ_mem)).comp p₀ hτ_at
        exact ((contDiff_psiStereo2.contDiffAt.mul hfb_at).add
          ((contDiff_const.sub contDiff_psiStereo2).contDiffAt.mul hf_opp_at)).congr_of_eventuallyEq hev
    · have hge : (5 / 2 : ℝ) < normSq2 p₀ := by linarith [not_lt.mp hp₀]
      have hopen_ext : IsOpen {p : Pt2 | (5 / 2 : ℝ) < normSq2 p} :=
        isOpen_lt continuous_const hcont_norm
      have hev :
          (fun p : Pt2 =>
            psiStereo2 p * f b p +
              (1 - psiStereo2 p) * (if normSq2 p = 0 then 0 else f (!b) (stereoTransition2 p)))
            =ᶠ[𝓝 p₀] (fun p : Pt2 => f (!b) (stereoTransition2 p)) := by
        filter_upwards [hopen_ext.mem_nhds hge] with p hp
        have hne : normSq2 p ≠ 0 := ne_of_gt (by linarith [show (5 / 2 : ℝ) < normSq2 p from hp])
        have hpsi : psiStereo2 p = 0 :=
          psiStereo2_eq_zero_of_ge (by linarith [show (5 / 2 : ℝ) < normSq2 p from hp])
        simp [hpsi, hne]
      have hτ_mem : stereoTransition2 p₀ ∈ stereoDisk2 4 := by
        change normSq2 (stereoTransition2 p₀) < 4
        have hne₀ : normSq2 p₀ ≠ 0 := ne_of_gt (by linarith)
        rw [normSq2_stereoTransition2 hne₀, div_lt_iff₀ (by linarith : 0 < normSq2 p₀)]
        linarith
      have hτ_at : ContDiffAt ℝ smoothOrder stereoTransition2 p₀ :=
        (contDiffOn_stereoTransition2 (s := {p : Pt2 | (5 / 2 : ℝ) < normSq2 p})
          (fun q hq => ne_of_gt (by linarith [show (5 / 2 : ℝ) < normSq2 q from hq]))).contDiffAt
          (hopen_ext.mem_nhds hge)
      have hf_opp_at : ContDiffAt ℝ smoothOrder (fun p => f (!b) (stereoTransition2 p)) p₀ :=
        ((hf_smooth (!b)).contDiffAt (hopen4.mem_nhds hτ_mem)).comp p₀ hτ_at
      exact hf_opp_at.congr_of_eventuallyEq hev
  transition p hp := by
    have hτ_ne : normSq2 (stereoTransition2 p) ≠ 0 := by
      rw [normSq2_stereoTransition2 hp]; exact one_div_ne_zero hp
    have hpart : psiStereo2 (stereoTransition2 p) = 1 - psiStereo2 p := by
      linarith [psiStereo2_partition hp]
    simp [hp, hτ_ne, stereoTransition2_involutive hp, hpart]
    ring

lemma ofDiskSmooth_eq_on_disk4 (f : Bool → Pt2 → ℝ)
    (hf_smooth : ∀ b : Bool, ContDiffOn ℝ smoothOrder (f b) (stereoDisk2 4))
    (hf_trans : ∀ p : Pt2, (1 / 4 : ℝ) < normSq2 p → normSq2 p < 4 →
      f false (stereoTransition2 p) = f true p)
    (b : Bool) {p : Pt2} (hp : normSq2 p < 4) :
    (ofDiskSmooth f hf_smooth hf_trans).chart b p = f b p := by
  dsimp [ofDiskSmooth]
  by_cases hle : normSq2 p ≤ 1 / 2
  · rw [psiStereo2_eq_one_of_le hle]; ring
  · have hgt : (1 / 4 : ℝ) < normSq2 p := by linarith [not_le.mp hle]
    have hne : normSq2 p ≠ 0 := ne_of_gt (by linarith)
    rw [ite_eq_right_iff.mpr (fun h0 => absurd h0 hne)]
    have htr : f (!b) (stereoTransition2 p) = f b p := by
      cases b
      · have hτ_gt : (1 / 4 : ℝ) < normSq2 (stereoTransition2 p) := by
          rw [normSq2_stereoTransition2 hne, lt_div_iff₀ (by linarith : 0 < normSq2 p)]; linarith
        have hτ_lt : normSq2 (stereoTransition2 p) < 4 := by
          rw [normSq2_stereoTransition2 hne, div_lt_iff₀ (by linarith : 0 < normSq2 p)]; linarith
        have h1 := hf_trans (stereoTransition2 p) hτ_gt hτ_lt
        rw [stereoTransition2_involutive hne] at h1
        exact h1.symm
      · exact hf_trans p hgt hp
    rw [htr]; ring

/-- Unit-sphere Cartesian coordinate functions `ω_0 = 2X/p`, `ω_1 = 2Y/p`,
`ω_2 = poleSign b * (1 - X² - Y²)/p` as elements of `SmoothSphereFn`. -/
def sphereOmega (i : Fin 3) : SmoothSphereFn where
  chart b p :=
    match i with
    | 0 => 2 * p.1 / (1 + normSq2 p)
    | 1 => 2 * p.2 / (1 + normSq2 p)
    | 2 => poleSign b * (1 - normSq2 p) / (1 + normSq2 p)
  smooth b := by
    have hnorm : ContDiff ℝ smoothOrder normSq2 :=
      (contDiff_fst.pow 2).add (contDiff_snd.pow 2)
    have hden : ContDiff ℝ smoothOrder (fun p : Pt2 => 1 + normSq2 p) :=
      contDiff_const.add hnorm
    fin_cases i
    · exact (contDiff_const.mul contDiff_fst).div hden one_add_normSq2_ne_zero
    · exact (contDiff_const.mul contDiff_snd).div hden one_add_normSq2_ne_zero
    · exact (contDiff_const.mul (contDiff_const.sub hnorm)).div hden one_add_normSq2_ne_zero
  transition p hp := by
    have hd1 : 1 + normSq2 p ≠ 0 := one_add_normSq2_ne_zero p
    have hd2 : 1 + normSq2 (stereoTransition2 p) ≠ 0 := one_add_normSq2_ne_zero _
    fin_cases i
    · dsimp
      rw [normSq2_stereoTransition2 hp] at hd2 ⊢
      unfold stereoTransition2; dsimp
      rw [div_eq_div_iff hd2 hd1]
      calc 2 * (p.1 / normSq2 p) * (1 + normSq2 p)
          = 2 * ((p.1 / normSq2 p) * normSq2 p) + 2 * p.1 * (1 / normSq2 p) := by ring
        _ = 2 * p.1 + 2 * p.1 * (1 / normSq2 p) := by rw [div_mul_cancel₀ _ hp]
        _ = 2 * p.1 * (1 + 1 / normSq2 p) := by ring
    · dsimp
      rw [normSq2_stereoTransition2 hp] at hd2 ⊢
      unfold stereoTransition2; dsimp
      rw [div_eq_div_iff hd2 hd1]
      calc 2 * (p.2 / normSq2 p) * (1 + normSq2 p)
          = 2 * ((p.2 / normSq2 p) * normSq2 p) + 2 * p.2 * (1 / normSq2 p) := by ring
        _ = 2 * p.2 + 2 * p.2 * (1 / normSq2 p) := by rw [div_mul_cancel₀ _ hp]
        _ = 2 * p.2 * (1 + 1 / normSq2 p) := by ring
    · dsimp [poleSign]
      rw [normSq2_stereoTransition2 hp] at hd2 ⊢
      rw [div_eq_div_iff hd2 hd1]
      calc -1 * (1 - 1 / normSq2 p) * (1 + normSq2 p)
          = -1 - normSq2 p + 1 / normSq2 p + (1 / normSq2 p) * normSq2 p := by ring
        _ = 1 / normSq2 p - normSq2 p := by rw [one_div_mul_cancel hp]; ring
        _ = 1 - normSq2 p + 1 / normSq2 p - normSq2 p * (1 / normSq2 p) := by
            rw [mul_one_div_cancel hp]; ring
        _ = 1 * (1 - normSq2 p) * (1 + 1 / normSq2 p) := by ring

lemma sphereOmega_sum_sq :
    (sphereOmega 0) * (sphereOmega 0) +
    (sphereOmega 1) * (sphereOmega 1) +
    (sphereOmega 2) * (sphereOmega 2) = 1 := by
  ext b p
  have hd : (1 + normSq2 p) * (1 + normSq2 p) ≠ 0 :=
    mul_ne_zero (one_add_normSq2_ne_zero p) (one_add_normSq2_ne_zero p)
  cases b <;>
    (dsimp [add_chart, mul_chart, one_chart, sphereOmega, poleSign]
     rw [div_mul_div_comm, div_mul_div_comm, div_mul_div_comm, ← add_div, ← add_div,
         div_eq_one_iff_eq hd]
     unfold normSq2; ring)

end SmoothSphereFn

end TruthMines.SubextremalKerrHorizonGluing
