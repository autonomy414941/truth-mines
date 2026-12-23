module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.CStarAlgebra.PositiveLinearFunctional
public import Mathlib.Analysis.CStarAlgebra.PositiveLinearMap
public import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.Normed.Module.WeakDual

/-!
# Positive linear functionals and states on unital C*-algebras

This module builds on Mathlib's `PositiveLinearMap` (`A →ₚ[ℂ] ℂ`), `PositiveContinuousLinearMap`
(`A →P[ℂ] ℂ`), `PositiveLinearMap.cauchy_schwarz_star_mul`,
`PositiveContinuousLinearMap.ofReal_opNorm_eq_map_one`, and
`ContinuousLinearMap.monotone_iff_opNorm_eq_map_one` to supply the basic API for positive linear
functionals and states on a unital C*-algebra `A`:

- Hermitian symmetry `f (star a) = star (f a)` and positivity of `f (star a * a)`.
- Automatic continuity with operator norm `‖toCLM f‖ = (f 1).re` and the sharp bound
  `‖f a‖ ≤ (f 1).re * ‖a‖`.
- The real-part Cauchy–Schwarz inequality for `f (star x * y)`.
- The positive cone `positiveCone A` and the state space `stateSet A` (with predicate `IsState`),
  convexity, norm-closedness, weak*-compactness in `WeakDual ℂ A`, and the norm-1 characterization.
- Vector states `vectorStateMap π ξ` induced by a `*`-representation and a vector.
- Existence of a state attaining `‖a‖ ^ 2` on `star a * a` (and `‖h‖` on a nonnegative element `h`)
  via Hahn–Banach and `CStarAlgebra.norm_mem_spectrum_of_nonneg`.

## References

* M. Takesaki, *Theory of Operator Algebras I*, Section I.9.
* J. Dixmier, *C*-Algebras*, Section 2.1.
* G. J. Murphy, *C*-Algebras and Operator Theory*, Sections 3.3 and 3.4.
-/

@[expose] public section

noncomputable section

open Complex Topology Filter
open scoped ComplexOrder InnerProductSpace NNReal

namespace TruthMines.Core.OperatorTheory.OperatorAlgebras

section PositiveFunctional

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- View a positive linear functional `f : A →ₚ[ℂ] ℂ` as a positive continuous linear functional
using Mathlib's automatic continuity instance. -/
def toPositiveCLM (f : A →ₚ[ℂ] ℂ) : A →P[ℂ] ℂ :=
  { toLinearMap := f.toLinearMap
    cont := map_continuous f
    monotone' := f.monotone' }

/-- View a positive linear functional `f : A →ₚ[ℂ] ℂ` as a continuous linear functional. -/
def toCLM (f : A →ₚ[ℂ] ℂ) : A →L[ℂ] ℂ :=
  (toPositiveCLM f : A →L[ℂ] ℂ)

@[simp]
theorem toPositiveCLM_apply (f : A →ₚ[ℂ] ℂ) (a : A) : toPositiveCLM f a = f a := rfl

@[simp]
theorem toCLM_apply (f : A →ₚ[ℂ] ℂ) (a : A) : toCLM f a = f a := rfl

theorem toCLM_monotone (f : A →ₚ[ℂ] ℂ) : Monotone (toCLM f) := f.monotone'

theorem map_star_mul_self_nonneg (f : A →ₚ[ℂ] ℂ) (a : A) : 0 ≤ f (star a * a) :=
  f.map_nonneg (star_mul_self_nonneg a)

theorem map_star_mul_self_re_nonneg (f : A →ₚ[ℂ] ℂ) (a : A) : 0 ≤ (f (star a * a)).re :=
  (Complex.nonneg_iff.mp (map_star_mul_self_nonneg f a)).1

theorem map_star_mul_self_im_eq_zero (f : A →ₚ[ℂ] ℂ) (a : A) : (f (star a * a)).im = 0 :=
  (Complex.nonneg_iff.mp (map_star_mul_self_nonneg f a)).2.symm

theorem map_star_mul_self_eq_re (f : A →ₚ[ℂ] ℂ) (a : A) :
    f (star a * a) = ((f (star a * a)).re : ℂ) :=
  Complex.ext rfl (by simp [map_star_mul_self_im_eq_zero f a])

theorem map_one_nonneg (f : A →ₚ[ℂ] ℂ) : 0 ≤ f 1 := by
  simpa using map_star_mul_self_nonneg f 1

theorem map_one_re_nonneg (f : A →ₚ[ℂ] ℂ) : 0 ≤ (f 1).re :=
  (Complex.nonneg_iff.mp (map_one_nonneg f)).1

theorem map_one_im_eq_zero (f : A →ₚ[ℂ] ℂ) : (f 1).im = 0 :=
  (Complex.nonneg_iff.mp (map_one_nonneg f)).2.symm

theorem map_one_eq_re (f : A →ₚ[ℂ] ℂ) : f 1 = ((f 1).re : ℂ) :=
  Complex.ext rfl (by simp [map_one_im_eq_zero f])

/-- Positive linear functionals take real values on self-adjoint elements. -/
theorem map_isSelfAdjoint_im_eq_zero (f : A →ₚ[ℂ] ℂ) {a : A} (ha : IsSelfAdjoint a) :
    (f a).im = 0 := by
  have hle : 0 ≤ ((‖a‖ : ℝ) : ℂ) • (1 : A) - a := by
    rw [sub_nonneg, Complex.coe_smul, ← Algebra.algebraMap_eq_smul_one]
    exact ha.le_algebraMap_norm_self
  have h := (Complex.nonneg_iff.mp (f.map_nonneg hle)).2
  rw [map_sub, map_smul, Complex.sub_im, smul_eq_mul,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    map_one_im_eq_zero f, mul_zero, zero_sub, eq_comm, neg_eq_zero] at h
  exact h

/-- **Hermitian symmetry** of positive linear functionals: `f (star a) = star (f a)`. -/
theorem map_star_eq_star_map (f : A →ₚ[ℂ] ℂ) (a : A) : f (star a) = star (f a) := by
  set x : A := (2⁻¹ : ℂ) • (a + star a)
  set y : A := (-(2⁻¹ : ℂ) * Complex.I) • (a - star a)
  have hx : IsSelfAdjoint x := by
    change star x = x
    dsimp only [x]
    rw [star_smul, star_add, star_star, add_comm]
    have hc : star (2⁻¹ : ℂ) = (2⁻¹ : ℂ) := by simp
    rw [hc]
  have hy : IsSelfAdjoint y := by
    change star y = y
    dsimp only [y]
    rw [star_smul, star_sub, star_star]
    have hc : star (-(2⁻¹ : ℂ) * Complex.I) = (2⁻¹ : ℂ) * Complex.I := by
      simp [Complex.conj_I]
    rw [hc, ← neg_sub a (star a), smul_neg, ← neg_smul, ← neg_mul]
  have hdecomp : a = x + Complex.I • y := by
    dsimp only [x, y]
    rw [smul_smul]
    have hI : Complex.I * (-(2⁻¹ : ℂ) * Complex.I) = (2⁻¹ : ℂ) := by
      calc Complex.I * (-(2⁻¹ : ℂ) * Complex.I) = -(2⁻¹ : ℂ) * (Complex.I * Complex.I) := by ring
        _ = (2⁻¹ : ℂ) := by rw [Complex.I_mul_I]; norm_num
    rw [hI, smul_add, smul_sub]
    have hadd : (2⁻¹ : ℂ) • a + (2⁻¹ : ℂ) • a = a := by
      rw [← add_smul]; norm_num
    calc a = (2⁻¹ : ℂ) • a + (2⁻¹ : ℂ) • a := hadd.symm
      _ = ((2⁻¹ : ℂ) • a + (2⁻¹ : ℂ) • star a) + ((2⁻¹ : ℂ) • a - (2⁻¹ : ℂ) • star a) := by abel
  have hstar : star a = x - Complex.I • y := by
    calc star a = star (x + Complex.I • y) := by rw [← hdecomp]
      _ = star x + star (Complex.I • y) := by rw [star_add]
      _ = star x + star Complex.I • star y := by rw [star_smul Complex.I y]
      _ = x - Complex.I • y := by
        rw [hx.star_eq, hy.star_eq, Complex.star_def, Complex.conj_I, neg_smul, sub_eq_add_neg]
  have hfx : star (f x) = f x := Complex.conj_eq_iff_im.mpr (map_isSelfAdjoint_im_eq_zero f hx)
  have hfy : star (f y) = f y := Complex.conj_eq_iff_im.mpr (map_isSelfAdjoint_im_eq_zero f hy)
  calc f (star a) = f (x - Complex.I • y) := by rw [hstar]
    _ = f x - f (Complex.I • y) := by rw [map_sub]
    _ = f x - Complex.I • f y := by rw [map_smul f Complex.I y]
    _ = star (f x) + star Complex.I • star (f y) := by
      rw [hfx, hfy, Complex.star_def, Complex.conj_I, neg_smul, sub_eq_add_neg]
    _ = star (f x + Complex.I • f y) := by rw [star_add, star_smul]
    _ = star (f x + f (Complex.I • y)) := by rw [map_smul f Complex.I y]
    _ = star (f a) := by rw [← map_add, ← hdecomp]

/-- Operator norm of a positive linear functional equals `f 1` (as a complex number). -/
theorem ofReal_opNorm_toCLM_eq_map_one (f : A →ₚ[ℂ] ℂ) : (‖toCLM f‖ : ℂ) = f 1 :=
  PositiveContinuousLinearMap.ofReal_opNorm_eq_map_one (toPositiveCLM f)

/-- Operator norm formula for a positive linear functional: `‖toCLM f‖ = (f 1).re`. -/
theorem opNorm_toCLM_eq_map_one_re (f : A →ₚ[ℂ] ℂ) : ‖toCLM f‖ = (f 1).re := by
  have h := congr_arg Complex.re (ofReal_opNorm_toCLM_eq_map_one f)
  simpa using h

/-- Boundedness of a positive linear functional with sharp constant `(f 1).re`. -/
theorem norm_map_le_map_one_re_mul_norm (f : A →ₚ[ℂ] ℂ) (a : A) :
    ‖f a‖ ≤ (f 1).re * ‖a‖ := by
  simpa [opNorm_toCLM_eq_map_one_re] using (toCLM f).le_opNorm a

/-- Real-part form of the Cauchy–Schwarz inequality for positive linear functionals. -/
theorem norm_map_star_mul_sq_le_re (f : A →ₚ[ℂ] ℂ) (x y : A) :
    ‖f (star x * y)‖ ^ 2 ≤ (f (star x * x)).re * (f (star y * y)).re := by
  have hre : ∀ z : A, ‖f (star z * z)‖ = (f (star z * z)).re := fun z => by
    conv_lhs => rw [map_star_mul_self_eq_re f z]
    rw [Complex.norm_real, Real.norm_of_nonneg (map_star_mul_self_re_nonneg f z)]
  simpa [hre] using PositiveLinearMap.norm_map_star_mul_sq_le f x y

/-- Quadratic Cauchy–Schwarz bound `‖f a‖ ^ 2 ≤ (f 1).re * (f (star a * a)).re`. -/
theorem norm_map_sq_le_map_one_re_mul (f : A →ₚ[ℂ] ℂ) (a : A) :
    ‖f a‖ ^ 2 ≤ (f 1).re * (f (star a * a)).re := by
  simpa using norm_map_star_mul_sq_le_re f 1 a

/-- Order bound `(f (star a * a)).re ≤ ‖a‖ ^ 2 * (f 1).re`. -/
theorem map_star_mul_self_re_le_norm_sq_mul (f : A →ₚ[ℂ] ℂ) (a : A) :
    (f (star a * a)).re ≤ ‖a‖ ^ 2 * (f 1).re := by
  have hle : star a * a ≤ ((‖a‖ ^ 2 : ℝ) : ℂ) • (1 : A) := by
    rw [Complex.coe_smul, ← Algebra.algebraMap_eq_smul_one]
    exact CStarAlgebra.star_mul_le_algebraMap_norm_sq a
  have h : (f (star a * a)).re ≤ (f (((‖a‖ ^ 2 : ℝ) : ℂ) • 1)).re :=
    (Complex.le_def.mp (f.monotone' hle)).1
  rw [map_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero] at h
  exact h

end PositiveFunctional

section States

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- A positive linear functional `f : A →ₚ[ℂ] ℂ` is a **state** if `f 1 = 1`. -/
def IsState (f : A →ₚ[ℂ] ℂ) : Prop := f 1 = 1

omit [StarOrderedRing A] in
theorem IsState.map_one {f : A →ₚ[ℂ] ℂ} (hf : IsState f) : f 1 = 1 := hf

theorem IsState.opNorm_toCLM_eq_one {f : A →ₚ[ℂ] ℂ} (hf : IsState f) : ‖toCLM f‖ = 1 := by
  rw [opNorm_toCLM_eq_map_one_re, hf, Complex.one_re]

theorem IsState.norm_map_le {f : A →ₚ[ℂ] ℂ} (hf : IsState f) (a : A) : ‖f a‖ ≤ ‖a‖ := by
  have h := norm_map_le_map_one_re_mul_norm f a
  rwa [hf.map_one, Complex.one_re, one_mul] at h

theorem isState_iff_opNorm_eq_one_and_map_one (f : A →ₚ[ℂ] ℂ) :
    IsState f ↔ ‖toCLM f‖ = 1 ∧ f 1 = 1 :=
  ⟨fun hf => ⟨hf.opNorm_toCLM_eq_one, hf⟩, fun h => h.2⟩

/-- The positive cone of continuous linear functionals on `A`. -/
def positiveCone (A : Type*) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] :
    Set (A →L[ℂ] ℂ) :=
  {φ | Monotone φ}

/-- The state space of a unital C*-algebra `A`, as a subset of `A →L[ℂ] ℂ`. -/
def stateSet (A : Type*) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] :
    Set (A →L[ℂ] ℂ) :=
  {φ | Monotone φ ∧ φ 1 = 1}

/-- Convert an element of `positiveCone A` (or `stateSet A`) to a Mathlib `PositiveLinearMap`. -/
def toPositiveLinearMap {φ : A →L[ℂ] ℂ} (hφ : Monotone φ) : A →ₚ[ℂ] ℂ :=
  { toLinearMap := φ.toLinearMap
    monotone' := hφ }

omit [StarOrderedRing A] in
@[simp]
theorem toPositiveLinearMap_apply {φ : A →L[ℂ] ℂ} (hφ : Monotone φ) (a : A) :
    toPositiveLinearMap hφ a = φ a := rfl

@[simp]
theorem toCLM_toPositiveLinearMap {φ : A →L[ℂ] ℂ} (hφ : Monotone φ) :
    toCLM (toPositiveLinearMap hφ) = φ := by
  ext a; rfl

theorem mem_stateSet_iff_isState {φ : A →L[ℂ] ℂ} :
    φ ∈ stateSet A ↔ ∃ hφ : Monotone φ, IsState (toPositiveLinearMap hφ) :=
  ⟨fun ⟨h1, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2⟩⟩

/-- Norm characterization of states: a continuous linear functional `φ` is a state if and only if
`‖φ‖ = 1` and `φ 1 = 1`. -/
theorem mem_stateSet_iff_opNorm_eq_one_and_map_one {φ : A →L[ℂ] ℂ} :
    φ ∈ stateSet A ↔ ‖φ‖ = 1 ∧ φ 1 = 1 := by
  constructor
  · rintro ⟨hmono, hone⟩
    refine ⟨?_, hone⟩
    have := (ContinuousLinearMap.monotone_iff_opNorm_eq_map_one (f := φ)).mp hmono
    rw [hone] at this
    exact_mod_cast this
  · rintro ⟨hnorm, hone⟩
    refine ⟨(ContinuousLinearMap.monotone_iff_opNorm_eq_map_one (f := φ)).mpr ?_, hone⟩
    rw [hnorm, hone]
    norm_num

/-- The positive cone of continuous linear functionals is convex over `ℝ`. -/
theorem positiveCone_convex : Convex ℝ (positiveCone A) := by
  intro φ hφ ψ hψ s t hs ht _ a b hab
  change (s : ℂ) * φ a + (t : ℂ) * ψ a ≤ (s : ℂ) * φ b + (t : ℂ) * ψ b
  exact add_le_add
    (mul_le_mul_of_nonneg_left (hφ hab) (Complex.zero_le_real.mpr hs))
    (mul_le_mul_of_nonneg_left (hψ hab) (Complex.zero_le_real.mpr ht))

/-- The state space of a unital C*-algebra is convex over `ℝ`. -/
theorem stateSet_convex : Convex ℝ (stateSet A) := by
  intro φ hφ ψ hψ s t hs ht hst
  refine ⟨positiveCone_convex hφ.1 hψ.1 hs ht hst, ?_⟩
  change (s : ℂ) * φ 1 + (t : ℂ) * ψ 1 = 1
  rw [hφ.2, hψ.2, mul_one, mul_one]
  exact_mod_cast hst

/-- Convex combinations of states remain states. -/
theorem IsState.convex_comb {f g : A →ₚ[ℂ] ℂ} (hf : IsState f) (hg : IsState g)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) :
    s • toCLM f + t • toCLM g ∈ stateSet A :=
  stateSet_convex ⟨f.monotone', hf.map_one⟩ ⟨g.monotone', hg.map_one⟩ hs ht hst

/-- The state space is norm-closed in `A →L[ℂ] ℂ`. -/
theorem stateSet_isClosed : IsClosed (stateSet A) := by
  have h : stateSet A = {φ : A →L[ℂ] ℂ | ‖φ‖ = 1} ∩ {φ : A →L[ℂ] ℂ | φ 1 = 1} := by
    ext φ; exact mem_stateSet_iff_opNorm_eq_one_and_map_one
  rw [h]
  exact (isClosed_eq continuous_norm continuous_const).inter
    (isClosed_eq (ContinuousLinearMap.apply ℂ ℂ (1 : A)).continuous continuous_const)

/-- The state space viewed inside the weak-* dual `WeakDual ℂ A` is compact (Banach–Alaoglu). -/
theorem isCompact_stateSet_weakDual :
    IsCompact ((StrongDual.toWeakDual (𝕜 := ℂ) (E := A)) '' stateSet A) := by
  let B : Set (WeakDual ℂ A) := WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℂ A) 1
  let S : Set (WeakDual ℂ A) := StrongDual.toWeakDual '' stateSet A
  have hB : IsCompact B := WeakDual.isCompact_closedBall (0 : StrongDual ℂ A) 1
  have hsub : S ⊆ B := by
    rintro _ ⟨φ, hφ, rfl⟩
    have hnorm : ‖φ‖ = 1 := (mem_stateSet_iff_opNorm_eq_one_and_map_one.mp hφ).1
    change φ ∈ Metric.closedBall (0 : StrongDual ℂ A) 1
    simp [hnorm]
  have heq : S = B ∩ {ψ : WeakDual ℂ A | ψ 1 = 1} := by
    ext ψ
    constructor
    · rintro ⟨φ, hφ, rfl⟩
      exact ⟨hsub ⟨φ, hφ, rfl⟩, hφ.2⟩
    · rintro ⟨hball, hone⟩
      refine ⟨WeakDual.toStrongDual ψ, ?_, rfl⟩
      rw [mem_stateSet_iff_opNorm_eq_one_and_map_one]
      have hle : ‖WeakDual.toStrongDual ψ‖ ≤ 1 := by simpa [B] using hball
      have h1le : ‖(1 : A)‖ ≤ 1 := by
        rcases subsingleton_or_nontrivial A with _ | _
        · rw [Subsingleton.elim (1 : A) 0, norm_zero]; norm_num
        · exact norm_one.le
      have hge : 1 ≤ ‖WeakDual.toStrongDual ψ‖ := by
        have h := (WeakDual.toStrongDual ψ).le_opNorm (1 : A)
        have h1 : WeakDual.toStrongDual ψ 1 = 1 := hone
        rw [h1, norm_one] at h
        calc (1 : ℝ) ≤ ‖WeakDual.toStrongDual ψ‖ * ‖(1 : A)‖ := h
          _ ≤ ‖WeakDual.toStrongDual ψ‖ * 1 := mul_le_mul_of_nonneg_left h1le (norm_nonneg _)
          _ = ‖WeakDual.toStrongDual ψ‖ := mul_one _
      exact ⟨le_antisymm hle hge, hone⟩
  have hclosed : IsClosed S := by
    rw [heq]
    exact hB.isClosed.inter (isClosed_eq (WeakDual.eval_continuous (1 : A)) continuous_const)
  exact hB.of_isClosed_subset hclosed hsub

/-- Pull back a vector state `a ↦ ⟪ξ, π a ξ⟫_ℂ` along a `*`-homomorphism. -/
def vectorStateMap {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (ξ : H) : A →ₚ[ℂ] ℂ where
  toFun a := ⟪ξ, π a ξ⟫_ℂ
  map_add' a b := by simp [inner_add_right]
  map_smul' c a := by simp [inner_smul_right]
  monotone' a b hab := by
    change ⟪ξ, π a ξ⟫_ℂ ≤ ⟪ξ, π b ξ⟫_ℂ
    have hnonneg : 0 ≤ π (b - a) := by
      have hmap : ∀ x : A, x ∈ AddSubmonoid.closure (Set.range fun s : A => star s * s) →
          π x ∈ AddSubmonoid.closure (Set.range fun s : H →L[ℂ] H => star s * s) := by
        intro x hx
        induction hx using AddSubmonoid.closure_induction with
        | mem _ hy =>
          obtain ⟨c, rfl⟩ := hy
          rw [map_mul, map_star]
          exact AddSubmonoid.subset_closure ⟨π c, rfl⟩
        | zero => simp
        | add x y _ _ hx hy =>
          rw [map_add]
          exact AddSubmonoid.add_mem _ hx hy
      exact StarOrderedRing.nonneg_iff.mpr
        (hmap (b - a) (StarOrderedRing.nonneg_iff.mp (sub_nonneg.mpr hab)))
    have hpos : (π (b - a)).IsPositive := ContinuousLinearMap.nonneg_iff_isPositive.mp hnonneg
    have hval : ((⟪(π (b - a)) ξ, ξ⟫_ℂ).re : ℂ) = ⟪(π (b - a)) ξ, ξ⟫_ℂ ∧
        0 ≤ (⟪(π (b - a)) ξ, ξ⟫_ℂ).re :=
      (ContinuousLinearMap.isPositive_iff_complex (π (b - a))).mp hpos ξ
    have hconj : ⟪ξ, π (b - a) ξ⟫_ℂ = ⟪π (b - a) ξ, ξ⟫_ℂ := by
      rw [← inner_conj_symm, ← hval.1, Complex.conj_ofReal]
    rw [Complex.le_def]
    have hsub : ⟪ξ, π b ξ⟫_ℂ - ⟪ξ, π a ξ⟫_ℂ = ⟪π (b - a) ξ, ξ⟫_ℂ := by
      rw [← inner_sub_right, ← sub_apply, ← map_sub, hconj]
    constructor
    · have := congr_arg Complex.re hsub
      rw [Complex.sub_re] at this
      linarith [hval.2]
    · have := congr_arg Complex.im hsub
      rw [Complex.sub_im, ← hval.1, Complex.ofReal_im] at this
      linarith

@[simp]
theorem vectorStateMap_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (ξ : H) (a : A) :
    vectorStateMap π ξ a = ⟪ξ, π a ξ⟫_ℂ := rfl

theorem isState_vectorStateMap {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) {ξ : H} (hξ : ‖ξ‖ = 1) :
    IsState (vectorStateMap π ξ) := by
  simp [IsState, inner_self_eq_norm_sq_to_K, hξ]

/-- For every nonnegative element `h` of a nontrivial unital C*-algebra `A`, there exists a state
`φ ∈ stateSet A` with `φ h = (‖h‖ : ℂ)`. -/
theorem exists_state_map_eq_norm_of_nonneg [Nontrivial A] {h : A} (hh : 0 ≤ h) :
    ∃ φ ∈ stateSet A, φ h = (‖h‖ : ℂ) := by
  have hmem : (‖h‖ : ℂ) ∈ spectrum ℂ h := by
    have := CStarAlgebra.norm_mem_spectrum_of_nonneg h hh
    simpa using spectrum.algebraMap_mem ℂ this
  let p : Subspace ℂ A := Submodule.span ℂ ({1, h} : Set A)
  have hbound : ∀ z w : ℂ, ‖z + w * (‖h‖ : ℂ)‖ ≤ ‖z • (1 : A) + w • h‖ := by
    intro z w
    have hspec : z + w * (‖h‖ : ℂ) ∈ spectrum ℂ (z • (1 : A) + w • h) := by
      rw [spectrum.mem_iff]
      intro hu
      have heq : algebraMap ℂ A (z + w * (‖h‖ : ℂ)) - (z • (1 : A) + w • h) =
          w • (algebraMap ℂ A (‖h‖ : ℂ) - h) := by
        simp only [Algebra.algebraMap_eq_smul_one, add_smul, mul_smul, smul_sub]
        abel
      rw [heq] at hu
      have hw : w ≠ 0 := by
        intro hw0
        subst hw0
        simp only [zero_smul] at hu
        exact not_isUnit_zero hu
      have hu' : IsUnit (algebraMap ℂ A (‖h‖ : ℂ) - h) := by
        have hunit := hu.smul (Units.mk0 w⁻¹ (inv_ne_zero hw))
        have hsmul : (Units.mk0 w⁻¹ (inv_ne_zero hw)) • (w • (algebraMap ℂ A (‖h‖ : ℂ) - h)) =
            algebraMap ℂ A (‖h‖ : ℂ) - h := by
          change w⁻¹ • (w • (algebraMap ℂ A (‖h‖ : ℂ) - h)) = _
          rw [smul_smul, inv_mul_cancel₀ hw, one_smul]
        exact hsmul ▸ hunit
      exact (spectrum.mem_iff.mp hmem) hu'
    exact spectrum.norm_le_norm_of_mem hspec
  let f₀_lin : p →ₗ[ℂ] ℂ :=
    { toFun := fun x =>
        let hz := Submodule.mem_span_pair.mp x.2
        hz.choose + hz.choose_spec.choose * (‖h‖ : ℂ)
      map_add' := fun x y => by
        have hx := Submodule.mem_span_pair.mp x.2
        have hy := Submodule.mem_span_pair.mp y.2
        have hxy := Submodule.mem_span_pair.mp (x + y).2
        have hzero : (hxy.choose - (hx.choose + hy.choose)) • (1 : A) +
            (hxy.choose_spec.choose - (hx.choose_spec.choose + hy.choose_spec.choose)) • h = 0 := by
          have e1 : hx.choose • (1 : A) + hx.choose_spec.choose • h = (x : A) :=
            hx.choose_spec.choose_spec
          have e2 : hy.choose • (1 : A) + hy.choose_spec.choose • h = (y : A) :=
            hy.choose_spec.choose_spec
          have e3 : hxy.choose • (1 : A) + hxy.choose_spec.choose • h = (x : A) + (y : A) :=
            hxy.choose_spec.choose_spec
          simp only [sub_smul, add_smul]
          calc hxy.choose • (1 : A) - (hx.choose • 1 + hy.choose • 1) +
                (hxy.choose_spec.choose • h - (hx.choose_spec.choose • h + hy.choose_spec.choose • h))
              = (hxy.choose • 1 + hxy.choose_spec.choose • h) -
                ((hx.choose • 1 + hx.choose_spec.choose • h) +
                  (hy.choose • 1 + hy.choose_spec.choose • h)) := by abel
            _ = 0 := by rw [e1, e2, e3, sub_self]
        have hb := hbound (hxy.choose - (hx.choose + hy.choose))
          (hxy.choose_spec.choose - (hx.choose_spec.choose + hy.choose_spec.choose))
        rw [hzero, norm_zero, norm_le_zero_iff] at hb
        linear_combination hb
      map_smul' := fun c x => by
        have hx := Submodule.mem_span_pair.mp x.2
        have hcx := Submodule.mem_span_pair.mp (c • x).2
        have hzero : (hcx.choose - c * hx.choose) • (1 : A) +
            (hcx.choose_spec.choose - c * hx.choose_spec.choose) • h = 0 := by
          have e1 : hx.choose • (1 : A) + hx.choose_spec.choose • h = (x : A) :=
            hx.choose_spec.choose_spec
          have e2 : hcx.choose • (1 : A) + hcx.choose_spec.choose • h = c • (x : A) :=
            hcx.choose_spec.choose_spec
          simp only [sub_smul, mul_smul]
          calc hcx.choose • (1 : A) - c • (hx.choose • 1) +
                (hcx.choose_spec.choose • h - c • (hx.choose_spec.choose • h))
              = (hcx.choose • 1 + hcx.choose_spec.choose • h) -
                c • (hx.choose • 1 + hx.choose_spec.choose • h) := by rw [smul_add]; abel
            _ = 0 := by rw [e1, e2, sub_self]
        have hb := hbound (hcx.choose - c * hx.choose)
          (hcx.choose_spec.choose - c * hx.choose_spec.choose)
        rw [hzero, norm_zero, norm_le_zero_iff] at hb
        change hcx.choose + hcx.choose_spec.choose * (‖h‖ : ℂ) =
          c * (hx.choose + hx.choose_spec.choose * (‖h‖ : ℂ))
        linear_combination hb }
  have hf₀_eval : ∀ z w : ℂ, ∀ hx : z • (1 : A) + w • h ∈ p,
      f₀_lin ⟨z • 1 + w • h, hx⟩ = z + w * (‖h‖ : ℂ) := by
    intro z w hx
    have hsp := Submodule.mem_span_pair.mp hx
    have hzero : (hsp.choose - z) • (1 : A) + (hsp.choose_spec.choose - w) • h = 0 := by
      simp only [sub_smul]
      calc hsp.choose • (1 : A) - z • 1 + (hsp.choose_spec.choose • h - w • h)
          = (hsp.choose • 1 + hsp.choose_spec.choose • h) - (z • 1 + w • h) := by abel
        _ = 0 := by rw [hsp.choose_spec.choose_spec, sub_self]
    have hb := hbound (hsp.choose - z) (hsp.choose_spec.choose - w)
    rw [hzero, norm_zero, norm_le_zero_iff] at hb
    change hsp.choose + hsp.choose_spec.choose * (‖h‖ : ℂ) = z + w * (‖h‖ : ℂ)
    linear_combination hb
  let f₀ : StrongDual ℂ p := f₀_lin.mkContinuous 1 fun x => by
    have hx := Submodule.mem_span_pair.mp x.2
    have hval : f₀_lin x = hx.choose + hx.choose_spec.choose * (‖h‖ : ℂ) := rfl
    rw [one_mul, hval]
    calc ‖hx.choose + hx.choose_spec.choose * (‖h‖ : ℂ)‖
        ≤ ‖hx.choose • (1 : A) + hx.choose_spec.choose • h‖ := hbound _ _
      _ = ‖x‖ := by rw [hx.choose_spec.choose_spec]; rfl
  obtain ⟨φ, hφ_ext, hφ_norm⟩ := exists_extension_norm_eq p f₀
  have h1_mem : (1 : A) ∈ p := Submodule.subset_span (by simp)
  have hh_mem : h ∈ p := Submodule.subset_span (by simp)
  have hf01 : f₀ ⟨1, h1_mem⟩ = 1 := by
    change f₀_lin ⟨1, h1_mem⟩ = 1
    simpa using hf₀_eval 1 0 (by simpa using h1_mem)
  have hf0h : f₀ ⟨h, hh_mem⟩ = (‖h‖ : ℂ) := by
    change f₀_lin ⟨h, hh_mem⟩ = (‖h‖ : ℂ)
    simpa using hf₀_eval 0 1 (by simpa using hh_mem)
  have hφ1 : φ 1 = 1 := by rw [hφ_ext ⟨1, h1_mem⟩, hf01]
  have hφh : φ h = (‖h‖ : ℂ) := by rw [hφ_ext ⟨h, hh_mem⟩, hf0h]
  have hnorm_eq : ‖φ‖ = 1 := by
    rw [hφ_norm]
    apply le_antisymm
    · exact LinearMap.mkContinuous_norm_le _ zero_le_one _
    · have hle := f₀.le_opNorm ⟨1, h1_mem⟩
      rw [hf01, norm_one] at hle
      have hn1 : ‖(⟨1, h1_mem⟩ : p)‖ = 1 := by
        change ‖(1 : A)‖ = 1
        exact norm_one
      rw [hn1, mul_one] at hle
      exact hle
  exact ⟨φ, mem_stateSet_iff_opNorm_eq_one_and_map_one.mpr ⟨hnorm_eq, hφ1⟩, hφh⟩

/-- Every nontrivial unital C*-algebra admits at least one state. -/
theorem stateSet_nonempty [Nontrivial A] : (stateSet A).Nonempty := by
  obtain ⟨φ, hφ, _⟩ := exists_state_map_eq_norm_of_nonneg (A := A) (h := 0) le_rfl
  exact ⟨φ, hφ⟩

/-- For every element `a` of a nontrivial unital C*-algebra `A`, there exists a state
`φ ∈ stateSet A` attaining `‖a‖ ^ 2` on `star a * a`. -/
theorem exists_state_map_star_mul_self_eq_norm_sq [Nontrivial A] (a : A) :
    ∃ φ ∈ stateSet A, φ (star a * a) = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
  obtain ⟨φ, hφ, hval⟩ := exists_state_map_eq_norm_of_nonneg (star_mul_self_nonneg a)
  refine ⟨φ, hφ, ?_⟩
  rw [hval, CStarRing.norm_star_mul_self, sq]

end States

end TruthMines.Core.OperatorTheory.OperatorAlgebras
