module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Completion
public import Mathlib.Analysis.Distribution.TemperedDistribution
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Topology.Algebra.Module.Equiv.Pi
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Normed.Operator.Prod
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Ring

/-!
# Scalar Schwinger functions in a scaling limit

Use the ordinary Mathlib Schwartz tests and tempered dual. The proper Euclidean
group, labelled permutations and the time reflection act on the test arguments.
The growth weight and derivative order are those of Osterwalder--Schrader II,
(2.1) and (4.1). The physical test space uses the existing OS radical
completion; no Wightman reconstruction is asserted in this module.
-/

@[expose] public section

set_option autoImplicit false

open Filter
open scoped Topology ContDiff SchwartzMap

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger

/-- No new distribution space: use the ordinary four-dimensional Euclidean
coordinate space and Mathlib's genuine pointwise tempered dual. -/
abbrev Euclidean4 := EuclideanSpace ℝ (Fin 4)
abbrev Test (n : ℕ) := 𝓢(Fin n → Euclidean4, ℂ)
abbrev Family (Label : Type*) :=
  (n : ℕ) → (Fin n → Label) → 𝓢'(Fin n → Euclidean4, ℂ)

variable {I Label : Type*} {l : Filter I}
variable {cut : I → Family Label} {limit : Family Label}

def PointwiseScaleConvergence (cut : I → Family Label) (l : Filter I)
    (limit : Family Label) : Prop :=
  ∀ (n : ℕ) (w : Fin n → Label), Tendsto (fun i => cut i n w) l (𝓝 (limit n w))

/-- Fixed-test evaluation is continuous in the selected, genuine
tempered-distribution topology. -/

theorem eval_limit (h : PointwiseScaleConvergence cut l limit)
    (n : ℕ) (w : Fin n → Label) (f : Test n) :
    Tendsto (fun i => cut i n w f) l (𝓝 (limit n w f)) :=
  PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.mp (h n w) f

variable [l.NeBot]

/-- Geometry is supplied by the actual transformed Schwartz tests. In
particular, vanishing cutoff defects must be proved for each desired
continuum symmetry, not just the lattice-preserving transformations. -/
theorem symmetry_defect_passes (h : PointwiseScaleConvergence cut l limit)
    {n : ℕ} (v w : Fin n → Label) (f g : Test n)
    (hd : Tendsto (fun i => cut i n v f - cut i n w g) l (𝓝 0)) :
    limit n v f = limit n w g :=
  sub_eq_zero.mp (tendsto_nhds_unique ((eval_limit h n v f).sub (eval_limit h n w g)) hd)

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger

variable {I Label : Type*} {l : Filter I} [l.NeBot]
variable {cut : I → Family Label} {limit : Family Label}

/-- Actual pullback by the same Euclidean rotation on every argument. -/
noncomputable def rotateTest (n : ℕ) (R : Euclidean4 ≃ₗᵢ[ℝ] Euclidean4) :
    Test n →L[ℂ] Test n :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (ContinuousLinearEquiv.piCongrRight fun _ : Fin n => R.toContinuousLinearEquiv)

@[simp] theorem rotateTest_apply (n : ℕ) (R : Euclidean4 ≃ₗᵢ[ℝ] Euclidean4)
    (f : Test n) (x : Fin n → Euclidean4) :
    rotateTest n R f x = f (fun j => R (x j)) := by
  simp only [rotateTest, SchwartzMap.compCLMOfContinuousLinearEquiv_apply]
  apply congrArg f
  funext j
  rfl

/-- Permute the spacetime arguments of an existing genuine Schwartz test. -/
noncomputable def permutationTest (n : ℕ) (p : Equiv.Perm (Fin n)) : Test n →L[ℂ] Test n :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (ContinuousLinearEquiv.piCongrLeft ℝ (fun _ : Fin n => Euclidean4) p)

@[simp] theorem permutationTest_apply (n : ℕ) (p : Equiv.Perm (Fin n))
    (f : Test n) (x : Fin n → Euclidean4) :
    permutationTest n p f x = f (fun j => x (p.symm j)) := by
  simp only [permutationTest, SchwartzMap.compCLMOfContinuousLinearEquiv_apply]
  apply congrArg f
  funext j
  simp [ContinuousLinearEquiv.piCongrLeft, Equiv.piCongrLeft]

theorem manifestPermutation_passes (h : PointwiseScaleConvergence cut l limit)
    (hperm : ∀ n (w : Fin n → Label) (f : Test n) (p : Equiv.Perm (Fin n)),
      ∀ᶠ i in l, cut i n w f = cut i n (w ∘ p) (permutationTest n p f)) :
    ∀ n (w : Fin n → Label) (f : Test n) (p : Equiv.Perm (Fin n)),
      limit n w f = limit n (w ∘ p) (permutationTest n p f) := by
  intro n w f p
  apply symmetry_defect_passes h w (w ∘ p) f (permutationTest n p f)
  have hd : (fun i => cut i n w f - cut i n (w ∘ p) (permutationTest n p f)) =ᶠ[l]
      (fun _ => (0 : ℂ)) := (hperm n w f p).mono fun _ hi => sub_eq_zero.mpr hi
  exact tendsto_const_nhds.congr' hd.symm

/-- Actual simultaneous translation of every Euclidean field argument. -/
noncomputable def translationTest (n : ℕ) (a : Euclidean4) : Test n →L[ℂ] Test n :=
  SchwartzMap.compCLMOfAntilipschitz ℂ
    ((Function.HasTemperateGrowth.id :
      Function.HasTemperateGrowth (id : (Fin n → Euclidean4) → (Fin n → Euclidean4))).add
      (Function.HasTemperateGrowth.const (fun _ : Fin n => a)))
    (isometry_add_right (fun _ : Fin n => a)).antilipschitzWith

@[simp] theorem translationTest_apply (n : ℕ) (a : Euclidean4)
    (f : Test n) (x : Fin n → Euclidean4) :
    translationTest n a f x = f (fun j => x j + a) := by
  simp only [translationTest, SchwartzMap.compCLMOfAntilipschitz_apply]
  apply congrArg f
  funext j
  rfl

theorem translation_recovery (h : PointwiseScaleConvergence cut l limit)
    (htr : ∀ n (w : Fin n → Label) (f : Test n) (a : Euclidean4), Tendsto
        (fun i => cut i n w f - cut i n w (translationTest n a f)) l (𝓝 0)) :
    ∀ n (w : Fin n → Label) (f : Test n) (a : Euclidean4),
      limit n w f = limit n w (translationTest n a f) :=
  fun n w f a => symmetry_defect_passes h w w f _ (htr n w f a)

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger

open scoped SchwartzMap ContDiff
open ContinuousLinearMap

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem norm_iterated_comp_contraction {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] (L : V →L[ℝ] E)
    (hL : ‖L‖ ≤ 1) (f : 𝓢(E, ℂ)) (n : ℕ) (x : V) :
    ‖iteratedFDeriv ℝ n (f ∘ L) x‖ ≤ ‖iteratedFDeriv ℝ n f (L x)‖ := by
  have hS : ContDiff ℝ ∞ (f : E → ℂ) := f.smooth'
  rw [L.iteratedFDeriv_comp_right (f := (f : E → ℂ)) hS x (i := n) (by simp)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hL)

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
private theorem prod_pow_le_sum (x : E × F) (k : ℕ) :
    ‖x‖ ^ k ≤ ‖x.1‖ ^ k + ‖x.2‖ ^ k := by
  change max ‖x.1‖ ‖x.2‖ ^ k ≤ _
  rcases le_total ‖x.1‖ ‖x.2‖ with h | h
  · rw [max_eq_right h]
    exact le_add_of_nonneg_left (pow_nonneg (norm_nonneg _) _)
  · rw [max_eq_left h]
    exact le_add_of_nonneg_right (pow_nonneg (norm_nonneg _) _)

/-- Actual separated Schwartz tests on the product Euclidean space, before
permuting the arguments into a single all-time Schwinger test. This does not
use a compact-support restriction on either variable. -/
noncomputable def outerTest (f : 𝓢(E, ℂ)) (g : 𝓢(F, ℂ)) : 𝓢(E × F, ℂ) where
  toFun x := f x.1 * g x.2
  smooth' := (f.smooth'.comp contDiff_fst).mul (g.smooth'.comp contDiff_snd)
  decay' k n := by
    let L := ContinuousLinearMap.fst ℝ E F
    let R := ContinuousLinearMap.snd ℝ E F
    let pf := fun a b => SchwartzMap.seminorm ℂ a b f
    let pg := fun a b => SchwartzMap.seminorm ℂ a b g
    refine ⟨∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
      (pf k i * pg 0 (n - i) + pf 0 i * pg k (n - i)), fun x => ?_⟩
    have hf₀ : ContDiff ℝ ∞ (f : E → ℂ) := f.smooth'
    have hg₀ : ContDiff ℝ ∞ (g : F → ℂ) := g.smooth'
    have hmul := norm_iteratedFDeriv_mul_le (f := (f : E → ℂ) ∘ L)
      (g := (g : F → ℂ) ∘ R) (hf₀.comp L.contDiff) (hg₀.comp R.contDiff) x (n := n) (by simp)
    refine (mul_le_mul_of_nonneg_left hmul (pow_nonneg (norm_nonneg _) _)).trans ?_
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    let df := ‖iteratedFDeriv ℝ i f x.1‖
    let dg := ‖iteratedFDeriv ℝ (n - i) g x.2‖
    have hf : ‖iteratedFDeriv ℝ i (f ∘ L) x‖ ≤ df :=
      norm_iterated_comp_contraction L (ContinuousLinearMap.norm_fst_le _ _ _) f i x
    have hg : ‖iteratedFDeriv ℝ (n - i) (g ∘ R) x‖ ≤ dg :=
      norm_iterated_comp_contraction R (ContinuousLinearMap.norm_snd_le _ _ _) g _ x
    calc
      _ =
          (n.choose i : ℝ) * (‖x‖ ^ k * (‖iteratedFDeriv ℝ i (f ∘ L) x‖ *
            ‖iteratedFDeriv ℝ (n - i) (g ∘ R) x‖)) := by ring
      _ ≤ (n.choose i : ℝ) * ((‖x.1‖ ^ k + ‖x.2‖ ^ k) * (df * dg)) := by
        gcongr
        exact prod_pow_le_sum x k
      _ = (n.choose i : ℝ) * ((‖x.1‖ ^ k * df) * dg + df * (‖x.2‖ ^ k * dg)) := by ring
      _ ≤ _ := by
        gcongr
        · exact SchwartzMap.le_seminorm ℂ k i f x.1
        · exact SchwartzMap.norm_iteratedFDeriv_le_seminorm ℂ g (n - i) x.2
        · exact SchwartzMap.norm_iteratedFDeriv_le_seminorm ℂ f i x.1
        · exact SchwartzMap.le_seminorm ℂ k (n - i) g x.2

@[simp] theorem outerTest_apply (f : 𝓢(E, ℂ)) (g : 𝓢(F, ℂ)) (e : E) (x : F) :
    outerTest f g (e, x) = f e * g x := rfl

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger


noncomputable def splitArguments (m n : ℕ) :
    (Fin (m + n) → Euclidean4) ≃L[ℝ] ((Fin m → Euclidean4) × (Fin n → Euclidean4)) :=
  (ContinuousLinearEquiv.piCongrLeft ℝ (fun _ : Fin m ⊕ Fin n => Euclidean4)
    finSumFinEquiv.symm).trans
      (ContinuousLinearEquiv.sumPiEquivProdPi ℝ (Fin m) (Fin n) (fun _ => Euclidean4))

/-- The genuine Schwartz product $(f\otimes g)$ on all the combined
spacetime coordinates. -/
noncomputable def combineTests {m n : ℕ} (f : Test m) (g : Test n) : Test (m + n) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (splitArguments m n) (outerTest f g)

theorem combineTests_apply {m n : ℕ} (f : Test m) (g : Test n)
    (x : Fin (m + n) → Euclidean4) :
    combineTests f g x =
      f (fun i => x (Fin.castAdd n i)) * g (fun j => x (Fin.natAdd m j)) := by
  simp only [combineTests, SchwartzMap.compCLMOfContinuousLinearEquiv_apply]
  let y := splitArguments m n x
  change f y.1 * g y.2 = _
  have h₁ : y.1 = fun i => x (Fin.castAdd n i) := by
    funext i
    simp [y, splitArguments, ContinuousLinearEquiv.piCongrLeft,
      ContinuousLinearEquiv.sumPiEquivProdPi, Equiv.piCongrLeft, Equiv.piCongrLeft',
      LinearEquiv.sumPiEquivProdPi, Equiv.sumPiEquivProdPi]
  have h₂ : y.2 = fun j => x (Fin.natAdd m j) := by
    funext j
    simp [y, splitArguments, ContinuousLinearEquiv.piCongrLeft,
      ContinuousLinearEquiv.sumPiEquivProdPi, Equiv.piCongrLeft, Equiv.piCongrLeft',
      LinearEquiv.sumPiEquivProdPi, Equiv.sumPiEquivProdPi]
  rw [h₁, h₂]

/-- Reflect the first block of time arguments and apply its complex adjoint,
then take the actual Schwartz tensor product with the second block. -/
noncomputable def reflectedTestPair {m n : ℕ} (θ : Euclidean4 ≃ₗᵢ[ℝ] Euclidean4)
    (f : Test m) (g : Test n) : Test (m + n) :=
  combineTests ((rotateTest m θ f).postcompCLM Complex.conjCLE.toContinuousLinearMap) g

theorem reflectedTestPair_apply {m n : ℕ} (θ : Euclidean4 ≃ₗᵢ[ℝ] Euclidean4)
    (f : Test m) (g : Test n) (x : Fin (m + n) → Euclidean4) :
    reflectedTestPair θ f g x =
      star (f (fun i => θ (x (Fin.castAdd n i)))) * g (fun j => x (Fin.natAdd m j)) := by
  simp [reflectedTestPair, combineTests_apply, SchwartzMap.postcompCLM_apply]

/-- Test functions with support in the strictly positive ordered time
chamber, including the degree-zero scalar term. -/
def PositiveOrdered {n : ℕ} (f : Test n) : Prop :=
  ∀ x ∈ tsupport (f : (Fin n → Euclidean4) → ℂ),
    (∀ k, 0 < (x k) 0) ∧ StrictMono (fun k => (x k) 0)

/-- Finite Schwinger Gram sums with all real spacetime arguments and all
orders. The same geometric time reflection is used for the whole family. -/
noncomputable def reflectedQuadratic {L : Type*} (S : Family L)
    (θ : Euclidean4 ≃ₗᵢ[ℝ] Euclidean4) {d : ℕ} (ord : Fin d → ℕ)
    (w : ∀ j, Fin (ord j) → L) (f : ∀ j, Test (ord j)) (c : Fin d → ℂ) : ℂ :=
  ∑ j : Fin d, ∑ k : Fin d, star (c j) * c k *
    S (ord j + ord k) (Fin.append (w j) (w k)) (reflectedTestPair θ (f j) (f k))

def ReflectionPositiveSchwinger {L : Type*} (S : Family L)
    (θ : Euclidean4 ≃ₗᵢ[ℝ] Euclidean4) : Prop :=
  ∀ d (ord : Fin d → ℕ) (w : ∀ j, Fin (ord j) → L) (f : ∀ j, Test (ord j)),
    (∀ j, PositiveOrdered (f j)) → ∀ c, 0 ≤ (reflectedQuadratic S θ ord w f c).re

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger

/-- The physical time reflection is an actual Euclidean linear isometry:
reverse coordinate zero and leave the other three coordinates fixed. -/
noncomputable def timeFlip : Euclidean4 ≃ₗᵢ[ℝ] Euclidean4 :=
  LinearIsometryEquiv.piLpCongrRight 2 (fun j : Fin 4 =>
    if j = 0 then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ)

@[simp] theorem timeFlip_apply (x : Euclidean4) (j : Fin 4) :
    timeFlip x j = if j = 0 then -x j else x j := by
  simp only [timeFlip, LinearIsometryEquiv.piLpCongrRight_apply]
  split <;> simp

theorem timeFlip_involutive : Function.Involutive timeFlip := by
  intro x
  ext j
  simp only [timeFlip_apply]
  by_cases h : j = 0 <;> simp [h]

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
variable {I L : Type*} {l : Filter I} [l.NeBot]
variable {S : I → Family L} {F : Family L}

theorem vacuum_normalization_passes (h : PointwiseScaleConvergence S l F)
    (h0 : ∀ (w : Fin 0 → L) (f : Test 0), ∀ᶠ i in l, S i 0 w f = f 0) :
    ∀ (w : Fin 0 → L) (f : Test 0), F 0 w f = f 0 :=
  fun w f => tendsto_nhds_unique (eval_limit h 0 w f)
    (tendsto_const_nhds.congr' ((h0 w f).mono fun _ hi => hi.symm))

/-- The actual separated, connected pair of whole smeared Schwinger blocks. -/
noncomputable def separatedMoment (S : Family L)
    {n k : ℕ} (v : Fin n → L) (w : Fin k → L) (f : Test n) (g : Test k)
    (a : Euclidean4) : ℂ :=
  S (n + k) (Fin.append v w) (combineTests f (translationTest k a g)) - S n v f * S k w g

/-- All-order clustering passes with a common vanishing envelope for each
pair of tests. No exponential envelope for arbitrary Schwartz tails is
required, and no temporal-only estimate is silently used for spacetime clustering. -/
theorem clustering_passes (h : PointwiseScaleConvergence S l F)
    {n k : ℕ} (v : Fin n → L) (w : Fin k → L) (f : Test n) (g : Test k)
    (bound : Euclidean4 → ℝ)
    (hbound₀ : Tendsto bound (Filter.comap (fun a : Euclidean4 => ‖a‖) atTop) (𝓝 0))
    (hbd : ∀ a : Euclidean4, ∀ᶠ i in l, ‖separatedMoment (S i) v w f g a‖ ≤ bound a) :
    Tendsto (separatedMoment F v w f g) (Filter.comap (fun a : Euclidean4 => ‖a‖) atTop) (𝓝 0) := by
  have hFinal (a : Euclidean4) : ‖separatedMoment F v w f g a‖ ≤ bound a := by
    have hh : Tendsto (fun i => separatedMoment (S i) v w f g a) l
        (𝓝 (separatedMoment F v w f g a)) :=
      (eval_limit h (n + k) (Fin.append v w) (combineTests f (translationTest k a g))).sub
        ((eval_limit h n v f).mul (eval_limit h k w g))
    exact le_of_tendsto_of_tendsto ((continuous_norm.tendsto _).comp hh) tendsto_const_nhds (hbd a)
  rw [Metric.tendsto_nhds]
  intro ε heps
  filter_upwards [(Metric.tendsto_nhds.mp hbound₀) ε heps] with a hε
  rw [Real.dist_eq, sub_zero] at hε
  rw [dist_eq_norm, sub_zero]
  exact (hFinal a).trans_lt ((le_abs_self _).trans_lt hε)

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger

/-- A unit coordinate axis in the real spacetime coordinates of an ordered tuple. -/
noncomputable def coordinateAxis {n : ℕ} (a : Fin n × Fin 4) : Fin n → Euclidean4 :=
  Function.update 0 a.1 (EuclideanSpace.single a.2 1)

theorem norm_coordinateAxis_le {n : ℕ} (a : Fin n × Fin 4) : ‖coordinateAxis a‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro j
  by_cases h : j = a.1
  · subst j
    simp [coordinateAxis, EuclideanSpace.single, PiLp.norm_single]
  · simp [coordinateAxis, Function.update_of_ne h]

private theorem norm_coordinateDeriv_le {n j : ℕ} (f : Test n)
    (x : Fin n → Euclidean4) (w : Fin j → Fin n × Fin 4) :
    ‖iteratedFDeriv ℝ j (f : (Fin n → Euclidean4) → ℂ) x (fun i => coordinateAxis (w i))‖ ≤
      ‖iteratedFDeriv ℝ j (f : (Fin n → Euclidean4) → ℂ) x‖ := by
  refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
  apply mul_le_of_le_one_right (norm_nonneg _)
  simpa using (Finset.prod_le_prod₀ (s := Finset.univ) (g := fun _ : Fin j => (1 : ℝ))
    (fun _ _ => norm_nonneg _) (fun _ _ => norm_coordinateAxis_le _))

/-- The polynomial weight of OS II (2.1): the square root of one plus the
sum of squares of all Euclidean coordinates, to the selected order. -/
noncomputable def osWeight {n : ℕ} (k : ℕ) (x : Fin n → Euclidean4) : ℝ :=
  Real.sqrt (1 + ∑ a : Fin n, ‖x a‖ ^ 2) ^ k

private theorem osWeight_le {n : ℕ} (k : ℕ) (x : Fin n → Euclidean4) :
    osWeight k x ≤ (1 + (n : ℝ)) ^ k * (max 1 ‖x‖) ^ k := by
  let r := max (1 : ℝ) ‖x‖
  have hr : 1 ≤ r := le_max_left _ _
  have hr0 : 0 ≤ r := zero_le_one.trans hr
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
  have hsum : (∑ a : Fin n, ‖x a‖ ^ 2) ≤ (n : ℝ) * r ^ 2 := by
    calc
      _ ≤ ∑ _ : Fin n, r ^ 2 :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm x i).trans (le_max_right _ _)) _
      _ = _ := by simp [nsmul_eq_mul]
  have hR : Real.sqrt (1 + ∑ a : Fin n, ‖x a‖ ^ 2) ≤ (1 + (n : ℝ)) * r := by
    apply (Real.sqrt_le_left (mul_nonneg (by positivity) hr0)).2
    calc
      _ ≤ 1 + (n : ℝ) * r ^ 2 := add_le_add_right hsum 1
      _ ≤ (1 + (n : ℝ)) * r ^ 2 := by
        have h₁ : 1 ≤ r ^ 2 := by simpa using pow_le_pow_left₀ zero_le_one hr 2
        nlinarith
      _ ≤ ((1 + (n : ℝ)) * r) ^ 2 := by
        rw [mul_pow]
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg r)
        nlinarith
  unfold osWeight
  rw [← mul_pow]
  exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hR _

/-- A concrete presentation of the OS II (2.1) norm on all field tuples,
with coordinate derivatives represented by words of length up to k. For a
smooth test, the value is independent of the ordering of repeated mixed
partials. The order-zero derivative is included. -/
noncomputable def osGrowthNorm {n : ℕ} (k : ℕ) (f : Test n) : ℝ :=
  sSup {r : ℝ | ∃ (j : ℕ), j ≤ k ∧ ∃ (x : Fin n → Euclidean4)
    (w : Fin j → Fin n × Fin 4), r =
      osWeight k x * ‖iteratedFDeriv ℝ j (f : (Fin n → Euclidean4) → ℂ) x
        (fun i => coordinateAxis (w i))‖}

private theorem osGrowthValues_bdd {n : ℕ} (k : ℕ) (f : Test n) :
    BddAbove {r : ℝ | ∃ (j : ℕ), j ≤ k ∧ ∃ (x : Fin n → Euclidean4)
      (w : Fin j → Fin n × Fin 4), r =
        osWeight k x * ‖iteratedFDeriv ℝ j (f : (Fin n → Euclidean4) → ℂ) x
          (fun i => coordinateAxis (w i))‖} := by
  let M (j : ℕ) := (1 + (n : ℝ)) ^ k *
    (SchwartzMap.seminorm ℂ 0 j f + SchwartzMap.seminorm ℂ k j f)
  refine ⟨∑ j ∈ Finset.range (k + 1), M j, ?_⟩
  rintro r ⟨j, hj, x, w, rfl⟩
  refine le_trans ?_ (Finset.single_le_sum (fun a _ => by positivity : ∀ a ∈ Finset.range (k + 1), 0 ≤ M a)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))
  have hw : 0 ≤ osWeight k x := pow_nonneg (Real.sqrt_nonneg _) _
  refine (mul_le_mul_of_nonneg_left (norm_coordinateDeriv_le f x w) hw).trans ?_
  refine (mul_le_mul_of_nonneg_right (osWeight_le k x) (norm_nonneg _)).trans ?_
  rw [mul_assoc]
  dsimp only [M]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  by_cases hx : ‖x‖ ≤ 1
  · rw [max_eq_left hx, one_pow, one_mul]
    exact (SchwartzMap.norm_iteratedFDeriv_le_seminorm ℂ f j x).trans
      (le_add_of_nonneg_right (apply_nonneg _ _))
  · rw [max_eq_right (le_of_not_ge hx)]
    exact (SchwartzMap.le_seminorm ℂ k j f x).trans
      (le_add_of_nonneg_left (apply_nonneg _ _))

theorem osGrowthNorm_ge_weightedDerivative {n j k : ℕ} (f : Test n)
    (hj : j ≤ k) (x : Fin n → Euclidean4) (w : Fin j → Fin n × Fin 4) :
    osWeight k x * ‖iteratedFDeriv ℝ j (f : (Fin n → Euclidean4) → ℂ) x
      (fun i => coordinateAxis (w i))‖ ≤ osGrowthNorm k f :=
  le_csSup (osGrowthValues_bdd k f) ⟨j, hj, x, w, rfl⟩

theorem exact_os75_growth_passes {I L : Type*} {l : Filter I} [l.NeBot]
    {S : I → Family L} {F : Family L} (h : PointwiseScaleConvergence S l F)
    (s : ℕ) (A b : ℝ)
    (hbd : ∀ n w (f : Test n), ∀ᶠ i in l, ‖S i n w f‖ ≤
      A * (n.factorial : ℝ) ^ b * osGrowthNorm (n * s) f) :
    ∀ n w (f : Test n), ‖F n w f‖ ≤
      A * (n.factorial : ℝ) ^ b * osGrowthNorm (n * s) f := by
  intro n w f
  exact le_of_tendsto_of_tendsto ((continuous_norm.tendsto _).comp (eval_limit h n w f))
    tendsto_const_nhds (hbd n w f)

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger

/-- One genuine ordered positive-time scalar Schwinger test, at arbitrary arity. -/
structure PositiveWord (L : Type*) where
  degree : ℕ
  labels : Fin degree → L
  test : Test degree
  future : PositiveOrdered test

/-- Finite formal sums of such test generators. Linearity relations among
tests are annihilated by the physical form and hence by OS quantization. -/
abbrev TestPolynomial (L : Type*) := PositiveWord L →₀ ℂ

noncomputable def realizePolynomial {L V : Type*} [AddCommMonoid V] [Module ℂ V]
    (v : PositiveWord L → V) : TestPolynomial L →ₗ[ℂ] V :=
  Finsupp.linearCombination ℂ v

theorem realizePolynomial_single {L V : Type*} [AddCommMonoid V] [Module ℂ V]
    (v : PositiveWord L → V) (x : PositiveWord L) (a : ℂ) :
    realizePolynomial v (Finsupp.single x a) = a • v x :=
  Finsupp.linearCombination_single ℂ a x

noncomputable def schwingerKernel {L : Type*} (F : Family L)
    (x y : PositiveWord L) : ℂ :=
  F (x.degree + y.degree) (Fin.append x.labels y.labels) (reflectedTestPair timeFlip x.test y.test)

noncomputable def schwingerPair {L : Type*} (F : Family L)
    (p q : TestPolynomial L) : ℂ :=
  p.sum (fun x a => q.sum (fun y b => star a * b * schwingerKernel F x y))

theorem schwingerKernel_tendsto {I L : Type*} {l : Filter I}
    {S : I → Family L} {F : Family L} (h : PointwiseScaleConvergence S l F)
    (x y : PositiveWord L) :
    Tendsto (fun i => schwingerKernel (S i) x y) l (𝓝 (schwingerKernel F x y)) :=
  eval_limit h _ _ _

theorem schwingerPair_tendsto {I L : Type*} {l : Filter I}
    {S : I → Family L} {F : Family L} (h : PointwiseScaleConvergence S l F)
    (p q : TestPolynomial L) :
    Tendsto (fun i => schwingerPair (S i) p q) l (𝓝 (schwingerPair F p q)) := by
  unfold schwingerPair Finsupp.sum
  apply tendsto_finsetSum
  intro x hx
  apply tendsto_finsetSum
  intro y hy
  exact tendsto_const_nhds.mul (schwingerKernel_tendsto h x y)

/-- Evaluation of a polynomial pairing on a Hilbert realization. -/
theorem realizePolynomial_inner_sum {L H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (v : PositiveWord L → H) (p q : TestPolynomial L) :
    inner ℂ (realizePolynomial v p) (realizePolynomial v q) =
      p.sum (fun x a => q.sum (fun y b => star a * b * inner ℂ (v x) (v y))) := by
  classical
  simp only [realizePolynomial, Finsupp.linearCombination_apply, Finsupp.sum,
    sum_inner, inner_sum, inner_smul_left, inner_smul_right, Finset.mul_sum]
  rw [Finset.sum_comm (s := q.support) (t := p.support)]
  apply Finset.sum_congr rfl
  intro x hx
  apply Finset.sum_congr rfl
  intro y hy
  change q y * (star (p x) * inner ℂ (v x) (v y)) = star (p x) * q y * inner ℂ (v x) (v y)
  ring

/-- Agreement on all single Schwartz words extends to the complete
finite-sum form, not just to diagonals of selected single channels. -/
theorem schwingerPair_eq_inner {L H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {F : Family L} (v : PositiveWord L → H)
    (h : ∀ x y, schwingerKernel F x y = inner ℂ (v x) (v y))
    (p q : TestPolynomial L) :
    schwingerPair F p q = inner ℂ (realizePolynomial v p) (realizePolynomial v q) := by
  simp only [schwingerPair, realizePolynomial_inner_sum, h]

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger

open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open UniformSpace
open scoped NNReal

/-- Translate the test (rather than its argument) in the future time direction. -/
noncomputable def timeVector (t : ℝ) : Euclidean4 := EuclideanSpace.single 0 t

@[simp] theorem timeVector_time (t : ℝ) : timeVector t 0 = t := by
  simp [timeVector, EuclideanSpace.single]

theorem translationTest_future {n : ℕ} (t : ℝ≥0) {f : Test n} (hf : PositiveOrdered f) :
    PositiveOrdered (translationTest n (-timeVector t) f) := by
  let σ : (Fin n → Euclidean4) ≃ₜ (Fin n → Euclidean4) :=
    Homeomorph.addRight (fun _ : Fin n => -timeVector t)
  have he : (translationTest n (-timeVector t) f : (Fin n → Euclidean4) → ℂ) =
      (f : (Fin n → Euclidean4) → ℂ) ∘ σ := by
    funext x
    exact translationTest_apply n (-timeVector t) f x
  intro x hx
  rw [he, tsupport_comp_eq_preimage] at hx
  have hc := hf (σ x) hx
  have ht (j : Fin n) : (σ x j) 0 = (x j) 0 - (t : ℝ) := by
    change (x j + -timeVector t) 0 = _
    simp [sub_eq_add_neg]
  refine ⟨fun j => ?_, fun j k hjk => ?_⟩
  · have hh := hc.1 j
    rw [ht j] at hh
    exact lt_of_le_of_lt t.property (sub_pos.mp hh)
  · have hh := hc.2 hjk
    change (σ x j) 0 < (σ x k) 0 at hh
    rw [ht j, ht k] at hh
    change (x j) 0 < (x k) 0
    linarith

noncomputable def advanceWord {L : Type*} (t : ℝ≥0) (f : PositiveWord L) : PositiveWord L where
  degree := f.degree
  labels := f.labels
  test := translationTest f.degree (-timeVector t) f.test
  future := translationTest_future t f.future

/-- The scalar one on the empty tuple. -/
noncomputable def vacuumTest : Test 0 where
  toFun := fun _ => 1
  smooth' := contDiff_const
  decay' k j := by
    let z : Fin 0 → Euclidean4 := 0
    refine ⟨‖z‖ ^ k * ‖iteratedFDeriv ℝ j (fun _ : Fin 0 → Euclidean4 => (1 : ℂ)) z‖, ?_⟩
    intro x
    rw [Subsingleton.elim x z]

@[simp] theorem vacuumTest_apply (x : Fin 0 → Euclidean4) : vacuumTest x = 1 := rfl

noncomputable def vacuumWord (L : Type*) : PositiveWord L where
  degree := 0
  labels := Fin.elim0
  test := vacuumTest
  future := fun _ _ => ⟨fun j => Fin.elim0 j, fun {j} => Fin.elim0 j⟩

theorem vacuumKernel_of_normalization {L : Type*} (F : Family L)
    (h : ∀ (w : Fin 0 → L) (f : Test 0), F 0 w f = f 0) :
    schwingerKernel F (vacuumWord L) (vacuumWord L) = 1 := by
  simp only [schwingerKernel, vacuumWord]
  exact (h (Fin.append (m := 0) (n := 0) Fin.elim0 Fin.elim0)
    (reflectedTestPair timeFlip vacuumTest vacuumTest)).trans (by
      exact (reflectedTestPair_apply timeFlip vacuumTest vacuumTest
        (0 : Fin (0 + 0) → Euclidean4)).trans (by simp))

theorem advanceWord_vacuum {L : Type*} (t : ℝ≥0) : advanceWord t (vacuumWord L) = vacuumWord L := by
  have ht : translationTest 0 (-timeVector t) vacuumTest = vacuumTest := by
    ext x
    simp
  have hh (f g : Test 0) (hf : PositiveOrdered f) (hg : PositiveOrdered g) (he : f = g) :
      (PositiveWord.mk 0 (Fin.elim0 : Fin 0 → L) f hf) = PositiveWord.mk 0 Fin.elim0 g hg := by
    subst g
    rfl
  exact hh _ _ _ _ ht

theorem realizePolynomial_map {L V W : Type*} [AddCommMonoid V] [Module ℂ V]
    [AddCommMonoid W] [Module ℂ W] (A : V →ₗ[ℂ] W) (v : PositiveWord L → V) (p : TestPolynomial L) :
    A (realizePolynomial v p) = realizePolynomial (fun x => A (v x)) p := by
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | single x a => rw [realizePolynomial_single, realizePolynomial_single, map_smul]

noncomputable def advancePolynomial {L : Type*} (t : ℝ≥0) :
    TestPolynomial L →ₗ[ℂ] TestPolynomial L :=
  realizePolynomial (fun x => Finsupp.single (advanceWord t x) 1)

theorem realizePolynomial_advance {L V : Type*} [AddCommMonoid V] [Module ℂ V]
    (v : PositiveWord L → V) (t : ℝ≥0) (p : TestPolynomial L) :
    realizePolynomial v (advancePolynomial t p) =
      realizePolynomial (fun x => v (advanceWord t x)) p := by
  rw [advancePolynomial, realizePolynomial_map]
  simp_rw [realizePolynomial_single, one_smul]

/-- The Schwinger form, using the standard OS Hilbert completion of a
semidefinite inner product rather than a separate quotient implementation. -/
@[instance_reducible] noncomputable def schwingerFormOfAgreement {L H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {F : Family L} (v : PositiveWord L → H)
    (h : ∀ x y, schwingerKernel F x y = inner ℂ (v x) (v y)) :
    PreInnerProductSpace.Core ℂ (TestPolynomial L) where
  inner := schwingerPair F
  conj_inner_symm p q := by
    simp only [schwingerPair_eq_inner v h]
    exact inner_conj_symm _ _
  re_inner_nonneg p := by
    simpa only [schwingerPair_eq_inner v h] using
      inner_self_nonneg (𝕜 := ℂ) (x := realizePolynomial v p)
  add_left p q r := by
    simp only [schwingerPair_eq_inner v h, map_add, inner_add_left]
  smul_left p q a := by simp only [schwingerPair_eq_inner v h, map_smul, inner_smul_left]

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger

theorem realized_Gram_limit {I L H : Type*} {l : Filter I}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {G : I → Type*} [∀ i, NormedAddCommGroup (G i)] [∀ i, InnerProductSpace ℂ (G i)]
    (p : ∀ i, PositiveWord L → G i) (q : PositiveWord L → H)
    (hc : ∀ x y, Tendsto (fun i => inner ℂ (p i x) (p i y)) l (𝓝 (inner ℂ (q x) (q y))))
    (x y : TestPolynomial L) :
    Tendsto (fun i => inner ℂ (realizePolynomial (p i) x) (realizePolynomial (p i) y)) l
      (𝓝 (inner ℂ (realizePolynomial q x) (realizePolynomial q y))) := by
  simp_rw [realizePolynomial_inner_sum, Finsupp.sum]
  apply tendsto_finsetSum
  intro x hx
  apply tendsto_finsetSum
  intro y hy
  exact tendsto_const_nhds.mul (hc x y)

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger

/-- Genuine scalar Euclidean Schwinger data, with the OS II growth bound.
These conditions do not assert Wightman reconstruction in Lean. For several
scalar labels the same distributions are tested after simultaneously
permuting the labels and the spacetime slots. -/
structure ScalarOsterwalderSchrader {L : Type*} (F : Family L) : Prop where
  normalized : ∀ (w : Fin 0 → L) (f : Test 0), F 0 w f = f 0
  linear_growth : ∃ (s : ℕ) (A b : ℝ), 0 < s ∧ 0 < A ∧ 0 ≤ b ∧
    ∀ n w (f : Test n), ‖F n w f‖ ≤ A * (n.factorial : ℝ) ^ b * osGrowthNorm (n * s) f
  translations : ∀ n (w : Fin n → L) (f : Test n) (a : Euclidean4),
    F n w f = F n w (translationTest n a f)
  rotations : ∀ n (w : Fin n → L) (f : Test n) (R : Euclidean4 ≃ₗᵢ[ℝ] Euclidean4),
    LinearMap.det R.toLinearEquiv.toLinearMap = 1 → F n w f = F n w (rotateTest n R f)
  reflected : ReflectionPositiveSchwinger F timeFlip
  permutations : ∀ n (w : Fin n → L) (f : Test n) (p : Equiv.Perm (Fin n)),
    F n w f = F n (w ∘ p) (permutationTest n p f)
  clustering : ∀ {n k : ℕ} (v : Fin n → L) (w : Fin k → L) (f : Test n) (g : Test k),
    Tendsto (separatedMoment F v w f g) (Filter.comap (fun a : Euclidean4 => ‖a‖) atTop) (𝓝 0)

/-- Exact uniform estimates and asymptotically restored symmetries of the
cutoffs. Pointwise distributional convergence itself is not asserted to
provide these estimates, nontriviality, or a limiting law. -/
structure ScalarSchwingerScaleEstimates {I L : Type*} (l : Filter I)
    (S : I → Family L) : Prop where
  normalized : ∀ (w : Fin 0 → L) (f : Test 0), ∀ᶠ i in l, S i 0 w f = f 0
  linear_growth : ∃ (s : ℕ) (A b : ℝ), 0 < s ∧ 0 < A ∧ 0 ≤ b ∧
    ∀ n w (f : Test n), ∀ᶠ i in l, ‖S i n w f‖ ≤
      A * (n.factorial : ℝ) ^ b * osGrowthNorm (n * s) f
  translations : ∀ n (w : Fin n → L) (f : Test n) (a : Euclidean4),
    Tendsto (fun i => S i n w f - S i n w (translationTest n a f)) l (𝓝 0)
  rotations : ∀ n (w : Fin n → L) (f : Test n) (R : Euclidean4 ≃ₗᵢ[ℝ] Euclidean4),
    LinearMap.det R.toLinearEquiv.toLinearMap = 1 →
      Tendsto (fun i => S i n w f - S i n w (rotateTest n R f)) l (𝓝 0)
  permutations : ∀ n (w : Fin n → L) (f : Test n) (p : Equiv.Perm (Fin n)),
    ∀ᶠ i in l, S i n w f = S i n (w ∘ p) (permutationTest n p f)
  clustering : ∀ {n k : ℕ} (v : Fin n → L) (w : Fin k → L) (f : Test n) (g : Test k),
    ∃ bound : Euclidean4 → ℝ,
      Tendsto bound (Filter.comap (fun a : Euclidean4 => ‖a‖) atTop) (𝓝 0) ∧
      ∀ a : Euclidean4, ∀ᶠ i in l, ‖separatedMoment (S i) v w f g a‖ ≤ bound a

/-- Full scalar Schwinger axioms on the limiting distributions. Reflection
positivity is supplied independently by the actual reflected lattice tests. -/
theorem scalar_OS_of_scale_estimates {I L : Type*} {l : Filter I} [l.NeBot]
    {S : I → Family L} {F : Family L} (hlim : PointwiseScaleConvergence S l F)
    (h : ScalarSchwingerScaleEstimates l S) (hpos : ReflectionPositiveSchwinger F timeFlip) :
    ScalarOsterwalderSchrader F where
  normalized := vacuum_normalization_passes hlim h.normalized
  linear_growth := by
    obtain ⟨s, A, b, hs, hA, hb, hbd⟩ := h.linear_growth
    exact ⟨s, A, b, hs, hA, hb, exact_os75_growth_passes hlim s A b hbd⟩
  translations := translation_recovery hlim h.translations
  rotations := fun n w f R hR => symmetry_defect_passes hlim w w f _
    (h.rotations n w f R hR)
  reflected := hpos
  permutations := manifestPermutation_passes hlim h.permutations
  clustering := by
    intro n k v w f g
    obtain ⟨bound, h₀, hbd⟩ := h.clustering v w f g
    exact clustering_passes hlim v w f g bound h₀ hbd

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger

open TruthMines.Core.OperatorTheory.OsterwalderSchrader

variable {L H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {F : Family L} (v : PositiveWord L → H)
variable (h : ∀ x y, schwingerKernel F x y = inner ℂ (v x) (v y))

/-- Isometric realization of the genuine Schwinger semidefinite form. -/
noncomputable def schwingerDomainIsometry : FormDomain (schwingerFormOfAgreement v h) →ₗᵢ[ℂ] H where
  toLinearMap := realizePolynomial v
  norm_map' x := by
    let p : TestPolynomial L := x
    have hx := inner_self_eq_norm_sq (𝕜 := ℂ) x
    change (schwingerPair F p p).re = ‖x‖ ^ 2 at hx
    rw [schwingerPair_eq_inner v h] at hx
    have hq := inner_self_eq_norm_sq (𝕜 := ℂ) (realizePolynomial v p)
    change (inner ℂ (realizePolynomial v p) (realizePolynomial v p)).re = _ at hq
    change ‖realizePolynomial v p‖ = ‖x‖
    nlinarith [norm_nonneg x, norm_nonneg (realizePolynomial v p)]

variable [CompleteSpace H]

noncomputable def schwingerEmbedding :
    FormDomain.PhysicalHilbert (schwingerFormOfAgreement v h) →ₗᵢ[ℂ] H :=
  (schwingerDomainIsometry v h).fromCompletion

theorem schwingerEmbedding_q (p : TestPolynomial L) :
    schwingerEmbedding v h (FormDomain.quantize (schwingerFormOfAgreement v h) p) =
      realizePolynomial v p :=
  LinearIsometry.fromCompletion_apply_coe _ (show FormDomain (schwingerFormOfAgreement v h) from p)

/-- If the sampled Schwinger polynomials are dense, their OS completion
is the entire measured physical Hilbert space, not a selected cyclic subspace. -/
noncomputable def schwingerCompletionEquiv (hDense : DenseRange (realizePolynomial v)) :
    FormDomain.PhysicalHilbert (schwingerFormOfAgreement v h) ≃ₗᵢ[ℂ] H :=
  LinearIsometryEquiv.ofSurjective (schwingerEmbedding v h) (by
    have hClosed := (schwingerEmbedding v h).isometry.isClosedEmbedding.isClosed_range
    have hs : Set.range (realizePolynomial v) ⊆ Set.range (schwingerEmbedding v h) := by
      rintro x ⟨p, rfl⟩
      exact ⟨FormDomain.quantize (schwingerFormOfAgreement v h) p, schwingerEmbedding_q v h p⟩
    have hd := Dense.mono hs hDense
    intro x
    have hx := hd x
    rwa [hClosed.closure_eq] at hx)

theorem schwingerCompletionEquiv_q (hDense : DenseRange (realizePolynomial v)) (p : TestPolynomial L) :
    schwingerCompletionEquiv v h hDense (FormDomain.quantize (schwingerFormOfAgreement v h) p) =
      realizePolynomial v p :=
  schwingerEmbedding_q v h p

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
