module

public import Mathlib.Analysis.Distribution.TemperedDistribution
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Topology.Algebra.Module.Equiv.Pi
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Normed.Operator.Prod
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Ring

/-!
# Scalar Schwinger test functions and Euclidean symmetries

Use the ordinary Mathlib Schwartz test spaces and tempered duals. The proper
Euclidean group, labelled permutations and time reflection act directly on the
spacetime arguments. The tensor products are Schwartz on the whole product
space; compact support is not part of the tensor product construction.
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
