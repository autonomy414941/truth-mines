module

public import Mathlib.Analysis.Distribution.TemperedDistribution
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Topology.Algebra.Module.Equiv.Pi
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Operator.Prod
public import Mathlib.Data.Fin.Rev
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

/-- The cutoff distributions agree under simultaneous permutation of scalar
labels and spacetime slots, eventually for each fixed labelled test. -/
def ScalePermutationInvariant {I L : Type*} (l : Filter I) (cut : I → Family L) : Prop :=
  ∀ n (w : Fin n → L) (f : Test n) (p : Equiv.Perm (Fin n)),
    ∀ᶠ i in l, cut i n w f = cut i n (w ∘ p) (permutationTest n p f)

theorem manifestPermutation_passes (h : PointwiseScaleConvergence cut l limit)
    (hperm : ScalePermutationInvariant l cut) :
    ∀ n (w : Fin n → Label) (f : Test n) (p : Equiv.Perm (Fin n)),
      limit n w f = limit n (w ∘ p) (permutationTest n p f) := by
  intro n w f p
  apply symmetry_defect_passes h w (w ∘ p) f (permutationTest n p f)
  have hd : (fun i => cut i n w f - cut i n (w ∘ p) (permutationTest n p f)) =ᶠ[l]
      (fun _ => (0 : ℂ)) := (hperm n w f p).mono fun _ hi => sub_eq_zero.mpr hi
  exact tendsto_const_nhds.congr' hd.symm

/-- Actual simultaneous translation of every Euclidean field argument. -/
noncomputable def translationTest (n : ℕ) (a : Euclidean4) : Test n →L[ℂ] Test n :=
  SchwartzMap.compSubConstCLM ℂ (fun _ : Fin n => -a)

@[simp] theorem translationTest_apply (n : ℕ) (a : Euclidean4)
    (f : Test n) (x : Fin n → Euclidean4) :
    translationTest n a f x = f (fun j => x j + a) := by
  simp only [translationTest, SchwartzMap.compSubConstCLM_apply]
  apply congrArg f
  funext j
  simp [sub_eq_add_neg]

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

/-- All cutoff jets move through the actual affine pullback with the
explicit power of the affine linear part, including order zero. -/
theorem affine_jet_le {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (f : 𝓢(G,ℂ)) (L : E →L[ℝ] G) (b : G) (j : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ j (fun y => f (L y+b)) x‖ ≤
      ‖iteratedFDeriv ℝ j (f : G → ℂ) (L x+b)‖ * ‖L‖^j := by
  let g : G → ℂ := fun y => f (y+b)
  have hg : ContDiff ℝ ∞ g := f.smooth'.comp (contDiff_id.add contDiff_const)
  change ‖iteratedFDeriv ℝ j (g ∘ L.toLinearMap) x‖ ≤ _
  have he : g ∘ L.toLinearMap = g ∘ L := rfl
  rw [he,L.iteratedFDeriv_comp_right hg x (by simp)]
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans_eq
  simp only [g,iteratedFDeriv_comp_add_right,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The affine jet bound on a linear contraction. -/
theorem norm_iterated_comp_contraction {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] (L : V →L[ℝ] E)
    (hL : ‖L‖ ≤ 1) (f : 𝓢(E, ℂ)) (n : ℕ) (x : V) :
    ‖iteratedFDeriv ℝ n (f ∘ L) x‖ ≤ ‖iteratedFDeriv ℝ n f (L x)‖ := by
  have he := affine_jet_le f L (0:E) n x
  simp only [add_zero] at he
  exact he.trans (mul_le_of_le_one_right (norm_nonneg _)
    (pow_le_one₀ (norm_nonneg _) hL))

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
private theorem prod_pow_le_sum (x : E × F) (k : ℕ) :
    ‖x‖ ^ k ≤ ‖x.1‖ ^ k + ‖x.2‖ ^ k := by
  change max ‖x.1‖ ‖x.2‖ ^ k ≤ _
  rcases le_total ‖x.1‖ ‖x.2‖ with h | h
  · rw [max_eq_right h]
    exact le_add_of_nonneg_left (pow_nonneg (norm_nonneg _) _)
  · rw [max_eq_left h]
    exact le_add_of_nonneg_right (pow_nonneg (norm_nonneg _) _)

noncomputable def outerBound (f : 𝓢(E, ℂ)) (g : 𝓢(F, ℂ)) (k n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
    (SchwartzMap.seminorm ℂ k i f * SchwartzMap.seminorm ℂ 0 (n - i) g +
      SchwartzMap.seminorm ℂ 0 i f * SchwartzMap.seminorm ℂ k (n - i) g)

theorem outer_product_bound (f : 𝓢(E, ℂ)) (g : 𝓢(F, ℂ)) (k n : ℕ)
    (x : E × F) :
    ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (fun x : E × F => f x.1 * g x.2) x‖ ≤
      outerBound f g k n := by
  unfold outerBound
  let L := ContinuousLinearMap.fst ℝ E F
  let R := ContinuousLinearMap.snd ℝ E F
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

/-- Actual separated Schwartz tests on the product Euclidean space, before
permuting the arguments into a single all-time Schwinger test. This does not
use a compact-support restriction on either variable. -/
noncomputable def outerTest (f : 𝓢(E, ℂ)) (g : 𝓢(F, ℂ)) : 𝓢(E × F, ℂ) where
  toFun x := f x.1 * g x.2
  smooth' := (f.smooth'.comp contDiff_fst).mul (g.smooth'.comp contDiff_snd)
  decay' k n := ⟨outerBound f g k n, outer_product_bound f g k n⟩

/-- The genuine product test has the standard finite product-seminorm bound. -/
theorem seminorm_outerTest_le (f : 𝓢(E, ℂ)) (g : 𝓢(F, ℂ)) (k n : ℕ) :
    SchwartzMap.seminorm ℂ k n (outerTest f g) ≤ outerBound f g k n :=
  SchwartzMap.seminorm_le_bound ℂ k n _ (by unfold outerBound; positivity)
    (outer_product_bound f g k n)

@[simp] theorem outerTest_apply (f : 𝓢(E, ℂ)) (g : 𝓢(F, ℂ)) (e : E) (x : F) :
    outerTest f g (e, x) = f e * g x := rfl

/-- Tensoring genuine Schwartz tests is jointly continuous in their full
Schwartz topologies. -/
theorem outerTest_tendsto {ι : Type*} {l : Filter ι}
    {f : 𝓢(E, ℂ)} {g : 𝓢(F, ℂ)} {u : ι → 𝓢(E, ℂ)} {v : ι → 𝓢(F, ℂ)}
    (hu : Tendsto u l (𝓝 f)) (hv : Tendsto v l (𝓝 g)) :
    Tendsto (fun i => outerTest (u i) (v i)) l (𝓝 (outerTest f g)) := by
  apply ((schwartz_withSeminorms ℂ (E × F) ℂ).tendsto_nhds _ _).2
  rintro ⟨k,n⟩ ε hε
  have hf0 : Tendsto (fun i => u i - f) l (𝓝 0) := by simpa using hu.sub (tendsto_const_nhds (x := f))
  have hg0 : Tendsto (fun i => v i - g) l (𝓝 0) := by simpa using hv.sub (tendsto_const_nhds (x := g))
  have hsemE (a b : ℕ) := (schwartz_withSeminorms ℂ E ℂ).continuous_seminorm (a,b)
  have hsemF (a b : ℕ) := (schwartz_withSeminorms ℂ F ℂ).continuous_seminorm (a,b)
  have h₁ : Tendsto (fun i => outerBound (u i - f) (v i) k n) l (𝓝 0) := by
    unfold outerBound
    have ht (a : ℕ) : Tendsto (fun i => (n.choose a : ℝ) *
        (SchwartzMap.seminorm ℂ k a (u i - f) * SchwartzMap.seminorm ℂ 0 (n-a) (v i) +
          SchwartzMap.seminorm ℂ 0 a (u i-f) * SchwartzMap.seminorm ℂ k (n-a) (v i))) l
        (𝓝 0) := by
      have h := ((((hsemE k a).tendsto _).comp hf0).mul
          (((hsemF 0 (n-a)).tendsto _).comp hv)).add
        ((((hsemE 0 a).tendsto _).comp hf0).mul (((hsemF k (n-a)).tendsto _).comp hv))
      simpa [schwartzSeminormFamily] using h.const_mul (n.choose a : ℝ)
    simpa using (tendsto_finsetSum (Finset.range (n+1)) fun a _ => ht a)
  have h₂ : Tendsto (fun i => outerBound f (v i-g) k n) l (𝓝 0) := by
    unfold outerBound
    have ht (a : ℕ) : Tendsto (fun i => (n.choose a : ℝ) *
        (SchwartzMap.seminorm ℂ k a f * SchwartzMap.seminorm ℂ 0 (n-a) (v i-g) +
          SchwartzMap.seminorm ℂ 0 a f * SchwartzMap.seminorm ℂ k (n-a) (v i-g))) l
        (𝓝 0) := by
      have h := ((((hsemF 0 (n-a)).tendsto _).comp hg0).const_mul
          (SchwartzMap.seminorm ℂ k a f)).add
        ((((hsemF k (n-a)).tendsto _).comp hg0).const_mul (SchwartzMap.seminorm ℂ 0 a f))
      simpa [schwartzSeminormFamily] using h.const_mul (n.choose a : ℝ)
    simpa using (tendsto_finsetSum (Finset.range (n+1)) fun a _ => ht a)
  have ht : Tendsto (fun i => outerBound (u i-f) (v i) k n + outerBound f (v i-g) k n)
      l (𝓝 0) := by simpa using h₁.add h₂
  filter_upwards [ht.eventually (Iio_mem_nhds hε)] with i hi
  have he : outerTest (u i) (v i) - outerTest f g =
      outerTest (u i-f) (v i) + outerTest f (v i-g) := by
    ext x
    rcases x with ⟨x,y⟩
    simp [outerTest_apply]
    ring
  change SchwartzMap.seminorm ℂ k n (outerTest (u i) (v i) - outerTest f g) < ε
  rw [he]
  exact ((map_add_le_add _ _ _).trans
    (add_le_add (seminorm_outerTest_le _ _ _ _) (seminorm_outerTest_le _ _ _ _))).trans_lt hi

theorem continuous_outerTest_left (g : 𝓢(F, ℂ)) :
    Continuous (fun f : 𝓢(E, ℂ) => outerTest f g) := by
  rw [continuous_iff_continuousAt]
  intro f
  exact outerTest_tendsto tendsto_id tendsto_const_nhds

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
  change outerTest f g (y.1, y.2) = _
  rw [outerTest_apply]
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

theorem continuous_combineTests_left {m n : ℕ} (g : Test n) :
    Continuous (fun f : Test m => combineTests f g) :=
  (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (splitArguments m n)).continuous.comp
    (continuous_outerTest_left g)

/-- The OS I §2 involution `Θf*`: conjugate, time-reflect and reverse the
order of the arguments. Reversal is not inferred from bosonic symmetry. -/
noncomputable def reflectedAdjoint {m : ℕ} (θ : Euclidean4 ≃ₗᵢ[ℝ] Euclidean4)
    (f : Test m) : Test m :=
  (rotateTest m θ (permutationTest m Fin.revPerm f)).postcompCLM
    Complex.conjCLE.toContinuousLinearMap

theorem reflectedAdjoint_apply {m : ℕ} (θ : Euclidean4 ≃ₗᵢ[ℝ] Euclidean4)
    (f : Test m) (x : Fin m → Euclidean4) :
    reflectedAdjoint θ f x = star (f (fun i => θ (x (Fin.rev i)))) := by
  simp [reflectedAdjoint, SchwartzMap.postcompCLM_apply, Fin.revPerm_symm]

/-- The genuine Schwartz tensor product of the OS adjoint with the
positive-time second block. -/
noncomputable def reflectedTestPair {m n : ℕ} (θ : Euclidean4 ≃ₗᵢ[ℝ] Euclidean4)
    (f : Test m) (g : Test n) : Test (m + n) :=
  combineTests (reflectedAdjoint θ f) g

theorem reflectedTestPair_apply {m n : ℕ} (θ : Euclidean4 ≃ₗᵢ[ℝ] Euclidean4)
    (f : Test m) (g : Test n) (x : Fin (m + n) → Euclidean4) :
    reflectedTestPair θ f g x =
      star (f (fun i => θ (x (Fin.castAdd n (Fin.rev i))))) *
        g (fun j => x (Fin.natAdd m j)) := by
  simp [reflectedTestPair, combineTests_apply, reflectedAdjoint_apply]

/-- Reverse the slots of only the first block. -/
def reverseFirstBlock (m n : ℕ) : Equiv.Perm (Fin (m + n)) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr Fin.revPerm (Equiv.refl (Fin n))).trans finSumFinEquiv)

theorem reverseFirstBlock_symm (m n : ℕ) :
    (reverseFirstBlock m n).symm = reverseFirstBlock m n := by
  ext i
  simp [reverseFirstBlock, Fin.revPerm_symm]

@[simp] theorem reverseFirstBlock_left {m n : ℕ} (i : Fin m) :
    reverseFirstBlock m n (Fin.castAdd n i) = Fin.castAdd n (Fin.rev i) := by
  rw [← finSumFinEquiv_apply_left, ← finSumFinEquiv_apply_left]
  simp [reverseFirstBlock]

@[simp] theorem reverseFirstBlock_right {m n : ℕ} (j : Fin n) :
    reverseFirstBlock m n (Fin.natAdd m j) = Fin.natAdd m j := by
  conv_lhs => rw [← finSumFinEquiv_apply_right]
  simp [reverseFirstBlock]

/-- For comparison with commuting samples, the classical reflected test is
the direct reflected product with just its first block permuted. -/
theorem reflectedTestPair_eq_permutation {m n : ℕ} (θ : Euclidean4 ≃ₗᵢ[ℝ] Euclidean4)
    (f : Test m) (g : Test n) :
    reflectedTestPair θ f g = permutationTest (m + n) (reverseFirstBlock m n)
      (combineTests ((rotateTest m θ f).postcompCLM Complex.conjCLE.toContinuousLinearMap) g) := by
  ext x
  simp [reflectedTestPair_apply, combineTests_apply, SchwartzMap.postcompCLM_apply,
    reverseFirstBlock_symm]

/-- The strict forward time chamber for a list of spacetime points. -/
def PositiveTimeChamber {n : ℕ} (x : Fin n → Euclidean4) : Prop :=
  (∀ k, 0 < (x k) 0) ∧ StrictMono (fun k => (x k) 0)

/-- The classical ordered positive-time Schwartz space (OS I, §2): the
test and all coordinate derivatives vanish outside the open chamber.
No condition `tsupport f ⊆ chamber` is imposed. Thus a flat test
whose closed support touches the time-zero boundary is allowed. Iterated
Fréchet derivatives express the full coordinate jet. -/
def PositiveOrdered {n : ℕ} (f : Test n) : Prop :=
  ∀ x : Fin n → Euclidean4, ¬ PositiveTimeChamber x →
    f x = 0 ∧ ∀ k, iteratedFDeriv ℝ k (f : (Fin n → Euclidean4) → ℂ) x = 0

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

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger

open Filter
open scoped Topology ContDiff SchwartzMap
namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem weighted_translation_derivative (f : 𝓢(E, ℂ)) (k j : ℕ)
    (x a : E) (ha : ‖a‖ ≤ 1) :
    ‖x‖ ^ k * ‖iteratedFDeriv ℝ j (f : E → ℂ) (x - a) - iteratedFDeriv ℝ j (f : E → ℂ) x‖ ≤
      2 ^ k * (SchwartzMap.seminorm ℂ 0 (j + 1) f + SchwartzMap.seminorm ℂ k (j + 1) f) * ‖a‖ := by
  let B : ℝ := 2 ^ k * (SchwartzMap.seminorm ℂ 0 (j + 1) f + SchwartzMap.seminorm ℂ k (j + 1) f)
  have hB : 0 ≤ B := by positivity
  by_cases h0 : ‖x‖ ^ k = 0
  · rw [h0, zero_mul]
    exact mul_nonneg hB (norm_nonneg _)
  have hpos : 0 < ‖x‖ ^ k := lt_of_le_of_ne (pow_nonneg (norm_nonneg _) _) (Ne.symm h0)
  let u := iteratedFDeriv ℝ j (f : E → ℂ)
  have hFinite : ContDiff ℝ (↑(j + 1) : ℕ∞ω) (f : E → ℂ) := f.smooth'.of_le (by simp)
  have hSmooth : Differentiable ℝ u :=
    hFinite.differentiable_iteratedFDeriv (m := j) (by exact_mod_cast Nat.lt_succ_self j)
  have hBound (y : E) (hy : y ∈ Metric.closedBall x 1) : ‖fderiv ℝ u y‖ ≤ B / ‖x‖ ^ k := by
    apply (le_div_iff₀ hpos).2
    have hy' : ‖x - y‖ ≤ 1 := by
      simpa only [← dist_eq_norm, dist_comm x y] using (Metric.mem_closedBall.mp hy)
    have hxy : ‖x‖ ≤ ‖y‖ + 1 := by
      calc
        ‖x‖ = ‖x - y + y‖ := by rw [sub_add_cancel]
        _ ≤ ‖x-y‖ + ‖y‖ := norm_add_le _ _
        _ ≤ ‖y‖ + 1 := by linarith
    rw [show ‖fderiv ℝ u y‖ = ‖iteratedFDeriv ℝ (j + 1) (f : E → ℂ) y‖ from norm_fderiv_iteratedFDeriv]
    let D := ‖iteratedFDeriv ℝ (j + 1) (f : E → ℂ) y‖
    change D * ‖x‖ ^ k ≤ B
    by_cases hb : ‖y‖ ≤ 1
    · have hx : ‖x‖ ≤ 2 := by linarith
      calc
        _ ≤ D * 2 ^ k := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) hx _) (norm_nonneg _)
        _ = 2 ^ k * D := mul_comm _ _
        _ ≤ B := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact (SchwartzMap.norm_iteratedFDeriv_le_seminorm ℂ f (j+1) y).trans
            (le_add_of_nonneg_right (apply_nonneg _ _))
    · have hx : ‖x‖ ≤ 2 * ‖y‖ := by linarith [le_of_not_ge hb]
      calc
        _ ≤ D * (2 * ‖y‖) ^ k :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx _) (norm_nonneg _)
        _ = 2 ^ k * (‖y‖ ^ k * D) := by rw [mul_pow]; ring
        _ ≤ B := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact (SchwartzMap.le_seminorm ℂ k (j+1) f y).trans
            (le_add_of_nonneg_left (apply_nonneg _ _))
  have hx0 : x ∈ Metric.closedBall x 1 := Metric.mem_closedBall_self zero_le_one
  have hxa : x - a ∈ Metric.closedBall x 1 := by
    apply Metric.mem_closedBall.mpr
    rwa [dist_eq_norm, sub_sub_cancel_left, norm_neg]
  have hm := (convex_closedBall x 1).norm_image_sub_le_of_norm_fderiv_le
    (𝕜 := ℝ) (f := u) (fun y _ => hSmooth y) hBound hx0 hxa
  rw [sub_sub_cancel_left, norm_neg] at hm
  calc
    _ ≤ ‖x‖ ^ k * (B / ‖x‖ ^ k * ‖a‖) :=
      mul_le_mul_of_nonneg_left hm hpos.le
    _ = (B / ‖x‖ ^ k * ‖x‖ ^ k) * ‖a‖ := by ring
    _ = _ := by rw [div_mul_cancel₀ _ hpos.ne']


theorem translation_seminorm_at_zero (f : 𝓢(E, ℂ)) (k j : ℕ) (a : E) (ha : ‖a‖ ≤ 1) :
    SchwartzMap.seminorm ℂ k j (f.compSubConstCLM ℂ a - f) ≤
      2 ^ k * (SchwartzMap.seminorm ℂ 0 (j + 1) f + SchwartzMap.seminorm ℂ k (j + 1) f) * ‖a‖ := by
  apply SchwartzMap.seminorm_le_bound _ _ _ _ (by positivity)
  intro x
  have hF : ((f.compSubConstCLM ℂ a - f : 𝓢(E, ℂ)) : E → ℂ) =
      (fun y => f (y - a)) - (f : E → ℂ) := by
    funext y
    rfl
  have hf : ContDiff ℝ j (f : E → ℂ) := f.smooth'.of_le (by simp)
  have hShift : ContDiff ℝ j (fun y => f (y - a)) := hf.comp (contDiff_id.sub contDiff_const)
  rw [hF, iteratedFDeriv_sub hShift hf]
  change ‖x‖ ^ k * ‖iteratedFDeriv ℝ j (fun y => f (y - a)) x -
    iteratedFDeriv ℝ j (f : E → ℂ) x‖ ≤ _
  rw [iteratedFDeriv_comp_sub]
  exact weighted_translation_derivative f k j x a ha

theorem translation_parameter_at_zero (f : 𝓢(E, ℂ)) :
    Tendsto (fun a : E => f.compSubConstCLM ℂ a) (𝓝 0) (𝓝 f) := by
  apply ((schwartz_withSeminorms ℂ E ℂ).tendsto_nhds _ f).2
  rintro ⟨k,j⟩ ε hε
  let B : ℝ := 2 ^ k * (SchwartzMap.seminorm ℂ 0 (j + 1) f + SchwartzMap.seminorm ℂ k (j + 1) f)
  have ht : Tendsto (fun a : E => B * ‖a‖) (𝓝 0) (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (continuous_norm.tendsto (0 : E))
  have hBall : ∀ᶠ a : E in 𝓝 0, ‖a‖ ≤ 1 := by
    have hh := (continuous_norm.tendsto (0 : E)).eventually
      (Iio_mem_nhds (show ‖(0 : E)‖ < 1 by simp))
    exact hh.mono (fun _ hx => le_of_lt hx)
  filter_upwards [hBall, ht.eventually (Iio_mem_nhds hε)] with a ha hB
  change SchwartzMap.seminorm ℂ k j (f.compSubConstCLM ℂ a - f) < ε
  exact (translation_seminorm_at_zero f k j a ha).trans_lt hB

theorem translation_parameter_continuous (f : 𝓢(E, ℂ)) :
    Continuous (fun a : E => f.compSubConstCLM ℂ a) := by
  rw [continuous_iff_continuousAt]
  intro s
  have hE : (fun a : E => f.compSubConstCLM ℂ a) =
      fun a => (f.compSubConstCLM ℂ (a - s)).compSubConstCLM ℂ s := by
    funext a
    rw [SchwartzMap.compSubConstCLM_comp, sub_add_cancel]
  have hS : Tendsto (fun a : E => a - s) (𝓝 s) (𝓝 0) := by
    have hc : Continuous (fun a : E => a - s) := continuous_id.sub continuous_const
    simpa only [sub_self] using hc.tendsto s
  exact (((SchwartzMap.compSubConstCLM ℂ s).continuous.tendsto f).comp
    ((translation_parameter_at_zero f).comp hS)).congr' (Eventually.of_forall fun a =>
      (congrFun hE a).symm)




end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
