module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.Domain
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.TensorDensity

/-!
# Continuous full-test vacuum vectors and cyclicity

Redundant symbols are identified by the positive-form radical. The
resulting full Schwartz test maps are linear and continuous. Separated
Schwartz tests determine distributions, ensuring that ordinary products
of the single-field smears generate the completed Hilbert space.
-/

@[expose] public section

set_option autoImplicit false

open Filter Set
open scoped SchwartzMap Topology

noncomputable section

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman

open Schwinger

variable {W : DistributionFamily} (d : PositiveData W)

theorem combine_add_right {m n : ℕ} (f : Test m) (g h : Test n) :
    combineTests f (g+h) = combineTests f g + combineTests f h := by
  ext x
  simp [combineTests_apply, mul_add]

theorem combine_smul_right {m n : ℕ} (f : Test m) (a : ℂ) (g : Test n) :
    combineTests f (a • g) = a • combineTests f g := by
  ext x
  simp [combineTests_apply, smul_eq_mul, mul_left_comm]

theorem combine_add_left {m n : ℕ} (f h : Test m) (g : Test n) :
    combineTests (f+h) g = combineTests f g + combineTests h g := by
  ext x
  simp [combineTests_apply, add_mul]

theorem combine_smul_left {m n : ℕ} (a : ℂ) (f : Test m) (g : Test n) :
    combineTests (a • f) g = a • combineTests f g := by
  ext x
  simp [combineTests_apply, smul_eq_mul, mul_assoc]

noncomputable def combineLeftCLM {m n : ℕ} (g : Test n) : Test m →L[ℂ] Test (m+n) where
  toFun f := combineTests f g
  map_add' f h := combine_add_left f h g
  map_smul' a f := combine_smul_left a f g
  cont := continuous_combineTests_left g

private theorem realize_smul_fun (a : ℂ) (f : Word → ℂ) (p : Polynomial) :
    realize (fun x => a * f x) p = a * realize f p := by
  classical
  simp only [realize, Finsupp.linearCombination_apply, Finsupp.sum, smul_eq_mul,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  ring

private theorem kernel_add_right (W : DistributionFamily) (x : Word)
    {n : ℕ} (f g : Test n) :
    kernel W x ⟨n,f+g⟩ = kernel W x ⟨n,f⟩ + kernel W x ⟨n,g⟩ := by
  rcases x with ⟨m,h⟩
  change W (m+n) (combineTests (reflectedAdjoint (LinearIsometryEquiv.refl ℝ Euclidean4) h) (f+g)) = _
  rw [combine_add_right, map_add]
  rfl

private theorem kernel_smul_right (W : DistributionFamily) (x : Word)
    {n : ℕ} (a : ℂ) (f : Test n) :
    kernel W x ⟨n,a • f⟩ = a * kernel W x ⟨n,f⟩ := by
  rcases x with ⟨m,h⟩
  change W (m+n) (combineTests (reflectedAdjoint (LinearIsometryEquiv.refl ℝ Euclidean4) h) (a • f)) = _
  rw [combine_smul_right, map_smul]
  rfl

theorem pair_smul_right (W : DistributionFamily) (p q : Polynomial) (a : ℂ) :
    pair W p (a • q) = a * pair W p q := by
  simp only [pair, map_smul, smul_eq_mul, star_mul]
  rw [show (fun x => star (realize (kernel W x) q) * star a) = (fun x => star a * star (realize (kernel W x) q)) from funext fun _ => mul_comm _ _, realize_smul_fun, star_mul, star_star]
  exact mul_comm _ _

theorem testVector_add {n : ℕ} (f g : Test n) :
    quantize d (basis ⟨n,f+g⟩) =
      quantize d (basis ⟨n,f⟩) + quantize d (basis ⟨n,g⟩) := by
  rw [← map_add]
  apply quantize_eq_of_pair d
  intro r
  rw [pair_add_right]
  simp only [pair, basis, realize_single, one_smul, kernel_add_right, star_add, realize_add_fun]

theorem testVector_smul {n : ℕ} (a : ℂ) (f : Test n) :
    quantize d (basis ⟨n,a • f⟩) = a • quantize d (basis ⟨n,f⟩) := by
  rw [← map_smul]
  apply quantize_eq_of_pair d
  intro r
  rw [pair_smul_right]
  simp only [pair, basis, realize_single, one_smul, kernel_smul_right, star_mul]
  rw [show (fun x => star (kernel W x ⟨n,f⟩) * star a) = (fun x => star a * star (kernel W x ⟨n,f⟩)) from funext fun _ => mul_comm _ _, realize_smul_fun, star_mul, star_star]
  exact mul_comm _ _

/-- The full jointly smeared field word applied to the vacuum. -/
def testVectorLinear (n : ℕ) : Test n →ₗ[ℂ] Hilbert d where
  toFun f := quantize d (basis ⟨n,f⟩)
  map_add' := testVector_add d
  map_smul' := testVector_smul d

@[simp] theorem testVectorLinear_apply (n : ℕ) (f : Test n) :
    testVectorLinear d n f = (wordVector d ⟨n,f⟩ : Hilbert d) := rfl

theorem testVector_inner {m n : ℕ} (f : Test m) (g : Test n) :
    inner ℂ (testVectorLinear d m f) (testVectorLinear d n g) =
      W (m+n) (reflectedTestPair (LinearIsometryEquiv.refl ℝ Euclidean4) f g) := by
  rw [testVectorLinear_apply, testVectorLinear_apply, kernel_wordVector]
  rfl

private theorem continuous_adjoint_test (n : ℕ) :
    Continuous (fun f : Test n =>
      reflectedAdjoint (LinearIsometryEquiv.refl ℝ Euclidean4) f) := by
  unfold reflectedAdjoint
  fun_prop

/-- Actual Hilbert convergence under genuine Schwartz convergence. -/
theorem testVector_continuous (n : ℕ) : Continuous (testVectorLinear d n) := by
  have h0 : Tendsto (testVectorLinear d n) (𝓝 0) (𝓝 0) := by
    apply Metric.tendsto_nhds.2
    intro ε hε
    have ha := (continuous_adjoint_test n).tendsto (0:Test n)
    have haz : reflectedAdjoint (LinearIsometryEquiv.refl ℝ Euclidean4) (0:Test n) = 0 := by
      ext x
      rw [reflectedAdjoint_apply]
      simp
    rw [haz] at ha
    have ht := outerTest_tendsto ha (tendsto_id : Tendsto (fun f : Test n => f) (𝓝 0) (𝓝 0))
    have hz : outerTest (0:Test n) (0:Test n) = 0 := by
      ext x
      change (0:Test n) x.1 * (0:Test n) x.2 = 0
      simp
    rw [hz] at ht
    let L : 𝓢((Fin n → Euclidean4) × (Fin n → Euclidean4),ℂ) →L[ℂ] Test (n+n) :=
      SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (splitArguments n n)
    have hL : Tendsto L (𝓝 0) (𝓝 0) := by
      have hx := L.continuous.tendsto 0
      rw [map_zero] at hx
      exact hx
    have hcomb := hL.comp ht
    have hWC : Tendsto (W (n+n)) (𝓝 0) (𝓝 0) := by
      have hx := (W (n+n)).continuous.tendsto 0
      rw [(W (n+n)).map_zero] at hx
      exact hx
    have hW : Tendsto (fun f : Test n =>
        (W (n+n) (reflectedTestPair (LinearIsometryEquiv.refl ℝ Euclidean4) f f)).re)
        (𝓝 0) (𝓝 0) := by
      have hWW := hWC.comp hcomb
      have hRe : Tendsto Complex.re (𝓝 0) (𝓝 0) := Complex.continuous_re.tendsto 0
      exact hRe.comp hWW
    filter_upwards [hW.eventually (Iio_mem_nhds (by positivity : (0:ℝ) < ε^2))] with f hf
    rw [dist_zero_right]
    have hsq : ‖testVectorLinear d n f‖^2 =
        (W (n+n) (reflectedTestPair (LinearIsometryEquiv.refl ℝ Euclidean4) f f)).re := by
      rw [← inner_self_eq_norm_sq (𝕜:=ℂ), testVector_inner]
      rfl
    nlinarith [norm_nonneg (testVectorLinear d n f)]
  rw [continuous_iff_continuousAt]
  intro f
  have ht : Tendsto (fun g : Test n => g-f) (𝓝 f) (𝓝 0) := by
    have hC : Continuous (fun g : Test n => g-f) := by fun_prop
    have hs := hC.tendsto f
    change Tendsto (fun g : Test n => g-f) (𝓝 f) (𝓝 (f-f)) at hs
    rw [sub_self] at hs
    exact hs
  have h := (h0.comp ht).add (tendsto_const_nhds (x:=testVectorLinear d n f))
  change Tendsto (testVectorLinear d n) (𝓝 f) (𝓝 (testVectorLinear d n f))
  rw [zero_add] at h
  apply h.congr'
  filter_upwards [] with x
  change testVectorLinear d n (x-f) + testVectorLinear d n f = testVectorLinear d n x
  rw [map_sub, sub_add_cancel]

def testVector (n : ℕ) : Test n →L[ℂ] Hilbert d :=
  ⟨testVectorLinear d n, testVector_continuous d n⟩

/-- Every finite ordered elementary-field test product, as one genuine
Schwartz test. -/
def productTest : (n : ℕ) → (Fin n → Test 1) → Test n
  | 0, _ => vacuumTest
  | n+1, f => combineTests (productTest n (fun i => f i.castSucc)) (f (Fin.last n))

theorem productTest_snoc (n : ℕ) (f : Fin n → Test 1) (g : Test 1) :
    productTest (n+1) (Fin.snoc f g) = combineTests (productTest n f) g := by
  simp [productTest, Fin.snoc_castSucc, Fin.snoc_last]

/-- The all-argument tempered distribution is determined by its values
on ordered products of single-argument Schwartz tests. -/
theorem product_tests_determine (n : ℕ) (T : Test n →L[ℂ] ℂ)
    (h : ∀ f : Fin n → Test 1, T (productTest n f) = 0) : ∀ f, T f = 0 := by
  induction n with
  | zero =>
      intro f
      let x : Fin 0 → Euclidean4 := fun i => Fin.elim0 i
      have he : f = f x • vacuumTest := by
        ext y
        have hy : y = x := funext fun i => Fin.elim0 i
        change f y = f x * 1
        simp [hy]
      rw [he, map_smul]
      have hz := h (fun i => Fin.elim0 i)
      change T vacuumTest = 0 at hz
      rw [hz, smul_zero]
  | succ n ih =>
      have hall (g : Test 1) (f : Test n) : T (combineTests f g) = 0 := by
        apply ih (T.comp (combineLeftCLM g)) _ f
        intro z
        change T (combineTests (productTest n z) g) = 0
        rw [← productTest_snoc]
        exact h _
      let S := T.comp (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (splitArguments n 1))
      have hS := separated_tests_determine S (fun f g => hall g f)
      intro f
      have he : SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (splitArguments n 1)
          (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (splitArguments n 1).symm f) = f := by
        ext x
        simp
      have hz := hS (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (splitArguments n 1).symm f)
      change T (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (splitArguments n 1)
        (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (splitArguments n 1).symm f)) = 0 at hz
      simpa only [he] using hz

/-- The elementary smeared-field operator monoid generates all separated
word vectors from the vacuum. -/
def fieldMonoid : Submonoid (Domain d →ₗ[ℂ] Domain d) :=
  Submonoid.closure (Set.range (smearedField d))

theorem field_productTest_mem (n : ℕ) (f : Fin n → Test 1) :
    field d ⟨n,productTest n f⟩ ∈ fieldMonoid d := by
  induction n with
  | zero =>
      have he : field d vacuumWord = 1 := by
        apply LinearMap.ext
        intro v
        obtain ⟨p,rfl⟩ := domainVector_surjective d v
        rw [field_domainVector]
        congr 1
        have he' : leftMultiply vacuumWord = LinearMap.id := by
          apply Finsupp.lhom_ext
          intro y a
          simp
        simp [he']
      change field d vacuumWord ∈ fieldMonoid d
      rw [he]
      exact (fieldMonoid d).one_mem
  | succ n ih =>
      change field d ((Word.mk n (productTest n (fun i => f i.castSucc))).tensor
        (Word.mk 1 (f (Fin.last n)))) ∈ _
      rw [← field_tensor]
      exact (fieldMonoid d).mul_mem (ih _) (Submonoid.subset_closure (Set.mem_range_self _))

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman
