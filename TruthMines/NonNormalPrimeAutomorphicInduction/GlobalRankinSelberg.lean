/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.NonNormalPrimeAutomorphicInduction.GlobalMirabolicEisenstein
public import TruthMines.NonNormalPrimeAutomorphicInduction.GlobalAutomorphicBridge
import TruthMines.Core.NumberTheory.Arith.Thesis.Unfold
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Topology.Algebra.Group.Units

/-!
# Global Rank-`n` Rankin–Selberg Pairing, Continuation, Functional Equation, Simple Pole, and Unfolding

Connects `GlobalMirabolicEisenstein` directly to global cuspidal Rankin–Selberg theory on
`AdelicGL n K` (`n ≥ 2`) and `CompletedSelfRSData` (`GlobalAutomorphicBridge`):

1. **Bi-invariant adelic matrix height & uniform Mirabolic growth**: defines the Borel-measurable,
   contragredient-invariant height `adelicGLHeight g ≥ 1` on `AdelicGL n K`, proves uniform
   small-idele geometry-of-numbers decay `tsum_adele_decay_idele_small_le` via single-archimedean-place
   box dilation, establishes uniform `(g, t)`-bounds for `mirabolicTheta` and its absolute row-series,
   and derives uniform `(g, s)`-ball bounds on `mirabolicCompletedNum` and its `s`-derivative via
   Cauchy's derivative estimate.
2. **Norm-one determinant subgroup `adelicGLNormOne`, contragredient-invariant Haar measure,
   and central archimedean ray splitting**: equips `G¹ = {g ∈ GL_n(𝔸_K) | |det g|_{𝔸_K} = 1}`
   with its contragredient-symmetrized Haar measure `adelicGLNormOneHaar`, exact Borel fundamental
   domains modulo `GL_n(K)` and `P_n(K)` (`Thesis.tile`), and direct-product decomposition
   `G¹ × ℝ ≃ₜ* GL_n(𝔸_K)`.
3. **Global Rankin–Selberg pairing, analytic continuation off `{0, 1}`, global functional equation,
   and `s = 1` simple pole**: constructs `globalRankinSelberg Φ φ₁ φ₂`, proves meromorphic
   continuation to all of `ℂ` analytic on `ℂ \ {0, 1}`, proves the phase-free global functional
   equation `Ψ(Φ, φ₁, φ₂, s) = Ψ(Φ̂, φ̃₁, φ̃₂, 1 - s)`, computes the exact `s = 1` `L²`-inner-product
   residue (yielding `meromorphicOrderAt = -1` for any nonzero `φ` and entireness when
   `⟨φ₁, φ₂⟩ = 0`).
4. **Global Poincaré–Mirabolic unfolding on `Re(s) > 1` & bridge to `CompletedSelfRSData`**:
   unfolds `globalRankinSelberg` onto `P_n(K) \ G¹` for `1 < s.re` and discharges
   `CompletedSelfRSData S_bad B` from finite spans of unfolded global Rankin–Selberg integrals.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Filter Topology MeasureTheory MeasureTheory.Measure Set Matrix NumberField
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson
open scoped Classical BigOperators NNReal ENNReal Pointwise RestrictedProduct

namespace TruthMines.NonNormalPrimeAutomorphicInduction

section AdelicGLMatrixHeightAndUniformMirabolicGrowth

private lemma prod_le_prod_real_rs {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (h0 : ∀ i ∈ s, 0 ≤ f i) (hle : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t hat ih =>
    rw [Finset.prod_cons, Finset.prod_cons]
    have ha0 : 0 ≤ f a := h0 a (Finset.mem_cons_self a t)
    have hga0 : 0 ≤ g a := le_trans ha0 (hle a (Finset.mem_cons_self a t))
    have ht0 : 0 ≤ ∏ i ∈ t, f i :=
      Finset.prod_nonneg fun i hi => h0 i (Finset.mem_cons_of_mem hi)
    exact mul_le_mul (hle a (Finset.mem_cons_self a t))
      (ih (fun i hi => h0 i (Finset.mem_cons_of_mem hi))
        (fun i hi => hle i (Finset.mem_cons_of_mem hi))) ht0 hga0

private lemma prod_le_one_real_rs {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (h0 : ∀ i ∈ s, 0 ≤ f i) (hle : ∀ i ∈ s, f i ≤ 1) :
    ∏ i ∈ s, f i ≤ 1 := by
  simpa using prod_le_prod_real_rs s h0 hle

private lemma one_le_prod_real_rs {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (h1 : ∀ i ∈ s, 1 ≤ f i) :
    1 ≤ ∏ i ∈ s, f i := by
  simpa using prod_le_prod_real_rs s (fun _ _ => zero_le_one) h1

private lemma single_le_prod_real_rs {ι : Type*} (s : Finset ι) {f : ι → ℝ} {a : ι}
    (h1 : ∀ i ∈ s, 1 ≤ f i) (ha : a ∈ s) :
    f a ≤ ∏ i ∈ s, f i := by
  classical
  rw [← Finset.mul_prod_erase s f ha]
  exact le_mul_of_one_le_right (le_trans zero_le_one (h1 a ha))
    (one_le_prod_real_rs (s.erase a) fun i hi => h1 i (Finset.mem_of_mem_erase hi))

private lemma prod_le_prod_of_subset_real_rs {ι : Type*} {s t : Finset ι} {f : ι → ℝ}
    (hst : s ⊆ t) (h1 : ∀ i ∈ t, 1 ≤ f i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ t, f i := by
  classical
  rw [← Finset.sdiff_union_of_subset hst, Finset.prod_union Finset.sdiff_disjoint]
  exact le_mul_of_one_le_left
    (le_trans zero_le_one (one_le_prod_real_rs s fun i hi => h1 i (hst hi)))
    (one_le_prod_real_rs (t \ s) fun i hi => h1 i (Finset.mem_sdiff.mp hi).1)

private def mulUnitHomeomorph {F : Type*} [NormedField F] (a : Fˣ) : F ≃ₜ F where
  toFun y := (a : F) * y
  invFun y := ((a⁻¹ : Fˣ) : F) * y
  left_inv y := by
    dsimp only
    rw [← mul_assoc, Units.inv_mul, one_mul]
  right_inv y := by
    dsimp only
    rw [← mul_assoc, Units.mul_inv, one_mul]
  continuous_toFun := continuous_const.mul continuous_id
  continuous_invFun := continuous_const.mul continuous_id

/-- `Adele.height` is Borel-measurable on `Adele K` (realized as the countable supremum of
continuous finite-place-set products). -/
theorem measurable_adele_height {K : Type*} [Field K] [NumberField K] :
    Measurable (Adele.height : Adele K → ℝ) := by
  let fS (S : Finset (Place K)) (x : Adele K) : ℝ :=
    ∏ v ∈ S, max 1 (v.moduleCharacter (x v))
  have hfS_cont : ∀ S : Finset (Place K), Continuous (fS S) := by
    intro S
    refine continuous_finsetProd S fun v _ => ?_
    simp_rw [Place.moduleCharacter_def]
    exact continuous_const.max ((continuous_norm.comp (Adele.continuous_eval v)).pow v.deg)
  let G : Adele K → ℝ≥0∞ := fun x => ⨆ S : Finset (Place K), ENNReal.ofReal (fS S x)
  have hG_meas : Measurable G :=
    Measurable.iSup fun S => ENNReal.measurable_ofReal.comp (hfS_cont S).measurable
  have hG_eq : ∀ x : Adele K, (G x).toReal = x.height := by
    intro x
    let S₀ : Finset (Place K) := (Adele.finite_height x).toFinset
    have hx_sub : Function.mulSupport
        (fun v : Place K => max 1 (v.moduleCharacter (x v))) ⊆ (S₀ : Set (Place K)) :=
      fun v hv => Finset.mem_coe.mpr ((Adele.finite_height x).mem_toFinset.mpr hv)
    have hx_eq : x.height = fS S₀ x :=
      finprod_eq_prod_of_mulSupport_subset _ hx_sub
    have hfS_le : ∀ S : Finset (Place K), fS S x ≤ fS S₀ x := by
      intro S
      have h1 : fS S x ≤ fS (S ∪ S₀) x :=
        prod_le_prod_of_subset_real_rs Finset.subset_union_left
          fun v _ => le_max_left 1 _
      have h2 : fS S₀ x = fS (S ∪ S₀) x := by
        refine Finset.prod_subset Finset.subset_union_right fun v _ hv₀ => ?_
        have hnot : v ∉ Function.mulSupport
            (fun w : Place K => max 1 (w.moduleCharacter (x w))) :=
          fun h => hv₀ ((Adele.finite_height x).mem_toFinset.mpr h)
        exact Function.notMem_mulSupport.mp hnot
      exact h1.trans h2.symm.le
    have hG_val : G x = ENNReal.ofReal x.height := by
      rw [hx_eq]
      exact le_antisymm
        (iSup_le fun S => ENNReal.ofReal_le_ofReal (hfS_le S))
        (le_iSup (fun S : Finset (Place K) => ENNReal.ofReal (fS S x)) S₀)
    rw [hG_val, ENNReal.toReal_ofReal (Adele.height_pos x).le]
  have hfun : (Adele.height : Adele K → ℝ) = fun x => (G x).toReal :=
    funext fun x => (hG_eq x).symm
  rw [hfun]
  exact ENNReal.measurable_toReal.comp hG_meas

/-- Product of entrywise adelic heights `∏_{i, j} (M i j).height ≥ 1` of an adelic matrix. -/
def adelicMatrixEntryHeight {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (M : Matrix (Fin n) (Fin n) (Adele K)) : ℝ :=
  ∏ i : Fin n, ∏ j : Fin n, (M i j).height

theorem one_le_adelicMatrixEntryHeight {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (M : Matrix (Fin n) (Fin n) (Adele K)) :
    1 ≤ adelicMatrixEntryHeight M :=
  one_le_prod_real_rs Finset.univ fun _ _ =>
    one_le_prod_real_rs Finset.univ fun _ _ => Adele.one_le_height _

@[simp] theorem adelicMatrixEntryHeight_transpose {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (M : Matrix (Fin n) (Fin n) (Adele K)) :
    adelicMatrixEntryHeight M.transpose = adelicMatrixEntryHeight M := by
  unfold adelicMatrixEntryHeight
  rw [Finset.prod_comm]
  rfl

/-- Bi-invariant, contragredient-symmetric adelic matrix height on `AdelicGL n K`:
`adelicGLHeight g = max (∏_{i,j} (g i j).height) (∏_{i,j} ((g⁻¹) i j).height) ≥ 1`. -/
def adelicGLHeight {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (g : AdelicGL n K) : ℝ :=
  max (adelicMatrixEntryHeight g.val) (adelicMatrixEntryHeight (g⁻¹ : AdelicGL n K).val)

theorem one_le_adelicGLHeight {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (g : AdelicGL n K) :
    1 ≤ adelicGLHeight g :=
  le_trans (one_le_adelicMatrixEntryHeight g.val) (le_max_left _ _)

theorem adelicGLHeight_pos {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (g : AdelicGL n K) :
    0 < adelicGLHeight g :=
  lt_of_lt_of_le zero_lt_one (one_le_adelicGLHeight g)

@[simp] theorem adelicGLHeight_inv {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (g : AdelicGL n K) :
    adelicGLHeight g⁻¹ = adelicGLHeight g := by
  unfold adelicGLHeight
  rw [inv_inv, max_comm]

@[simp] theorem adelicGLHeight_glTranspose {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (g : AdelicGL n K) :
    adelicGLHeight (glTranspose g) = adelicGLHeight g := by
  have hinv : ((glTranspose g)⁻¹ : AdelicGL n K).val = (g⁻¹ : AdelicGL n K).val.transpose := by
    apply Units.inv_eq_of_mul_eq_one_right
    rw [glTranspose_val, ← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]
  unfold adelicGLHeight
  rw [glTranspose_val, hinv, adelicMatrixEntryHeight_transpose, adelicMatrixEntryHeight_transpose]

@[simp] theorem adelicGLHeight_glContragredient {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (g : AdelicGL n K) :
    adelicGLHeight (glContragredient g) = adelicGLHeight g := by
  change adelicGLHeight (glTranspose g⁻¹) = adelicGLHeight g
  rw [adelicGLHeight_glTranspose, adelicGLHeight_inv]

/-- Finite-sum adelic height inequality derived from `Adele.height_add_bound`. -/
theorem exists_adele_height_sum_bound (K : Type*) [Field K] [NumberField K] :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {ι : Type*} (s : Finset ι) (f : ι → Adele K),
      (∑ i ∈ s, f i).height ≤ C ^ s.card * ∏ i ∈ s, (f i).height := by
  obtain ⟨C₀, _, hbd₀⟩ := Adele.height_add_bound K
  let C : ℝ := max C₀ 1
  have hC1 : 1 ≤ C := le_max_right C₀ 1
  have hC0 : 0 ≤ C := le_trans zero_le_one hC1
  have h0_height : (0 : Adele K).height = 1 := by
    have hmc : (fun v : Place K => max 1 (v.moduleCharacter ((0 : Adele K) v))) = fun _ => 1 := by
      funext v
      change max 1 (v.moduleCharacter 0) = 1
      rw [map_zero]
      exact max_eq_left zero_le_one
    rw [Adele.height, hmc, finprod_one]
  refine ⟨C, hC1, fun {ι} s f => ?_⟩
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [h0_height]
  | @insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.card_insert_of_notMem hat, pow_succ',
      Finset.prod_insert hat]
    have hadd : (f a + ∑ i ∈ t, f i).height ≤ C * (f a).height * (∑ i ∈ t, f i).height := by
      have h1 := hbd₀ (f a) (∑ i ∈ t, f i)
      have hleC : C₀ ≤ C := le_max_left C₀ 1
      have h2 : C₀ * ((f a).height * (∑ i ∈ t, f i).height) ≤
          C * (f a).height * (∑ i ∈ t, f i).height := by
        rw [mul_assoc C]
        exact mul_le_mul_of_nonneg_right hleC
          (mul_nonneg (Adele.height_pos _).le (Adele.height_pos _).le)
      exact h1.trans h2
    calc (f a + ∑ i ∈ t, f i).height
        ≤ (C * (f a).height) * (∑ i ∈ t, f i).height := by linarith [hadd]
      _ ≤ (C * (f a).height) * (C ^ t.card * ∏ i ∈ t, (f i).height) :=
          mul_le_mul_of_nonneg_left ih (mul_nonneg hC0 (Adele.height_pos _).le)
      _ = (C * C ^ t.card) * ((f a).height * ∏ i ∈ t, (f i).height) := by ring

/-- Uniform inverse-action height bound: for every `n : ℕ` and number field `K`, there exists
`A ≥ 1` such that `(y j).height ≤ A * adelicGLHeight g * ∏ i, (rowScaleRight 1 g y i).height`
for all `g : AdelicGL n K`, `y : Fin n → Adele K`, and `j : Fin n`. -/
theorem exists_adele_height_rowScaleRight_inv_bound (n : ℕ) (K : Type*) [Field K] [NumberField K] :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (g : AdelicGL n K) (y : Fin n → Adele K) (j : Fin n),
      (y j).height ≤ A * adelicGLHeight g * ∏ i : Fin n, (rowScaleRight 1 g y i).height := by
  obtain ⟨C, hC1, hsum_bd⟩ := exists_adele_height_sum_bound K
  refine ⟨C ^ n, one_le_pow₀ hC1, fun g y j => ?_⟩
  let z : Fin n → Adele K := rowScaleRight 1 g y
  have hz_eq : y = z ᵥ* (g⁻¹ : AdelicGL n K).val := by
    have h1 : z = y ᵥ* g.val := by
      funext k
      simp [z, rowScaleRight, map_one, one_mul]
    rw [h1, Matrix.vecMul_vecMul, Units.mul_inv, Matrix.vecMul_one]
  have hyj : y j = ∑ i : Fin n, z i * (g⁻¹ : AdelicGL n K).val i j := by
    rw [hz_eq]
    rfl
  rw [hyj]
  have h1 := hsum_bd (Finset.univ : Finset (Fin n))
    (fun i : Fin n => z i * (g⁻¹ : AdelicGL n K).val i j)
  rw [Finset.card_univ, Fintype.card_fin] at h1
  have hprod_mul :
      (∏ i : Fin n, (z i * (g⁻¹ : AdelicGL n K).val i j).height) ≤
        (∏ i : Fin n, (z i).height) *
          (∏ i : Fin n, ((g⁻¹ : AdelicGL n K).val i j).height) := by
    rw [← Finset.prod_mul_distrib]
    exact prod_le_prod_real_rs Finset.univ (fun i _ => (Adele.height_pos _).le)
      fun i _ => Adele.height_mul (z i) ((g⁻¹ : AdelicGL n K).val i j)
  have hcol_le :
      (∏ i : Fin n, ((g⁻¹ : AdelicGL n K).val i j).height) ≤ adelicGLHeight g := by
    have hmat :
        (∏ i : Fin n, ((g⁻¹ : AdelicGL n K).val i j).height) ≤
          adelicMatrixEntryHeight (g⁻¹ : AdelicGL n K).val := by
      unfold adelicMatrixEntryHeight
      rw [Finset.prod_comm]
      exact single_le_prod_real_rs (Finset.univ : Finset (Fin n))
        (fun k _ => one_le_prod_real_rs (Finset.univ : Finset (Fin n))
          fun i _ => Adele.one_le_height ((g⁻¹ : AdelicGL n K).val i k))
        (Finset.mem_univ j)
    exact hmat.trans (le_max_right _ _)
  have hC_nn : 0 ≤ C ^ n := pow_nonneg (le_trans zero_le_one hC1) n
  have hz_nn : 0 ≤ ∏ i : Fin n, (z i).height :=
    Finset.prod_nonneg fun i _ => (Adele.height_pos _).le
  calc (∑ i : Fin n, z i * (g⁻¹ : AdelicGL n K).val i j).height
      ≤ C ^ n * ∏ i : Fin n, (z i * (g⁻¹ : AdelicGL n K).val i j).height := h1
    _ ≤ C ^ n * ((∏ i : Fin n, (z i).height) *
          (∏ i : Fin n, ((g⁻¹ : AdelicGL n K).val i j).height)) :=
        mul_le_mul_of_nonneg_left hprod_mul hC_nn
    _ ≤ C ^ n * ((∏ i : Fin n, (z i).height) * adelicGLHeight g) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcol_le hz_nn) hC_nn
    _ = C ^ n * adelicGLHeight g * ∏ i : Fin n, (z i).height := by ring

/-- Uniform Schwartz–Bruhat rapid-decay bound across all `g : AdelicGL n K`:
for every `Φ ∈ SchwartzBruhat (Fin n) K` and `k : ℕ`, there exists `C ≥ 0` such that
`(∏ j, (y j).height ^ k) * ‖Φ (rowScaleRight 1 g y)‖ ≤ C * (adelicGLHeight g) ^ (n * k)`
for all `g : AdelicGL n K` and `y : Fin n → Adele K`. -/
theorem schwartzBruhat_rowScaleRight_uniform_height_bound
    {n : ℕ} {K : Type*} [Field K] [NumberField K]
    {Φ : (Fin n → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin n) K) (k : ℕ) :
    ∃ C ≥ 0, ∀ (g : AdelicGL n K) (y : Fin n → Adele K),
      (∏ j : Fin n, (y j).height ^ k) * ‖Φ (rowScaleRight 1 g y)‖ ≤
        C * (adelicGLHeight g) ^ (n * k) := by
  obtain ⟨A, hA1, hinv_bd⟩ := exists_adele_height_rowScaleRight_inv_bound n K
  obtain ⟨C₀, hC₀_nn, hΦ_bd⟩ := schwartzBruhat_arbitrary_height_bound hΦ (n * k)
  have hA_nn : 0 ≤ A := le_trans zero_le_one hA1
  refine ⟨C₀ * A ^ (n * k), mul_nonneg hC₀_nn (pow_nonneg hA_nn _), fun g y => ?_⟩
  let z : Fin n → Adele K := rowScaleRight 1 g y
  have hprod_y :
      (∏ j : Fin n, (y j).height) ≤
        (A * adelicGLHeight g) ^ n * (∏ i : Fin n, (z i).height) ^ n := by
    calc (∏ j : Fin n, (y j).height)
        ≤ ∏ _j : Fin n, (A * adelicGLHeight g * ∏ i : Fin n, (z i).height) :=
          prod_le_prod_real_rs Finset.univ (fun j _ => (Adele.height_pos (y j)).le)
            (fun j _ => hinv_bd g y j)
      _ = (A * adelicGLHeight g * ∏ i : Fin n, (z i).height) ^ n := by
          simp [Finset.prod_const]
      _ = (A * adelicGLHeight g) ^ n * (∏ i : Fin n, (z i).height) ^ n := mul_pow _ _ n
  have hpow_k :
      (∏ j : Fin n, (y j).height ^ k) ≤
        (A ^ (n * k) * (adelicGLHeight g) ^ (n * k)) *
          ∏ i : Fin n, (z i).height ^ (n * k) := by
    have h1 : (∏ j : Fin n, (y j).height ^ k) = (∏ j : Fin n, (y j).height) ^ k :=
      Finset.prod_pow Finset.univ k (fun j : Fin n => (y j).height)
    have h2 : (∏ i : Fin n, (z i).height) ^ (n * k) = ∏ i : Fin n, (z i).height ^ (n * k) :=
      (Finset.prod_pow Finset.univ (n * k) (fun i : Fin n => (z i).height)).symm
    rw [h1]
    calc (∏ j : Fin n, (y j).height) ^ k
        ≤ ((A * adelicGLHeight g) ^ n * (∏ i : Fin n, (z i).height) ^ n) ^ k :=
          pow_le_pow_left₀ (Finset.prod_nonneg fun j _ => (Adele.height_pos _).le) hprod_y k
      _ = (A * adelicGLHeight g) ^ (n * k) * (∏ i : Fin n, (z i).height) ^ (n * k) := by
          rw [mul_pow, ← pow_mul, ← pow_mul]
      _ = (A ^ (n * k) * (adelicGLHeight g) ^ (n * k)) *
            ∏ i : Fin n, (z i).height ^ (n * k) := by
          rw [mul_pow, h2]
  calc (∏ j : Fin n, (y j).height ^ k) * ‖Φ z‖
      ≤ ((A ^ (n * k) * (adelicGLHeight g) ^ (n * k)) *
          ∏ i : Fin n, (z i).height ^ (n * k)) * ‖Φ z‖ :=
        mul_le_mul_of_nonneg_right hpow_k (norm_nonneg _)
    _ = (A ^ (n * k) * (adelicGLHeight g) ^ (n * k)) *
          ((∏ i : Fin n, (z i).height ^ (n * k)) * ‖Φ z‖) := by ring
    _ ≤ (A ^ (n * k) * (adelicGLHeight g) ^ (n * k)) * C₀ :=
        mul_le_mul_of_nonneg_left (hΦ_bd z)
          (mul_nonneg (pow_nonneg hA_nn _) (pow_nonneg (adelicGLHeight_pos g).le _))
    _ = (C₀ * A ^ (n * k)) * (adelicGLHeight g) ^ (n * k) := by ring

/-- Small-idele geometry-of-numbers lattice-sum bound for `Adele.decay`:
there exists `K₁ ≥ 0` such that for every idele `t ∈ 𝔸_K^×` with `|t|_{𝔸_K} ≤ 1`,
`∑' β : K, (Idele.toAdele t * algebraMap K (Adele K) β).decay ≤ K₁ · |t|_{𝔸_K}⁻¹`. -/
theorem tsum_adele_decay_idele_small_le (K : Type*) [Field K] [NumberField K] :
    ∃ K₁ ≥ 0, ∀ t : Idele K, Idele.moduleCharacter t ≤ 1 →
      (Summable fun β : K => (Idele.toAdele t * algebraMap K (Adele K) β).decay) ∧
      (∑' β : K, (Idele.toAdele t * algebraMap K (Adele K) β).decay) ≤
        K₁ * (Idele.moduleCharacter t)⁻¹ := by
  let v₀ : InfinitePlace K := Classical.arbitrary (InfinitePlace K)
  let U_open (v : Place K) : Set v.Completion :=
    if v.IsInf then Metric.ball (0 : v.Completion) (1 / 2) else (v.subring : Set v.Completion)
  let U_comp (v : Place K) : Set v.Completion :=
    if v.IsInf then Metric.closedBall (0 : v.Completion) (1 / 2) else (v.subring : Set v.Completion)
  let B₀ : Set (Adele K) := Adele.pi U_open
  let B_bar : Set (Adele K) := Adele.pi U_comp
  have hB_open : IsOpen B₀ := by
    refine Adele.isOpen_pi (fun v => ?_) ?_
    · dsimp only [U_open]
      split_ifs
      · exact Metric.isOpen_ball
      · exact Place.isOpen_subring v
    · filter_upwards [Place.eventually_not_isInf (K := K)] with v hv
      simp [U_open, hv]
  have hB_bar_comp : IsCompact B_bar := by
    refine Adele.isCompact_pi (fun v => ?_) ?_
    · dsimp only [U_comp]
      split_ifs with hv
      · exact isCompact_closedBall 0 (1 / 2)
      · exact Place.isCompact_subring v hv
    · filter_upwards [Place.eventually_not_isInf (K := K)] with v hv
      simp [U_comp, hv]
  have hB_sub : B₀ ⊆ B_bar := by
    intro y hy
    rw [Adele.mem_pi] at hy ⊢
    intro v
    specialize hy v
    dsimp only [U_open, U_comp] at hy ⊢
    split_ifs at hy ⊢
    · exact Metric.ball_subset_closedBall hy
    · exact hy
  have h0_mem : (0 : Adele K) ∈ B₀ := by
    rw [Adele.mem_pi]
    intro v
    dsimp only [U_open]
    split_ifs
    · exact Metric.mem_ball_self (by norm_num)
    · exact v.subring.zero_mem
  have hμ_pos : 0 < (Adele.dx K) B₀ :=
    hB_open.measure_pos (Adele.dx K) ⟨0, h0_mem⟩
  have hμ_lt_top : (Adele.dx K) B₀ < ⊤ :=
    lt_of_le_of_lt (measure_mono hB_sub) hB_bar_comp.measure_lt_top
  have hvol_pos : 0 < (Adele.dx K).real B₀ :=
    ENNReal.toReal_pos hμ_pos.ne' hμ_lt_top.ne
  have hy_height : ∀ y ∈ B₀, y.height = 1 := by
    intro y hy
    rw [Adele.mem_pi] at hy
    have hmc_one : ∀ v : Place K, max 1 (v.moduleCharacter (y v)) = 1 := by
      intro v
      apply max_eq_left
      apply Place.mc_le_one v
      have hyv := hy v
      dsimp only [U_open] at hyv
      by_cases hinf : v.IsInf
      · simp only [hinf, ↓reduceIte, Metric.mem_ball, dist_zero_right] at hyv
        linarith
      · cases v with
        | inf w => exact absurd (Place.isInf_inf w) hinf
        | fin w =>
          simp only [Place.not_isInf_fin, ↓reduceIte] at hyv
          exact (Place.mem_subring_fin w _).mp hyv
    simp [Adele.height, hmc_one]
  obtain ⟨C_dec, hC_dec_nn, hdec_bd⟩ := Adele.decay_add_bound K
  let C₁ : ℝ := max C_dec 1
  have hdec_lower : ∀ (x : Adele K), ∀ y ∈ B₀, x.decay ≤ C₁ ^ 3 * (x + y).decay := by
    intro x y hy
    have h1 := hdec_bd (x + y) (-y)
    rw [add_neg_cancel_right, Adele.height_neg, hy_height y hy, mul_one] at h1
    exact le_trans h1 (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hC_dec_nn (le_max_left _ _) 3) (Adele.decay_nonneg _))
  let I_dec : ℝ := ∫ z : Adele K, z.decay ∂Adele.dx K
  have hI_dec_nn : 0 ≤ I_dec :=
    integral_nonneg fun z => Adele.decay_nonneg z
  let K₁ : ℝ := (C₁ ^ 3 * I_dec) / (Adele.dx K).real B₀
  have hU_open_meas_and_lt_top : ∀ v : Place K,
      IsOpen (U_open v) ∧ v.dx (U_open v) < ⊤ := by
    intro v
    dsimp only [U_open]
    split_ifs with hinf
    · exact ⟨Metric.isOpen_ball,
        lt_of_le_of_lt (measure_mono Metric.ball_subset_closedBall)
          (isCompact_closedBall (0 : v.Completion) (1 / 2)).measure_lt_top⟩
    · exact ⟨Place.isOpen_subring v, (Place.isCompact_subring v hinf).measure_lt_top⟩
  have hB₀_prod_vol :
      Integrable (B₀.indicator fun _ : Adele K => (1 : ℝ)) (Adele.dx K) ∧
        (∫ x, B₀.indicator (fun _ => (1 : ℝ)) x ∂Adele.dx K) =
          ∏ᶠ v : Place K, ∫ y, (U_open v).indicator (fun _ => (1 : ℝ)) y ∂v.dx := by
    let f (v : Place K) : v.Completion → ℝ := (U_open v).indicator fun _ => 1
    have hf_int : ∀ v : Place K, Integrable (f v) v.dx := fun v =>
      (integrableOn_const (hU_open_meas_and_lt_top v).2.ne).integrable_indicator
        (hU_open_meas_and_lt_top v).1.measurableSet
    have he : ∀ᶠ v : Place K in cofinite,
        MeasurableSet (v.subring : Set v.Completion) ∧
          v.dx (v.subring : Set v.Completion) = 1 ∧
          f v = (v.subring : Set v.Completion).indicator fun _ => 1 := by
      filter_upwards [Place.eventually_not_isInf (K := K),
        Place.eventually_dx_subring (K := K)] with v hv hdx
      refine ⟨(Place.isOpen_subring v).measurableSet, hdx, ?_⟩
      dsimp only [f, U_open]
      simp [hv]
    obtain ⟨hF_int, hF_val, -⟩ := (Adele.projective K).integral_basic f hf_int he
    have hF_eq : (fun x : Adele K => ∏ᶠ v : Place K, f v (x v)) =
        B₀.indicator fun _ => (1 : ℝ) := by
      funext x
      have hx_fin : Function.HasFiniteMulSupport (fun v : Place K => f v (x v)) := by
        filter_upwards [he, Adele.eventually_mem x] with v ⟨_, _, hfv⟩ hxv
        change f v (x v) = 1
        rw [hfv]
        exact Set.indicator_of_mem hxv _
      by_cases hx : x ∈ B₀
      · rw [Set.indicator_of_mem hx]
        have hx' := hx
        rw [Adele.mem_pi] at hx'
        have hall : ∀ v : Place K, f v (x v) = 1 := fun v =>
          Set.indicator_of_mem (hx' v) _
        simp [hall]
      · rw [Set.indicator_of_notMem hx]
        have hex : ∃ v : Place K, x v ∉ U_open v := by
          contrapose! hx
          rw [Adele.mem_pi]
          exact hx
        obtain ⟨v₁, hv₁⟩ := hex
        exact finprod_eq_zero (f := fun v => f v (x v)) v₁
          (Set.indicator_of_notMem hv₁ _) hx_fin
    rw [hF_eq] at hF_int hF_val
    exact ⟨hF_int, hF_val⟩
  refine ⟨K₁, div_nonneg (mul_nonneg (pow_nonneg (le_trans zero_le_one (le_max_right _ _)) 3)
    hI_dec_nn) hvol_pos.le, fun t ht_le1 => ?_⟩
  have ht_pos : 0 < Idele.moduleCharacter t := Idele.moduleCharacter_pos t
  let deg₀ : ℕ := (Place.inf v₀).deg
  have hdeg₀_pos : 0 < deg₀ := Place.deg_pos (Place.inf v₀)
  have hdeg₀_real_pos : 0 < (deg₀ : ℝ) := Nat.cast_pos.mpr hdeg₀_pos
  let r : ℝ := (Idele.moduleCharacter t) ^ ((deg₀ : ℝ)⁻¹)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos ht_pos _
  have hr_le1 : r ≤ 1 := Real.rpow_le_one ht_pos.le ht_le1 (inv_nonneg.mpr hdeg₀_real_pos.le)
  have hr_pow : r ^ deg₀ = Idele.moduleCharacter t := by
    rw [← Real.rpow_natCast r deg₀, ← Real.rpow_mul ht_pos.le,
      inv_mul_cancel₀ hdeg₀_real_pos.ne', Real.rpow_one]
  let a_unit : (Place.inf v₀).Completionˣ :=
    Units.map (algebraMap ℝ (Place.inf v₀).Completion).toMonoidHom (Units.mk0 r hr_pos.ne')
  have ha_val : (a_unit : (Place.inf v₀).Completion) =
      algebraMap ℝ (Place.inf v₀).Completion r := rfl
  have ha_norm : ‖(a_unit : (Place.inf v₀).Completion)‖ = r := by
    rw [ha_val, norm_algebraMap', Real.norm_of_nonneg hr_pos.le]
  have ha_mc : (Place.inf v₀).moduleCharacter (a_unit : (Place.inf v₀).Completion) =
      Idele.moduleCharacter t := by
    rw [Place.moduleCharacter_def, ha_norm, hr_pow]
  let U_t (v : Place K) : Set v.Completion :=
    if h : v = Place.inf v₀ then
      (h ▸ a_unit : v.Completionˣ) • U_open v
    else U_open v
  let B_t : Set (Adele K) := Adele.pi U_t
  have hUt_v₀ : U_t (Place.inf v₀) = a_unit • U_open (Place.inf v₀) := by
    simp [U_t]
  have hUt_img_v₀ : U_t (Place.inf v₀) =
      mulUnitHomeomorph a_unit '' U_open (Place.inf v₀) := by
    rw [hUt_v₀]
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y, hy, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y, hy, rfl⟩
  have hUt_sub : ∀ v : Place K, U_t v ⊆ U_open v := by
    intro v
    by_cases hv : v = Place.inf v₀
    · subst hv
      rw [hUt_v₀]
      rintro _ ⟨y, hy, rfl⟩
      dsimp only [U_open] at hy ⊢
      simp only [Place.isInf_inf, ↓reduceIte, Metric.mem_ball, dist_zero_right] at hy ⊢
      change ‖(a_unit : (Place.inf v₀).Completion) * y‖ < 1 / 2
      rw [norm_mul, ha_norm]
      calc r * ‖y‖ ≤ 1 * ‖y‖ := mul_le_mul_of_nonneg_right hr_le1 (norm_nonneg y)
        _ = ‖y‖ := one_mul _
        _ < 1 / 2 := hy
    · simp [U_t, hv]
  have hBt_sub : B_t ⊆ B₀ := by
    intro y hy
    rw [Adele.mem_pi] at hy ⊢
    exact fun v => hUt_sub v (hy v)
  have hBt_open : IsOpen B_t := by
    refine Adele.isOpen_pi (fun v => ?_) ?_
    · by_cases hv : v = Place.inf v₀
      · subst hv
        rw [hUt_img_v₀]
        exact (mulUnitHomeomorph a_unit).isOpenMap _ (hU_open_meas_and_lt_top _).1
      · simp only [U_t, hv, ↓reduceDIte]
        exact (hU_open_meas_and_lt_top v).1
    · filter_upwards [Place.eventually_not_isInf (K := K)] with v hv
      have hne : v ≠ Place.inf v₀ := fun h => hv (h ▸ Place.isInf_inf v₀)
      simp [U_t, U_open, hne, hv]
  have hBt_vol : (Adele.dx K).real B_t = Idele.moduleCharacter t * (Adele.dx K).real B₀ := by
    let g (v : Place K) : v.Completion → ℝ := (U_t v).indicator fun _ => 1
    have hUt_open_fin : ∀ v : Place K, IsOpen (U_t v) ∧ v.dx (U_t v) < ⊤ := by
      intro v
      refine ⟨?_, lt_of_le_of_lt (measure_mono (hUt_sub v)) (hU_open_meas_and_lt_top v).2⟩
      by_cases hv : v = Place.inf v₀
      · subst hv
        rw [hUt_img_v₀]
        exact (mulUnitHomeomorph a_unit).isOpenMap _ (hU_open_meas_and_lt_top _).1
      · simp only [U_t, hv, ↓reduceDIte]
        exact (hU_open_meas_and_lt_top v).1
    have hg_int : ∀ v : Place K, Integrable (g v) v.dx := fun v =>
      (integrableOn_const (hUt_open_fin v).2.ne).integrable_indicator
        (hUt_open_fin v).1.measurableSet
    have he : ∀ᶠ v : Place K in cofinite,
        MeasurableSet (v.subring : Set v.Completion) ∧
          v.dx (v.subring : Set v.Completion) = 1 ∧
          g v = (v.subring : Set v.Completion).indicator fun _ => 1 := by
      filter_upwards [Place.eventually_not_isInf (K := K),
        Place.eventually_dx_subring (K := K)] with v hv hdx
      have hne : v ≠ Place.inf v₀ := fun h => hv (h ▸ Place.isInf_inf v₀)
      refine ⟨(Place.isOpen_subring v).measurableSet, hdx, ?_⟩
      dsimp only [g, U_t, U_open]
      simp [hne, hv]
    obtain ⟨_, hG_val, -⟩ := (Adele.projective K).integral_basic g hg_int he
    have hG_eq : (fun x : Adele K => ∏ᶠ v : Place K, g v (x v)) =
        B_t.indicator fun _ => (1 : ℝ) := by
      funext x
      have hx_fin : Function.HasFiniteMulSupport (fun v : Place K => g v (x v)) := by
        filter_upwards [he, Adele.eventually_mem x] with v ⟨_, _, hgv⟩ hxv
        change g v (x v) = 1
        rw [hgv]
        exact Set.indicator_of_mem hxv _
      by_cases hx : x ∈ B_t
      · rw [Set.indicator_of_mem hx]
        have hx' := hx
        rw [Adele.mem_pi] at hx'
        have hall : ∀ v : Place K, g v (x v) = 1 := fun v =>
          Set.indicator_of_mem (hx' v) _
        simp [hall]
      · rw [Set.indicator_of_notMem hx]
        have hex : ∃ v : Place K, x v ∉ U_t v := by
          contrapose! hx
          rw [Adele.mem_pi]
          exact hx
        obtain ⟨v₁, hv₁⟩ := hex
        exact finprod_eq_zero (f := fun v => g v (x v)) v₁
          (Set.indicator_of_notMem hv₁ _) hx_fin
    rw [hG_eq] at hG_val
    have hBt_int_eq : (∫ x, B_t.indicator (fun _ => (1 : ℝ)) x ∂Adele.dx K) =
        (Adele.dx K).real B_t := by
      rw [integral_indicator hBt_open.measurableSet, setIntegral_const, smul_eq_mul, mul_one]
    have hB₀_int_eq : (∫ x, B₀.indicator (fun _ => (1 : ℝ)) x ∂Adele.dx K) =
        (Adele.dx K).real B₀ := by
      rw [integral_indicator hB_open.measurableSet, setIntegral_const, smul_eq_mul, mul_one]
    let f₀ (v : Place K) : ℝ := ∫ y, (U_open v).indicator (fun _ => (1 : ℝ)) y ∂v.dx
    let m (v : Place K) : ℝ := if v = Place.inf v₀ then Idele.moduleCharacter t else 1
    have hfactor : ∀ v : Place K, (∫ y, g v y ∂v.dx) = m v * f₀ v := by
      intro v
      by_cases hv : v = Place.inf v₀
      · subst hv
        have hm_eq : m (Place.inf v₀) = Idele.moduleCharacter t := by simp [m]
        have hg_int_v₀ :
            (∫ y, g (Place.inf v₀) y ∂(Place.inf v₀).dx) =
              ((Place.inf v₀).dx (a_unit • U_open (Place.inf v₀))).toReal := by
          dsimp only [g]
          rw [integral_indicator (hUt_open_fin (Place.inf v₀)).1.measurableSet,
            setIntegral_const, smul_eq_mul, mul_one, Measure.real, hUt_v₀]
        have hf₀_int_v₀ :
            f₀ (Place.inf v₀) = ((Place.inf v₀).dx (U_open (Place.inf v₀))).toReal := by
          dsimp only [f₀]
          rw [integral_indicator (hU_open_meas_and_lt_top (Place.inf v₀)).1.measurableSet,
            setIntegral_const, smul_eq_mul, mul_one, Measure.real]
        rw [hg_int_v₀, hm_eq, hf₀_int_v₀, Place.dx_smul, ha_mc, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal ht_pos.le]
      · dsimp only [g, f₀, m]
        simp [U_t, hv]
    have hm_fin : Function.HasFiniteMulSupport m := by
      refine (Set.finite_singleton (Place.inf v₀)).subset ?_
      intro v hv
      rw [Function.mem_mulSupport] at hv
      exact Set.mem_singleton_iff.mpr (by
        by_contra hne
        exact hv (by simp [m, hne]))
    have hf₀_fin : Function.HasFiniteMulSupport f₀ := by
      filter_upwards [Place.eventually_not_isInf (K := K),
        Place.eventually_dx_subring (K := K)] with v hv hdx
      change f₀ v = 1
      dsimp only [f₀, U_open]
      simp [hv, integral_indicator (Place.isOpen_subring v).measurableSet, Measure.real, hdx]
    rw [← hBt_int_eq, hG_val]
    simp_rw [hfactor]
    rw [finprod_mul_distrib hm_fin hf₀_fin, ← hB₀_prod_vol.2, hB₀_int_eq]
    have hm_prod : (∏ᶠ v : Place K, m v) = Idele.moduleCharacter t := by
      rw [finprod_eq_single m (Place.inf v₀)]
      · simp [m]
      · intro v hv
        simp [m, hv]
    rw [hm_prod]
  have hBt_vol_pos : 0 < (Adele.dx K).real B_t := by
    rw [hBt_vol]
    exact mul_pos ht_pos hvol_pos
  let U_tr (β : K) : Set (Adele K) :=
    (fun y => Idele.toAdele t * algebraMap K (Adele K) β + y) '' B_t
  have hU_pre : ∀ β : K, U_tr β =
      (fun z => -(Idele.toAdele t * algebraMap K (Adele K) β) + z) ⁻¹' B_t := by
    intro β
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa using hy
    · intro hz
      refine ⟨-(Idele.toAdele t * algebraMap K (Adele K) β) + z, hz, ?_⟩
      abel_nf
  have hU_meas : ∀ β : K, MeasurableSet (U_tr β) := fun β => by
    rw [hU_pre β]
    exact hBt_open.measurableSet.preimage (continuous_const.add continuous_id).measurable
  have hU_vol : ∀ β : K, (Adele.dx K).real (U_tr β) = (Adele.dx K).real B_t := by
    intro β
    rw [hU_pre β, Measure.real, Measure.real,
      measure_preimage_add (Adele.dx K) (-(Idele.toAdele t * algebraMap K (Adele K) β)) B_t]
  have hU_disj : Pairwise (fun β₁ β₂ : K => Disjoint (U_tr β₁) (U_tr β₂)) := by
    intro β₁ β₂ hne
    rw [Set.disjoint_left]
    intro z hz₁ hz₂
    rcases hz₁ with ⟨y₁, hy₁, rfl⟩
    rcases hz₂ with ⟨y₂, hy₂, heq⟩
    let δ : K := β₁ - β₂
    have hδ_ne : δ ≠ 0 := sub_ne_zero.mpr hne
    let δu : Kˣ := Units.mk0 δ hδ_ne
    let w : Idele K := t * Idele.diag δu
    have hw_mod : Idele.moduleCharacter w = Idele.moduleCharacter t := by
      rw [map_mul, Idele.moduleCharacter_diag, mul_one]
    have hw_adele : Idele.toAdele w = y₂ - y₁ := by
      have h1 : Idele.toAdele w = Idele.toAdele t * algebraMap K (Adele K) δ := by
        simp [w, map_mul, Idele.toAdele_diag, δu]
      rw [h1]
      dsimp only [δ]
      rw [map_sub, mul_sub]
      exact eq_sub_of_add_eq' (by linear_combination -heq)
    have hmc_v₀ : (Place.inf v₀).moduleCharacter ((w (Place.inf v₀) :
        (Place.inf v₀).Completionˣ) : (Place.inf v₀).Completion) <
        Idele.moduleCharacter t := by
      have hw_val : ((w (Place.inf v₀) : (Place.inf v₀).Completionˣ) :
          (Place.inf v₀).Completion) = y₂ (Place.inf v₀) - y₁ (Place.inf v₀) := by
        change (Idele.toAdele w) (Place.inf v₀) = _
        rw [hw_adele]
        rfl
      have hy_norm : ∀ y ∈ B_t, ‖y (Place.inf v₀)‖ < r / 2 := by
        intro y hy
        have hy' := hy
        rw [Adele.mem_pi] at hy'
        have hyv := hy' (Place.inf v₀)
        rw [hUt_v₀] at hyv
        rcases hyv with ⟨u, hu, hEq⟩
        dsimp only [U_open] at hu
        simp only [Place.isInf_inf, ↓reduceIte, Metric.mem_ball, dist_zero_right] at hu
        rw [← hEq]
        change ‖(a_unit : (Place.inf v₀).Completion) * u‖ < r / 2
        rw [norm_mul, ha_norm]
        nlinarith [hr_pos]
      have hdiff_lt : ‖y₂ (Place.inf v₀) - y₁ (Place.inf v₀)‖ < r := by
        calc ‖y₂ (Place.inf v₀) - y₁ (Place.inf v₀)‖
            ≤ ‖y₂ (Place.inf v₀)‖ + ‖y₁ (Place.inf v₀)‖ := norm_sub_le _ _
          _ < r / 2 + r / 2 := add_lt_add (hy_norm y₂ hy₂) (hy_norm y₁ hy₁)
          _ = r := add_halves r
      rw [hw_val, Place.moduleCharacter_def, ← hr_pow]
      exact pow_lt_pow_left₀ hdiff_lt (norm_nonneg _) hdeg₀_pos.ne'
    have hmc_le1 : ∀ v : Place K, v ≠ Place.inf v₀ →
        v.moduleCharacter ((w v : v.Completionˣ) : v.Completion) ≤ 1 := by
      intro v _hv_ne
      have hw_val : ((w v : v.Completionˣ) : v.Completion) = y₂ v - y₁ v := by
        change (Idele.toAdele w) v = _
        rw [hw_adele]
        rfl
      rw [hw_val]
      apply Place.mc_le_one v
      have hy₁' := hBt_sub hy₁
      have hy₂' := hBt_sub hy₂
      rw [Adele.mem_pi] at hy₁' hy₂'
      have hy₁v := hy₁' v
      have hy₂v := hy₂' v
      dsimp only [U_open] at hy₁v hy₂v
      by_cases hinf : v.IsInf
      · simp only [hinf, ↓reduceIte, Metric.mem_ball, dist_zero_right] at hy₁v hy₂v
        calc ‖y₂ v - y₁ v‖ ≤ ‖y₂ v‖ + ‖y₁ v‖ := norm_sub_le _ _
          _ ≤ 1 := by linarith
      · cases v with
        | inf w' => exact absurd (Place.isInf_inf w') hinf
        | fin w' =>
          simp only [Place.not_isInf_fin, ↓reduceIte] at hy₁v hy₂v
          exact (Place.mem_subring_fin w' _).mp ((Place.fin w').subring.sub_mem hy₂v hy₁v)
    have hfin_w := Idele.finite_moduleCharacter w
    let S : Finset (Place K) := insert (Place.inf v₀) hfin_w.toFinset
    have hw_sub : Function.mulSupport
        (fun v : Place K => v.moduleCharacter ((w v : v.Completionˣ) : v.Completion)) ⊆
          (S : Set (Place K)) :=
      fun v hv => Finset.mem_coe.mpr (Finset.mem_insert_of_mem (hfin_w.mem_toFinset.mpr hv))
    have hprod_lt : Idele.moduleCharacter w < Idele.moduleCharacter t := by
      rw [Idele.moduleCharacter_def w, finprod_eq_prod_of_mulSupport_subset _ hw_sub,
        ← Finset.mul_prod_erase S _ (Finset.mem_insert_self (Place.inf v₀) _)]
      have hrest_le1 :
          (∏ v ∈ S.erase (Place.inf v₀),
            v.moduleCharacter ((w v : v.Completionˣ) : v.Completion)) ≤ 1 :=
        prod_le_one_real_rs (S.erase (Place.inf v₀))
          (fun v _ => Place.moduleCharacter_nonneg v _)
          fun v hv => hmc_le1 v (Finset.ne_of_mem_erase hv)
      calc (Place.inf v₀).moduleCharacter ((w (Place.inf v₀) :
              (Place.inf v₀).Completionˣ) : (Place.inf v₀).Completion) *
            (∏ v ∈ S.erase (Place.inf v₀),
              v.moduleCharacter ((w v : v.Completionˣ) : v.Completion))
          ≤ (Place.inf v₀).moduleCharacter ((w (Place.inf v₀) :
              (Place.inf v₀).Completionˣ) : (Place.inf v₀).Completion) * 1 :=
            mul_le_mul_of_nonneg_left hrest_le1 (Place.moduleCharacter_nonneg _ _)
        _ = (Place.inf v₀).moduleCharacter ((w (Place.inf v₀) :
              (Place.inf v₀).Completionˣ) : (Place.inf v₀).Completion) := mul_one _
        _ < Idele.moduleCharacter t := hmc_v₀
    exact (ne_of_lt hprod_lt) hw_mod
  have hfin_sum : ∀ F : Finset K,
      (∑ β ∈ F, (Idele.toAdele t * algebraMap K (Adele K) β).decay) ≤
        K₁ * (Idele.moduleCharacter t)⁻¹ := by
    intro F
    have hstep : ∀ β ∈ F,
        (Adele.dx K).real B_t * (Idele.toAdele t * algebraMap K (Adele K) β).decay ≤
          C₁ ^ 3 * ∫ z in U_tr β, z.decay ∂Adele.dx K := by
      intro β _
      have hpt : ∀ z ∈ U_tr β,
          (Idele.toAdele t * algebraMap K (Adele K) β).decay ≤ C₁ ^ 3 * z.decay := by
        rintro z ⟨y, hy, rfl⟩
        exact hdec_lower _ y (hBt_sub hy)
      have hint_U : IntegrableOn Adele.decay (U_tr β) (Adele.dx K) :=
        (Adele.integrable_decay (K := K)).integrableOn
      have hconst_int : IntegrableOn
          (fun _ : Adele K => (Idele.toAdele t * algebraMap K (Adele K) β).decay)
          (U_tr β) (Adele.dx K) := by
        refine integrableOn_const ?_
        have hlt : (Adele.dx K) (U_tr β) < ⊤ := by
          rw [hU_pre β, measure_preimage_add]
          exact lt_of_le_of_lt (measure_mono hBt_sub) hμ_lt_top
        exact hlt.ne
      have hint_le := setIntegral_mono_on hconst_int (hint_U.const_mul (C₁ ^ 3))
        (hU_meas β) hpt
      rw [setIntegral_const, smul_eq_mul, hU_vol β, integral_const_mul] at hint_le
      exact hint_le
    have hsum_U :
        (∑ β ∈ F, ∫ z in U_tr β, z.decay ∂Adele.dx K) ≤ I_dec := by
      rw [← integral_biUnion_finset F (fun β _ => hU_meas β)
        (fun β₁ _ β₂ _ hne => hU_disj hne)
        (fun β _ => (Adele.integrable_decay (K := K)).integrableOn)]
      exact setIntegral_le_integral (Adele.integrable_decay (K := K))
        (.of_forall fun z => Adele.decay_nonneg z)
    have hmul_sum :
        (Adele.dx K).real B_t *
          (∑ β ∈ F, (Idele.toAdele t * algebraMap K (Adele K) β).decay) ≤
          C₁ ^ 3 * I_dec := by
      rw [Finset.mul_sum]
      calc (∑ β ∈ F, (Adele.dx K).real B_t *
              (Idele.toAdele t * algebraMap K (Adele K) β).decay)
          ≤ ∑ β ∈ F, C₁ ^ 3 * ∫ z in U_tr β, z.decay ∂Adele.dx K :=
            Finset.sum_le_sum hstep
        _ = C₁ ^ 3 * ∑ β ∈ F, ∫ z in U_tr β, z.decay ∂Adele.dx K :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ C₁ ^ 3 * I_dec :=
            mul_le_mul_of_nonneg_left hsum_U
              (pow_nonneg (le_trans zero_le_one (le_max_right _ _)) 3)
    have hdiv := (le_div_iff₀' hBt_vol_pos).mpr hmul_sum
    calc (∑ β ∈ F, (Idele.toAdele t * algebraMap K (Adele K) β).decay)
        ≤ (C₁ ^ 3 * I_dec) / (Adele.dx K).real B_t := hdiv
      _ = K₁ * (Idele.moduleCharacter t)⁻¹ := by
          rw [hBt_vol]
          dsimp only [K₁]
          ring
  have hsum : Summable (fun β : K => (Idele.toAdele t * algebraMap K (Adele K) β).decay) :=
    summable_of_sum_le (fun _ => Adele.decay_nonneg _) hfin_sum
  exact ⟨hsum, hsum.tsum_le_of_sum_le hfin_sum⟩

private theorem fin_pi_decay_finset_sum_le {K : Type*} [Field K] [NumberField K]
    {d : K → ℝ} (hd_nn : ∀ β : K, 0 ≤ d β) {B : ℝ} (hB_nn : 0 ≤ B)
    (hsum : Summable d) (htsum : (∑' β : K, d β) ≤ B) :
    ∀ (m : ℕ) (F : Finset (Fin m → K)),
      (∑ ξ ∈ F, ∏ i : Fin m, d (ξ i)) ≤ B ^ m := by
  intro m
  induction m with
  | zero =>
    intro F
    rw [pow_zero]
    have hcard : F.card ≤ 1 := le_trans (Finset.card_le_univ F) (by simp)
    calc ∑ ξ ∈ F, ∏ i : Fin 0, d (ξ i)
        = ∑ _ξ ∈ F, (1 : ℝ) := by simp
      _ = (F.card : ℝ) := by simp
      _ ≤ 1 := by exact_mod_cast hcard
  | succ k ih =>
    intro F
    let S₀ : Finset K := F.image (fun ξ => ξ 0)
    let S_tail : Finset (Fin k → K) := F.image Fin.tail
    let emb : (K × (Fin k → K)) ↪ (Fin (k + 1) → K) :=
      ⟨fun p => Fin.cons p.1 p.2, fun p₁ p₂ h => Prod.ext
        (by simpa using congrFun h 0)
        (funext fun i => by simpa using congrFun h i.succ)⟩
    have hsub : F ⊆ (S₀ ×ˢ S_tail).map emb := by
      intro ξ hξ
      rw [Finset.mem_map]
      refine ⟨(ξ 0, Fin.tail ξ), Finset.mem_product.mpr ⟨?_, ?_⟩, Fin.cons_self_tail ξ⟩
      · exact Finset.mem_image_of_mem (fun η : Fin (k + 1) → K => η 0) hξ
      · exact Finset.mem_image_of_mem (Fin.tail : (Fin (k + 1) → K) → (Fin k → K)) hξ
    calc ∑ ξ ∈ F, ∏ i : Fin (k + 1), d (ξ i)
        ≤ ∑ ξ ∈ (S₀ ×ˢ S_tail).map emb, ∏ i : Fin (k + 1), d (ξ i) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
            Finset.prod_nonneg fun _ _ => hd_nn _
      _ = (∑ a ∈ S₀, d a) * (∑ η ∈ S_tail, ∏ i : Fin k, d (η i)) := by
          rw [Finset.sum_map, Finset.sum_product]
          have hcons : ∀ (a : K) (η : Fin k → K),
              (∏ i : Fin (k + 1), d (emb (a, η) i)) = d a * ∏ i : Fin k, d (η i) := by
            intro a η
            rw [Fin.prod_univ_succ]
            rfl
          simp_rw [hcons, ← Finset.mul_sum]
          rw [← Finset.sum_mul]
      _ ≤ B * B ^ k := by
          refine mul_le_mul ?_ (ih S_tail)
            (Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => hd_nn _) hB_nn
          exact le_trans (hsum.sum_le_tsum S₀ fun _ _ => hd_nn _) htsum
      _ = B ^ (k + 1) := (pow_succ' _ _).symm

/-- Uniform absolute row-series rapid decay for `1 ≤ |t|_{𝔸_K}` across all `g : AdelicGL n K`:
for every `Φ ∈ SchwartzBruhat (Fin n) K` and `M : ℕ`, there exists `C ≥ 0` such that
`∑' ξ : {x : Fin n → K // x ≠ 0}, ‖Φ (rowScaleRight t g (diagVec (Fin n) K ξ.1))‖ ≤ C * (adelicGLHeight g) ^ (n * (M + 3)) * |t|^{-M}`
whenever `1 ≤ |t|_{𝔸_K}`. -/
theorem tsum_norm_rowScaleRight_ge_one_le {n : ℕ} {K : Type*} [Field K] [NumberField K]
    {Φ : (Fin n → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin n) K) (M : ℕ) :
    ∃ C ≥ 0, ∀ (g : AdelicGL n K) (t : Idele K), 1 ≤ Idele.moduleCharacter t →
      (Summable fun ξ : {x : Fin n → K // x ≠ 0} =>
        ‖Φ (rowScaleRight t g (diagVec (Fin n) K ξ.1))‖) ∧
      (∑' ξ : {x : Fin n → K // x ≠ 0},
        ‖Φ (rowScaleRight t g (diagVec (Fin n) K ξ.1))‖) ≤
        C * (adelicGLHeight g) ^ (n * (M + 3)) * ((Idele.moduleCharacter t) ^ M)⁻¹ := by
  obtain ⟨C₀, hC₀_nn, hΦ_bd⟩ := schwartzBruhat_rowScaleRight_uniform_height_bound hΦ (M + 3)
  obtain ⟨K₀, hK₀_nn, hdecay_bd⟩ := tsum_adele_decay_idele_le K
  refine ⟨C₀ * K₀ ^ n, mul_nonneg hC₀_nn (pow_nonneg hK₀_nn n), fun g t ht => ?_⟩
  obtain ⟨hsum_d, htsum_d⟩ := hdecay_bd t ht
  let H_fac : ℝ := C₀ * (adelicGLHeight g) ^ (n * (M + 3)) * ((Idele.moduleCharacter t) ^ M)⁻¹
  have hH_nn : 0 ≤ H_fac := by
    dsimp only [H_fac]
    exact mul_nonneg (mul_nonneg hC₀_nn (pow_nonneg (adelicGLHeight_pos g).le _))
      (inv_nonneg.mpr (pow_pos (Idele.moduleCharacter_pos t) M).le)
  have hterm_bd : ∀ ξ : {x : Fin n → K // x ≠ 0},
      ‖Φ (rowScaleRight t g (diagVec (Fin n) K ξ.1))‖ ≤
        H_fac * ∏ i : Fin n, (Idele.toAdele t * algebraMap K (Adele K) (ξ.1 i)).decay := by
    intro ξ
    rw [rowScaleRight_decomp]
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp ξ.2
    let y : Fin n → Adele K := rowScaleRight t 1 (diagVec (Fin n) K ξ.1)
    have hy_eq : ∀ i : Fin n, y i = Idele.toAdele t * algebraMap K (Adele K) (ξ.1 i) := by
      intro i
      simp [y, rowScaleRight, diagVec, Matrix.vecMul, dotProduct, Matrix.one_apply]
    have hi₀_h : Idele.moduleCharacter t ≤ (y i₀).height := by
      rw [hy_eq i₀]
      let γ : Kˣ := Units.mk0 (ξ.1 i₀) hi₀
      have h1 : Idele.toAdele t * algebraMap K (Adele K) (ξ.1 i₀) =
          Idele.toAdele (t * Idele.diag γ) := by
        rw [map_mul, Idele.toAdele_diag]
        rfl
      rw [h1]
      have h2 := moduleCharacter_le_height_toAdele (t * Idele.diag γ)
      rwa [map_mul, Idele.moduleCharacter_diag, mul_one] at h2
    have hpow_prod :
        ((Idele.moduleCharacter t) ^ M * ∏ i : Fin n, (y i).height ^ 3) ≤
          ∏ i : Fin n, (y i).height ^ (M + 3) := by
      have hsplit : (∏ i : Fin n, (y i).height ^ (M + 3)) =
          (∏ i : Fin n, (y i).height ^ M) * (∏ i : Fin n, (y i).height ^ 3) := by
        simp_rw [pow_add]
        exact Finset.prod_mul_distrib
      rw [hsplit]
      refine mul_le_mul_of_nonneg_right ?_
        (Finset.prod_nonneg fun i _ => pow_nonneg (Adele.height_pos (y i)).le 3)
      have hsingle : (y i₀).height ^ M ≤ ∏ i : Fin n, (y i).height ^ M :=
        single_le_prod_real_rs Finset.univ
          (fun i _ => one_le_pow₀ (Adele.one_le_height (y i)))
          (Finset.mem_univ i₀)
      exact le_trans (pow_le_pow_left₀ (Idele.moduleCharacter_pos t).le hi₀_h M) hsingle
    have hmain := le_trans
      (mul_le_mul_of_nonneg_right hpow_prod (norm_nonneg (Φ (rowScaleRight 1 g y))))
      (hΦ_bd g y)
    have hpos_t : 0 < (Idele.moduleCharacter t) ^ M :=
      pow_pos (Idele.moduleCharacter_pos t) M
    have hpos_h : 0 < ∏ i : Fin n, (y i).height ^ 3 :=
      Finset.prod_pos fun i _ => pow_pos (Adele.height_pos (y i)) 3
    have hdecay_prod : (∏ i : Fin n, (Idele.toAdele t * algebraMap K (Adele K) (ξ.1 i)).decay) =
        (∏ i : Fin n, (y i).height ^ 3)⁻¹ := by
      simp_rw [← hy_eq, Adele.decay, Finset.prod_inv_distrib]
    rw [hdecay_prod]
    exact (le_mul_inv_iff₀ hpos_h).mpr
      ((le_mul_inv_iff₀ hpos_t).mpr (by linarith [hmain]))
  let d (β : K) : ℝ := (Idele.toAdele t * algebraMap K (Adele K) β).decay
  have hfin_pi := fin_pi_decay_finset_sum_le (fun _ => Adele.decay_nonneg _) hK₀_nn hsum_d htsum_d n
  have hfin_sub : ∀ F : Finset {x : Fin n → K // x ≠ 0},
      (∑ ξ ∈ F, ∏ i : Fin n, d (ξ.1 i)) ≤ K₀ ^ n := by
    intro F
    let emb_sub : {x : Fin n → K // x ≠ 0} ↪ (Fin n → K) := ⟨Subtype.val, Subtype.val_injective⟩
    have heq : (∑ ξ ∈ F, ∏ i : Fin n, d (ξ.1 i)) =
        ∑ ξ ∈ F.map emb_sub, ∏ i : Fin n, d (ξ i) := by
      rw [Finset.sum_map]
      rfl
    rw [heq]
    exact hfin_pi (F.map emb_sub)
  have hsum_sub : Summable (fun ξ : {x : Fin n → K // x ≠ 0} => ∏ i : Fin n, d (ξ.1 i)) :=
    summable_of_sum_le (fun _ => Finset.prod_nonneg fun _ _ => Adele.decay_nonneg _) hfin_sub
  have hsub_le : (∑' ξ : {x : Fin n → K // x ≠ 0}, ∏ i : Fin n, d (ξ.1 i)) ≤ K₀ ^ n :=
    hsum_sub.tsum_le_of_sum_le hfin_sub
  have hsum_norm : Summable (fun ξ : {x : Fin n → K // x ≠ 0} =>
      ‖Φ (rowScaleRight t g (diagVec (Fin n) K ξ.1))‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_bd (hsum_sub.mul_left H_fac)
  refine ⟨hsum_norm, ?_⟩
  calc (∑' ξ : {x : Fin n → K // x ≠ 0},
          ‖Φ (rowScaleRight t g (diagVec (Fin n) K ξ.1))‖)
      ≤ ∑' ξ : {x : Fin n → K // x ≠ 0}, H_fac * ∏ i : Fin n, d (ξ.1 i) :=
        hsum_norm.tsum_le_tsum hterm_bd (hsum_sub.mul_left H_fac)
    _ = H_fac * ∑' ξ : {x : Fin n → K // x ≠ 0}, ∏ i : Fin n, d (ξ.1 i) := tsum_mul_left
    _ ≤ H_fac * K₀ ^ n := mul_le_mul_of_nonneg_left hsub_le hH_nn
    _ = (C₀ * K₀ ^ n) * (adelicGLHeight g) ^ (n * (M + 3)) *
          ((Idele.moduleCharacter t) ^ M)⁻¹ := by dsimp only [H_fac]; ring

/-- Uniform `mirabolicTheta` rapid decay for `1 ≤ |t|_{𝔸_K}` across all `g : AdelicGL n K`. -/
theorem mirabolicTheta_uniform_rapid_decay_ge_one {n : ℕ} {K : Type*} [Field K] [NumberField K]
    {Φ : (Fin n → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin n) K) (M : ℕ) :
    ∃ C ≥ 0, ∀ (g : AdelicGL n K) (t : Idele K), 1 ≤ Idele.moduleCharacter t →
      ‖mirabolicTheta Φ g t‖ ≤
        C * (adelicGLHeight g) ^ (n * (M + 3)) * ((Idele.moduleCharacter t) ^ M)⁻¹ := by
  obtain ⟨C, hC_nn, hbd⟩ := tsum_norm_rowScaleRight_ge_one_le hΦ M
  refine ⟨C, hC_nn, fun g t ht => ?_⟩
  obtain ⟨hsum, htsum⟩ := hbd g t ht
  unfold mirabolicTheta
  exact (norm_tsum_le_tsum_norm hsum).trans htsum

/-- Uniform absolute row-series polynomial bound for `|t|_{𝔸_K} ≤ 1` across all `g : AdelicGL n K`:
there exists `C ≥ 0` such that
`∑' ξ : {x : Fin n → K // x ≠ 0}, ‖Φ (rowScaleRight t g (diagVec (Fin n) K ξ.1))‖ ≤ C * (adelicGLHeight g) ^ (3 * n) * |t|^{-n}`
whenever `|t|_{𝔸_K} ≤ 1`. -/
theorem tsum_norm_rowScaleRight_le_one_le {n : ℕ} {K : Type*} [Field K] [NumberField K]
    {Φ : (Fin n → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin n) K) :
    ∃ C ≥ 0, ∀ (g : AdelicGL n K) (t : Idele K), Idele.moduleCharacter t ≤ 1 →
      (Summable fun ξ : {x : Fin n → K // x ≠ 0} =>
        ‖Φ (rowScaleRight t g (diagVec (Fin n) K ξ.1))‖) ∧
      (∑' ξ : {x : Fin n → K // x ≠ 0},
        ‖Φ (rowScaleRight t g (diagVec (Fin n) K ξ.1))‖) ≤
        C * (adelicGLHeight g) ^ (3 * n) * ((Idele.moduleCharacter t) ^ n)⁻¹ := by
  obtain ⟨C₀, hC₀_nn, hΦ_bd⟩ := schwartzBruhat_rowScaleRight_uniform_height_bound hΦ 3
  obtain ⟨K₁, hK₁_nn, hdecay_bd⟩ := tsum_adele_decay_idele_small_le K
  refine ⟨C₀ * K₁ ^ n, mul_nonneg hC₀_nn (pow_nonneg hK₁_nn n), fun g t ht => ?_⟩
  obtain ⟨hsum_d, htsum_d⟩ := hdecay_bd t ht
  have ht_pos : 0 < Idele.moduleCharacter t := Idele.moduleCharacter_pos t
  let H_fac : ℝ := C₀ * (adelicGLHeight g) ^ (3 * n)
  have hH_nn : 0 ≤ H_fac :=
    mul_nonneg hC₀_nn (pow_nonneg (adelicGLHeight_pos g).le _)
  have hterm_bd : ∀ ξ : {x : Fin n → K // x ≠ 0},
      ‖Φ (rowScaleRight t g (diagVec (Fin n) K ξ.1))‖ ≤
        H_fac * ∏ i : Fin n, (Idele.toAdele t * algebraMap K (Adele K) (ξ.1 i)).decay := by
    intro ξ
    rw [rowScaleRight_decomp]
    let y : Fin n → Adele K := rowScaleRight t 1 (diagVec (Fin n) K ξ.1)
    have hy_eq : ∀ i : Fin n, y i = Idele.toAdele t * algebraMap K (Adele K) (ξ.1 i) := by
      intro i
      simp [y, rowScaleRight, diagVec, Matrix.vecMul, dotProduct, Matrix.one_apply]
    have hmain : (∏ i : Fin n, (y i).height ^ 3) * ‖Φ (rowScaleRight 1 g y)‖ ≤ H_fac := by
      have h1 := hΦ_bd g y
      rwa [mul_comm n 3] at h1
    have hpos_h : 0 < ∏ i : Fin n, (y i).height ^ 3 :=
      Finset.prod_pos fun i _ => pow_pos (Adele.height_pos (y i)) 3
    have hdecay_prod : (∏ i : Fin n, (Idele.toAdele t * algebraMap K (Adele K) (ξ.1 i)).decay) =
        (∏ i : Fin n, (y i).height ^ 3)⁻¹ := by
      simp_rw [← hy_eq, Adele.decay, Finset.prod_inv_distrib]
    rw [hdecay_prod]
    exact (le_mul_inv_iff₀ hpos_h).mpr (by linarith [hmain])
  let B : ℝ := K₁ * (Idele.moduleCharacter t)⁻¹
  have hB_nn : 0 ≤ B := mul_nonneg hK₁_nn (inv_nonneg.mpr ht_pos.le)
  let d (β : K) : ℝ := (Idele.toAdele t * algebraMap K (Adele K) β).decay
  have hfin_pi := fin_pi_decay_finset_sum_le (fun _ => Adele.decay_nonneg _) hB_nn hsum_d htsum_d n
  have hfin_sub : ∀ F : Finset {x : Fin n → K // x ≠ 0},
      (∑ ξ ∈ F, ∏ i : Fin n, d (ξ.1 i)) ≤ B ^ n := by
    intro F
    let emb_sub : {x : Fin n → K // x ≠ 0} ↪ (Fin n → K) := ⟨Subtype.val, Subtype.val_injective⟩
    have heq : (∑ ξ ∈ F, ∏ i : Fin n, d (ξ.1 i)) =
        ∑ ξ ∈ F.map emb_sub, ∏ i : Fin n, d (ξ i) := by
      rw [Finset.sum_map]
      rfl
    rw [heq]
    exact hfin_pi (F.map emb_sub)
  have hsum_sub : Summable (fun ξ : {x : Fin n → K // x ≠ 0} => ∏ i : Fin n, d (ξ.1 i)) :=
    summable_of_sum_le (fun _ => Finset.prod_nonneg fun _ _ => Adele.decay_nonneg _) hfin_sub
  have hsub_le : (∑' ξ : {x : Fin n → K // x ≠ 0}, ∏ i : Fin n, d (ξ.1 i)) ≤ B ^ n :=
    hsum_sub.tsum_le_of_sum_le hfin_sub
  have hsum_norm : Summable (fun ξ : {x : Fin n → K // x ≠ 0} =>
      ‖Φ (rowScaleRight t g (diagVec (Fin n) K ξ.1))‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_bd (hsum_sub.mul_left H_fac)
  refine ⟨hsum_norm, ?_⟩
  calc (∑' ξ : {x : Fin n → K // x ≠ 0},
          ‖Φ (rowScaleRight t g (diagVec (Fin n) K ξ.1))‖)
      ≤ ∑' ξ : {x : Fin n → K // x ≠ 0}, H_fac * ∏ i : Fin n, d (ξ.1 i) :=
        hsum_norm.tsum_le_tsum hterm_bd (hsum_sub.mul_left H_fac)
    _ = H_fac * ∑' ξ : {x : Fin n → K // x ≠ 0}, ∏ i : Fin n, d (ξ.1 i) := tsum_mul_left
    _ ≤ H_fac * B ^ n := mul_le_mul_of_nonneg_left hsub_le hH_nn
    _ = (C₀ * K₁ ^ n) * (adelicGLHeight g) ^ (3 * n) *
          ((Idele.moduleCharacter t) ^ n)⁻¹ := by
        dsimp only [H_fac, B]
        rw [mul_pow, inv_pow]
        ring

/-- Uniform `mirabolicTheta` bound for `|t|_{𝔸_K} ≤ 1` across all `g : AdelicGL n K`. -/
theorem mirabolicTheta_uniform_bound_le_one {n : ℕ} {K : Type*} [Field K] [NumberField K]
    {Φ : (Fin n → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin n) K) :
    ∃ C ≥ 0, ∀ (g : AdelicGL n K) (t : Idele K), Idele.moduleCharacter t ≤ 1 →
      ‖mirabolicTheta Φ g t‖ ≤
        C * (adelicGLHeight g) ^ (3 * n) * ((Idele.moduleCharacter t) ^ n)⁻¹ := by
  obtain ⟨C, hC_nn, hbd⟩ := tsum_norm_rowScaleRight_le_one_le hΦ
  refine ⟨C, hC_nn, fun g t ht => ?_⟩
  obtain ⟨hsum, htsum⟩ := hbd g t ht
  unfold mirabolicTheta
  exact (norm_tsum_le_tsum_norm hsum).trans htsum

/-- Uniform rapid decay of `mirabolicCentered n (mirabolicTheta Ψ h) b u` on the entire half-space
`1 ≤ |u|_{𝔸_K}` across all `h : AdelicGL n K`. -/
theorem mirabolicCentered_uniform_decay_ge_one {n : ℕ} {K : Type*} [Field K] [NumberField K]
    {Ψ : (Fin n → Adele K) → ℂ} (hΨ : Ψ ∈ SchwartzBruhat (Fin n) K)
    (b : Idele K) (M : ℕ) :
    ∃ C ≥ 0, ∀ (h : AdelicGL n K) (u : Idele K), 1 ≤ Idele.moduleCharacter u →
      ‖mirabolicCentered n (mirabolicTheta Ψ h) b u‖ ≤
        C * (adelicGLHeight h) ^ (n * (M + 3)) * ((Idele.moduleCharacter u) ^ M)⁻¹ := by
  obtain ⟨C_ge, hC_ge_nn, hbd_ge⟩ := mirabolicTheta_uniform_rapid_decay_ge_one hΨ M
  obtain ⟨C_le, hC_le_nn, hbd_le⟩ := mirabolicTheta_uniform_bound_le_one hΨ
  let hb : ℝ := Idele.moduleCharacter b
  have hb_pos : 0 < hb := Idele.moduleCharacter_pos b
  let C_shift (k : ℕ) : ℝ := C_ge * ((hb ^ k) ^ M)⁻¹ + C_le * ((hb ^ k) ^ (n + M))⁻¹
  have hshift_bd : ∀ (k : ℕ) (h : AdelicGL n K) (u : Idele K), 1 ≤ Idele.moduleCharacter u →
      ‖mirabolicTheta Ψ h (b ^ k * u)‖ ≤
        C_shift k * (adelicGLHeight h) ^ (n * (M + 3)) *
          ((Idele.moduleCharacter u) ^ M)⁻¹ := by
    intro k h u hu1
    have hu_pos : 0 < Idele.moduleCharacter u := Idele.moduleCharacter_pos u
    have hmc : Idele.moduleCharacter (b ^ k * u) = hb ^ k * Idele.moduleCharacter u := by
      rw [map_mul, map_pow]
    have hH_le : (adelicGLHeight h) ^ (3 * n) ≤ (adelicGLHeight h) ^ (n * (M + 3)) := by
      refine pow_le_pow_right₀ (one_le_adelicGLHeight h) ?_
      rw [mul_comm 3 n]
      exact Nat.mul_le_mul_left n (by omega)
    rcases le_or_gt 1 (Idele.moduleCharacter (b ^ k * u)) with hge | hlt
    · have h1 := hbd_ge h (b ^ k * u) hge
      rw [hmc, mul_pow, mul_inv] at h1
      have hC_le : C_ge * ((hb ^ k) ^ M)⁻¹ ≤ C_shift k := by
        dsimp only [C_shift]
        have : 0 ≤ C_le * ((hb ^ k) ^ (n + M))⁻¹ :=
          mul_nonneg hC_le_nn (inv_nonneg.mpr (pow_pos (pow_pos hb_pos k) _).le)
        linarith
      calc ‖mirabolicTheta Ψ h (b ^ k * u)‖
          ≤ (C_ge * ((hb ^ k) ^ M)⁻¹) * (adelicGLHeight h) ^ (n * (M + 3)) *
              ((Idele.moduleCharacter u) ^ M)⁻¹ := by linarith [h1]
        _ ≤ C_shift k * (adelicGLHeight h) ^ (n * (M + 3)) *
              ((Idele.moduleCharacter u) ^ M)⁻¹ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hC_le (pow_nonneg (adelicGLHeight_pos h).le _))
              (inv_nonneg.mpr (pow_pos hu_pos M).le)
    · have h1 := hbd_le h (b ^ k * u) hlt.le
      rw [hmc] at hlt h1
      have hprod_M : (hb ^ k) ^ M * (Idele.moduleCharacter u) ^ M ≤ 1 := by
        rw [← mul_pow]
        exact pow_le_one₀ (mul_nonneg (pow_pos hb_pos k).le hu_pos.le) hlt.le
      have h_um' : 1 ≤ ((hb ^ k) ^ M)⁻¹ * ((Idele.moduleCharacter u) ^ M)⁻¹ := by
        have hpos_prod : 0 < (hb ^ k) ^ M * (Idele.moduleCharacter u) ^ M :=
          mul_pos (pow_pos (pow_pos hb_pos k) M) (pow_pos hu_pos M)
        rw [← mul_inv]
        exact (one_le_inv₀ hpos_prod).mpr hprod_M
      have hpow_cmp : ((hb ^ k * Idele.moduleCharacter u) ^ n)⁻¹ ≤
          ((hb ^ k) ^ (n + M))⁻¹ * ((Idele.moduleCharacter u) ^ M)⁻¹ := by
        rw [mul_pow, mul_inv, pow_add, mul_inv, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (pow_pos (pow_pos hb_pos k) n).le)
        have h_u_inv_le1 : ((Idele.moduleCharacter u) ^ n)⁻¹ ≤ 1 :=
          inv_le_one_of_one_le₀ (one_le_pow₀ hu1)
        exact h_u_inv_le1.trans h_um'
      have hC_le : C_le * ((hb ^ k) ^ (n + M))⁻¹ ≤ C_shift k := by
        dsimp only [C_shift]
        have : 0 ≤ C_ge * ((hb ^ k) ^ M)⁻¹ :=
          mul_nonneg hC_ge_nn (inv_nonneg.mpr (pow_pos (pow_pos hb_pos k) M).le)
        linarith
      calc ‖mirabolicTheta Ψ h (b ^ k * u)‖
          ≤ C_le * (adelicGLHeight h) ^ (3 * n) *
              ((hb ^ k * Idele.moduleCharacter u) ^ n)⁻¹ := h1
        _ ≤ C_le * (adelicGLHeight h) ^ (n * (M + 3)) *
              (((hb ^ k) ^ (n + M))⁻¹ * ((Idele.moduleCharacter u) ^ M)⁻¹) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hH_le hC_le_nn) hpow_cmp
              (inv_nonneg.mpr (pow_pos (mul_pos (pow_pos hb_pos k) hu_pos) n).le)
              (mul_nonneg hC_le_nn (pow_nonneg (adelicGLHeight_pos h).le _))
        _ = (C_le * ((hb ^ k) ^ (n + M))⁻¹) * (adelicGLHeight h) ^ (n * (M + 3)) *
              ((Idele.moduleCharacter u) ^ M)⁻¹ := by ring
        _ ≤ C_shift k * (adelicGLHeight h) ^ (n * (M + 3)) *
              ((Idele.moduleCharacter u) ^ M)⁻¹ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hC_le (pow_nonneg (adelicGLHeight_pos h).le _))
              (inv_nonneg.mpr (pow_pos hu_pos M).le)
  let C_tot : ℝ := C_shift 0 + (1 + hb ^ n) * C_shift 1 + hb ^ n * C_shift 2
  refine ⟨C_tot, ?_, fun h u hu1 => ?_⟩
  · have hcs : ∀ k : ℕ, 0 ≤ C_shift k := fun k =>
      add_nonneg
        (mul_nonneg hC_ge_nn (inv_nonneg.mpr (pow_pos (pow_pos hb_pos k) M).le))
        (mul_nonneg hC_le_nn (inv_nonneg.mpr (pow_pos (pow_pos hb_pos k) _).le))
    have := hcs 0; have := hcs 1; have := hcs 2
    dsimp only [C_tot]
    positivity
  · have hcent_eq : mirabolicCentered n (mirabolicTheta Ψ h) b u =
        mirabolicTheta Ψ h (b ^ 0 * u) -
          ((1 + hb ^ n : ℝ) : ℂ) * mirabolicTheta Ψ h (b ^ 1 * u) +
          ((hb ^ n : ℝ) : ℂ) * mirabolicTheta Ψ h (b ^ 2 * u) := by
      unfold mirabolicCentered Thesis.Tate.diff
      dsimp only [hb]
      rw [pow_zero, one_mul u, pow_one, sq, mul_assoc]
      push_cast
      ring
    rw [hcent_eq]
    have h0 := hshift_bd 0 h u hu1
    have h1 := hshift_bd 1 h u hu1
    have h2 := hshift_bd 2 h u hu1
    calc ‖mirabolicTheta Ψ h (b ^ 0 * u) -
            ((1 + hb ^ n : ℝ) : ℂ) * mirabolicTheta Ψ h (b ^ 1 * u) +
            ((hb ^ n : ℝ) : ℂ) * mirabolicTheta Ψ h (b ^ 2 * u)‖
        ≤ ‖mirabolicTheta Ψ h (b ^ 0 * u) -
            ((1 + hb ^ n : ℝ) : ℂ) * mirabolicTheta Ψ h (b ^ 1 * u)‖ +
            ‖((hb ^ n : ℝ) : ℂ) * mirabolicTheta Ψ h (b ^ 2 * u)‖ := norm_add_le _ _
      _ ≤ ‖mirabolicTheta Ψ h (b ^ 0 * u)‖ +
            ‖((1 + hb ^ n : ℝ) : ℂ) * mirabolicTheta Ψ h (b ^ 1 * u)‖ +
            ‖((hb ^ n : ℝ) : ℂ) * mirabolicTheta Ψ h (b ^ 2 * u)‖ :=
          add_le_add_left (norm_sub_le _ _) _
      _ = ‖mirabolicTheta Ψ h (b ^ 0 * u)‖ +
            (1 + hb ^ n) * ‖mirabolicTheta Ψ h (b ^ 1 * u)‖ +
            hb ^ n * ‖mirabolicTheta Ψ h (b ^ 2 * u)‖ := by
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
      _ ≤ C_shift 0 * (adelicGLHeight h) ^ (n * (M + 3)) * ((Idele.moduleCharacter u) ^ M)⁻¹ +
            (1 + hb ^ n) *
              (C_shift 1 * (adelicGLHeight h) ^ (n * (M + 3)) *
                ((Idele.moduleCharacter u) ^ M)⁻¹) +
            hb ^ n *
              (C_shift 2 * (adelicGLHeight h) ^ (n * (M + 3)) *
                ((Idele.moduleCharacter u) ^ M)⁻¹) := by
          refine add_le_add (add_le_add h0 ?_) ?_
          · exact mul_le_mul_of_nonneg_left h1 (by positivity)
          · exact mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = C_tot * (adelicGLHeight h) ^ (n * (M + 3)) *
            ((Idele.moduleCharacter u) ^ M)⁻¹ := by dsimp only [C_tot]; ring

/-- Uniform closed-ball polynomial height bound for `mirabolicCompletedNum Φ 1 g a s` across all
`g ∈ AdelicGL n K` with `adelicGLDetMod g = 1` and all `s ∈ Metric.closedBall s₀ B`. -/
theorem mirabolicCompletedNum_uniform_closedBall_bound
    {n : ℕ} {K : Type*} [Field K] [NumberField K]
    {Φ : (Fin n → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin n) K)
    (a : Idele K) (s₀ : ℂ) (B : ℝ) (hB : 0 ≤ B) :
    ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧
      ∀ (g : AdelicGL n K), adelicGLDetMod g = 1 →
        ∀ s ∈ Metric.closedBall s₀ B,
          ‖mirabolicCompletedNum Φ 1 g a s‖ ≤ C * (adelicGLHeight g) ^ N := by
  let S_max : ℝ := ‖s₀‖ + B
  have hS_nn : 0 ≤ S_max := add_nonneg (norm_nonneg s₀) hB
  obtain ⟨M, hM⟩ := exists_nat_gt ((n : ℝ) * (S_max + 1) + 1)
  obtain ⟨C₁, hC₁_nn, hbd₁⟩ := mirabolicCentered_uniform_decay_ge_one hΦ a M
  obtain ⟨C₂, hC₂_nn, hbd₂⟩ :=
    mirabolicCentered_uniform_decay_ge_one (vecFourier_mem hΦ) a⁻¹ M
  let N : ℕ := n * (M + 3)
  let S_ge : Set (Idele K) := {t : Idele K | 1 ≤ Idele.moduleCharacter t}
  let S_le : Set (Idele K) := {t : Idele K | Idele.moduleCharacter t ≤ 1}
  have hint_ge : Integrable (S_ge.indicator fun t => (Idele.moduleCharacter t) ^ (-(1 : ℝ)))
      (Idele.classSlice K) :=
    integrableOn_idele_ge_neg_rpow zero_lt_one zero_lt_one
  have hint_le : Integrable (S_le.indicator fun t => (Idele.moduleCharacter t) ^ (1 : ℝ))
      (Idele.classSlice K) :=
    integrableOn_idele_le_rpow zero_lt_one zero_lt_one
  let dom : Idele K → ℝ := fun t =>
    C₁ * S_ge.indicator (fun u => (Idele.moduleCharacter u) ^ (-(1 : ℝ))) t +
      C₂ * S_le.indicator (fun u => (Idele.moduleCharacter u) ^ (1 : ℝ)) t
  have hdom_int : Integrable dom (Idele.classSlice K) :=
    (hint_ge.const_mul C₁).add (hint_le.const_mul C₂)
  have hdom_nn : ∀ t : Idele K, 0 ≤ dom t := by
    intro t
    dsimp only [dom]
    refine add_nonneg (mul_nonneg hC₁_nn ?_) (mul_nonneg hC₂_nn ?_)
    · by_cases ht : t ∈ S_ge
      · rw [Set.indicator_of_mem ht]; exact Real.rpow_nonneg (Idele.moduleCharacter_pos t).le _
      · rw [Set.indicator_of_notMem ht]
    · by_cases ht : t ∈ S_le
      · rw [Set.indicator_of_mem ht]; exact Real.rpow_nonneg (Idele.moduleCharacter_pos t).le _
      · rw [Set.indicator_of_notMem ht]
  let I_dom : ℝ := ∫ t, dom t ∂Idele.classSlice K
  have hI_nn : 0 ≤ I_dom := integral_nonneg hdom_nn
  refine ⟨I_dom, N, hI_nn, fun g hg_det s hs_ball => ?_⟩
  have hs_norm : ‖s‖ ≤ S_max := by
    have h1 : ‖s - s₀‖ ≤ B := by simpa [Metric.mem_closedBall, dist_eq_norm] using hs_ball
    have h2 : ‖s‖ ≤ ‖s - s₀‖ + ‖s₀‖ := by
      calc ‖s‖ = ‖(s - s₀) + s₀‖ := by ring_nf
        _ ≤ ‖s - s₀‖ + ‖s₀‖ := norm_add_le _ _
    dsimp only [S_max]
    linarith
  have hs_re_le : s.re ≤ S_max := (Complex.re_le_norm s).trans hs_norm
  have hs_re_ge : -S_max ≤ s.re := by
    have h1 : (-s).re ≤ ‖-s‖ := Complex.re_le_norm (-s)
    rw [Complex.neg_re, norm_neg] at h1
    linarith [h1.trans hs_norm]
  have hpt_bd : ∀ t : Idele K,
      ‖Thesis.Tate.twist (mirabolicCentered n (mirabolicTheta Φ g) a)
        ((1 : CFT.Hecke K) ^ n) ((n : ℂ) * s) t‖ ≤
        (adelicGLHeight g) ^ N * dom t := by
    intro t
    have ht_pos : 0 < Idele.moduleCharacter t := Idele.moduleCharacter_pos t
    have htw_norm :
        ‖Thesis.Tate.twist (mirabolicCentered n (mirabolicTheta Φ g) a)
          ((1 : CFT.Hecke K) ^ n) ((n : ℂ) * s) t‖ =
          ‖mirabolicCentered n (mirabolicTheta Φ g) a t‖ *
            (Idele.moduleCharacter t) ^ ((n : ℝ) * s.re) := by
      unfold Thesis.Tate.twist
      rw [one_pow, CFT.Hecke.zetaTwist_apply, CFT.Hecke.one_apply, OneMemClass.coe_one,
        one_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht_pos]
      simp [Complex.mul_re]
    rw [htw_norm]
    rcases le_or_gt 1 (Idele.moduleCharacter t) with ht_ge | ht_lt
    · have hc := hbd₁ g t ht_ge
      have hexp_le : -(M : ℝ) + (n : ℝ) * s.re ≤ -(1 : ℝ) := by
        have hns : (n : ℝ) * s.re ≤ (n : ℝ) * S_max :=
          mul_le_mul_of_nonneg_left hs_re_le (Nat.cast_nonneg n)
        linarith
      have hrpow_cmp : ((Idele.moduleCharacter t) ^ M)⁻¹ *
          (Idele.moduleCharacter t) ^ ((n : ℝ) * s.re) ≤
          (Idele.moduleCharacter t) ^ (-(1 : ℝ)) := by
        rw [← Real.rpow_natCast (Idele.moduleCharacter t) M, ← Real.rpow_neg ht_pos.le,
          ← Real.rpow_add ht_pos]
        exact Real.rpow_le_rpow_of_exponent_le ht_ge hexp_le
      have hge_mem : t ∈ S_ge := ht_ge
      have h2_nn : 0 ≤ C₂ * S_le.indicator (fun u => (Idele.moduleCharacter u) ^ (1 : ℝ)) t := by
        refine mul_nonneg hC₂_nn ?_
        by_cases hle : t ∈ S_le
        · rw [Set.indicator_of_mem hle]; exact Real.rpow_nonneg ht_pos.le 1
        · rw [Set.indicator_of_notMem hle]
      calc ‖mirabolicCentered n (mirabolicTheta Φ g) a t‖ *
              (Idele.moduleCharacter t) ^ ((n : ℝ) * s.re)
          ≤ (C₁ * (adelicGLHeight g) ^ N * ((Idele.moduleCharacter t) ^ M)⁻¹) *
              (Idele.moduleCharacter t) ^ ((n : ℝ) * s.re) :=
            mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg ht_pos.le _)
        _ = (adelicGLHeight g) ^ N * (C₁ * (((Idele.moduleCharacter t) ^ M)⁻¹ *
              (Idele.moduleCharacter t) ^ ((n : ℝ) * s.re))) := by ring
        _ ≤ (adelicGLHeight g) ^ N * (C₁ * (Idele.moduleCharacter t) ^ (-(1 : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrpow_cmp hC₁_nn)
              (pow_nonneg (adelicGLHeight_pos g).le N)
        _ ≤ (adelicGLHeight g) ^ N * dom t := by
            refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (adelicGLHeight_pos g).le N)
            dsimp only [dom]
            rw [Set.indicator_of_mem hge_mem]
            linarith
    · have ht_inv_ge : 1 ≤ Idele.moduleCharacter t⁻¹ := by
        rw [map_inv]
        exact (one_le_inv₀ ht_pos).mpr ht_lt.le
      have hpoiss := mirabolicCentered_poisson hΦ g a t
      rw [hg_det, mul_one] at hpoiss
      have hc_dual := hbd₂ (glContragredient g) t⁻¹ ht_inv_ge
      rw [adelicGLHeight_glContragredient, map_inv, inv_pow, inv_inv] at hc_dual
      have hcent_bd :
          ‖mirabolicCentered n (mirabolicTheta Φ g) a t‖ ≤
            C₂ * (adelicGLHeight g) ^ N *
              (((Idele.moduleCharacter t) ^ n)⁻¹ * (Idele.moduleCharacter t) ^ M) := by
        rw [hpoiss, norm_mul, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg (pow_pos ht_pos n).le]
        calc ((Idele.moduleCharacter t) ^ n)⁻¹ *
                ‖mirabolicCentered n
                  (mirabolicTheta (vecFourier (Fin n) K Φ) (glContragredient g)) a⁻¹ t⁻¹‖
            ≤ ((Idele.moduleCharacter t) ^ n)⁻¹ *
                (C₂ * (adelicGLHeight g) ^ N * (Idele.moduleCharacter t) ^ M) :=
              mul_le_mul_of_nonneg_left hc_dual (inv_nonneg.mpr (pow_pos ht_pos n).le)
          _ = C₂ * (adelicGLHeight g) ^ N *
                (((Idele.moduleCharacter t) ^ n)⁻¹ * (Idele.moduleCharacter t) ^ M) := by ring
      have hexp_ge : 1 ≤ -(n : ℝ) + (M : ℝ) + (n : ℝ) * s.re := by
        have hns : -(n : ℝ) * S_max ≤ (n : ℝ) * s.re := by
          have h1 := mul_le_mul_of_nonneg_left hs_re_ge (Nat.cast_nonneg n)
          linarith
        linarith
      have hrpow_cmp :
          (((Idele.moduleCharacter t) ^ n)⁻¹ * (Idele.moduleCharacter t) ^ M) *
            (Idele.moduleCharacter t) ^ ((n : ℝ) * s.re) ≤
          (Idele.moduleCharacter t) ^ (1 : ℝ) := by
        rw [← Real.rpow_natCast (Idele.moduleCharacter t) n, ← Real.rpow_neg ht_pos.le,
          ← Real.rpow_natCast (Idele.moduleCharacter t) M,
          ← Real.rpow_add ht_pos, ← Real.rpow_add ht_pos]
        exact Real.rpow_le_rpow_of_exponent_ge ht_pos ht_lt.le hexp_ge
      have hle_mem : t ∈ S_le := ht_lt.le
      have h1_nn : 0 ≤ C₁ * S_ge.indicator (fun u => (Idele.moduleCharacter u) ^ (-(1 : ℝ))) t := by
        refine mul_nonneg hC₁_nn ?_
        by_cases hge : t ∈ S_ge
        · rw [Set.indicator_of_mem hge]; exact Real.rpow_nonneg ht_pos.le _
        · rw [Set.indicator_of_notMem hge]
      calc ‖mirabolicCentered n (mirabolicTheta Φ g) a t‖ *
              (Idele.moduleCharacter t) ^ ((n : ℝ) * s.re)
          ≤ (C₂ * (adelicGLHeight g) ^ N *
              (((Idele.moduleCharacter t) ^ n)⁻¹ * (Idele.moduleCharacter t) ^ M)) *
              (Idele.moduleCharacter t) ^ ((n : ℝ) * s.re) :=
            mul_le_mul_of_nonneg_right hcent_bd (Real.rpow_nonneg ht_pos.le _)
        _ = (adelicGLHeight g) ^ N * (C₂ *
              ((((Idele.moduleCharacter t) ^ n)⁻¹ * (Idele.moduleCharacter t) ^ M) *
                (Idele.moduleCharacter t) ^ ((n : ℝ) * s.re))) := by ring
        _ ≤ (adelicGLHeight g) ^ N * (C₂ * (Idele.moduleCharacter t) ^ (1 : ℝ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrpow_cmp hC₂_nn)
              (pow_nonneg (adelicGLHeight_pos g).le N)
        _ ≤ (adelicGLHeight g) ^ N * dom t := by
            refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (adelicGLHeight_pos g).le N)
            dsimp only [dom]
            rw [Set.indicator_of_mem hle_mem]
            linarith
  have hnum_eq : mirabolicCompletedNum Φ 1 g a s =
      mirabolicZeta n (mirabolicCentered n (mirabolicTheta Φ g) a) 1 s := by
    unfold mirabolicCompletedNum
    rw [hg_det, CFT.Hecke.one_apply, OneMemClass.coe_one, Complex.ofReal_one,
      Complex.one_cpow, one_mul, one_mul]
  rw [hnum_eq]
  unfold mirabolicZeta Thesis.Tate.zeta
  calc ‖∫ t, Thesis.Tate.twist (mirabolicCentered n (mirabolicTheta Φ g) a)
          ((1 : CFT.Hecke K) ^ n) ((n : ℂ) * s) t ∂Idele.classSlice K‖
      ≤ ∫ t, ‖Thesis.Tate.twist (mirabolicCentered n (mirabolicTheta Φ g) a)
          ((1 : CFT.Hecke K) ^ n) ((n : ℂ) * s) t‖ ∂Idele.classSlice K :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ t, (adelicGLHeight g) ^ N * dom t ∂Idele.classSlice K :=
        integral_mono (integrable_mirabolicCentered_twist hΦ 1 g a s).norm
          (hdom_int.const_mul _) hpt_bd
    _ = I_dom * (adelicGLHeight g) ^ N := by
        rw [integral_const_mul, mul_comm]

/-- Uniform ball polynomial height bound on **both** `mirabolicCompletedNum Φ 1 g a s` and its
complex derivative `deriv (mirabolicCompletedNum Φ 1 g a) s` across all `g ∈ AdelicGL n K` with
`adelicGLDetMod g = 1` and all `s ∈ Metric.ball s₀ R`. -/
theorem mirabolicCompletedNum_and_deriv_uniform_ball_bound
    {n : ℕ} {K : Type*} [Field K] [NumberField K]
    {Φ : (Fin n → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin n) K)
    (a : Idele K) (s₀ : ℂ) {R : ℝ} (hR : 0 < R) :
    ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧
      ∀ (g : AdelicGL n K), adelicGLDetMod g = 1 →
        ∀ s ∈ Metric.ball s₀ R,
          ‖mirabolicCompletedNum Φ 1 g a s‖ ≤ C * (adelicGLHeight g) ^ N ∧
            ‖deriv (mirabolicCompletedNum Φ 1 g a) s‖ ≤ C * (adelicGLHeight g) ^ N := by
  have hR1 : 0 ≤ R + 1 := by linarith
  obtain ⟨C, N, hC_nn, hbd⟩ :=
    mirabolicCompletedNum_uniform_closedBall_bound hΦ a s₀ (R + 1) hR1
  refine ⟨C, N, hC_nn, fun g hg_det s hs_ball => ?_⟩
  have hs_sub : s ∈ Metric.closedBall s₀ (R + 1) :=
    Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hs_ball)
  refine ⟨hbd g hg_det s hs_sub, ?_⟩
  have hdiff : Differentiable ℂ (mirabolicCompletedNum Φ 1 g a) :=
    fun z => (analyticAt_mirabolicCompletedNum hΦ 1 g a z).differentiableAt
  have hsphere_sub : Metric.sphere s 1 ⊆ Metric.closedBall s₀ (R + 1) := by
    intro z hz
    rw [Metric.mem_sphere] at hz
    rw [Metric.mem_closedBall]
    have hs_dist : dist s s₀ < R := Metric.mem_ball.mp hs_ball
    calc dist z s₀ ≤ dist z s + dist s s₀ := dist_triangle z s s₀
      _ ≤ 1 + R := by linarith
      _ = R + 1 := add_comm 1 R
  have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
    (c := s) (R := 1) (C := C * (adelicGLHeight g) ^ N)
    zero_lt_one hdiff.diffContOnCl fun z hz => hbd g hg_det z (hsphere_sub hz)
  simpa only [div_one] using hcauchy

end AdelicGLMatrixHeightAndUniformMirabolicGrowth

section AdelicGLNormOneSubgroupHaarAndRaySplitting

private instance instLocallyCompactAdelicMatrixRS (n : ℕ) (K : Type*) [Field K] [NumberField K] :
    LocallyCompactSpace (Matrix (Fin n) (Fin n) (Adele K)) :=
  inferInstanceAs (LocallyCompactSpace (Fin n → Fin n → Adele K))

private instance instSecondCountableAdelicMatrixRS (n : ℕ) (K : Type*) [Field K] [NumberField K] :
    SecondCountableTopology (Matrix (Fin n) (Fin n) (Adele K)) :=
  inferInstanceAs (SecondCountableTopology (Fin n → Fin n → Adele K))

private instance instTopologicalSpaceAdelicGLRS (n : ℕ) (K : Type*) [Field K] [NumberField K] :
    TopologicalSpace (AdelicGL n K) :=
  inferInstanceAs (TopologicalSpace (Matrix (Fin n) (Fin n) (Adele K))ˣ)

private instance instLocallyCompactAdelicGLRS (n : ℕ) (K : Type*) [Field K] [NumberField K] :
    LocallyCompactSpace (AdelicGL n K) :=
  inferInstanceAs (LocallyCompactSpace (Matrix (Fin n) (Fin n) (Adele K))ˣ)

private instance instSecondCountableAdelicGLRS (n : ℕ) (K : Type*) [Field K] [NumberField K] :
    SecondCountableTopology (AdelicGL n K) := by
  let M := Matrix (Fin n) (Fin n) (Adele K)
  let : SecondCountableTopology M := instSecondCountableAdelicMatrixRS n K
  let : SecondCountableTopology Mᵐᵒᵖ := MulOpposite.opHomeomorph.symm.secondCountableTopology
  let : SecondCountableTopology (M × Mᵐᵒᵖ) := inferInstance
  exact Units.isEmbedding_embedProduct.secondCountableTopology

theorem continuous_adelicGLDetIdele {n : ℕ} {K : Type*} [Field K] [NumberField K] :
    Continuous (adelicGLDetIdele : AdelicGL n K → Idele K) := by
  have hdet_cont : Continuous (Matrix.GeneralLinearGroup.det : AdelicGL n K → (Adele K)ˣ) := by
    apply Units.continuous_iff.mpr
    refine ⟨Continuous.matrix_det Units.continuous_val, ?_⟩
    have hinv_eq : (fun g : AdelicGL n K => (((Matrix.GeneralLinearGroup.det g)⁻¹ : (Adele K)ˣ) : Adele K)) =
        fun g => (g⁻¹ : AdelicGL n K).val.det := by
      funext g
      rw [← map_inv]
      rfl
    rw [hinv_eq]
    exact Continuous.matrix_det Units.continuous_coe_inv
  exact Idele.continuous_unitsEquiv_symm.comp hdet_cont

theorem continuous_adelicGLDetMod {n : ℕ} {K : Type*} [Field K] [NumberField K] :
    Continuous (adelicGLDetMod : AdelicGL n K → ℝ) :=
  Idele.continuous_moduleCharacter.comp continuous_adelicGLDetIdele

theorem continuous_glTranspose_adelicGL {n : ℕ} {K : Type*} [Field K] [NumberField K] :
    Continuous (glTranspose : AdelicGL n K → AdelicGL n K) := by
  apply Units.continuous_iff.mpr
  refine ⟨continuous_matrix fun i j => ?_, continuous_matrix fun i j => ?_⟩
  · have hrow : Continuous (fun M : Matrix (Fin n) (Fin n) (Adele K) => M j) := continuous_apply j
    exact (continuous_apply i).comp (hrow.comp Units.continuous_val)
  · have hinv : ∀ g : AdelicGL n K,
        ((glTranspose g)⁻¹ : AdelicGL n K).val i j = (g⁻¹ : AdelicGL n K).val j i := by
      intro g
      have h1 : ((glTranspose g)⁻¹ : AdelicGL n K).val = (g⁻¹ : AdelicGL n K).val.transpose := by
        apply Units.inv_eq_of_mul_eq_one_right
        rw [glTranspose_val, ← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]
      rw [h1, Matrix.transpose_apply]
    simp_rw [hinv]
    have hrow : Continuous (fun M : Matrix (Fin n) (Fin n) (Adele K) => M j) := continuous_apply j
    exact (continuous_apply i).comp (hrow.comp Units.continuous_coe_inv)

theorem continuous_glContragredient_adelicGL {n : ℕ} {K : Type*} [Field K] [NumberField K] :
    Continuous (glContragredient : AdelicGL n K → AdelicGL n K) :=
  continuous_glTranspose_adelicGL.comp continuous_inv

/-- Closed norm-one determinant subgroup `{g ∈ GL_n(𝔸_K) | |det g|_{𝔸_K} = 1}`. -/
def adelicGLNormOneSubgroup (n : ℕ) (K : Type*) [Field K] [NumberField K] :
    Subgroup (AdelicGL n K) where
  carrier := {g : AdelicGL n K | adelicGLDetMod g = 1}
  one_mem' := adelicGLDetMod_one
  mul_mem' {g h} hg hh := by
    change adelicGLDetMod (g * h) = 1
    rw [adelicGLDetMod_mul, hg, hh, mul_one]
  inv_mem' {g} hg := by
    change adelicGLDetMod g⁻¹ = 1
    rw [adelicGLDetMod_inv, hg, inv_one]

theorem isClosed_adelicGLNormOneSubgroup (n : ℕ) (K : Type*) [Field K] [NumberField K] :
    IsClosed (adelicGLNormOneSubgroup n K : Set (AdelicGL n K)) :=
  isClosed_eq continuous_adelicGLDetMod continuous_const

/-- Dedicated type wrapper for `G¹ = {g ∈ GL_n(𝔸_K) | |det g|_{𝔸_K} = 1}` equipped with the
Borel `σ`-algebra of its locally compact second-countable subgroup topology (avoiding any
`MeasurableSpace` diamond with `Units.instMeasurableSpace` on `AdelicGL n K`). -/
def AdelicGLNormOne (n : ℕ) (K : Type*) [Field K] [NumberField K] : Type _ :=
  adelicGLNormOneSubgroup n K

instance instGroupAdelicGLNormOne (n : ℕ) (K : Type*) [Field K] [NumberField K] :
    Group (AdelicGLNormOne n K) :=
  inferInstanceAs (Group (adelicGLNormOneSubgroup n K))

instance instTopologicalSpaceAdelicGLNormOne (n : ℕ) (K : Type*) [Field K] [NumberField K] :
    TopologicalSpace (AdelicGLNormOne n K) :=
  TopologicalSpace.induced (Subtype.val : adelicGLNormOneSubgroup n K → AdelicGL n K) inferInstance

instance instIsTopologicalGroupAdelicGLNormOne (n : ℕ) (K : Type*) [Field K] [NumberField K] :
    IsTopologicalGroup (AdelicGLNormOne n K) :=
  inferInstanceAs (IsTopologicalGroup (adelicGLNormOneSubgroup n K))

instance instT2SpaceAdelicGLNormOne (n : ℕ) (K : Type*) [Field K] [NumberField K] :
    T2Space (AdelicGLNormOne n K) :=
  inferInstanceAs (T2Space (adelicGLNormOneSubgroup n K))

instance instSecondCountableAdelicGLNormOne (n : ℕ) (K : Type*) [Field K] [NumberField K] :
    SecondCountableTopology (AdelicGLNormOne n K) :=
  (Topology.IsInducing.subtypeVal :
    Topology.IsInducing (Subtype.val : adelicGLNormOneSubgroup n K → AdelicGL n K)).secondCountableTopology

instance instLocallyCompactAdelicGLNormOne (n : ℕ) (K : Type*) [Field K] [NumberField K] :
    LocallyCompactSpace (AdelicGLNormOne n K) := by
  have hce : IsClosedEmbedding (Subtype.val : AdelicGLNormOne n K → AdelicGL n K) :=
    { toIsInducing :=
        (Topology.IsInducing.subtypeVal :
          Topology.IsInducing (Subtype.val : adelicGLNormOneSubgroup n K → AdelicGL n K))
      injective := Subtype.val_injective
      isClosed_range := by
        convert isClosed_adelicGLNormOneSubgroup n K
        ext g
        exact ⟨fun ⟨x, hx⟩ => hx ▸ x.2, fun hg => ⟨⟨g, hg⟩, rfl⟩⟩ }
  exact hce.locallyCompactSpace

instance instMeasurableSpaceAdelicGLNormOne (n : ℕ) (K : Type*) [Field K] [NumberField K] :
    MeasurableSpace (AdelicGLNormOne n K) :=
  borel (AdelicGLNormOne n K)

instance instBorelSpaceAdelicGLNormOne (n : ℕ) (K : Type*) [Field K] [NumberField K] :
    BorelSpace (AdelicGLNormOne n K) := ⟨rfl⟩

/-- Underlying matrix element in `AdelicGL n K` of `g : AdelicGLNormOne n K`. -/
def AdelicGLNormOne.val {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (g : AdelicGLNormOne n K) : AdelicGL n K :=
  Subtype.val g

@[ext] theorem AdelicGLNormOne.ext {n : ℕ} {K : Type*} [Field K] [NumberField K]
    {g₁ g₂ : AdelicGLNormOne n K} (h : g₁.val = g₂.val) : g₁ = g₂ :=
  Subtype.ext h

@[simp] theorem AdelicGLNormOne.val_one {n : ℕ} {K : Type*} [Field K] [NumberField K] :
    (1 : AdelicGLNormOne n K).val = 1 := rfl

@[simp] theorem AdelicGLNormOne.val_mul {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (g h : AdelicGLNormOne n K) :
    (g * h).val = g.val * h.val := rfl

@[simp] theorem AdelicGLNormOne.val_inv {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (g : AdelicGLNormOne n K) :
    (g⁻¹).val = (g.val)⁻¹ := rfl

@[simp] theorem AdelicGLNormOne.detMod_eq_one {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (g : AdelicGLNormOne n K) :
    adelicGLDetMod g.val = 1 :=
  g.property

theorem continuous_adelicGLNormOne_val {n : ℕ} {K : Type*} [Field K] [NumberField K] :
    Continuous (AdelicGLNormOne.val : AdelicGLNormOne n K → AdelicGL n K) :=
  continuous_subtype_val

theorem measurable_adelicGLHeight_normOne {n : ℕ} {K : Type*} [Field K] [NumberField K] :
    Measurable (fun g : AdelicGLNormOne n K => adelicGLHeight g.val) := by
  have hmat : ∀ f : AdelicGLNormOne n K → Matrix (Fin n) (Fin n) (Adele K),
      Continuous f → Measurable (fun g : AdelicGLNormOne n K => adelicMatrixEntryHeight (f g)) := by
    intro f hf
    unfold adelicMatrixEntryHeight
    refine Finset.measurable_prod Finset.univ fun i _ =>
      Finset.measurable_prod Finset.univ fun j _ => ?_
    have hrow : Continuous (fun M : Matrix (Fin n) (Fin n) (Adele K) => M i) := continuous_apply i
    exact measurable_adele_height.comp
      (((continuous_apply j).comp (hrow.comp hf)).measurable)
  have h1 := hmat (fun g => g.val.val) (Units.continuous_val.comp continuous_adelicGLNormOne_val)
  have h2 := hmat (fun g => (g.val⁻¹ : AdelicGL n K).val)
    (Units.continuous_coe_inv.comp continuous_adelicGLNormOne_val)
  exact h1.max h2

/-- Involutive contragredient topological group automorphism `g ↦ (g⁻¹)ᵀ` on `AdelicGLNormOne n K`. -/
def glContragredientNormOne (n : ℕ) (K : Type*) [Field K] [NumberField K] :
    AdelicGLNormOne n K ≃ₜ* AdelicGLNormOne n K where
  toFun g := ⟨glContragredient g.val, by
    change adelicGLDetMod (glContragredient g.val) = 1
    rw [adelicGLDetMod_glContragredient, g.detMod_eq_one, inv_one]⟩
  invFun g := ⟨glContragredient g.val, by
    change adelicGLDetMod (glContragredient g.val) = 1
    rw [adelicGLDetMod_glContragredient, g.detMod_eq_one, inv_one]⟩
  left_inv g := AdelicGLNormOne.ext (glContragredient_involutive g.val)
  right_inv g := AdelicGLNormOne.ext (glContragredient_involutive g.val)
  map_mul' g h := AdelicGLNormOne.ext (map_mul glContragredient g.val h.val)
  continuous_toFun :=
    (continuous_glContragredient_adelicGL.comp continuous_adelicGLNormOne_val).subtype_mk _
  continuous_invFun :=
    (continuous_glContragredient_adelicGL.comp continuous_adelicGLNormOne_val).subtype_mk _

@[simp] theorem glContragredientNormOne_val {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (g : AdelicGLNormOne n K) :
    (glContragredientNormOne n K g).val = glContragredient g.val := rfl

@[simp] theorem glContragredientNormOne_involutive {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (g : AdelicGLNormOne n K) :
    glContragredientNormOne n K (glContragredientNormOne n K g) = g :=
  AdelicGLNormOne.ext (glContragredient_involutive g.val)

def chosenNormOnePositiveCompact (n : ℕ) (K : Type*) [Field K] [NumberField K] :
    TopologicalSpace.PositiveCompacts (AdelicGLNormOne n K) :=
  Classical.arbitrary (TopologicalSpace.PositiveCompacts (AdelicGLNormOne n K))

/-- Contragredient-symmetrized left Haar measure `μ₀ + μ₀.map glContragredientNormOne` on
`AdelicGLNormOne n K`. -/
def adelicGLNormOneHaar (n : ℕ) (K : Type*) [Field K] [NumberField K] :
    Measure (AdelicGLNormOne n K) :=
  Measure.haarMeasure (chosenNormOnePositiveCompact n K) +
    (Measure.haarMeasure (chosenNormOnePositiveCompact n K)).map (glContragredientNormOne n K)

instance isMulLeftInvariant_adelicGLNormOneHaar (n : ℕ) (K : Type*) [Field K] [NumberField K] :
    IsMulLeftInvariant (adelicGLNormOneHaar n K) := by
  let μ₀ := Measure.haarMeasure (chosenNormOnePositiveCompact n K)
  let φ := glContragredientNormOne n K
  have hφ_meas : Measurable φ := φ.continuous.measurable
  have hmap_inv : IsMulLeftInvariant (μ₀.map φ) := by
    refine ⟨fun g => ?_⟩
    have hcomp : ((g * ·) ∘ ⇑φ) = (⇑φ ∘ (φ.symm g * ·)) := by
      funext x
      change g * φ x = φ (φ.symm g * x)
      rw [map_mul, φ.apply_symm_apply]
    rw [Measure.map_map (measurable_const_mul g) hφ_meas, hcomp,
      ← Measure.map_map hφ_meas (measurable_const_mul (φ.symm g)),
      map_mul_left_eq_self μ₀ (φ.symm g)]
  change IsMulLeftInvariant (μ₀ + μ₀.map φ)
  refine ⟨fun g => ?_⟩
  rw [Measure.map_add _ _ (measurable_const_mul g), map_mul_left_eq_self μ₀ g,
    hmap_inv.map_mul_left_eq_self g]

instance isHaarMeasure_adelicGLNormOneHaar (n : ℕ) (K : Type*) [Field K] [NumberField K] :
    IsHaarMeasure (adelicGLNormOneHaar n K) := by
  let μ₀ := Measure.haarMeasure (chosenNormOnePositiveCompact n K)
  let φ := glContragredientNormOne n K
  have hφ_meas : Measurable (⇑φ) := φ.continuous.measurable
  have hfin : IsFiniteMeasureOnCompacts (adelicGLNormOneHaar n K) := by
    refine ⟨fun C hC => ?_⟩
    change μ₀ C + (μ₀.map φ) C < ⊤
    rw [Measure.map_apply hφ_meas hC.isClosed.measurableSet]
    exact ENNReal.add_lt_top.mpr
      ⟨hC.measure_lt_top, (φ.toHomeomorph.isCompact_preimage.mpr hC).measure_lt_top⟩
  have hopen : IsOpenPosMeasure (adelicGLNormOneHaar n K) := by
    refine ⟨fun U hU hne => ?_⟩
    change μ₀ U + (μ₀.map φ) U ≠ 0
    intro h0
    have hμ0 : μ₀ U = 0 := (add_eq_zero.mp h0).1
    exact (hU.measure_ne_zero μ₀ hne) hμ0
  exact
    { toIsFiniteMeasureOnCompacts := hfin
      toIsOpenPosMeasure := hopen
      toIsMulLeftInvariant := isMulLeftInvariant_adelicGLNormOneHaar n K }

/-- `glContragredientNormOne n K` preserves `adelicGLNormOneHaar n K`. -/
theorem measurePreserving_glContragredientNormOne (n : ℕ) (K : Type*) [Field K] [NumberField K] :
    MeasurePreserving (glContragredientNormOne n K)
      (adelicGLNormOneHaar n K) (adelicGLNormOneHaar n K) := by
  let μ₀ := Measure.haarMeasure (chosenNormOnePositiveCompact n K)
  let φ := glContragredientNormOne n K
  have hφ_meas : Measurable φ := φ.continuous.measurable
  refine ⟨hφ_meas, ?_⟩
  change (μ₀ + μ₀.map φ).map φ = μ₀ + μ₀.map φ
  rw [Measure.map_add _ _ hφ_meas, Measure.map_map hφ_meas hφ_meas]
  have hcomp_id : (⇑φ ∘ ⇑φ) = id := funext (glContragredientNormOne_involutive (n := n) (K := K))
  rw [hcomp_id, Measure.map_id, add_comm]

/-- Diagonal embedding of `GL_n(K)` into `AdelicGLNormOne n K`. -/
def rationalGLNormOne (n : ℕ) (K : Type*) [Field K] [NumberField K] :
    Matrix.GeneralLinearGroup (Fin n) K →* AdelicGLNormOne n K where
  toFun γ := ⟨rationalGL n K γ, adelicGLDetMod_rationalGL γ⟩
  map_one' := AdelicGLNormOne.ext (map_one (rationalGL n K))
  map_mul' γ₁ γ₂ := AdelicGLNormOne.ext (map_mul (rationalGL n K) γ₁ γ₂)

@[simp] theorem rationalGLNormOne_val {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (γ : Matrix.GeneralLinearGroup (Fin n) K) :
    (rationalGLNormOne n K γ).val = rationalGL n K γ := rfl

theorem rationalGLNormOne_injective (n : ℕ) (K : Type*) [Field K] [NumberField K] :
    Function.Injective (rationalGLNormOne n K) := by
  intro γ₁ γ₂ h
  exact rationalGL_injective n K (congrArg AdelicGLNormOne.val h)

@[simp] theorem glContragredient_rationalGL {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (γ : Matrix.GeneralLinearGroup (Fin n) K) :
    glContragredient (rationalGL n K γ) = rationalGL n K (glContragredient γ) := by
  apply Units.ext
  refine Matrix.ext fun i j => ?_
  change (rationalGL n K γ⁻¹).val j i = (rationalGL n K (glContragredient γ)).val i j
  rw [map_inv]
  rfl

@[simp] theorem glContragredientNormOne_rationalGLNormOne
    {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (γ : Matrix.GeneralLinearGroup (Fin n) K) :
    glContragredientNormOne n K (rationalGLNormOne n K γ) =
      rationalGLNormOne n K (glContragredient γ) :=
  AdelicGLNormOne.ext (glContragredient_rationalGL γ)

instance countable_generalLinearGroup_numberField (n : ℕ) (K : Type*) [Field K] [NumberField K] :
    Countable (Matrix.GeneralLinearGroup (Fin n) K) := by
  have hK : Countable K :=
    (Adele.principalEquiv K).injective.countable
  let emb : Matrix.GeneralLinearGroup (Fin n) K → (Fin n → Fin n → K) :=
    fun γ i j => γ.val i j
  have hinj : Function.Injective emb := fun γ₁ γ₂ h =>
    Units.ext (Matrix.ext fun i j => congrFun (congrFun h i) j)
  exact hinj.countable

instance discreteTopology_rationalGLNormOneRange (n : ℕ) (K : Type*) [Field K] [NumberField K] :
    DiscreteTopology (rationalGLNormOne n K).range := by
  let ι : (rationalGLNormOne n K).range → (rationalGL n K).range :=
    fun g => ⟨g.1.val, by
      obtain ⟨γ, hγ⟩ := g.2
      exact ⟨γ, by rw [← hγ]; rfl⟩⟩
  have hcont : Continuous ι :=
    (continuous_adelicGLNormOne_val.comp continuous_subtype_val).subtype_mk _
  have hinj : Function.Injective ι := by
    intro g₁ g₂ h
    have hv : (ι g₁).1 = (ι g₂).1 := congrArg Subtype.val h
    exact Subtype.ext (AdelicGLNormOne.ext hv)
  apply discreteTopology_of_isOpen_singleton_one
  have he : ι ⁻¹' {ι 1} = ({1} : Set (rationalGLNormOne n K).range) := by
    ext g
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun hg => hinj hg, fun hg => hg ▸ rfl⟩
  rw [← he]
  exact (isOpen_discrete {ι 1}).preimage hcont

instance countable_rationalGLNormOneRange (n : ℕ) (K : Type*) [Field K] [NumberField K] :
    Countable (rationalGLNormOne n K).range :=
  Set.countable_coe_iff.mpr (Set.countable_range (rationalGLNormOne n K))

/-- Exact Borel fundamental domain for `GL_n(K) \ G¹` constructed via `Thesis.tile`. -/
def normOneFundDomain (n : ℕ) (K : Type*) [Field K] [NumberField K] :
    Set (AdelicGLNormOne n K) :=
  (Thesis.tile (rationalGLNormOne n K).range
    (Set.univ : Set (AdelicGLNormOne n K)) MeasurableSet.univ
    (fun _ => ⟨1, Set.mem_univ _⟩)).choose

theorem measurableSet_normOneFundDomain (n : ℕ) (K : Type*) [Field K] [NumberField K] :
    MeasurableSet (normOneFundDomain n K) :=
  (Thesis.tile (rationalGLNormOne n K).range
    (Set.univ : Set (AdelicGLNormOne n K)) MeasurableSet.univ
    (fun _ => ⟨1, Set.mem_univ _⟩)).choose_spec.2.1

theorem normOneFundDomain_unique (n : ℕ) (K : Type*) [Field K] [NumberField K]
    (g : AdelicGLNormOne n K) :
    ∃! u : (rationalGLNormOne n K).range, (u : AdelicGLNormOne n K) * g ∈ normOneFundDomain n K :=
  (Thesis.tile (rationalGLNormOne n K).range
    (Set.univ : Set (AdelicGLNormOne n K)) MeasurableSet.univ
    (fun _ => ⟨1, Set.mem_univ _⟩)).choose_spec.2.2 g

theorem isFundamentalDomain_normOneFundDomain (n : ℕ) (K : Type*) [Field K] [NumberField K] :
    IsFundamentalDomain (rationalGLNormOne n K).range (normOneFundDomain n K)
      (adelicGLNormOneHaar n K) :=
  IsFundamentalDomain.mk' (measurableSet_normOneFundDomain n K).nullMeasurableSet
    (normOneFundDomain_unique n K)

/-- `glContragredientNormOne n K` maps `normOneFundDomain n K` to another exact fundamental domain
for `GL_n(K)` in `AdelicGLNormOne n K`. -/
theorem isFundamentalDomain_glContragredient_normOneFundDomain
    (n : ℕ) (K : Type*) [Field K] [NumberField K] :
    IsFundamentalDomain (rationalGLNormOne n K).range
      ((glContragredientNormOne n K) '' normOneFundDomain n K)
      (adelicGLNormOneHaar n K) := by
  let φ := glContragredientNormOne n K
  have hmeas : MeasurableSet (φ '' normOneFundDomain n K) :=
    φ.toHomeomorph.toMeasurableEquiv.measurableSet_image.mpr (measurableSet_normOneFundDomain n K)
  let eΓ : (rationalGLNormOne n K).range ≃ (rationalGLNormOne n K).range :=
    { toFun := fun u => ⟨φ u.1, by
        obtain ⟨γ, hγ⟩ := u.2
        exact ⟨glContragredient γ, by
          rw [← glContragredientNormOne_rationalGLNormOne, hγ]⟩⟩
      invFun := fun u => ⟨φ u.1, by
        obtain ⟨γ, hγ⟩ := u.2
        exact ⟨glContragredient γ, by
          rw [← glContragredientNormOne_rationalGLNormOne, hγ]⟩⟩
      left_inv := fun u => Subtype.ext (glContragredientNormOne_involutive u.1)
      right_inv := fun u => Subtype.ext (glContragredientNormOne_involutive u.1) }
  refine IsFundamentalDomain.mk' hmeas.nullMeasurableSet fun g => ?_
  have hiff : ∀ u : (rationalGLNormOne n K).range,
      (u : AdelicGLNormOne n K) * g ∈ φ '' normOneFundDomain n K ↔
        (eΓ u : AdelicGLNormOne n K) * φ g ∈ normOneFundDomain n K := by
    intro u
    constructor
    · rintro ⟨x, hx, hEq⟩
      have hx_eq : φ ((u : AdelicGLNormOne n K) * g) = x := by
        rw [← hEq, glContragredientNormOne_involutive]
      rw [map_mul] at hx_eq
      change φ (u : AdelicGLNormOne n K) * φ g ∈ normOneFundDomain n K
      rwa [hx_eq]
    · intro hmem
      refine ⟨(eΓ u : AdelicGLNormOne n K) * φ g, hmem, ?_⟩
      change φ (φ (u : AdelicGLNormOne n K) * φ g) = (u : AdelicGLNormOne n K) * g
      rw [map_mul, glContragredientNormOne_involutive, glContragredientNormOne_involutive]
  obtain ⟨u₀, hu₀, huniq⟩ := normOneFundDomain_unique n K (φ g)
  refine ⟨eΓ.symm u₀, ?_, ?_⟩
  · change ((eΓ.symm u₀ : AdelicGLNormOne n K) * g) ∈ φ '' normOneFundDomain n K
    rw [hiff, eΓ.apply_symm_apply]
    exact hu₀
  · intro u hu
    have hu' : (u : AdelicGLNormOne n K) * g ∈ φ '' normOneFundDomain n K := hu
    apply eΓ.injective
    rw [eΓ.apply_symm_apply]
    exact huniq (eΓ u) ((hiff u).mp hu')

/-- Rational mirabolic subgroup `P_n(K)` embedded in `AdelicGLNormOne n K`. -/
def mirabolicNormOneSubgroup (n : ℕ) (K : Type*) [Field K] [NumberField K] :
    Subgroup (AdelicGLNormOne n K) :=
  ((rationalGLNormOne n K).comp (mirabolicSubgroup n K).subtype).range

instance discreteTopology_mirabolicNormOneSubgroup (n : ℕ) (K : Type*) [Field K] [NumberField K] :
    DiscreteTopology (mirabolicNormOneSubgroup n K) := by
  let ι : mirabolicNormOneSubgroup n K → (rationalGLNormOne n K).range :=
    fun g => ⟨g.1, by
      obtain ⟨p, hp⟩ := g.2
      exact ⟨p.1, hp⟩⟩
  have hcont : Continuous ι := continuous_subtype_val.subtype_mk _
  have hinj : Function.Injective ι := by
    intro g₁ g₂ h
    have hv : (ι g₁).1 = (ι g₂).1 := congrArg Subtype.val h
    exact Subtype.ext hv
  apply discreteTopology_of_isOpen_singleton_one
  have he : ι ⁻¹' {ι 1} = ({1} : Set (mirabolicNormOneSubgroup n K)) := by
    ext g
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun hg => hinj hg, fun hg => hg ▸ rfl⟩
  rw [← he]
  exact (isOpen_discrete {ι 1}).preimage hcont

instance countable_mirabolicNormOneSubgroup (n : ℕ) (K : Type*) [Field K] [NumberField K] :
    Countable (mirabolicNormOneSubgroup n K) :=
  Set.countable_coe_iff.mpr
    (Set.countable_range ((rationalGLNormOne n K).comp (mirabolicSubgroup n K).subtype))

/-- Exact Borel fundamental domain for `P_n(K) \ G¹` constructed via `Thesis.tile`. -/
def mirabolicNormOneFundDomain (n : ℕ) (K : Type*) [Field K] [NumberField K] :
    Set (AdelicGLNormOne n K) :=
  (Thesis.tile (mirabolicNormOneSubgroup n K)
    (Set.univ : Set (AdelicGLNormOne n K)) MeasurableSet.univ
    (fun _ => ⟨1, Set.mem_univ _⟩)).choose

theorem measurableSet_mirabolicNormOneFundDomain (n : ℕ) (K : Type*) [Field K] [NumberField K] :
    MeasurableSet (mirabolicNormOneFundDomain n K) :=
  (Thesis.tile (mirabolicNormOneSubgroup n K)
    (Set.univ : Set (AdelicGLNormOne n K)) MeasurableSet.univ
    (fun _ => ⟨1, Set.mem_univ _⟩)).choose_spec.2.1

theorem mirabolicNormOneFundDomain_unique (n : ℕ) (K : Type*) [Field K] [NumberField K]
    (g : AdelicGLNormOne n K) :
    ∃! u : mirabolicNormOneSubgroup n K,
      (u : AdelicGLNormOne n K) * g ∈ mirabolicNormOneFundDomain n K :=
  (Thesis.tile (mirabolicNormOneSubgroup n K)
    (Set.univ : Set (AdelicGLNormOne n K)) MeasurableSet.univ
    (fun _ => ⟨1, Set.mem_univ _⟩)).choose_spec.2.2 g

theorem isFundamentalDomain_mirabolicNormOneFundDomain
    (n : ℕ) (K : Type*) [Field K] [NumberField K] :
    IsFundamentalDomain (mirabolicNormOneSubgroup n K) (mirabolicNormOneFundDomain n K)
      (adelicGLNormOneHaar n K) :=
  IsFundamentalDomain.mk' (measurableSet_mirabolicNormOneFundDomain n K).nullMeasurableSet
    (mirabolicNormOneFundDomain_unique n K)

/-- Single-archimedean-place central ray `u ↦ c(u) ∈ Idele K` with `|c(u)|_{𝔸_K} = exp u`. -/
def centralRayIdele (K : Type*) [Field K] [NumberField K] (u : ℝ) : Idele K :=
  let v₀ : InfinitePlace K := Classical.arbitrary (InfinitePlace K)
  let r : ℝ := Real.exp (u / ((Place.inf v₀).deg : ℝ))
  Idele.single (Place.inf v₀)
    (Units.map (algebraMap ℝ (Place.inf v₀).Completion).toMonoidHom
      (Units.mk0 r (Real.exp_pos _).ne'))

@[simp] theorem moduleCharacter_centralRayIdele {K : Type*} [Field K] [NumberField K] (u : ℝ) :
    Idele.moduleCharacter (centralRayIdele K u) = Real.exp u := by
  let v₀ : InfinitePlace K := Classical.arbitrary (InfinitePlace K)
  have hdeg : ((Place.inf v₀).deg : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Place.deg_pos (Place.inf v₀)).ne'
  unfold centralRayIdele
  rw [Idele.moduleCharacter_single, Place.moduleCharacter_def]
  change ‖algebraMap ℝ (Place.inf v₀).Completion (Real.exp (u / ((Place.inf v₀).deg : ℝ)))‖ ^
      (Place.inf v₀).deg = Real.exp u
  rw [norm_algebraMap', Real.norm_of_nonneg (Real.exp_pos _).le,
    ← Real.exp_nat_mul, mul_div_cancel₀ _ hdeg]

/-- Every `g ∈ AdelicGL n K` (`n ≥ 1`) factors as `scalarAdelicGL n c * g₁.val` for some
`c : Idele K` and `g₁ : AdelicGLNormOne n K`. -/
theorem exists_scalar_mul_adelicGLNormOne {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (hn : 1 ≤ n) (g : AdelicGL n K) :
    ∃ (c : Idele K) (g₁ : AdelicGLNormOne n K), g = scalarAdelicGL n c * g₁.val := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let u : ℝ := Real.log (adelicGLDetMod g) / (n : ℝ)
  let c : Idele K := centralRayIdele K u
  have hdet_g₁ : adelicGLDetMod (scalarAdelicGL n c⁻¹ * g) = 1 := by
    rw [adelicGLDetMod_mul, adelicGLDetMod_scalarAdelicGL, map_inv,
      moduleCharacter_centralRayIdele, inv_pow, ← Real.exp_nat_mul]
    have hnu : (n : ℝ) * u = Real.log (adelicGLDetMod g) := mul_div_cancel₀ _ hn_ne
    rw [hnu, Real.exp_log (adelicGLDetMod_pos g),
      inv_mul_cancel₀ (adelicGLDetMod_pos g).ne']
  refine ⟨c, ⟨scalarAdelicGL n c⁻¹ * g, hdet_g₁⟩, ?_⟩
  change g = scalarAdelicGL n c * (scalarAdelicGL n c⁻¹ * g)
  rw [← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]

end AdelicGLNormOneSubgroupHaarAndRaySplitting


section GlobalRankinSelbergPairingContinuationAndResidue

/-- Rapid-decay automorphic function on `GL_n(𝔸_K)` modulo `GL_n(K)` along `G¹`: continuous on
`G¹`, `GL_n(K)`-left-invariant on `GL_n(𝔸_K)`, and square-integrable against arbitrary polynomial
powers `(adelicGLHeight g)^N` on `normOneFundDomain n K` (for both `φ` and `φ̃`). Every cuspidal
automorphic form on `GL_n(𝔸_K)` satisfies these rapid-decay bounds. -/
structure RapidDecayAutomorphicForm (n : ℕ) (K : Type*) [Field K] [NumberField K] where
  toFun : AdelicGL n K → ℂ
  continuous_normOne : Continuous (fun g : AdelicGLNormOne n K => toFun g.val)
  automorphic_left : ∀ (γ : Matrix.GeneralLinearGroup (Fin n) K) (g : AdelicGL n K),
    toFun (rationalGL n K γ * g) = toFun g
  rapid_decay_fundDomain :
    ∀ N : ℕ, IntegrableOn
      (fun g : AdelicGLNormOne n K => ‖toFun g.val‖ ^ 2 * (adelicGLHeight g.val) ^ N)
      (normOneFundDomain n K) (adelicGLNormOneHaar n K)
  rapid_decay_dual_fundDomain :
    ∀ N : ℕ, IntegrableOn
      (fun g : AdelicGLNormOne n K =>
        ‖toFun (glContragredient g.val)‖ ^ 2 * (adelicGLHeight g.val) ^ N)
      (normOneFundDomain n K) (adelicGLNormOneHaar n K)

/-- Contragredient `φ̃(g) = φ((g⁻¹)ᵀ)` of a rapid-decay automorphic form. -/
def RapidDecayAutomorphicForm.contragredient {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (φ : RapidDecayAutomorphicForm n K) : RapidDecayAutomorphicForm n K where
  toFun g := φ.toFun (glContragredient g)
  continuous_normOne :=
    φ.continuous_normOne.comp (glContragredientNormOne n K).continuous
  automorphic_left γ g := by
    rw [map_mul, glContragredient_rationalGL, φ.automorphic_left]
  rapid_decay_fundDomain N := φ.rapid_decay_dual_fundDomain N
  rapid_decay_dual_fundDomain N := by
    simpa only [glContragredient_involutive] using φ.rapid_decay_fundDomain N

@[simp] theorem RapidDecayAutomorphicForm.contragredient_toFun
    {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (φ : RapidDecayAutomorphicForm n K) (g : AdelicGL n K) :
    φ.contragredient.toFun g = φ.toFun (glContragredient g) := rfl

@[simp] theorem RapidDecayAutomorphicForm.contragredient_involutive
    {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (φ : RapidDecayAutomorphicForm n K) :
    φ.contragredient.contragredient = φ := by
  cases φ
  simp [RapidDecayAutomorphicForm.contragredient, glContragredient_involutive]

/-- By AM-GM (`x * y ≤ (x^2 + y^2) / 2`), the product `‖φ₁(g)‖ * ‖φ₂(g)‖ * (adelicGLHeight g)^N`
is integrable on `normOneFundDomain n K` for every `N : ℕ`. -/
theorem RapidDecayAutomorphicForm.integrableOn_pair_norm_height_pow
    {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (φ₁ φ₂ : RapidDecayAutomorphicForm n K) (N : ℕ) :
    IntegrableOn
      (fun g : AdelicGLNormOne n K =>
        ‖φ₁.toFun g.val‖ * ‖φ₂.toFun g.val‖ * (adelicGLHeight g.val) ^ N)
      (normOneFundDomain n K) (adelicGLNormOneHaar n K) := by
  have hdom : IntegrableOn
      (fun g : AdelicGLNormOne n K =>
        (1 / 2 : ℝ) * (‖φ₁.toFun g.val‖ ^ 2 * (adelicGLHeight g.val) ^ N +
          ‖φ₂.toFun g.val‖ ^ 2 * (adelicGLHeight g.val) ^ N))
      (normOneFundDomain n K) (adelicGLNormOneHaar n K) :=
    ((φ₁.rapid_decay_fundDomain N).add (φ₂.rapid_decay_fundDomain N)).const_mul (1 / 2 : ℝ)
  have hmeas : Measurable
      (fun g : AdelicGLNormOne n K =>
        ‖φ₁.toFun g.val‖ * ‖φ₂.toFun g.val‖ * (adelicGLHeight g.val) ^ N) :=
    ((φ₁.continuous_normOne.norm.measurable).mul
      (φ₂.continuous_normOne.norm.measurable)).mul
      ((measurable_adelicGLHeight_normOne (n := n) (K := K)).pow_const N)
  refine hdom.mono' hmeas.aestronglyMeasurable (.of_forall fun g => ?_)
  have hnn : 0 ≤ ‖φ₁.toFun g.val‖ * ‖φ₂.toFun g.val‖ * (adelicGLHeight g.val) ^ N :=
    mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (pow_nonneg (adelicGLHeight_pos g.val).le N)
  rw [Real.norm_of_nonneg hnn]
  have hamgm : 2 * (‖φ₁.toFun g.val‖ * ‖φ₂.toFun g.val‖) ≤
      ‖φ₁.toFun g.val‖ ^ 2 + ‖φ₂.toFun g.val‖ ^ 2 := by
    nlinarith [sq_nonneg (‖φ₁.toFun g.val‖ - ‖φ₂.toFun g.val‖)]
  have hH_nn : 0 ≤ (adelicGLHeight g.val) ^ N := pow_nonneg (adelicGLHeight_pos g.val).le N
  have hmul := mul_le_mul_of_nonneg_right hamgm hH_nn
  linarith

/-- Global `L²` inner product `⟨φ₁, φ₂⟩_{G¹} = ∫_{GL_n(K) \ G¹} φ₁(g) conj(φ₂(g)) dμ(g)`. -/
def normOneInner {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (φ₁ φ₂ : RapidDecayAutomorphicForm n K) : ℂ :=
  ∫ g in normOneFundDomain n K,
    φ₁.toFun g.val * starRingEnd ℂ (φ₂.toFun g.val) ∂adelicGLNormOneHaar n K

theorem integrableOn_normOneInner_integrand {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (φ₁ φ₂ : RapidDecayAutomorphicForm n K) :
    IntegrableOn
      (fun g : AdelicGLNormOne n K => φ₁.toFun g.val * starRingEnd ℂ (φ₂.toFun g.val))
      (normOneFundDomain n K) (adelicGLNormOneHaar n K) := by
  have hdom := φ₁.integrableOn_pair_norm_height_pow φ₂ 0
  have hcont : Continuous
      (fun g : AdelicGLNormOne n K => φ₁.toFun g.val * starRingEnd ℂ (φ₂.toFun g.val)) :=
    φ₁.continuous_normOne.mul (Complex.continuous_conj.comp φ₂.continuous_normOne)
  refine hdom.mono' hcont.aestronglyMeasurable (.of_forall fun g => ?_)
  rw [norm_mul, RCLike.norm_conj, pow_zero, mul_one]

/-- Contragredient invariance of the global `L²` inner product on `GL_n(K) \ G¹`:
`⟨φ̃₁, φ̃₂⟩_{G¹} = ⟨φ₁, φ₂⟩_{G¹}`. -/
theorem normOneInner_contragredient {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (φ₁ φ₂ : RapidDecayAutomorphicForm n K) :
    normOneInner φ₁.contragredient φ₂.contragredient = normOneInner φ₁ φ₂ := by
  let θ := glContragredientNormOne n K
  let D₁ := normOneFundDomain n K
  let μ := adelicGLNormOneHaar n K
  let f : AdelicGLNormOne n K → ℂ :=
    fun g => φ₁.toFun g.val * starRingEnd ℂ (φ₂.toFun g.val)
  have hf_inv : ∀ (u : (rationalGLNormOne n K).range) (x : AdelicGLNormOne n K),
      f (u • x) = f x := by
    intro u x
    obtain ⟨γ, hγ⟩ := u.2
    have hux : (u • x).val = rationalGL n K γ * x.val := by
      change ((u : AdelicGLNormOne n K) * x).val = rationalGL n K γ * x.val
      rw [AdelicGLNormOne.val_mul, ← hγ, rationalGLNormOne_val]
    dsimp only [f]
    rw [hux, φ₁.automorphic_left, φ₂.automorphic_left]
  unfold normOneInner
  change (∫ g in D₁, f (θ g) ∂μ) = ∫ g in D₁, f g ∂μ
  rw [← (measurePreserving_glContragredientNormOne n K).setIntegral_image_emb
    θ.toHomeomorph.measurableEmbedding f D₁]
  exact IsFundamentalDomain.setIntegral_eq
    (isFundamentalDomain_glContragredient_normOneFundDomain n K)
    (isFundamentalDomain_normOneFundDomain n K) hf_inv

theorem normOneInner_self_eq_ofReal {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (φ : RapidDecayAutomorphicForm n K) :
    normOneInner φ φ =
      ((∫ g in normOneFundDomain n K, ‖φ.toFun g.val‖ ^ 2 ∂adelicGLNormOneHaar n K : ℝ) : ℂ) := by
  unfold normOneInner
  have hpt : ∀ g : AdelicGLNormOne n K,
      φ.toFun g.val * starRingEnd ℂ (φ.toFun g.val) = ((‖φ.toFun g.val‖ ^ 2 : ℝ) : ℂ) := by
    intro g
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp_rw [hpt]
  exact integral_ofReal

/-- Strict `L²`-positivity: if `φ(g₀) ≠ 0` at some `g₀ ∈ G¹`, then `0 < (normOneInner φ φ).re`
and `normOneInner φ φ ≠ 0`. -/
theorem normOneInner_self_re_pos {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (φ : RapidDecayAutomorphicForm n K)
    (h_ne : ∃ g₀ : AdelicGLNormOne n K, φ.toFun g₀.val ≠ 0) :
    0 < (normOneInner φ φ).re ∧ normOneInner φ φ ≠ 0 := by
  let D₁ := normOneFundDomain n K
  let μ := adelicGLNormOneHaar n K
  let F : AdelicGLNormOne n K → ℝ := fun g => ‖φ.toFun g.val‖ ^ 2
  have hre : (normOneInner φ φ).re = ∫ g in D₁, F g ∂μ := by
    rw [normOneInner_self_eq_ofReal, Complex.ofReal_re]
  have hF_nn : ∀ g : AdelicGLNormOne n K, 0 ≤ F g := fun g => sq_nonneg _
  have hF_int : IntegrableOn F D₁ μ := by
    simpa only [F, pow_zero, mul_one] using φ.rapid_decay_fundDomain 0
  have hpos_int : 0 < ∫ g in D₁, F g ∂μ := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae (.of_forall hF_nn) hF_int]
    let U : Set (AdelicGLNormOne n K) := Function.support F
    have hU_open : IsOpen U := by
      have hc : Continuous F := (φ.continuous_normOne.norm).pow 2
      exact isOpen_compl_singleton.preimage hc
    obtain ⟨g₀, hg₀⟩ := h_ne
    have hU_ne : U.Nonempty := ⟨g₀, by
      dsimp only [U, Function.mem_support, F]
      exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hg₀)⟩
    have hμU_pos : 0 < μ U := (hU_open.measure_ne_zero μ hU_ne).bot_lt
    have hU_inv : ∀ (u : (rationalGLNormOne n K).range),
        (fun x : AdelicGLNormOne n K => (u : AdelicGLNormOne n K) * x) ⁻¹' (U ∩ D₁) =
          U ∩ ((fun x : AdelicGLNormOne n K => (u : AdelicGLNormOne n K) * x) ⁻¹' D₁) := by
      intro u
      obtain ⟨γ, hγ⟩ := u.2
      ext x
      simp only [Set.mem_preimage, Set.mem_inter_iff, U, Function.mem_support, F]
      have hux : ((u : AdelicGLNormOne n K) * x).val = rationalGL n K γ * x.val := by
        rw [AdelicGLNormOne.val_mul, ← hγ, rationalGLNormOne_val]
      rw [hux, φ.automorphic_left]
    have hU_cov : U = ⋃ u : (rationalGLNormOne n K).range,
        ((fun x : AdelicGLNormOne n K => (u : AdelicGLNormOne n K) * x) ⁻¹' (U ∩ D₁)) := by
      ext x
      simp only [Set.mem_iUnion]
      constructor
      · intro hxU
        obtain ⟨u, hu, _⟩ := normOneFundDomain_unique n K x
        refine ⟨u, ?_⟩
        rw [hU_inv u]
        exact ⟨hxU, hu⟩
      · rintro ⟨u, hxu⟩
        rw [hU_inv u] at hxu
        exact hxu.1
    by_contra hnot
    have hzero : μ (U ∩ D₁) = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hnot)
    have hpiece_zero : ∀ u : (rationalGLNormOne n K).range,
        μ ((fun x : AdelicGLNormOne n K => (u : AdelicGLNormOne n K) * x) ⁻¹' (U ∩ D₁)) = 0 := by
      intro u
      have hmeas_inter : MeasurableSet (U ∩ D₁) :=
        hU_open.measurableSet.inter (measurableSet_normOneFundDomain n K)
      rw [← Measure.map_apply (measurable_const_mul (u : AdelicGLNormOne n K)) hmeas_inter,
        map_mul_left_eq_self μ (u : AdelicGLNormOne n K), hzero]
    have hμU_zero : μ U = 0 := by
      rw [hU_cov]
      exact measure_iUnion_null hpiece_zero
    exact hμU_pos.ne' hμU_zero
  rw [← hre] at hpos_int
  refine ⟨hpos_int, ?_⟩
  intro h0
  rw [h0, Complex.zero_re] at hpos_int
  exact lt_irrefl 0 hpos_int

/-- If `φ` transforms under central matrices `scalarAdelicGL n c` by a nonvanishing scalar (such as
any unitary Hecke central character `ω(c)`) and `φ(g) ≠ 0` at some `g ∈ AdelicGL n K` (`n ≥ 1`),
then `0 < (normOneInner φ φ).re` and `normOneInner φ φ ≠ 0`. -/
theorem normOneInner_self_ne_zero_of_central_equivariant
    {n : ℕ} {K : Type*} [Field K] [NumberField K] (hn : 1 ≤ n)
    (φ : RapidDecayAutomorphicForm n K)
    (ω : Idele K → ℂ)
    (h_cent : ∀ (c : Idele K) (g : AdelicGL n K),
      φ.toFun (scalarAdelicGL n c * g) = ω c * φ.toFun g)
    (h_ne : ∃ g : AdelicGL n K, φ.toFun g ≠ 0) :
    0 < (normOneInner φ φ).re ∧ normOneInner φ φ ≠ 0 := by
  obtain ⟨g, hg⟩ := h_ne
  obtain ⟨c, g₁, rfl⟩ := exists_scalar_mul_adelicGLNormOne hn g
  rw [h_cent] at hg
  exact normOneInner_self_re_pos φ ⟨g₁, right_ne_zero_of_mul hg⟩

theorem continuous_rowScaleRight_normOne_prod {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (x : Fin n → Adele K) :
    Continuous (fun p : AdelicGLNormOne n K × Idele K => rowScaleRight p.2 p.1.val x) := by
  refine continuous_pi fun j => ?_
  have ht : Continuous (fun p : AdelicGLNormOne n K × Idele K => Idele.toAdele p.2) :=
    Idele.continuous_toAdele.comp continuous_snd
  have hg_mat : Continuous (fun p : AdelicGLNormOne n K × Idele K => p.1.val.val) :=
    Units.continuous_val.comp (continuous_adelicGLNormOne_val.comp continuous_fst)
  have hvec : Continuous (fun p : AdelicGLNormOne n K × Idele K => (x ᵥ* p.1.val.val) j) := by
    change Continuous (fun p : AdelicGLNormOne n K × Idele K => ∑ i : Fin n, x i * p.1.val.val i j)
    refine continuous_finsetSum Finset.univ fun i _ => ?_
    have hrow : Continuous (fun M : Matrix (Fin n) (Fin n) (Adele K) => M i) := continuous_apply i
    exact continuous_const.mul ((continuous_apply j).comp (hrow.comp hg_mat))
  exact ht.mul hvec

theorem measurable_mirabolicTheta_normOne_prod_shift {n : ℕ} {K : Type*} [Field K] [NumberField K]
    {Φ : (Fin n → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin n) K) (b : Idele K) :
    Measurable (fun p : AdelicGLNormOne n K × Idele K => mirabolicTheta Φ p.1.val (b * p.2)) := by
  have : Countable (Fin n → K) :=
    (principalEquivVec (Fin n) K).countable_iff.mpr (principalVec_countable (Fin n) K)
  have : Countable {x : Fin n → K // x ≠ 0} := Subtype.countable
  have hΦ_meas : Measurable Φ := (schwartzBruhat_summation hΦ).1.measurable
  have hmul_b : Continuous (fun t : Idele K => b * t) := continuous_const.mul continuous_id
  refine Measurable.tsum fun ξ => ?_
  refine hΦ_meas.comp (measurable_pi_iff.mpr fun j => ?_)
  have ht : Measurable (fun p : AdelicGLNormOne n K × Idele K => Idele.toAdele (b * p.2)) :=
    (Idele.continuous_toAdele.comp hmul_b).measurable.comp measurable_snd
  have hvec : Measurable (fun p : AdelicGLNormOne n K × Idele K =>
      (diagVec (Fin n) K ξ.1 ᵥ* p.1.val.val) j) := by
    have hg1 : Continuous (fun g : AdelicGLNormOne n K =>
        (diagVec (Fin n) K ξ.1 ᵥ* g.val.val) j) := by
      change Continuous (fun g : AdelicGLNormOne n K =>
        ∑ i : Fin n, diagVec (Fin n) K ξ.1 i * g.val.val i j)
      refine continuous_finsetSum Finset.univ fun i _ => ?_
      have hrow : Continuous (fun M : Matrix (Fin n) (Fin n) (Adele K) => M i) := continuous_apply i
      exact continuous_const.mul
        ((continuous_apply j).comp (hrow.comp (Units.continuous_val.comp continuous_adelicGLNormOne_val)))
    exact hg1.measurable.comp measurable_fst
  exact ht.mul hvec

theorem measurable_mirabolicTheta_normOne_prod {n : ℕ} {K : Type*} [Field K] [NumberField K]
    {Φ : (Fin n → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin n) K) :
    Measurable (fun p : AdelicGLNormOne n K × Idele K => mirabolicTheta Φ p.1.val p.2) := by
  simpa only [one_mul] using measurable_mirabolicTheta_normOne_prod_shift (n := n) (K := K) hΦ 1

theorem measurable_mirabolicCompletedNum_normOne {n : ℕ} {K : Type*} [Field K] [NumberField K]
    {Φ : (Fin n → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin n) K)
    (a : Idele K) (s : ℂ) :
    Measurable (fun g : AdelicGLNormOne n K => mirabolicCompletedNum Φ 1 g.val a s) := by
  have hm0 := measurable_mirabolicTheta_normOne_prod (n := n) (K := K) hΦ
  have hsh : ∀ b : Idele K,
      Measurable (fun p : AdelicGLNormOne n K × Idele K => mirabolicTheta Φ p.1.val (b * p.2)) :=
    measurable_mirabolicTheta_normOne_prod_shift (n := n) (K := K) hΦ
  have hm1 : Measurable (fun p : AdelicGLNormOne n K × Idele K =>
      Thesis.Tate.diff (mirabolicTheta Φ p.1.val) a 1 p.2) := by
    have heq1 : (fun p : AdelicGLNormOne n K × Idele K =>
        Thesis.Tate.diff (mirabolicTheta Φ p.1.val) a 1 p.2) =
        (fun p => mirabolicTheta Φ p.1.val p.2) - (fun p => mirabolicTheta Φ p.1.val (a * p.2)) := by
      funext p
      dsimp only [Thesis.Tate.diff, Pi.sub_apply]
      rw [one_mul]
    rw [heq1]
    exact hm0.sub (hsh a)
  have hm_cent : Measurable (fun p : AdelicGLNormOne n K × Idele K =>
      mirabolicCentered n (mirabolicTheta Φ p.1.val) a p.2) := by
    dsimp only [mirabolicCentered, Thesis.Tate.diff]
    have hm1_shift : Measurable (fun p : AdelicGLNormOne n K × Idele K =>
        Thesis.Tate.diff (mirabolicTheta Φ p.1.val) a 1 (a * p.2)) := by
      have heq2 : (fun p : AdelicGLNormOne n K × Idele K =>
          Thesis.Tate.diff (mirabolicTheta Φ p.1.val) a 1 (a * p.2)) =
          (fun p => mirabolicTheta Φ p.1.val (a * p.2)) -
            (fun p => mirabolicTheta Φ p.1.val ((a * a) * p.2)) := by
        funext p
        dsimp only [Thesis.Tate.diff, Pi.sub_apply]
        rw [one_mul, mul_assoc]
      rw [heq2]
      exact (hsh a).sub (hsh (a * a))
    exact hm1.sub (measurable_const.mul hm1_shift)
  have hm_twist : Measurable (fun p : AdelicGLNormOne n K × Idele K =>
      Thesis.Tate.twist (mirabolicCentered n (mirabolicTheta Φ p.1.val) a)
        ((1 : CFT.Hecke K) ^ n) ((n : ℂ) * s) p.2) :=
    hm_cent.mul ((((1 : CFT.Hecke K) ^ n).continuous_zetaTwist ((n : ℂ) * s)).measurable.comp
      measurable_snd)
  have hsm_int : StronglyMeasurable (fun g : AdelicGLNormOne n K =>
      mirabolicZeta n (mirabolicCentered n (mirabolicTheta Φ g.val) a) 1 s) :=
    (hm_twist.stronglyMeasurable).integral_prod_right
  have heq : (fun g : AdelicGLNormOne n K => mirabolicCompletedNum Φ 1 g.val a s) =
      fun g => mirabolicZeta n (mirabolicCentered n (mirabolicTheta Φ g.val) a) 1 s := by
    funext g
    unfold mirabolicCompletedNum
    rw [g.detMod_eq_one, CFT.Hecke.one_apply, OneMemClass.coe_one, Complex.ofReal_one,
      Complex.one_cpow, one_mul, one_mul]
  rw [heq]
  exact hsm_int.measurable

theorem measurable_deriv_mirabolicCompletedNum_normOne
    {n : ℕ} {K : Type*} [Field K] [NumberField K]
    {Φ : (Fin n → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin n) K)
    (a : Idele K) (s : ℂ) :
    Measurable (fun g : AdelicGLNormOne n K => deriv (mirabolicCompletedNum Φ 1 g.val a) s) := by
  let seq : ℕ → AdelicGLNormOne n K → ℂ := fun k g =>
    ((k : ℂ) + 1) *
      (mirabolicCompletedNum Φ 1 g.val a (s + ((k : ℂ) + 1)⁻¹) -
        mirabolicCompletedNum Φ 1 g.val a s)
  have hseq_meas : ∀ k : ℕ, Measurable (seq k) := fun k =>
    measurable_const.mul
      ((measurable_mirabolicCompletedNum_normOne hΦ a (s + ((k : ℂ) + 1)⁻¹)).sub
        (measurable_mirabolicCompletedNum_normOne hΦ a s))
  refine measurable_of_tendsto_metrizable hseq_meas (tendsto_pi_nhds.mpr fun g => ?_)
  have hd : HasDerivAt (mirabolicCompletedNum Φ 1 g.val a)
      (deriv (mirabolicCompletedNum Φ 1 g.val a) s) s :=
    (analyticAt_mirabolicCompletedNum hΦ 1 g.val a s).differentiableAt.hasDerivAt
  have hinv_tend : Tendsto (fun k : ℕ => (((k : ℂ) + 1))⁻¹) atTop (𝓝[≠] (0 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, .of_forall fun k => ?_⟩
    · have hreal : Tendsto (fun k : ℕ => (((k : ℝ) + 1))⁻¹) atTop (𝓝 (0 : ℝ)) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hcast : Tendsto (fun k : ℕ => (((((k : ℝ) + 1))⁻¹ : ℝ) : ℂ)) atTop (𝓝 ((0 : ℝ) : ℂ)) :=
        (Complex.continuous_ofReal.tendsto 0).comp hreal
      rw [Complex.ofReal_zero] at hcast
      exact hcast.congr fun k => by push_cast; rfl
    · exact inv_ne_zero (by exact_mod_cast Nat.succ_ne_zero k)
  have hslope := (hasDerivAt_iff_tendsto_slope_zero.mp hd).comp hinv_tend
  refine hslope.congr fun k => ?_
  dsimp only [Function.comp_apply, seq]
  rw [smul_eq_mul, inv_inv]

/-- Entire numerator of the global rank-`n` Rankin–Selberg pairing on `GL_n(K) \ G¹`:
`∫_{normOneFundDomain n K} φ₁(g) conj(φ₂(g)) mirabolicCompletedNum Φ 1 g a s dμ(g)`. -/
def globalRankinSelbergNum {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (Φ : (Fin n → Adele K) → ℂ)
    (φ₁ φ₂ : RapidDecayAutomorphicForm n K) (a : Idele K) (s : ℂ) : ℂ :=
  ∫ g in normOneFundDomain n K,
    (φ₁.toFun g.val * starRingEnd ℂ (φ₂.toFun g.val)) *
      mirabolicCompletedNum Φ 1 g.val a s
    ∂adelicGLNormOneHaar n K

theorem integrableOn_globalRankinSelbergNum_integrand
    {n : ℕ} {K : Type*} [Field K] [NumberField K]
    {Φ : (Fin n → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin n) K)
    (φ₁ φ₂ : RapidDecayAutomorphicForm n K) (a : Idele K) (s : ℂ) :
    IntegrableOn
      (fun g : AdelicGLNormOne n K =>
        (φ₁.toFun g.val * starRingEnd ℂ (φ₂.toFun g.val)) *
          mirabolicCompletedNum Φ 1 g.val a s)
      (normOneFundDomain n K) (adelicGLNormOneHaar n K) := by
  obtain ⟨C, N, _, hbd⟩ := mirabolicCompletedNum_and_deriv_uniform_ball_bound hΦ a s zero_lt_one
  have hdom : IntegrableOn
      (fun g : AdelicGLNormOne n K =>
        C * (‖φ₁.toFun g.val‖ * ‖φ₂.toFun g.val‖ * (adelicGLHeight g.val) ^ N))
      (normOneFundDomain n K) (adelicGLNormOneHaar n K) :=
    (φ₁.integrableOn_pair_norm_height_pow φ₂ N).const_mul C
  have hpair_cont : Continuous
      (fun g : AdelicGLNormOne n K => φ₁.toFun g.val * starRingEnd ℂ (φ₂.toFun g.val)) :=
    φ₁.continuous_normOne.mul (Complex.continuous_conj.comp φ₂.continuous_normOne)
  have hmeas : Measurable
      (fun g : AdelicGLNormOne n K =>
        (φ₁.toFun g.val * starRingEnd ℂ (φ₂.toFun g.val)) *
          mirabolicCompletedNum Φ 1 g.val a s) :=
    hpair_cont.measurable.mul (measurable_mirabolicCompletedNum_normOne hΦ a s)
  refine hdom.mono' hmeas.aestronglyMeasurable (.of_forall fun g => ?_)
  rw [norm_mul, norm_mul, RCLike.norm_conj]
  have hs_mem : s ∈ Metric.ball s 1 := Metric.mem_ball_self zero_lt_one
  have hnum_le := (hbd g.val g.detMod_eq_one s hs_mem).1
  calc (‖φ₁.toFun g.val‖ * ‖φ₂.toFun g.val‖) * ‖mirabolicCompletedNum Φ 1 g.val a s‖
      ≤ (‖φ₁.toFun g.val‖ * ‖φ₂.toFun g.val‖) * (C * (adelicGLHeight g.val) ^ N) :=
        mul_le_mul_of_nonneg_left hnum_le (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = C * (‖φ₁.toFun g.val‖ * ‖φ₂.toFun g.val‖ * (adelicGLHeight g.val) ^ N) := by ring

/-- `globalRankinSelbergNum Φ φ₁ φ₂ a` is differentiable everywhere on `ℂ` with complex derivative
computed under the `GL_n(K) \ G¹` integral. -/
theorem hasDerivAt_globalRankinSelbergNum
    {n : ℕ} {K : Type*} [Field K] [NumberField K]
    {Φ : (Fin n → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin n) K)
    (φ₁ φ₂ : RapidDecayAutomorphicForm n K) (a : Idele K) (s₀ : ℂ) :
    HasDerivAt (globalRankinSelbergNum Φ φ₁ φ₂ a)
      (∫ g in normOneFundDomain n K,
        (φ₁.toFun g.val * starRingEnd ℂ (φ₂.toFun g.val)) *
          deriv (mirabolicCompletedNum Φ 1 g.val a) s₀
        ∂adelicGLNormOneHaar n K) s₀ := by
  let μ_D := (adelicGLNormOneHaar n K).restrict (normOneFundDomain n K)
  obtain ⟨C, N, _, hbd⟩ := mirabolicCompletedNum_and_deriv_uniform_ball_bound hΦ a s₀ zero_lt_one
  let F : ℂ → AdelicGLNormOne n K → ℂ := fun s g =>
    (φ₁.toFun g.val * starRingEnd ℂ (φ₂.toFun g.val)) *
      mirabolicCompletedNum Φ 1 g.val a s
  let F' : ℂ → AdelicGLNormOne n K → ℂ := fun s g =>
    (φ₁.toFun g.val * starRingEnd ℂ (φ₂.toFun g.val)) *
      deriv (mirabolicCompletedNum Φ 1 g.val a) s
  let bound : AdelicGLNormOne n K → ℝ := fun g =>
    C * (‖φ₁.toFun g.val‖ * ‖φ₂.toFun g.val‖ * (adelicGLHeight g.val) ^ N)
  have hpair_cont : Continuous
      (fun g : AdelicGLNormOne n K => φ₁.toFun g.val * starRingEnd ℂ (φ₂.toFun g.val)) :=
    φ₁.continuous_normOne.mul (Complex.continuous_conj.comp φ₂.continuous_normOne)
  have hF_meas : ∀ᶠ s : ℂ in 𝓝 s₀, AEStronglyMeasurable (F s) μ_D :=
    .of_forall fun s =>
      (hpair_cont.measurable.mul
        (measurable_mirabolicCompletedNum_normOne hΦ a s)).aestronglyMeasurable
  have hF0_int : Integrable (F s₀) μ_D :=
    integrableOn_globalRankinSelbergNum_integrand hΦ φ₁ φ₂ a s₀
  have hF'0_meas : AEStronglyMeasurable (F' s₀) μ_D :=
    (hpair_cont.measurable.mul
      (measurable_deriv_mirabolicCompletedNum_normOne hΦ a s₀)).aestronglyMeasurable
  have hbound_int : Integrable bound μ_D :=
    (φ₁.integrableOn_pair_norm_height_pow φ₂ N).const_mul C
  have hderiv_le : ∀ᵐ g ∂μ_D, ∀ s ∈ Metric.ball s₀ 1, ‖F' s g‖ ≤ bound g := by
    refine .of_forall fun g s hs => ?_
    dsimp only [F', bound]
    rw [norm_mul, norm_mul, RCLike.norm_conj]
    calc (‖φ₁.toFun g.val‖ * ‖φ₂.toFun g.val‖) *
            ‖deriv (mirabolicCompletedNum Φ 1 g.val a) s‖
        ≤ (‖φ₁.toFun g.val‖ * ‖φ₂.toFun g.val‖) * (C * (adelicGLHeight g.val) ^ N) :=
          mul_le_mul_of_nonneg_left (hbd g.val g.detMod_eq_one s hs).2
            (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = C * (‖φ₁.toFun g.val‖ * ‖φ₂.toFun g.val‖ * (adelicGLHeight g.val) ^ N) := by ring
  have hhasDeriv : ∀ᵐ g ∂μ_D, ∀ s ∈ Metric.ball s₀ 1,
      HasDerivAt (fun z => F z g) (F' s g) s := by
    refine .of_forall fun g s _ => ?_
    exact ((analyticAt_mirabolicCompletedNum hΦ 1 g.val a s).differentiableAt.hasDerivAt).const_mul
      (φ₁.toFun g.val * starRingEnd ℂ (φ₂.toFun g.val))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds s₀ zero_lt_one) hF_meas hF0_int hF'0_meas
    hderiv_le hbound_int hhasDeriv).2

/-- `globalRankinSelbergNum Φ φ₁ φ₂ a` is an entire function of `s ∈ ℂ`. -/
theorem analyticAt_globalRankinSelbergNum
    {n : ℕ} {K : Type*} [Field K] [NumberField K]
    {Φ : (Fin n → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin n) K)
    (φ₁ φ₂ : RapidDecayAutomorphicForm n K) (a : Idele K) (s : ℂ) :
    AnalyticAt ℂ (globalRankinSelbergNum Φ φ₁ φ₂ a) s := by
  have hdiff : Differentiable ℂ (globalRankinSelbergNum Φ φ₁ φ₂ a) :=
    fun z => (hasDerivAt_globalRankinSelbergNum hΦ φ₁ φ₂ a z).differentiableAt
  exact Differentiable.analyticAt hdiff s

@[simp] theorem mirabolicCompletedNum_rationalGL_left
    {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (Φ : (Fin n → Adele K) → ℂ) (γ : Matrix.GeneralLinearGroup (Fin n) K)
    (g : AdelicGL n K) (a : Idele K) (s : ℂ) :
    mirabolicCompletedNum Φ 1 (rationalGL n K γ * g) a s =
      mirabolicCompletedNum Φ 1 g a s := by
  have htheta : mirabolicTheta Φ (rationalGL n K γ * g) = mirabolicTheta Φ g :=
    funext fun t => mirabolicTheta_rationalGL_left Φ γ g t
  unfold mirabolicCompletedNum
  rw [htheta, adelicGLDetMod_mul, adelicGLDetMod_rationalGL, one_mul,
    CFT.Hecke.one_apply, CFT.Hecke.one_apply]

/-- Exact phase-free global functional equation of the entire numerator `globalRankinSelbergNum`:
`globalRankinSelbergNum Φ φ₁ φ₂ a s =
 globalRankinSelbergNum (vecFourier (Fin n) K Φ) φ̃₁ φ̃₂ a⁻¹ (1 - s)` for all `s ∈ ℂ`. -/
theorem globalRankinSelbergNum_functional_equation
    {n : ℕ} {K : Type*} [Field K] [NumberField K]
    {Φ : (Fin n → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin n) K)
    (φ₁ φ₂ : RapidDecayAutomorphicForm n K) (a : Idele K) (s : ℂ) :
    globalRankinSelbergNum Φ φ₁ φ₂ a s =
      globalRankinSelbergNum (vecFourier (Fin n) K Φ)
        φ₁.contragredient φ₂.contragredient a⁻¹ (1 - s) := by
  let θ := glContragredientNormOne n K
  let D₁ := normOneFundDomain n K
  let μ := adelicGLNormOneHaar n K
  let H : AdelicGLNormOne n K → ℂ := fun x =>
    (φ₁.contragredient.toFun x.val * starRingEnd ℂ (φ₂.contragredient.toFun x.val)) *
      mirabolicCompletedNum (vecFourier (Fin n) K Φ) 1 x.val a⁻¹ (1 - s)
  have hpt : ∀ g : AdelicGLNormOne n K,
      (φ₁.toFun g.val * starRingEnd ℂ (φ₂.toFun g.val)) *
        mirabolicCompletedNum Φ 1 g.val a s = H (θ g) := by
    intro g
    dsimp only [H, θ]
    rw [RapidDecayAutomorphicForm.contragredient_toFun,
      RapidDecayAutomorphicForm.contragredient_toFun,
      glContragredientNormOne_val, glContragredient_involutive,
      mirabolicCompletedNum_functional_equation hΦ 1 g.val a s, inv_one]
  have hH_inv : ∀ (u : (rationalGLNormOne n K).range) (x : AdelicGLNormOne n K),
      H (u • x) = H x := by
    intro u x
    obtain ⟨γ, hγ⟩ := u.2
    have hux : (u • x).val = rationalGL n K γ * x.val := by
      change ((u : AdelicGLNormOne n K) * x).val = rationalGL n K γ * x.val
      rw [AdelicGLNormOne.val_mul, ← hγ, rationalGLNormOne_val]
    dsimp only [H]
    rw [hux, φ₁.contragredient.automorphic_left, φ₂.contragredient.automorphic_left,
      mirabolicCompletedNum_rationalGL_left]
  unfold globalRankinSelbergNum
  simp_rw [hpt]
  change (∫ g in D₁, H (θ g) ∂μ) = ∫ g in D₁, H g ∂μ
  rw [← (measurePreserving_glContragredientNormOne n K).setIntegral_image_emb
    θ.toHomeomorph.measurableEmbedding H D₁]
  exact IsFundamentalDomain.setIntegral_eq
    (isFundamentalDomain_glContragredient_normOneFundDomain n K)
    (isFundamentalDomain_normOneFundDomain n K) hH_inv

/-- Auxiliary raw quotient `globalRankinSelbergNum / mirabolicDenom` for an auxiliary idele `a`. -/
def globalRankinSelbergRaw {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (Φ : (Fin n → Adele K) → ℂ)
    (φ₁ φ₂ : RapidDecayAutomorphicForm n K) (a : Idele K) (s : ℂ) : ℂ :=
  globalRankinSelbergNum Φ φ₁ φ₂ a s / mirabolicDenom n (1 : CFT.Hecke K) a s

private lemma meromorphicOn_globalRankinSelbergRaw
    {n : ℕ} {K : Type*} [Field K] [NumberField K]
    {Φ : (Fin n → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin n) K)
    (φ₁ φ₂ : RapidDecayAutomorphicForm n K) (a : Idele K) :
    MeromorphicOn (globalRankinSelbergRaw Φ φ₁ φ₂ a) Set.univ := by
  have hnum : MeromorphicNFOn (globalRankinSelbergNum Φ φ₁ φ₂ a) Set.univ :=
    fun s _ => (analyticAt_globalRankinSelbergNum hΦ φ₁ φ₂ a s).meromorphicNFAt
  have hden : MeromorphicNFOn (mirabolicDenom n (1 : CFT.Hecke K) a) Set.univ :=
    fun s _ => (analyticAt_mirabolicDenom n (1 : CFT.Hecke K) a s).meromorphicNFAt
  exact hnum.meromorphicOn.div hden.meromorphicOn

/-- Normal-form meromorphic continuation of the global rank-`n` Rankin–Selberg pairing
`Ψ(Φ, φ₁, φ₂, s)` across all of `ℂ`. -/
def globalRankinSelberg {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (Φ : (Fin n → Adele K) → ℂ)
    (φ₁ φ₂ : RapidDecayAutomorphicForm n K) : ℂ → ℂ :=
  toMeromorphicNFOn (globalRankinSelbergRaw Φ φ₁ φ₂ (mirabolicBaseIdele K)) Set.univ

theorem globalRankinSelberg_meromorphicNFOn
    {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (Φ : (Fin n → Adele K) → ℂ)
    (φ₁ φ₂ : RapidDecayAutomorphicForm n K) :
    MeromorphicNFOn (globalRankinSelberg Φ φ₁ φ₂) Set.univ :=
  meromorphicNFOn_toMeromorphicNFOn _ Set.univ

/-- On `{s | 1 < s.re}`, `globalRankinSelbergRaw Φ φ₁ φ₂ a s` (`|a|_{𝔸_K} ≠ 1`) coincides with
the integral of `φ₁(g) conj(φ₂(g)) mirabolicEisenstein Φ 1 g s` over `normOneFundDomain n K`. -/
theorem globalRankinSelbergRaw_eq_integral_of_one_lt_re
    {n : ℕ} {K : Type*} [Field K] [NumberField K] (hn : 1 ≤ n)
    {Φ : (Fin n → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin n) K)
    (φ₁ φ₂ : RapidDecayAutomorphicForm n K)
    {a : Idele K} (ha : Idele.moduleCharacter a ≠ 1) {s : ℂ} (hs : 1 < s.re) :
    globalRankinSelbergRaw Φ φ₁ φ₂ a s =
      ∫ g in normOneFundDomain n K,
        (φ₁.toFun g.val * starRingEnd ℂ (φ₂.toFun g.val)) *
          mirabolicEisenstein Φ 1 g.val s
        ∂adelicGLNormOneHaar n K := by
  unfold globalRankinSelbergRaw globalRankinSelbergNum
  rw [← integral_div]
  refine integral_congr_ae (.of_forall fun g => ?_)
  dsimp only
  rw [mul_div_assoc]
  congr 1
  change mirabolicRaw Φ 1 g.val a s = mirabolicEisenstein Φ 1 g.val s
  rw [mirabolicRaw_eq_zeta hn hΦ 1 g.val ha hs,
    mirabolicEisenstein_eq_on_re_gt_one hn hΦ 1 g.val hs]

/-- For every auxiliary idele `a` with `|a|_{𝔸_K} ≠ 1` and every `s ∈ ℂ`,
`globalRankinSelberg Φ φ₁ φ₂` agrees with `globalRankinSelbergRaw Φ φ₁ φ₂ a` on a punctured
neighborhood of `s`. -/
theorem globalRankinSelberg_eventuallyEq_raw
    {n : ℕ} {K : Type*} [Field K] [NumberField K] (hn : 1 ≤ n)
    {Φ : (Fin n → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin n) K)
    (φ₁ φ₂ : RapidDecayAutomorphicForm n K)
    {a : Idele K} (ha : Idele.moduleCharacter a ≠ 1) (s : ℂ) :
    globalRankinSelberg Φ φ₁ φ₂ =ᶠ[𝓝[≠] s] globalRankinSelbergRaw Φ φ₁ φ₂ a := by
  let a₀ := mirabolicBaseIdele K
  have ha₀_ne : Idele.moduleCharacter a₀ ≠ 1 :=
    (one_lt_mirabolicBaseIdele_moduleCharacter K).ne'
  have hM_raw0 := meromorphicOn_globalRankinSelbergRaw hΦ φ₁ φ₂ a₀
  have hM_rawa := meromorphicOn_globalRankinSelbergRaw hΦ φ₁ φ₂ a
  have hM_rs := (globalRankinSelberg_meromorphicNFOn Φ φ₁ φ₂).meromorphicOn
  have hev_nf2 : globalRankinSelberg Φ φ₁ φ₂ =ᶠ[𝓝[≠] (2 : ℂ)]
      globalRankinSelbergRaw Φ φ₁ φ₂ a₀ := by
    have hcod := (toMeromorphicNFOn_eqOn_codiscrete hM_raw0).symm
    have hle : 𝓝[≠] (2 : ℂ) ≤ Filter.codiscreteWithin Set.univ := by
      rw [Filter.codiscreteWithin]
      have hset : (Set.univ \ {(2 : ℂ)} : Set ℂ) = {(2 : ℂ)}ᶜ := by ext y; simp
      rw [← hset]
      exact le_biSup (fun x : ℂ => 𝓝[Set.univ \ {x}] x) (Set.mem_univ (2 : ℂ))
    exact hcod.filter_mono hle
  have hev_a2 : globalRankinSelbergRaw Φ φ₁ φ₂ a₀ =ᶠ[𝓝[≠] (2 : ℂ)]
      globalRankinSelbergRaw Φ φ₁ φ₂ a := by
    have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have hmem : (2 : ℂ) ∈ {z : ℂ | 1 < z.re} := by norm_num
    refine eventually_nhdsWithin_of_eventually_nhds
      (Filter.Eventually.mono (hopen.mem_nhds hmem) fun z hz => ?_)
    rw [globalRankinSelbergRaw_eq_integral_of_one_lt_re hn hΦ φ₁ φ₂ ha₀_ne hz,
      globalRankinSelbergRaw_eq_integral_of_one_lt_re hn hΦ φ₁ φ₂ ha hz]
  exact Thesis.mero_eq_on isPreconnected_univ hM_rs hM_rawa
    (Set.mem_univ (2 : ℂ)) (hev_nf2.trans hev_a2) (Set.mem_univ s)

/-- Analyticity of `globalRankinSelberg Φ φ₁ φ₂` on all of `ℂ \ {0, 1}` (including along the
entire critical line `Re(s) = 1/2`). -/
theorem analyticAt_globalRankinSelberg
    {n : ℕ} {K : Type*} [Field K] [NumberField K] (hn : 1 ≤ n)
    {Φ : (Fin n → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin n) K)
    (φ₁ φ₂ : RapidDecayAutomorphicForm n K)
    {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    AnalyticAt ℂ (globalRankinSelberg Φ φ₁ φ₂) s := by
  obtain ⟨a, ha_ne, hden_ne⟩ :=
    exists_mirabolicDenom_ne hn (1 : CFT.Hecke K) s (fun _ => ⟨hs0, hs1⟩)
  have han_raw : AnalyticAt ℂ (globalRankinSelbergRaw Φ φ₁ φ₂ a) s :=
    (analyticAt_globalRankinSelbergNum hΦ φ₁ φ₂ a s).div
      (analyticAt_mirabolicDenom n (1 : CFT.Hecke K) a s) hden_ne
  exact Thesis.mero_analytic
    (globalRankinSelberg_meromorphicNFOn Φ φ₁ φ₂ (Set.mem_univ s))
    han_raw (globalRankinSelberg_eventuallyEq_raw hn hΦ φ₁ φ₂ ha_ne s)

/-- At every `s ∈ ℂ` where `mirabolicDenom n 1 a s ≠ 0` (`|a|_{𝔸_K} ≠ 1`, `s ∉ {0, 1}`),
`globalRankinSelberg Φ φ₁ φ₂ s = globalRankinSelbergRaw Φ φ₁ φ₂ a s`. -/
theorem globalRankinSelberg_eq_raw_of_denom_ne
    {n : ℕ} {K : Type*} [Field K] [NumberField K] (hn : 1 ≤ n)
    {Φ : (Fin n → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin n) K)
    (φ₁ φ₂ : RapidDecayAutomorphicForm n K)
    {a : Idele K} (ha : Idele.moduleCharacter a ≠ 1)
    {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1)
    (hden : mirabolicDenom n (1 : CFT.Hecke K) a s ≠ 0) :
    globalRankinSelberg Φ φ₁ φ₂ s = globalRankinSelbergRaw Φ φ₁ φ₂ a s := by
  have han_lhs : ContinuousAt (globalRankinSelberg Φ φ₁ φ₂) s :=
    (analyticAt_globalRankinSelberg hn hΦ φ₁ φ₂ hs0 hs1).continuousAt
  have han_rhs : ContinuousAt (globalRankinSelbergRaw Φ φ₁ φ₂ a) s :=
    ((analyticAt_globalRankinSelbergNum hΦ φ₁ φ₂ a s).div
      (analyticAt_mirabolicDenom n (1 : CFT.Hecke K) a s) hden).continuousAt
  have hev := globalRankinSelberg_eventuallyEq_raw hn hΦ φ₁ φ₂ ha s
  have hnhds : Filter.NeBot (𝓝[≠] s) := inferInstance
  exact tendsto_nhds_unique
    (han_lhs.tendsto.mono_left nhdsWithin_le_nhds)
    ((han_rhs.tendsto.mono_left nhdsWithin_le_nhds).congr' hev.symm)

/-- At every `s ∈ ℂ \ {0, 1}` (in particular everywhere on the critical line `Re(s) = 1/2`),
`globalRankinSelberg Φ φ₁ φ₂ s` equals the convergent integral
`∫_{normOneFundDomain n K} φ₁(g) conj(φ₂(g)) mirabolicEisenstein Φ 1 g s dμ(g)`. -/
theorem globalRankinSelberg_eq_integral_mirabolicEisenstein
    {n : ℕ} {K : Type*} [Field K] [NumberField K] (hn : 1 ≤ n)
    {Φ : (Fin n → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin n) K)
    (φ₁ φ₂ : RapidDecayAutomorphicForm n K)
    {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    globalRankinSelberg Φ φ₁ φ₂ s =
      ∫ g in normOneFundDomain n K,
        (φ₁.toFun g.val * starRingEnd ℂ (φ₂.toFun g.val)) *
          mirabolicEisenstein Φ 1 g.val s
        ∂adelicGLNormOneHaar n K := by
  obtain ⟨a, ha_ne, hden_ne⟩ :=
    exists_mirabolicDenom_ne hn (1 : CFT.Hecke K) s (fun _ => ⟨hs0, hs1⟩)
  rw [globalRankinSelberg_eq_raw_of_denom_ne hn hΦ φ₁ φ₂ ha_ne hs0 hs1 hden_ne]
  unfold globalRankinSelbergRaw globalRankinSelbergNum
  rw [← integral_div]
  refine integral_congr_ae (.of_forall fun g => ?_)
  dsimp only
  rw [mul_div_assoc]
  congr 1
  change mirabolicRaw Φ 1 g.val a s = mirabolicEisenstein Φ 1 g.val s
  have han_eis : ContinuousAt (mirabolicEisenstein Φ 1 g.val) s :=
    (mirabolicEisenstein_analyticAt hn hΦ 1 g.val s (fun _ => ⟨hs0, hs1⟩)).continuousAt
  have han_raw : ContinuousAt (mirabolicRaw Φ 1 g.val a) s :=
    ((analyticAt_mirabolicCompletedNum hΦ 1 g.val a s).div
      (analyticAt_mirabolicDenom n (1 : CFT.Hecke K) a s) hden_ne).continuousAt
  have hev := mirabolicEisenstein_eventuallyEq_raw hn hΦ 1 g.val ha_ne s
  have hnhds : Filter.NeBot (𝓝[≠] s) := inferInstance
  exact tendsto_nhds_unique
    (han_raw.tendsto.mono_left nhdsWithin_le_nhds)
    ((han_eis.tendsto.mono_left nhdsWithin_le_nhds).congr' hev)

private lemma meromorphicNFOn_comp_one_sub_rs {f : ℂ → ℂ} (hf : MeromorphicNFOn f Set.univ) :
    MeromorphicNFOn (fun s : ℂ => f (1 - s)) Set.univ := by
  intro s₀ _
  have hcont : Continuous (fun s : ℂ => 1 - s) := continuous_const.sub continuous_id
  rcases hf (Set.mem_univ (1 - s₀)) with hzero | ⟨m, g, hg_an, hg_ne, hgev⟩
  · left
    exact ((hcont.tendsto s₀).eventually hzero).mono fun s hs => hs
  · right
    let g' (s : ℂ) : ℂ := (-1 : ℂ) ^ m * g (1 - s)
    have hg'_an : AnalyticAt ℂ g' s₀ :=
      analyticAt_const.mul (hg_an.comp (analyticAt_const.sub analyticAt_id))
    have hg'_ne : g' s₀ ≠ 0 :=
      mul_ne_zero (zpow_ne_zero m (by norm_num)) hg_ne
    refine ⟨m, g', hg'_an, hg'_ne, ?_⟩
    refine ((hcont.tendsto s₀).eventually hgev).mono fun s hs => ?_
    change f (1 - s) = (s - s₀) ^ m * ((-1 : ℂ) ^ m * g (1 - s))
    have hs' : f (1 - s) = ((1 - s) - (1 - s₀)) ^ m * g (1 - s) := hs
    have hsub : (1 - s) - (1 - s₀) = (-1 : ℂ) * (s - s₀) := by ring
    rw [hs', hsub, mul_zpow]
    ring

/-- Exact phase-free global functional equation of `globalRankinSelberg` across all of `ℂ`:
`Ψ(Φ, φ₁, φ₂, s) = Ψ(Φ̂, φ̃₁, φ̃₂, 1 - s)`. -/
theorem globalRankinSelberg_functional_equation
    {n : ℕ} {K : Type*} [Field K] [NumberField K] (hn : 1 ≤ n)
    {Φ : (Fin n → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin n) K)
    (φ₁ φ₂ : RapidDecayAutomorphicForm n K) (s : ℂ) :
    globalRankinSelberg Φ φ₁ φ₂ s =
      globalRankinSelberg (vecFourier (Fin n) K Φ)
        φ₁.contragredient φ₂.contragredient (1 - s) := by
  let a₀ := mirabolicBaseIdele K
  have ha₀_ne : Idele.moduleCharacter a₀ ≠ 1 :=
    (one_lt_mirabolicBaseIdele_moduleCharacter K).ne'
  have ha₀_inv_ne : Idele.moduleCharacter a₀⁻¹ ≠ 1 := by
    rw [map_inv]
    exact inv_ne_one.mpr ha₀_ne
  have hraw_fe : ∀ z : ℂ, globalRankinSelbergRaw Φ φ₁ φ₂ a₀ z =
      globalRankinSelbergRaw (vecFourier (Fin n) K Φ)
        φ₁.contragredient φ₂.contragredient a₀⁻¹ (1 - z) := by
    intro z
    unfold globalRankinSelbergRaw
    rw [globalRankinSelbergNum_functional_equation hΦ φ₁ φ₂ a₀ z]
    have hden := mirabolicDenom_dual n (1 : CFT.Hecke K) a₀ z
    rw [inv_one] at hden
    rw [hden]
  have hev_lhs := globalRankinSelberg_eventuallyEq_raw hn hΦ φ₁ φ₂ ha₀_ne 2
  have hev_rhs_at := globalRankinSelberg_eventuallyEq_raw hn (vecFourier_mem hΦ)
    φ₁.contragredient φ₂.contragredient ha₀_inv_ne (-1 : ℂ)
  have hev_rhs : (fun z : ℂ =>
      globalRankinSelberg (vecFourier (Fin n) K Φ)
        φ₁.contragredient φ₂.contragredient (1 - z)) =ᶠ[𝓝[≠] (2 : ℂ)]
      fun z => globalRankinSelbergRaw (vecFourier (Fin n) K Φ)
        φ₁.contragredient φ₂.contragredient a₀⁻¹ (1 - z) := by
    have htend : Tendsto (fun z : ℂ => 1 - z) (𝓝[≠] (2 : ℂ)) (𝓝[≠] (-1 : ℂ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hc : Continuous (fun z : ℂ => 1 - z) := continuous_const.sub continuous_id
        have hval : (1 : ℂ) - 2 = -1 := by norm_num
        simpa [hval] using hc.tendsto (2 : ℂ) |>.mono_left nhdsWithin_le_nhds
      · refine eventually_nhdsWithin_iff.mpr (.of_forall fun z hz => ?_)
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hz ⊢
        intro h1
        apply hz
        linear_combination -h1
    exact htend.eventually hev_rhs_at
  have hev_eq : globalRankinSelberg Φ φ₁ φ₂ =ᶠ[𝓝[≠] (2 : ℂ)]
      fun z => globalRankinSelberg (vecFourier (Fin n) K Φ)
        φ₁.contragredient φ₂.contragredient (1 - z) :=
    (hev_lhs.trans (.of_forall hraw_fe)).trans hev_rhs.symm
  have hfe_fun := Thesis.meroNF_ext
    (globalRankinSelberg_meromorphicNFOn Φ φ₁ φ₂)
    (meromorphicNFOn_comp_one_sub_rs
      (globalRankinSelberg_meromorphicNFOn (vecFourier (Fin n) K Φ)
        φ₁.contragredient φ₂.contragredient))
    hev_eq
  exact congrFun hfe_fun s

/-- Exact evaluation of `globalRankinSelbergNum Φ φ₁ φ₂ (mirabolicBaseIdele K)` at `s = 1`
in terms of `Φ̂(0)` and `normOneInner φ₁ φ₂`. -/
theorem globalRankinSelbergNum_at_one
    {n : ℕ} {K : Type*} [Field K] [NumberField K]
    {Φ : (Fin n → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin n) K)
    (φ₁ φ₂ : RapidDecayAutomorphicForm n K) :
    globalRankinSelbergNum Φ φ₁ φ₂ (mirabolicBaseIdele K) 1 =
      (1 - ((Real.exp 1 ^ n : ℝ) : ℂ)⁻¹) *
        ((Idele.classSlice K).real (ideleShell (mirabolicBaseIdele K)) : ℂ) *
        vecFourier (Fin n) K Φ 0 * normOneInner φ₁ φ₂ := by
  unfold globalRankinSelbergNum normOneInner
  simp_rw [mirabolicCompletedNum_one_at_one hΦ,
    mul_comm (_ * _) (_ * _ * vecFourier (Fin n) K Φ 0)]
  rw [integral_const_mul]

/-- Exact `s = 1` residue limit for `globalRankinSelberg Φ φ₁ φ₂`:
`lim_{s → 1, s ≠ 1} (s - 1) Ψ(Φ, φ₁, φ₂, s) =
 (μ(ideleShell a₀) / n) · Φ̂(0) · ⟨φ₁, φ₂⟩_{G¹}`. -/
theorem globalRankinSelberg_residue_tendsto_at_one
    {n : ℕ} {K : Type*} [Field K] [NumberField K] (hn : 1 ≤ n)
    {Φ : (Fin n → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin n) K)
    (φ₁ φ₂ : RapidDecayAutomorphicForm n K) :
    Tendsto (fun s : ℂ => (s - 1) * globalRankinSelberg Φ φ₁ φ₂ s) (𝓝[≠] (1 : ℂ))
      (𝓝 ((((Idele.classSlice K).real (ideleShell (mirabolicBaseIdele K)) / (n : ℝ) : ℝ) : ℂ) *
        vecFourier (Fin n) K Φ 0 * normOneInner φ₁ φ₂)) := by
  let a₀ := mirabolicBaseIdele K
  have ha₀_ne : Idele.moduleCharacter a₀ ≠ 1 :=
    (one_lt_mirabolicBaseIdele_moduleCharacter K).ne'
  obtain ⟨hden1, hden_deriv⟩ := hasDerivAt_mirabolicDenom_one_at_one (K := K) n
  have h1_sub_ne : (1 - ((Real.exp 1 ^ n : ℝ) : ℂ)⁻¹) ≠ 0 := by
    have hlt : (Real.exp 1 ^ n)⁻¹ < (1 : ℝ) :=
      inv_lt_one_of_one_lt₀ (one_lt_pow₀ (Real.one_lt_exp_iff.mpr zero_lt_one) (by omega))
    intro h0
    have hre := congrArg Complex.re h0
    simp only [Complex.sub_re, Complex.one_re, ← Complex.ofReal_inv, Complex.ofReal_re,
      Complex.zero_re] at hre
    linarith
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hderiv_ne : (1 - ((Real.exp 1 ^ n : ℝ) : ℂ)⁻¹) * (n : ℂ) ≠ 0 :=
    mul_ne_zero h1_sub_ne hn_ne
  have hslope : Tendsto (fun s : ℂ => mirabolicDenom n 1 a₀ s / (s - 1)) (𝓝[≠] (1 : ℂ))
      (𝓝 ((1 - ((Real.exp 1 ^ n : ℝ) : ℂ)⁻¹) * (n : ℂ))) := by
    have hs := hasDerivAt_iff_tendsto_slope.mp hden_deriv
    refine hs.congr' (eventually_nhdsWithin_iff.mpr (.of_forall fun s _ => ?_))
    dsimp only [a₀]
    simp [slope_def_field, hden1]
  have hnum_tend : Tendsto (globalRankinSelbergNum Φ φ₁ φ₂ a₀) (𝓝[≠] (1 : ℂ))
      (𝓝 ((1 - ((Real.exp 1 ^ n : ℝ) : ℂ)⁻¹) *
        ((Idele.classSlice K).real (ideleShell a₀) : ℂ) *
        vecFourier (Fin n) K Φ 0 * normOneInner φ₁ φ₂)) := by
    rw [← globalRankinSelbergNum_at_one hΦ φ₁ φ₂]
    exact (analyticAt_globalRankinSelbergNum hΦ φ₁ φ₂ a₀ 1).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  have hquot_tend := hnum_tend.div hslope hderiv_ne
  have hval_eq :
      ((1 - ((Real.exp 1 ^ n : ℝ) : ℂ)⁻¹) *
          ((Idele.classSlice K).real (ideleShell a₀) : ℂ) *
          vecFourier (Fin n) K Φ 0 * normOneInner φ₁ φ₂) /
        ((1 - ((Real.exp 1 ^ n : ℝ) : ℂ)⁻¹) * (n : ℂ)) =
      (((Idele.classSlice K).real (ideleShell a₀) / (n : ℝ) : ℝ) : ℂ) *
        vecFourier (Fin n) K Φ 0 * normOneInner φ₁ φ₂ := by
    rw [Complex.ofReal_div, Complex.ofReal_natCast,
      mul_assoc (1 - ((Real.exp 1 ^ n : ℝ) : ℂ)⁻¹),
      mul_assoc (1 - ((Real.exp 1 ^ n : ℝ) : ℂ)⁻¹),
      mul_div_mul_left _ _ h1_sub_ne]
    ring
  rw [hval_eq] at hquot_tend
  have hev_rs := globalRankinSelberg_eventuallyEq_raw hn hΦ φ₁ φ₂ ha₀_ne 1
  have hev_fn : (fun s : ℂ =>
      globalRankinSelbergNum Φ φ₁ φ₂ a₀ s / (mirabolicDenom n 1 a₀ s / (s - 1))) =ᶠ[𝓝[≠] (1 : ℂ)]
      fun s : ℂ => (s - 1) * globalRankinSelberg Φ φ₁ φ₂ s := by
    refine hev_rs.mono fun s hs => ?_
    dsimp only
    by_cases hsub : s - 1 = 0
    · rw [hsub, zero_mul, div_zero, div_zero]
    · rw [hs]
      unfold globalRankinSelbergRaw
      rw [div_div_eq_mul_div, mul_comm _ (s - 1), mul_div_assoc]
  exact hquot_tend.congr' hev_fn

lemma meromorphicOrderAt_eq_neg_one_of_residue_tendsto
    {F : ℂ → ℂ} {s₀ R : ℂ} (hnf : MeromorphicNFAt F s₀)
    (htend : Tendsto (fun s : ℂ => (s - s₀) * F s) (𝓝[≠] s₀) (𝓝 R)) (hR : R ≠ 0) :
    meromorphicOrderAt F s₀ = ((-1 : ℤ) : WithTop ℤ) := by
  have hnhds : Filter.NeBot (𝓝[≠] s₀) := inferInstance
  have hmero : MeromorphicAt F s₀ := hnf.meromorphicAt
  rcases hnf with hzero | ⟨m, g_reg, hg_an, hg_ne, hgev⟩
  · exfalso
    have h0_tend : Tendsto (fun s : ℂ => (s - s₀) * F s) (𝓝[≠] s₀) (𝓝 (0 : ℂ)) := by
      refine tendsto_const_nhds.congr' ?_
      refine (Filter.Eventually.filter_mono nhdsWithin_le_nhds hzero).mono fun s hs => ?_
      change (0 : ℂ) = (s - s₀) * F s
      rw [show F s = 0 from hs, mul_zero]
    exact hR (tendsto_nhds_unique htend h0_tend)
  · have hm_eq : m = -1 := by
      by_cases hm_nonneg : 0 ≤ m
      · exfalso
        lift m to ℕ using hm_nonneg
        have hsub_tend : Tendsto (fun s : ℂ => (s - s₀) ^ (m + 1) * g_reg s)
            (𝓝[≠] s₀) (𝓝 (0 : ℂ)) := by
          have hc : ContinuousAt (fun s : ℂ => (s - s₀) ^ (m + 1) * g_reg s) s₀ :=
            ((continuousAt_id.sub continuousAt_const).pow (m + 1)).mul hg_an.continuousAt
          have hval : (s₀ - s₀) ^ (m + 1) * g_reg s₀ = 0 := by simp
          have ht : Tendsto (fun s : ℂ => (s - s₀) ^ (m + 1) * g_reg s) (𝓝[≠] s₀)
              (𝓝 ((s₀ - s₀) ^ (m + 1) * g_reg s₀)) :=
            hc.tendsto.mono_left nhdsWithin_le_nhds
          rwa [hval] at ht
        have hev_m : (fun s : ℂ => (s - s₀) ^ (m + 1) * g_reg s) =ᶠ[𝓝[≠] s₀]
            fun s : ℂ => (s - s₀) * F s := by
          refine (Filter.Eventually.filter_mono nhdsWithin_le_nhds hgev).mono fun s hs => ?_
          dsimp only
          have hs' : F s = (s - s₀) ^ (m : ℤ) * g_reg s := hs
          rw [hs', zpow_natCast, pow_succ', mul_assoc]
        exact hR (tendsto_nhds_unique htend (hsub_tend.congr' hev_m))
      · by_cases hm_neg1 : m = -1
        · exact hm_neg1
        · exfalso
          have hm_le_neg2 : m ≤ -2 := by omega
          let k : ℕ := (-m - 1).toNat
          have hk_cast : (k : ℤ) = -m - 1 := Int.toNat_of_nonneg (by omega)
          have hk_ne0 : k ≠ 0 := by
            intro hk0
            rw [hk0] at hk_cast
            omega
          have hpow_zero : Tendsto (fun s : ℂ => (s - s₀) ^ k) (𝓝[≠] s₀) (𝓝 (0 : ℂ)) := by
            have hc : ContinuousAt (fun s : ℂ => (s - s₀) ^ k) s₀ :=
              (continuousAt_id.sub continuousAt_const).pow k
            have hval : (s₀ - s₀) ^ k = 0 := by rw [sub_self, zero_pow hk_ne0]
            have ht : Tendsto (fun s : ℂ => (s - s₀) ^ k) (𝓝[≠] s₀) (𝓝 ((s₀ - s₀) ^ k)) :=
              hc.tendsto.mono_left nhdsWithin_le_nhds
            rwa [hval] at ht
          have hprod_zero : Tendsto (fun s : ℂ => (s - s₀) ^ k * ((s - s₀) * F s))
              (𝓝[≠] s₀) (𝓝 (0 : ℂ)) := by
            simpa using hpow_zero.mul htend
          have hev_g : (fun s : ℂ => (s - s₀) ^ k * ((s - s₀) * F s)) =ᶠ[𝓝[≠] s₀] g_reg := by
            refine (eventually_mem_nhdsWithin.and
              (Filter.Eventually.filter_mono nhdsWithin_le_nhds hgev)).mono fun s ⟨hs_ne, hs⟩ => ?_
            dsimp only
            have hsub_ne : s - s₀ ≠ 0 := sub_ne_zero.mpr hs_ne
            have hs' : F s = (s - s₀) ^ m * g_reg s := hs
            rw [hs', ← zpow_natCast (s - s₀) k]
            calc (s - s₀) ^ (k : ℤ) * ((s - s₀) * ((s - s₀) ^ m * g_reg s))
                = ((s - s₀) ^ (k : ℤ) * (s - s₀) ^ (1 : ℤ) * (s - s₀) ^ m) * g_reg s := by
                  rw [zpow_one]; ring
              _ = (s - s₀) ^ ((k : ℤ) + 1 + m) * g_reg s := by
                  rw [← zpow_add₀ hsub_ne, ← zpow_add₀ hsub_ne]
              _ = g_reg s := by
                  have hexp0 : (k : ℤ) + 1 + m = 0 := by omega
                  rw [hexp0, zpow_zero, one_mul]
          have hg_zero := tendsto_nhds_unique (hprod_zero.congr' hev_g)
            (hg_an.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
          exact hg_ne hg_zero.symm
    subst hm_eq
    exact (meromorphicOrderAt_eq_int_iff hmero).mpr
      ⟨g_reg, hg_an, hg_ne, Filter.Eventually.filter_mono nhdsWithin_le_nhds hgev⟩

private lemma analyticAt_of_meromorphicNFAt_of_residue_zero
    {F : ℂ → ℂ} {s₀ : ℂ} (hnf : MeromorphicNFAt F s₀)
    (htend : Tendsto (fun s : ℂ => (s - s₀) * F s) (𝓝[≠] s₀) (𝓝 (0 : ℂ))) :
    AnalyticAt ℂ F s₀ := by
  have hnhds : Filter.NeBot (𝓝[≠] s₀) := inferInstance
  rcases hnf with hzero | ⟨m, g_reg, hg_an, hg_ne, hgev⟩
  · exact analyticAt_const.congr hzero.symm
  · by_cases hm_nonneg : 0 ≤ m
    · lift m to ℕ using hm_nonneg
      have han_model : AnalyticAt ℂ (fun s : ℂ => (s - s₀) ^ m * g_reg s) s₀ :=
        ((analyticAt_id.sub analyticAt_const).pow m).mul hg_an
      have hgev_nat : F =ᶠ[𝓝 s₀] fun s : ℂ => (s - s₀) ^ m * g_reg s := by
        refine hgev.mono fun s hs => ?_
        have hs' : F s = (s - s₀) ^ (m : ℤ) * g_reg s := hs
        simpa only [zpow_natCast] using hs'
      exact han_model.congr hgev_nat.symm
    · exfalso
      let k : ℕ := (-m - 1).toNat
      have hk_cast : (k : ℤ) = -m - 1 := Int.toNat_of_nonneg (by omega)
      have hpow_tend : Tendsto (fun s : ℂ => (s - s₀) ^ k) (𝓝[≠] s₀) (𝓝 ((0 : ℂ) ^ k)) := by
        have hc : ContinuousAt (fun s : ℂ => (s - s₀) ^ k) s₀ :=
          (continuousAt_id.sub continuousAt_const).pow k
        have ht : Tendsto (fun s : ℂ => (s - s₀) ^ k) (𝓝[≠] s₀) (𝓝 ((s₀ - s₀) ^ k)) :=
          hc.tendsto.mono_left nhdsWithin_le_nhds
        simpa only [sub_self] using ht
      have hprod_zero : Tendsto (fun s : ℂ => (s - s₀) ^ k * ((s - s₀) * F s))
          (𝓝[≠] s₀) (𝓝 (0 : ℂ)) := by
        simpa only [mul_zero] using hpow_tend.mul htend
      have hev_g : (fun s : ℂ => (s - s₀) ^ k * ((s - s₀) * F s)) =ᶠ[𝓝[≠] s₀] g_reg := by
        refine (eventually_mem_nhdsWithin.and
          (Filter.Eventually.filter_mono nhdsWithin_le_nhds hgev)).mono fun s ⟨hs_ne, hs⟩ => ?_
        dsimp only
        have hsub_ne : s - s₀ ≠ 0 := sub_ne_zero.mpr hs_ne
        have hs' : F s = (s - s₀) ^ m * g_reg s := hs
        rw [hs', ← zpow_natCast (s - s₀) k]
        calc (s - s₀) ^ (k : ℤ) * ((s - s₀) * ((s - s₀) ^ m * g_reg s))
            = ((s - s₀) ^ (k : ℤ) * (s - s₀) ^ (1 : ℤ) * (s - s₀) ^ m) * g_reg s := by
              rw [zpow_one]; ring
          _ = (s - s₀) ^ ((k : ℤ) + 1 + m) * g_reg s := by
              rw [← zpow_add₀ hsub_ne, ← zpow_add₀ hsub_ne]
          _ = g_reg s := by
              have hexp0 : (k : ℤ) + 1 + m = 0 := by omega
              rw [hexp0, zpow_zero, one_mul]
      have hg_zero := tendsto_nhds_unique (hprod_zero.congr' hev_g)
        (hg_an.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      exact hg_ne hg_zero.symm

/-- Exact simple pole (`meromorphicOrderAt = -1`) of `globalRankinSelberg Φ φ₁ φ₂` at `s = 1`
whenever `Φ̂(0) ≠ 0` and `normOneInner φ₁ φ₂ ≠ 0`. -/
theorem globalRankinSelberg_meromorphicOrderAt_one
    {n : ℕ} {K : Type*} [Field K] [NumberField K] (hn : 1 ≤ n)
    {Φ : (Fin n → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin n) K)
    (φ₁ φ₂ : RapidDecayAutomorphicForm n K)
    (hΦ_hat0 : vecFourier (Fin n) K Φ 0 ≠ 0)
    (hinner : normOneInner φ₁ φ₂ ≠ 0) :
    meromorphicOrderAt (globalRankinSelberg Φ φ₁ φ₂) 1 = ((-1 : ℤ) : WithTop ℤ) := by
  have hvol_pos : 0 < (Idele.classSlice K).real (ideleShell (mirabolicBaseIdele K)) :=
    (ideleShell_measure_pos_and_lt_top (one_lt_mirabolicBaseIdele_moduleCharacter K)).2.2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hn)
  have hR_ne :
      ((((Idele.classSlice K).real (ideleShell (mirabolicBaseIdele K)) / (n : ℝ) : ℝ) : ℂ) *
        vecFourier (Fin n) K Φ 0 * normOneInner φ₁ φ₂) ≠ 0 :=
    mul_ne_zero
      (mul_ne_zero (Complex.ofReal_ne_zero.mpr (div_pos hvol_pos hn_pos).ne') hΦ_hat0)
      hinner
  exact meromorphicOrderAt_eq_neg_one_of_residue_tendsto
    (globalRankinSelberg_meromorphicNFOn Φ φ₁ φ₂ (Set.mem_univ 1))
    (globalRankinSelberg_residue_tendsto_at_one hn hΦ φ₁ φ₂) hR_ne

/-- Diagonal self-Rankin–Selberg simple pole theorem: for every `φ : RapidDecayAutomorphicForm n K`
(`n ≥ 1`) nonvanishing at some `g₀ ∈ G¹`, `globalRankinSelberg (standardVectorTest n K).eval φ φ`
has an exact simple pole (`meromorphicOrderAt = -1`) at `s = 1`. -/
theorem globalRankinSelberg_self_meromorphicOrderAt_one
    {n : ℕ} {K : Type*} [Field K] [NumberField K] (hn : 1 ≤ n)
    (φ : RapidDecayAutomorphicForm n K)
    (h_ne : ∃ g₀ : AdelicGLNormOne n K, φ.toFun g₀.val ≠ 0) :
    meromorphicOrderAt
      (globalRankinSelberg (standardVectorTest n K).eval φ φ) 1 = ((-1 : ℤ) : WithTop ℤ) := by
  refine globalRankinSelberg_meromorphicOrderAt_one hn
    (standardVectorTest_mem_schwartzBruhat n K) φ φ ?_ (normOneInner_self_re_pos φ h_ne).2
  rw [vecFourier_standardVectorTest_zero]
  exact one_ne_zero

/-- Global orthogonality implies entirety on all of `ℂ`: whenever `⟨φ₁, φ₂⟩_{G¹} = 0`, both the
`s = 1` residue and (via `globalRankinSelberg_functional_equation` + `normOneInner_contragredient`)
the `s = 0` residue vanish, so `globalRankinSelberg Φ φ₁ φ₂` is analytic at every `s ∈ ℂ`. -/
theorem entire_globalRankinSelberg_of_inner_zero
    {n : ℕ} {K : Type*} [Field K] [NumberField K] (hn : 1 ≤ n)
    {Φ : (Fin n → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin n) K)
    (φ₁ φ₂ : RapidDecayAutomorphicForm n K)
    (hinner : normOneInner φ₁ φ₂ = 0) (s : ℂ) :
    AnalyticAt ℂ (globalRankinSelberg Φ φ₁ φ₂) s := by
  have han1_for : ∀ {Ψ : (Fin n → Adele K) → ℂ} (hΨ : Ψ ∈ SchwartzBruhat (Fin n) K)
      (ψ₁ ψ₂ : RapidDecayAutomorphicForm n K),
      normOneInner ψ₁ ψ₂ = 0 → AnalyticAt ℂ (globalRankinSelberg Ψ ψ₁ ψ₂) 1 := by
    intro Ψ hΨ ψ₁ ψ₂ h0
    have htend := globalRankinSelberg_residue_tendsto_at_one hn hΨ ψ₁ ψ₂
    rw [h0, mul_zero] at htend
    exact analyticAt_of_meromorphicNFAt_of_residue_zero
      (globalRankinSelberg_meromorphicNFOn Ψ ψ₁ ψ₂ (Set.mem_univ 1)) htend
  by_cases hs1 : s = 1
  · subst hs1
    exact han1_for hΦ φ₁ φ₂ hinner
  · by_cases hs0 : s = 0
    · subst hs0
      have hfe : globalRankinSelberg Φ φ₁ φ₂ =
          fun z : ℂ => globalRankinSelberg (vecFourier (Fin n) K Φ)
            φ₁.contragredient φ₂.contragredient (1 - z) :=
        funext (globalRankinSelberg_functional_equation hn hΦ φ₁ φ₂)
      rw [hfe]
      have hinner_cg : normOneInner φ₁.contragredient φ₂.contragredient = 0 := by
        rw [normOneInner_contragredient, hinner]
      have han_dual := han1_for (vecFourier_mem hΦ)
        φ₁.contragredient φ₂.contragredient hinner_cg
      have h10 : (1 : ℂ) - 0 = 1 := by norm_num
      rw [← h10] at han_dual
      exact han_dual.comp (analyticAt_const.sub analyticAt_id)
    · exact analyticAt_globalRankinSelberg hn hΦ φ₁ φ₂ hs0 hs1

end GlobalRankinSelbergPairingContinuationAndResidue


section GlobalRankinSelbergMirabolicUnfoldingAndBridge

/-- Coset translate `(Quotient.out c)⁻¹ • normOneFundDomain (m + 1) K` inside
`AdelicGLNormOne (m + 1) K` for a left coset
`c ∈ GL_{m+1}(K) ⧸ mirabolicSubgroup (m + 1) K`. -/
def mirabolicCosetTile (m : ℕ) (K : Type*) [Field K] [NumberField K]
    (c : Matrix.GeneralLinearGroup (Fin (m + 1)) K ⧸ mirabolicSubgroup (m + 1) K) :
    Set (AdelicGLNormOne (m + 1) K) :=
  (fun g : AdelicGLNormOne (m + 1) K =>
    rationalGLNormOne (m + 1) K (Quotient.out c)⁻¹ * g) '' normOneFundDomain (m + 1) K

/-- Countable disjoint union of coset tiles forming an explicit Borel fundamental domain for
`P_{m+1}(K)` in `AdelicGLNormOne (m + 1) K`. -/
def mirabolicTiledFundDomain (m : ℕ) (K : Type*) [Field K] [NumberField K] :
    Set (AdelicGLNormOne (m + 1) K) :=
  ⋃ c : Matrix.GeneralLinearGroup (Fin (m + 1)) K ⧸ mirabolicSubgroup (m + 1) K,
    mirabolicCosetTile m K c

instance countable_mirabolicCosetQuotient (m : ℕ) (K : Type*) [Field K] [NumberField K] :
    Countable (Matrix.GeneralLinearGroup (Fin (m + 1)) K ⧸ mirabolicSubgroup (m + 1) K) :=
  Quotient.countable

theorem measurableSet_mirabolicCosetTile (m : ℕ) (K : Type*) [Field K] [NumberField K]
    (c : Matrix.GeneralLinearGroup (Fin (m + 1)) K ⧸ mirabolicSubgroup (m + 1) K) :
    MeasurableSet (mirabolicCosetTile m K c) :=
  (Homeomorph.mulLeft (rationalGLNormOne (m + 1) K (Quotient.out c)⁻¹)).toMeasurableEquiv
    |>.measurableSet_image.mpr (measurableSet_normOneFundDomain (m + 1) K)

theorem measurableSet_mirabolicTiledFundDomain (m : ℕ) (K : Type*) [Field K] [NumberField K] :
    MeasurableSet (mirabolicTiledFundDomain m K) :=
  MeasurableSet.iUnion (measurableSet_mirabolicCosetTile m K)

theorem pairwise_disjoint_mirabolicCosetTile (m : ℕ) (K : Type*) [Field K] [NumberField K] :
    Pairwise (Function.onFun Disjoint (mirabolicCosetTile m K)) := by
  intro c₁ c₂ hc_ne
  change Disjoint (mirabolicCosetTile m K c₁) (mirabolicCosetTile m K c₂)
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  rcases hx₁ with ⟨g₁, hg₁, rfl⟩
  rcases hx₂ with ⟨g₂, hg₂, hEq⟩
  dsimp only at hEq
  let γ₁ := Quotient.out c₁
  let γ₂ := Quotient.out c₂
  have hEq' : rationalGLNormOne (m + 1) K γ₂⁻¹ * g₂ = rationalGLNormOne (m + 1) K γ₁⁻¹ * g₁ := hEq
  have htrans : rationalGLNormOne (m + 1) K (γ₂ * γ₁⁻¹) * g₁ = g₂ := by
    rw [map_mul, mul_assoc, ← hEq', ← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]
  obtain ⟨u₀, _, huniq⟩ := normOneFundDomain_unique (m + 1) K g₁
  let u_id : (rationalGLNormOne (m + 1) K).range := ⟨1, ⟨1, map_one _⟩⟩
  let u_δ : (rationalGLNormOne (m + 1) K).range :=
    ⟨rationalGLNormOne (m + 1) K (γ₂ * γ₁⁻¹), ⟨γ₂ * γ₁⁻¹, rfl⟩⟩
  have hid_mem : (u_id : AdelicGLNormOne (m + 1) K) * g₁ ∈ normOneFundDomain (m + 1) K := by
    change 1 * g₁ ∈ normOneFundDomain (m + 1) K
    rwa [one_mul]
  have hδ_mem : (u_δ : AdelicGLNormOne (m + 1) K) * g₁ ∈ normOneFundDomain (m + 1) K := by
    change rationalGLNormOne (m + 1) K (γ₂ * γ₁⁻¹) * g₁ ∈ normOneFundDomain (m + 1) K
    rwa [htrans]
  have hu_eq : u_δ = u_id := (huniq u_δ hδ_mem).trans (huniq u_id hid_mem).symm
  have hγ_prod : γ₂ * γ₁⁻¹ = 1 := by
    apply rationalGLNormOne_injective (m + 1) K
    have hv_eq : (u_δ : AdelicGLNormOne (m + 1) K) = (u_id : AdelicGLNormOne (m + 1) K) :=
      congrArg Subtype.val hu_eq
    simpa only [u_δ, u_id, map_one] using hv_eq
  have hγ_eq : γ₁ = γ₂ := (mul_inv_eq_one.mp hγ_prod).symm
  apply hc_ne
  calc c₁ = ⟦γ₁⟧ := (Quotient.out_eq c₁).symm
    _ = ⟦γ₂⟧ := by rw [hγ_eq]
    _ = c₂ := Quotient.out_eq c₂

theorem isFundamentalDomain_mirabolicTiledFundDomain
    (m : ℕ) (K : Type*) [Field K] [NumberField K] :
    IsFundamentalDomain (mirabolicNormOneSubgroup (m + 1) K)
      (mirabolicTiledFundDomain m K) (adelicGLNormOneHaar (m + 1) K) := by
  refine IsFundamentalDomain.mk' (measurableSet_mirabolicTiledFundDomain m K).nullMeasurableSet
    fun x => ?_
  obtain ⟨u₀, hu₀, huniq⟩ := normOneFundDomain_unique (m + 1) K x
  obtain ⟨γ₀, hγ₀⟩ := u₀.2
  let c₀ : Matrix.GeneralLinearGroup (Fin (m + 1)) K ⧸ mirabolicSubgroup (m + 1) K := ⟦γ₀⟧
  let δ₀ : Matrix.GeneralLinearGroup (Fin (m + 1)) K := Quotient.out c₀
  have hrel₀ : δ₀⁻¹ * γ₀ ∈ mirabolicSubgroup (m + 1) K := by
    have hq : (⟦δ₀⟧ :
        Matrix.GeneralLinearGroup (Fin (m + 1)) K ⧸ mirabolicSubgroup (m + 1) K) = ⟦γ₀⟧ :=
      Quotient.out_eq c₀
    exact QuotientGroup.leftRel_apply.mp (Quotient.exact hq)
  let p₀ : mirabolicSubgroup (m + 1) K := ⟨δ₀⁻¹ * γ₀, hrel₀⟩
  let v₀ : mirabolicNormOneSubgroup (m + 1) K :=
    ⟨rationalGLNormOne (m + 1) K p₀.1, ⟨p₀, rfl⟩⟩
  refine ⟨v₀, ?_, ?_⟩
  · change (v₀ : AdelicGLNormOne (m + 1) K) * x ∈ mirabolicTiledFundDomain m K
    refine Set.mem_iUnion.mpr ⟨c₀, (u₀ : AdelicGLNormOne (m + 1) K) * x, hu₀, ?_⟩
    change rationalGLNormOne (m + 1) K δ₀⁻¹ * ((u₀ : AdelicGLNormOne (m + 1) K) * x) =
      rationalGLNormOne (m + 1) K (δ₀⁻¹ * γ₀) * x
    rw [← hγ₀, ← mul_assoc, ← map_mul]
  · intro v hv
    have hv' : (v : AdelicGLNormOne (m + 1) K) * x ∈ mirabolicTiledFundDomain m K := hv
    obtain ⟨p, hp⟩ := v.2
    obtain ⟨c, g, hg_mem, hg_eq⟩ := Set.mem_iUnion.mp hv'
    let δ := Quotient.out c
    have hg_prod : rationalGLNormOne (m + 1) K (δ * p.1) * x = g := by
      have h1 : rationalGLNormOne (m + 1) K δ *
          (rationalGLNormOne (m + 1) K δ⁻¹ * g) =
          rationalGLNormOne (m + 1) K δ * ((v : AdelicGLNormOne (m + 1) K) * x) :=
        congrArg (fun y => rationalGLNormOne (m + 1) K δ * y) hg_eq
      have hv_val : (v : AdelicGLNormOne (m + 1) K) = rationalGLNormOne (m + 1) K p.1 := by
        rw [← hp]; rfl
      rw [← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul,
        hv_val, ← mul_assoc, ← map_mul] at h1
      exact h1.symm
    let u_cand : (rationalGLNormOne (m + 1) K).range :=
      ⟨rationalGLNormOne (m + 1) K (δ * p.1), ⟨δ * p.1, rfl⟩⟩
    have hcand_mem : (u_cand : AdelicGLNormOne (m + 1) K) * x ∈ normOneFundDomain (m + 1) K := by
      change rationalGLNormOne (m + 1) K (δ * p.1) * x ∈ normOneFundDomain (m + 1) K
      rwa [hg_prod]
    have hu_eq : u_cand = u₀ := huniq u_cand hcand_mem
    have hγ_eq : δ * p.1 = γ₀ := by
      apply rationalGLNormOne_injective (m + 1) K
      have hv_eq : (u_cand : AdelicGLNormOne (m + 1) K) = (u₀ : AdelicGLNormOne (m + 1) K) :=
        congrArg Subtype.val hu_eq
      rwa [← hγ₀] at hv_eq
    have hc_eq : c = c₀ := by
      have hq : (⟦δ⟧ :
          Matrix.GeneralLinearGroup (Fin (m + 1)) K ⧸ mirabolicSubgroup (m + 1) K) = ⟦γ₀⟧ := by
        rw [← hγ_eq]
        apply Quotient.sound
        refine QuotientGroup.leftRel_apply.mpr ?_
        have hsimp : δ⁻¹ * (δ * p.1) = p.1 := by group
        rw [hsimp]
        exact p.2
      exact (Quotient.out_eq c).symm.trans hq
    have hδ_eq : δ = δ₀ := congrArg Quotient.out hc_eq
    have hp_eq : p.1 = δ₀⁻¹ * γ₀ := by
      rw [← hγ_eq, ← hδ_eq]
      group
    apply Subtype.ext
    change (v : AdelicGLNormOne (m + 1) K) = rationalGLNormOne (m + 1) K (δ₀⁻¹ * γ₀)
    have hv_val : (v : AdelicGLNormOne (m + 1) K) = rationalGLNormOne (m + 1) K p.1 := by
      rw [← hp]; rfl
    rw [hv_val, hp_eq]

/-- Unfolded inner Mirabolic pairing over `P_{m+1}(K) \ G¹` at scale `t ∈ 𝔸_K^×`:
`∫_{mirabolicNormOneFundDomain (m + 1) K} φ₁(g) conj(φ₂(g)) Φ(t · e_{last} g) dμ(g)`. -/
def mirabolicUnfoldedInner {m : ℕ} {K : Type*} [Field K] [NumberField K]
    (Φ : (Fin (m + 1) → Adele K) → ℂ)
    (φ₁ φ₂ : RapidDecayAutomorphicForm (m + 1) K) (t : Idele K) : ℂ :=
  ∫ g in mirabolicNormOneFundDomain (m + 1) K,
    (φ₁.toFun g.val * starRingEnd ℂ (φ₂.toFun g.val)) *
      Φ (rowScaleRight t g.val (diagVec (Fin (m + 1)) K (bottomBasisRow m K)))
    ∂adelicGLNormOneHaar (m + 1) K

/-- Uniform `(g, t)`-bound on the absolute `GL_{m+1}(K) ⧸ P_{m+1}(K)` coset series of `Φ`:
there exist `C ≥ 0` and `N : ℕ` such that for all `g ∈ G¹` and `t ∈ 𝔸_K^×`:
- if `1 ≤ |t|_{𝔸_K}` and `M : ℕ` (with `C_M, N_M`), the absolute coset sum is bounded by
  `C_M * (adelicGLHeight g)^{N_M} * |t|^{-M}`;
- if `|t|_{𝔸_K} ≤ 1`, the absolute coset sum is bounded by
  `C * (adelicGLHeight g)^N * |t|^{-(m + 1)}`. -/
theorem tsum_norm_mirabolicCoset_eq_sub
    {m : ℕ} {K : Type*} [Field K] [NumberField K]
    {Φ : (Fin (m + 1) → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin (m + 1)) K)
    (g : AdelicGL (m + 1) K) (t : Idele K) :
    Summable (fun c : Matrix.GeneralLinearGroup (Fin (m + 1)) K ⧸ mirabolicSubgroup (m + 1) K =>
      ‖Φ (rowScaleRight t
        (rationalGL (m + 1) K (Quotient.out c)⁻¹ * g)
        (diagVec (Fin (m + 1)) K (bottomBasisRow m K)))‖) ∧
    (∑' c : Matrix.GeneralLinearGroup (Fin (m + 1)) K ⧸ mirabolicSubgroup (m + 1) K,
      ‖Φ (rowScaleRight t
        (rationalGL (m + 1) K (Quotient.out c)⁻¹ * g)
        (diagVec (Fin (m + 1)) K (bottomBasisRow m K)))‖) =
      ∑' ξ : {x : Fin (m + 1) → K // x ≠ 0},
        ‖Φ (rowScaleRight t g (diagVec (Fin (m + 1)) K ξ.1))‖ := by
  have hfull : Summable (fun ξ : Fin (m + 1) → K =>
      ‖Φ (rowScaleRight t g (diagVec (Fin (m + 1)) K ξ))‖) :=
    (vector_poisson (schwartzBruhat_rowScaleRight t g hΦ)).1
  have hsub : Summable (fun ξ : {x : Fin (m + 1) → K // x ≠ 0} =>
      ‖Φ (rowScaleRight t g (diagVec (Fin (m + 1)) K ξ.1))‖) :=
    hfull.comp_injective Subtype.val_injective
  have hterm_eq : ∀ c : Matrix.GeneralLinearGroup (Fin (m + 1)) K ⧸ mirabolicSubgroup (m + 1) K,
      ‖Φ (rowScaleRight t
        (rationalGL (m + 1) K (Quotient.out c)⁻¹ * g)
        (diagVec (Fin (m + 1)) K (bottomBasisRow m K)))‖ =
      ‖Φ (rowScaleRight t g (diagVec (Fin (m + 1)) K (mirabolicCosetEquiv m K c).1))‖ := by
    intro c
    have hout : (⟦Quotient.out c⟧ :
        Matrix.GeneralLinearGroup (Fin (m + 1)) K ⧸ mirabolicSubgroup (m + 1) K) = c :=
      Quotient.out_eq c
    have hrow : (mirabolicCosetEquiv m K c).1 =
        bottomBasisRow m K ᵥ*
          ((Quotient.out c)⁻¹ : Matrix.GeneralLinearGroup (Fin (m + 1)) K).val :=
      congrArg Subtype.val (congrArg (mirabolicCosetEquiv m K) hout.symm)
    rw [hrow, ← rowScaleRight_rationalGL_mul]
  have hcoset_sum : Summable
      (fun c : Matrix.GeneralLinearGroup (Fin (m + 1)) K ⧸ mirabolicSubgroup (m + 1) K =>
        ‖Φ (rowScaleRight t
          (rationalGL (m + 1) K (Quotient.out c)⁻¹ * g)
          (diagVec (Fin (m + 1)) K (bottomBasisRow m K)))‖) := by
    simp_rw [hterm_eq]
    exact (mirabolicCosetEquiv m K).summable_iff.mpr hsub
  refine ⟨hcoset_sum, ?_⟩
  simp_rw [hterm_eq]
  exact (mirabolicCosetEquiv m K).tsum_eq
    (fun ξ : {x : Fin (m + 1) → K // x ≠ 0} =>
      ‖Φ (rowScaleRight t g (diagVec (Fin (m + 1)) K ξ.1))‖)

/-- Exact fixed-scale Poincaré–Mirabolic unfolding identity on `G¹`:
for every `t ∈ 𝔸_K^×`, integrating `(φ₁ * conj φ₂) * Φ(t · e_{last} g)` over
`P_{m+1}(K) \ G¹` equals integrating `(φ₁ * conj φ₂) * mirabolicTheta Φ g t` over
`GL_{m+1}(K) \ G¹`. -/
theorem mirabolicUnfoldedInner_eq_integral_mirabolicTheta
    {m : ℕ} {K : Type*} [Field K] [NumberField K]
    {Φ : (Fin (m + 1) → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin (m + 1)) K)
    (φ₁ φ₂ : RapidDecayAutomorphicForm (m + 1) K) (t : Idele K) :
    mirabolicUnfoldedInner Φ φ₁ φ₂ t =
      ∫ g in normOneFundDomain (m + 1) K,
        (φ₁.toFun g.val * starRingEnd ℂ (φ₂.toFun g.val)) * mirabolicTheta Φ g.val t
        ∂adelicGLNormOneHaar (m + 1) K := by
  let D_G := normOneFundDomain (m + 1) K
  let D_P := mirabolicNormOneFundDomain (m + 1) K
  let μ := adelicGLNormOneHaar (m + 1) K
  let k_t : AdelicGLNormOne (m + 1) K → ℂ := fun g =>
    (φ₁.toFun g.val * starRingEnd ℂ (φ₂.toFun g.val)) *
      Φ (rowScaleRight t g.val (diagVec (Fin (m + 1)) K (bottomBasisRow m K)))
  have hΦ_cont : Continuous Φ := (schwartzBruhat_summation hΦ).1
  have hk_cont : Continuous k_t := by
    refine (φ₁.continuous_normOne.mul (Complex.continuous_conj.comp φ₂.continuous_normOne)).mul ?_
    refine hΦ_cont.comp (continuous_pi fun j => ?_)
    have hvec : Continuous (fun g : AdelicGLNormOne (m + 1) K =>
        (diagVec (Fin (m + 1)) K (bottomBasisRow m K) ᵥ* g.val.val) j) := by
      change Continuous (fun g : AdelicGLNormOne (m + 1) K =>
        ∑ i : Fin (m + 1),
          diagVec (Fin (m + 1)) K (bottomBasisRow m K) i * g.val.val i j)
      refine continuous_finsetSum Finset.univ fun i _ => ?_
      have hrow : Continuous (fun M : Matrix (Fin (m + 1)) (Fin (m + 1)) (Adele K) => M i) :=
        continuous_apply i
      exact continuous_const.mul
        ((continuous_apply j).comp (hrow.comp (Units.continuous_val.comp continuous_adelicGLNormOne_val)))
    exact continuous_const.mul hvec
  have hk_inv : ∀ (v : mirabolicNormOneSubgroup (m + 1) K) (g : AdelicGLNormOne (m + 1) K),
      k_t (v • g) = k_t g := by
    intro v g
    obtain ⟨p, hp⟩ := v.2
    have hvg : (v • g).val = rationalGL (m + 1) K p.1 * g.val := by
      change ((v : AdelicGLNormOne (m + 1) K) * g).val = rationalGL (m + 1) K p.1 * g.val
      rw [AdelicGLNormOne.val_mul, ← hp]
      rfl
    have hrow_fix : bottomBasisRow m K ᵥ* p.1.val = bottomBasisRow m K :=
      (mem_mirabolicSubgroup_iff_vecMul_bottomBasisRow p.1).mp p.2
    dsimp only [k_t]
    rw [hvg, φ₁.automorphic_left, φ₂.automorphic_left,
      rowScaleRight_rationalGL_mul, hrow_fix]
  have hfull_bd : ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧
      ∀ g : AdelicGLNormOne (m + 1) K,
        (∑' ξ : {x : Fin (m + 1) → K // x ≠ 0},
          ‖Φ (rowScaleRight t g.val (diagVec (Fin (m + 1)) K ξ.1))‖) ≤
          C * (adelicGLHeight g.val) ^ N := by
    by_cases ht_ge : 1 ≤ Idele.moduleCharacter t
    · obtain ⟨C₀, hC₀_nn, hbd₀⟩ :=
        tsum_norm_rowScaleRight_ge_one_le (n := m + 1) (K := K) hΦ 0
      refine ⟨C₀, (m + 1) * (0 + 3), hC₀_nn, fun g => ?_⟩
      simpa only [pow_zero, inv_one, mul_one] using (hbd₀ g.val t ht_ge).2
    · have ht_le : Idele.moduleCharacter t ≤ 1 := (not_le.mp ht_ge).le
      obtain ⟨C₀, hC₀_nn, hbd₀⟩ :=
        tsum_norm_rowScaleRight_le_one_le (n := m + 1) (K := K) hΦ
      have ht_pos : 0 < Idele.moduleCharacter t := Idele.moduleCharacter_pos t
      refine ⟨C₀ * ((Idele.moduleCharacter t) ^ (m + 1))⁻¹, 3 * (m + 1),
        mul_nonneg hC₀_nn (inv_nonneg.mpr (pow_nonneg ht_pos.le _)), fun g => ?_⟩
      calc (∑' ξ : {x : Fin (m + 1) → K // x ≠ 0},
              ‖Φ (rowScaleRight t g.val (diagVec (Fin (m + 1)) K ξ.1))‖)
          ≤ C₀ * (adelicGLHeight g.val) ^ (3 * (m + 1)) *
              ((Idele.moduleCharacter t) ^ (m + 1))⁻¹ := (hbd₀ g.val t ht_le).2
        _ = (C₀ * ((Idele.moduleCharacter t) ^ (m + 1))⁻¹) *
              (adelicGLHeight g.val) ^ (3 * (m + 1)) := by ring
  obtain ⟨C_t, N_t, hC_nn, htsum_bd⟩ := hfull_bd
  let Q := Matrix.GeneralLinearGroup (Fin (m + 1)) K ⧸ mirabolicSubgroup (m + 1) K
  let F_c : Q → AdelicGLNormOne (m + 1) K → ℂ := fun c g =>
    k_t (rationalGLNormOne (m + 1) K (Quotient.out c)⁻¹ * g)
  have hF_eq : ∀ (c : Q) (g : AdelicGLNormOne (m + 1) K),
      F_c c g =
        (φ₁.toFun g.val * starRingEnd ℂ (φ₂.toFun g.val)) *
          Φ (rowScaleRight t (rationalGL (m + 1) K (Quotient.out c)⁻¹ * g.val)
            (diagVec (Fin (m + 1)) K (bottomBasisRow m K))) := by
    intro c g
    dsimp only [F_c, k_t]
    rw [AdelicGLNormOne.val_mul, rationalGLNormOne_val,
      φ₁.automorphic_left, φ₂.automorphic_left]
  have hsum_F_le : ∀ g : AdelicGLNormOne (m + 1) K,
      Summable (fun c : Q => ‖F_c c g‖) ∧
        (∑' c : Q, ‖F_c c g‖) ≤
          C_t * (‖φ₁.toFun g.val‖ * ‖φ₂.toFun g.val‖ * (adelicGLHeight g.val) ^ N_t) := by
    intro g
    obtain ⟨hcs, hceq⟩ := tsum_norm_mirabolicCoset_eq_sub hΦ g.val t
    have hnorm_c : ∀ c : Q,
        ‖F_c c g‖ =
          (‖φ₁.toFun g.val‖ * ‖φ₂.toFun g.val‖) *
            ‖Φ (rowScaleRight t (rationalGL (m + 1) K (Quotient.out c)⁻¹ * g.val)
              (diagVec (Fin (m + 1)) K (bottomBasisRow m K)))‖ := by
      intro c
      rw [hF_eq, norm_mul, norm_mul, RCLike.norm_conj]
    simp_rw [hnorm_c]
    refine ⟨hcs.mul_left _, ?_⟩
    rw [tsum_mul_left, hceq]
    calc (‖φ₁.toFun g.val‖ * ‖φ₂.toFun g.val‖) *
            (∑' ξ : {x : Fin (m + 1) → K // x ≠ 0},
              ‖Φ (rowScaleRight t g.val (diagVec (Fin (m + 1)) K ξ.1))‖)
        ≤ (‖φ₁.toFun g.val‖ * ‖φ₂.toFun g.val‖) * (C_t * (adelicGLHeight g.val) ^ N_t) :=
          mul_le_mul_of_nonneg_left (htsum_bd g)
            (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = C_t * (‖φ₁.toFun g.val‖ * ‖φ₂.toFun g.val‖ * (adelicGLHeight g.val) ^ N_t) := by
          ring
  have htile_mp : ∀ c : Q,
      MeasurePreserving
        (fun g : AdelicGLNormOne (m + 1) K =>
          rationalGLNormOne (m + 1) K (Quotient.out c)⁻¹ * g) μ μ :=
    fun c =>
      ⟨(measurable_const_mul _), map_mul_left_eq_self μ _⟩
  have hk_int_tiled : IntegrableOn k_t (mirabolicTiledFundDomain m K) μ := by
    refine ⟨hk_cont.aestronglyMeasurable, ?_⟩
    change (∫⁻ x in mirabolicTiledFundDomain m K, ‖k_t x‖ₑ ∂μ) < ⊤
    unfold mirabolicTiledFundDomain
    rw [lintegral_iUnion (measurableSet_mirabolicCosetTile m K)
      (pairwise_disjoint_mirabolicCosetTile m K)]
    have hpiece_lint : ∀ c : Q,
        (∫⁻ x in mirabolicCosetTile m K c, ‖k_t x‖ₑ ∂μ) =
          ∫⁻ g in D_G, ‖F_c c g‖ₑ ∂μ := by
      intro c
      let L_c := Homeomorph.mulLeft (rationalGLNormOne (m + 1) K (Quotient.out c)⁻¹)
      have htile_meas : MeasurableSet (mirabolicCosetTile m K c) :=
        measurableSet_mirabolicCosetTile m K c
      have hDG_meas : MeasurableSet D_G := measurableSet_normOneFundDomain (m + 1) K
      have hmem_iff : ∀ g : AdelicGLNormOne (m + 1) K,
          L_c g ∈ mirabolicCosetTile m K c ↔ g ∈ D_G := by
        intro g
        unfold mirabolicCosetTile
        change L_c g ∈ L_c '' D_G ↔ g ∈ D_G
        exact ⟨fun ⟨y, hy, hEq⟩ => L_c.injective hEq ▸ hy, fun hg => ⟨g, hg, rfl⟩⟩
      calc (∫⁻ x in mirabolicCosetTile m K c, ‖k_t x‖ₑ ∂μ)
          = ∫⁻ x, (mirabolicCosetTile m K c).indicator (fun y => ‖k_t y‖ₑ) x ∂μ :=
            (lintegral_indicator htile_meas _).symm
        _ = ∫⁻ x, (mirabolicCosetTile m K c).indicator (fun y => ‖k_t y‖ₑ) x ∂(μ.map L_c) := by
            have hmap_L : μ.map L_c = μ :=
              map_mul_left_eq_self μ (rationalGLNormOne (m + 1) K (Quotient.out c)⁻¹)
            rw [hmap_L]
        _ = ∫⁻ g, (mirabolicCosetTile m K c).indicator (fun y => ‖k_t y‖ₑ) (L_c g) ∂μ :=
            lintegral_map ((hk_cont.enorm.measurable).indicator htile_meas)
              L_c.continuous.measurable
        _ = ∫⁻ g, D_G.indicator (fun g => ‖F_c c g‖ₑ) g ∂μ := by
            refine lintegral_congr fun g => ?_
            by_cases hg : g ∈ D_G
            · rw [Set.indicator_of_mem ((hmem_iff g).mpr hg), Set.indicator_of_mem hg]
              rfl
            · have hnot : L_c g ∉ mirabolicCosetTile m K c := fun h => hg ((hmem_iff g).mp h)
              rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hg]
        _ = ∫⁻ g in D_G, ‖F_c c g‖ₑ ∂μ := lintegral_indicator hDG_meas _
    simp_rw [hpiece_lint]
    have hFc_aemeas : ∀ c : Q, AEMeasurable (fun g => ‖F_c c g‖ₑ) (μ.restrict D_G) :=
      fun c => ((hk_cont.comp (continuous_const.mul continuous_id)).enorm.measurable).aemeasurable
    rw [← lintegral_tsum hFc_aemeas]
    have hdom_int : IntegrableOn
        (fun g : AdelicGLNormOne (m + 1) K =>
          C_t * (‖φ₁.toFun g.val‖ * ‖φ₂.toFun g.val‖ * (adelicGLHeight g.val) ^ N_t)) D_G μ :=
      (φ₁.integrableOn_pair_norm_height_pow φ₂ N_t).const_mul C_t
    refine lt_of_le_of_lt (lintegral_mono fun g => ?_) hdom_int.2
    have hnn_dom : 0 ≤ C_t *
        (‖φ₁.toFun g.val‖ * ‖φ₂.toFun g.val‖ * (adelicGLHeight g.val) ^ N_t) :=
      mul_nonneg hC_nn
        (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          (pow_nonneg (adelicGLHeight_pos g.val).le N_t))
    have htsum_enn :
        (∑' c : Q, ‖F_c c g‖ₑ) = ENNReal.ofReal (∑' c : Q, ‖F_c c g‖) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) (hsum_F_le g).1]
      exact tsum_congr fun c => (ofReal_norm (F_c c g)).symm
    rw [htsum_enn, ← ofReal_norm, Real.norm_of_nonneg hnn_dom]
    exact ENNReal.ofReal_le_ofReal (hsum_F_le g).2
  unfold mirabolicUnfoldedInner
  change (∫ g in D_P, k_t g ∂μ) = _
  rw [IsFundamentalDomain.setIntegral_eq
    (isFundamentalDomain_mirabolicNormOneFundDomain (m + 1) K)
    (isFundamentalDomain_mirabolicTiledFundDomain m K) hk_inv]
  unfold mirabolicTiledFundDomain
  rw [MeasureTheory.integral_iUnion (measurableSet_mirabolicCosetTile m K)
    (pairwise_disjoint_mirabolicCosetTile m K) hk_int_tiled]
  have hpiece_int : ∀ c : Q,
      (∫ x in mirabolicCosetTile m K c, k_t x ∂μ) = ∫ g in D_G, F_c c g ∂μ := by
    intro c
    let L_c := Homeomorph.mulLeft (rationalGLNormOne (m + 1) K (Quotient.out c)⁻¹)
    exact (htile_mp c).setIntegral_image_emb L_c.measurableEmbedding k_t D_G
  simp_rw [hpiece_int]
  have hhasSum := MeasureTheory.hasSum_integral_of_dominated_convergence
    (μ := μ.restrict D_G)
    (F := F_c)
    (f := fun g => (φ₁.toFun g.val * starRingEnd ℂ (φ₂.toFun g.val)) * mirabolicTheta Φ g.val t)
    (bound := fun c g => ‖F_c c g‖)
    (fun c => (hk_cont.comp (continuous_const.mul continuous_id)).aestronglyMeasurable)
    (fun _ => .of_forall fun _ => le_rfl)
    (.of_forall fun g => (hsum_F_le g).1)
    (by
      have hdom_int : Integrable
          (fun g : AdelicGLNormOne (m + 1) K =>
            C_t * (‖φ₁.toFun g.val‖ * ‖φ₂.toFun g.val‖ * (adelicGLHeight g.val) ^ N_t))
          (μ.restrict D_G) :=
        (φ₁.integrableOn_pair_norm_height_pow φ₂ N_t).const_mul C_t
      have htsum_meas : Measurable (fun g : AdelicGLNormOne (m + 1) K => ∑' c : Q, ‖F_c c g‖) :=
        Measurable.tsum fun c =>
          (hk_cont.comp (continuous_const.mul continuous_id)).norm.measurable
      refine hdom_int.mono' htsum_meas.aestronglyMeasurable (.of_forall fun g => ?_)
      rw [Real.norm_of_nonneg (tsum_nonneg fun _ => norm_nonneg _)]
      exact (hsum_F_le g).2)
    (.of_forall fun g => by
      have hsumm_c : Summable (fun c : Q => F_c c g) := (hsum_F_le g).1.of_norm
      have htsum_val : (∑' c : Q, F_c c g) =
          (φ₁.toFun g.val * starRingEnd ℂ (φ₂.toFun g.val)) * mirabolicTheta Φ g.val t := by
        simp_rw [hF_eq]
        rw [tsum_mul_left, mirabolicTheta_eq_tsum_mirabolicCoset]
      rw [← htsum_val]
      exact hsumm_c.hasSum)
  exact hhasSum.tsum_eq

/-- Global Poincaré–Mirabolic unfolding of `globalRankinSelberg Φ φ₁ φ₂ s` onto
`P_{m+1}(K) \ G¹` across the half-plane `1 < s.re`:
`globalRankinSelberg Φ φ₁ φ₂ s =
 ∫_{K^× \ 𝔸_K^×} mirabolicUnfoldedInner Φ φ₁ φ₂ t · |t|_{𝔸_K}^{(m + 1) s} d^×t`. -/
theorem globalRankinSelberg_unfold_of_one_lt_re
    {m : ℕ} {K : Type*} [Field K] [NumberField K]
    {Φ : (Fin (m + 1) → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin (m + 1)) K)
    (φ₁ φ₂ : RapidDecayAutomorphicForm (m + 1) K)
    {s : ℂ} (hs : 1 < s.re) :
    globalRankinSelberg Φ φ₁ φ₂ s =
      ∫ t, mirabolicUnfoldedInner Φ φ₁ φ₂ t *
          ((Idele.moduleCharacter t : ℝ) : ℂ) ^ (((m + 1 : ℕ) : ℂ) * s)
        ∂Idele.classSlice K := by
  have hn : 1 ≤ m + 1 := Nat.succ_le_succ (Nat.zero_le m)
  have hs0 : s ≠ 0 := by
    intro h0; rw [h0, Complex.zero_re] at hs; linarith
  have hs1 : s ≠ 1 := by
    intro h1; rw [h1, Complex.one_re] at hs; linarith
  rw [globalRankinSelberg_eq_integral_mirabolicEisenstein hn hΦ φ₁ φ₂ hs0 hs1]
  let D_G := normOneFundDomain (m + 1) K
  let μ_D := (adelicGLNormOneHaar (m + 1) K).restrict D_G
  let ν := Idele.classSlice K
  let J : AdelicGLNormOne (m + 1) K → Idele K → ℂ := fun g t =>
    (φ₁.toFun g.val * starRingEnd ℂ (φ₂.toFun g.val)) *
      (mirabolicTheta Φ g.val t *
        ((Idele.moduleCharacter t : ℝ) : ℂ) ^ (((m + 1 : ℕ) : ℂ) * s))
  have heis_pt : ∀ g : AdelicGLNormOne (m + 1) K,
      (φ₁.toFun g.val * starRingEnd ℂ (φ₂.toFun g.val)) *
          mirabolicEisenstein Φ 1 g.val s =
        ∫ t, J g t ∂ν := by
    intro g
    rw [mirabolicEisenstein_eq_on_re_gt_one hn hΦ 1 g.val hs, g.detMod_eq_one,
      CFT.Hecke.one_apply, OneMemClass.coe_one, Complex.ofReal_one, Complex.one_cpow,
      one_mul, one_mul]
    unfold mirabolicZeta Thesis.Tate.zeta
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun t => ?_)
    dsimp only [J]
    unfold Thesis.Tate.twist
    rw [one_pow, CFT.Hecke.zetaTwist_apply, CFT.Hecke.one_apply, OneMemClass.coe_one, one_mul]
  have hJ_meas : Measurable (Function.uncurry J) := by
    have hpair : Measurable (fun p : AdelicGLNormOne (m + 1) K × Idele K =>
        φ₁.toFun p.1.val * starRingEnd ℂ (φ₂.toFun p.1.val)) :=
      (φ₁.continuous_normOne.mul
        (Complex.continuous_conj.comp φ₂.continuous_normOne)).measurable.comp measurable_fst
    have htheta := measurable_mirabolicTheta_normOne_prod (n := m + 1) (K := K) hΦ
    have hcpow_cont : Continuous (fun t : Idele K =>
        ((Idele.moduleCharacter t : ℝ) : ℂ) ^ (((m + 1 : ℕ) : ℂ) * s)) := by
      have heq : (fun t : Idele K =>
          ((Idele.moduleCharacter t : ℝ) : ℂ) ^ (((m + 1 : ℕ) : ℂ) * s)) =
          fun t => (((1 : CFT.Hecke K) ^ (m + 1)).zetaTwist (((m + 1 : ℕ) : ℂ) * s)) t := by
        funext t
        rw [one_pow, CFT.Hecke.zetaTwist_apply, CFT.Hecke.one_apply, OneMemClass.coe_one, one_mul]
      rw [heq]
      exact ((1 : CFT.Hecke K) ^ (m + 1)).continuous_zetaTwist (((m + 1 : ℕ) : ℂ) * s)
    exact hpair.mul (htheta.mul (hcpow_cont.measurable.comp measurable_snd))
  have hJ_prod_int : Integrable (Function.uncurry J) (μ_D.prod ν) := by
    rw [integrable_prod_iff hJ_meas.aestronglyMeasurable]
    refine ⟨.of_forall fun g => ?_, ?_⟩
    · have htw := integrable_mirabolicTheta_twist hn hΦ 1 g.val hs
      have hcongr : (fun y : Idele K => Function.uncurry J (g, y)) =
          fun t => (φ₁.toFun g.val * starRingEnd ℂ (φ₂.toFun g.val)) *
            Thesis.Tate.twist (mirabolicTheta Φ g.val) ((1 : CFT.Hecke K) ^ (m + 1))
              (((m + 1 : ℕ) : ℂ) * s) t := by
        funext t
        dsimp only [Function.uncurry, J]
        unfold Thesis.Tate.twist
        rw [one_pow, CFT.Hecke.zetaTwist_apply, CFT.Hecke.one_apply, OneMemClass.coe_one, one_mul]
      rw [hcongr]
      exact htw.const_mul _
    · let M_deg : ℕ := Nat.ceil (((m + 1 : ℕ) : ℝ) * s.re) + 2
      obtain ⟨C₁, hC₁_nn, hbd₁⟩ :=
        mirabolicTheta_uniform_rapid_decay_ge_one (n := m + 1) (K := K) hΦ M_deg
      obtain ⟨C₂, hC₂_nn, hbd₂⟩ :=
        mirabolicTheta_uniform_bound_le_one (n := m + 1) (K := K) hΦ
      let N₁ : ℕ := (m + 1) * (M_deg + 3)
      let N₂ : ℕ := 3 * (m + 1)
      let N : ℕ := max N₁ N₂
      let S_ge : Set (Idele K) := {t : Idele K | 1 ≤ Idele.moduleCharacter t}
      let S_le : Set (Idele K) := {t : Idele K | Idele.moduleCharacter t ≤ 1}
      have hε_pos : 0 < ((m + 1 : ℕ) : ℝ) * (s.re - 1) :=
        mul_pos (by exact_mod_cast Nat.succ_pos m) (sub_pos.mpr hs)
      let dom_t : Idele K → ℝ := fun t =>
        C₁ * S_ge.indicator (fun u => (Idele.moduleCharacter u) ^ (-(1 : ℝ))) t +
          C₂ * S_le.indicator
            (fun u => (Idele.moduleCharacter u) ^ (((m + 1 : ℕ) : ℝ) * (s.re - 1))) t
      have hdom_t_int : Integrable dom_t ν :=
        ((integrableOn_idele_ge_neg_rpow (K := K) zero_lt_one zero_lt_one).const_mul C₁).add
          ((integrableOn_idele_le_rpow (K := K) zero_lt_one hε_pos).const_mul C₂)
      let I_dom : ℝ := ∫ t, dom_t t ∂ν
      have houter_dom : Integrable
          (fun g : AdelicGLNormOne (m + 1) K =>
            I_dom * (‖φ₁.toFun g.val‖ * ‖φ₂.toFun g.val‖ * (adelicGLHeight g.val) ^ N)) μ_D :=
        (φ₁.integrableOn_pair_norm_height_pow φ₂ N).const_mul I_dom
      have hinner_meas : StronglyMeasurable
          (fun g : AdelicGLNormOne (m + 1) K => ∫ t, ‖Function.uncurry J (g, t)‖ ∂ν) :=
        (hJ_meas.norm.stronglyMeasurable).integral_prod_right
      refine houter_dom.mono' hinner_meas.aestronglyMeasurable (.of_forall fun g => ?_)
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      have hJ_int_g : Integrable (fun t : Idele K => ‖Function.uncurry J (g, t)‖) ν := by
        have htw := integrable_mirabolicTheta_twist hn hΦ 1 g.val hs
        have hcongr : (fun t : Idele K => ‖Function.uncurry J (g, t)‖) =
            fun t => ‖(φ₁.toFun g.val * starRingEnd ℂ (φ₂.toFun g.val)) *
              Thesis.Tate.twist (mirabolicTheta Φ g.val) ((1 : CFT.Hecke K) ^ (m + 1))
                (((m + 1 : ℕ) : ℂ) * s) t‖ := by
          funext t
          dsimp only [Function.uncurry, J]
          unfold Thesis.Tate.twist
          rw [one_pow, CFT.Hecke.zetaTwist_apply, CFT.Hecke.one_apply, OneMemClass.coe_one, one_mul]
        rw [hcongr]
        exact (htw.const_mul _).norm
      have hpt_le : ∀ t : Idele K,
          ‖Function.uncurry J (g, t)‖ ≤
            (‖φ₁.toFun g.val‖ * ‖φ₂.toFun g.val‖ * (adelicGLHeight g.val) ^ N) * dom_t t := by
        intro t
        have ht_pos : 0 < Idele.moduleCharacter t := Idele.moduleCharacter_pos t
        have hH1 : 1 ≤ adelicGLHeight g.val := one_le_adelicGLHeight g.val
        have hcpow_norm :
            ‖((Idele.moduleCharacter t : ℝ) : ℂ) ^ (((m + 1 : ℕ) : ℂ) * s)‖ =
              (Idele.moduleCharacter t) ^ (((m + 1 : ℕ) : ℝ) * s.re) := by
          rw [Complex.norm_cpow_eq_rpow_re_of_pos ht_pos]
          simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
        dsimp only [Function.uncurry, J]
        rw [norm_mul, norm_mul, norm_mul, RCLike.norm_conj, hcpow_norm]
        by_cases ht_ge : 1 ≤ Idele.moduleCharacter t
        · have hth := hbd₁ g.val t ht_ge
          have hpow1 : (adelicGLHeight g.val) ^ N₁ ≤ (adelicGLHeight g.val) ^ N :=
            pow_le_pow_right₀ hH1 (le_max_left N₁ N₂)
          have hM_le : -(M_deg : ℝ) + ((m + 1 : ℕ) : ℝ) * s.re ≤ -(1 : ℝ) := by
            have hceil : ((m + 1 : ℕ) : ℝ) * s.re ≤ (Nat.ceil (((m + 1 : ℕ) : ℝ) * s.re) : ℝ) :=
              Nat.le_ceil _
            have hM_cast : (M_deg : ℝ) = (Nat.ceil (((m + 1 : ℕ) : ℝ) * s.re) : ℝ) + 2 := by
              dsimp [M_deg]; push_cast; ring
            linarith
          have hrpow_le :
              ((Idele.moduleCharacter t) ^ M_deg)⁻¹ *
                (Idele.moduleCharacter t) ^ (((m + 1 : ℕ) : ℝ) * s.re) ≤
              (Idele.moduleCharacter t) ^ (-(1 : ℝ)) := by
            rw [← Real.rpow_natCast (Idele.moduleCharacter t) M_deg,
              ← Real.rpow_neg ht_pos.le, ← Real.rpow_add ht_pos]
            exact Real.rpow_le_rpow_of_exponent_le ht_ge hM_le
          have h2_nn : 0 ≤ C₂ * S_le.indicator
              (fun u => (Idele.moduleCharacter u) ^ (((m + 1 : ℕ) : ℝ) * (s.re - 1))) t := by
            refine mul_nonneg hC₂_nn ?_
            by_cases hle : t ∈ S_le
            · rw [Set.indicator_of_mem hle]; exact Real.rpow_nonneg ht_pos.le _
            · rw [Set.indicator_of_notMem hle]
          have hdom_ge : C₁ * (Idele.moduleCharacter t) ^ (-(1 : ℝ)) ≤ dom_t t := by
            have ht_mem : t ∈ S_ge := ht_ge
            dsimp only [dom_t]
            rw [Set.indicator_of_mem ht_mem]
            linarith
          calc (‖φ₁.toFun g.val‖ * ‖φ₂.toFun g.val‖) *
                  (‖mirabolicTheta Φ g.val t‖ *
                    (Idele.moduleCharacter t) ^ (((m + 1 : ℕ) : ℝ) * s.re))
              ≤ (‖φ₁.toFun g.val‖ * ‖φ₂.toFun g.val‖) *
                  ((C₁ * (adelicGLHeight g.val) ^ N *
                    ((Idele.moduleCharacter t) ^ M_deg)⁻¹) *
                    (Idele.moduleCharacter t) ^ (((m + 1 : ℕ) : ℝ) * s.re)) := by
                refine mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg ht_pos.le _))
                  (mul_nonneg (norm_nonneg _) (norm_nonneg _))
                exact hth.trans (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hpow1 hC₁_nn)
                  (inv_nonneg.mpr (pow_nonneg ht_pos.le _)))
            _ = (‖φ₁.toFun g.val‖ * ‖φ₂.toFun g.val‖ * (adelicGLHeight g.val) ^ N) *
                  (C₁ * (((Idele.moduleCharacter t) ^ M_deg)⁻¹ *
                    (Idele.moduleCharacter t) ^ (((m + 1 : ℕ) : ℝ) * s.re))) := by ring
            _ ≤ (‖φ₁.toFun g.val‖ * ‖φ₂.toFun g.val‖ * (adelicGLHeight g.val) ^ N) *
                  dom_t t := by
                refine mul_le_mul_of_nonneg_left
                  ((mul_le_mul_of_nonneg_left hrpow_le hC₁_nn).trans hdom_ge)
                  (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
                    (pow_nonneg (adelicGLHeight_pos g.val).le N))
        · have ht_le : Idele.moduleCharacter t ≤ 1 := (not_le.mp ht_ge).le
          have hth := hbd₂ g.val t ht_le
          have hpow2 : (adelicGLHeight g.val) ^ N₂ ≤ (adelicGLHeight g.val) ^ N :=
            pow_le_pow_right₀ hH1 (le_max_right N₁ N₂)
          have hrpow_eq :
              ((Idele.moduleCharacter t) ^ (m + 1))⁻¹ *
                (Idele.moduleCharacter t) ^ (((m + 1 : ℕ) : ℝ) * s.re) =
              (Idele.moduleCharacter t) ^ (((m + 1 : ℕ) : ℝ) * (s.re - 1)) := by
            rw [← Real.rpow_natCast (Idele.moduleCharacter t) (m + 1),
              ← Real.rpow_neg ht_pos.le, ← Real.rpow_add ht_pos]
            congr 1
            ring
          have h1_nn : 0 ≤ C₁ * S_ge.indicator
              (fun u => (Idele.moduleCharacter u) ^ (-(1 : ℝ))) t := by
            refine mul_nonneg hC₁_nn ?_
            by_cases hge : t ∈ S_ge
            · rw [Set.indicator_of_mem hge]; exact Real.rpow_nonneg ht_pos.le _
            · rw [Set.indicator_of_notMem hge]
          have hdom_le :
              C₂ * (Idele.moduleCharacter t) ^ (((m + 1 : ℕ) : ℝ) * (s.re - 1)) ≤ dom_t t := by
            have ht_mem : t ∈ S_le := ht_le
            dsimp only [dom_t]
            rw [Set.indicator_of_mem ht_mem]
            linarith
          calc (‖φ₁.toFun g.val‖ * ‖φ₂.toFun g.val‖) *
                  (‖mirabolicTheta Φ g.val t‖ *
                    (Idele.moduleCharacter t) ^ (((m + 1 : ℕ) : ℝ) * s.re))
              ≤ (‖φ₁.toFun g.val‖ * ‖φ₂.toFun g.val‖) *
                  ((C₂ * (adelicGLHeight g.val) ^ N *
                    ((Idele.moduleCharacter t) ^ (m + 1))⁻¹) *
                    (Idele.moduleCharacter t) ^ (((m + 1 : ℕ) : ℝ) * s.re)) := by
                refine mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg ht_pos.le _))
                  (mul_nonneg (norm_nonneg _) (norm_nonneg _))
                exact hth.trans (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hpow2 hC₂_nn)
                  (inv_nonneg.mpr (pow_nonneg ht_pos.le _)))
            _ = (‖φ₁.toFun g.val‖ * ‖φ₂.toFun g.val‖ * (adelicGLHeight g.val) ^ N) *
                  (C₂ * (((Idele.moduleCharacter t) ^ (m + 1))⁻¹ *
                    (Idele.moduleCharacter t) ^ (((m + 1 : ℕ) : ℝ) * s.re))) := by ring
            _ ≤ (‖φ₁.toFun g.val‖ * ‖φ₂.toFun g.val‖ * (adelicGLHeight g.val) ^ N) *
                  dom_t t := by
                rw [hrpow_eq]
                exact mul_le_mul_of_nonneg_left hdom_le
                  (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
                    (pow_nonneg (adelicGLHeight_pos g.val).le N))
      calc (∫ t, ‖Function.uncurry J (g, t)‖ ∂ν)
          ≤ ∫ t, (‖φ₁.toFun g.val‖ * ‖φ₂.toFun g.val‖ * (adelicGLHeight g.val) ^ N) *
              dom_t t ∂ν :=
            integral_mono hJ_int_g (hdom_t_int.const_mul _) hpt_le
        _ = I_dom * (‖φ₁.toFun g.val‖ * ‖φ₂.toFun g.val‖ * (adelicGLHeight g.val) ^ N) := by
            rw [integral_const_mul, mul_comm]
  simp_rw [heis_pt]
  change (∫ g, (∫ t, J g t ∂ν) ∂μ_D) = _
  rw [MeasureTheory.integral_integral_swap hJ_prod_int]
  refine integral_congr_ae (.of_forall fun t => ?_)
  dsimp only [J]
  have hpull : (∫ g, (φ₁.toFun g.val * starRingEnd ℂ (φ₂.toFun g.val)) *
      (mirabolicTheta Φ g.val t *
        ((Idele.moduleCharacter t : ℝ) : ℂ) ^ (((m + 1 : ℕ) : ℂ) * s)) ∂μ_D) =
      (∫ g, (φ₁.toFun g.val * starRingEnd ℂ (φ₂.toFun g.val)) *
        mirabolicTheta Φ g.val t ∂μ_D) *
        ((Idele.moduleCharacter t : ℝ) : ℂ) ^ (((m + 1 : ℕ) : ℂ) * s) := by
    simp_rw [← mul_assoc]
    exact integral_mul_const _ _
  rw [hpull, ← mirabolicUnfoldedInner_eq_integral_mirabolicTheta hΦ φ₁ φ₂ t]


/-- Finite linear combination `∑_{r < R} c_r Ψ(Φ_r, φ_{1,r}, φ_{2,r}, s)` of global rank-`p`
Rankin–Selberg pairings (realizing the completed JPSS Rankin–Selberg `L`-function). -/
def globalRankinSelbergSpan {p : ℕ} {M : Type*} [Field M] [NumberField M]
    {R : ℕ} (c : Fin R → ℂ)
    (Φ : Fin R → (Fin p → Adele M) → ℂ)
    (φ₁ φ₂ : Fin R → RapidDecayAutomorphicForm p M) (s : ℂ) : ℂ :=
  ∑ r : Fin R, c r * globalRankinSelberg (Φ r) (φ₁ r) (φ₂ r) s

/-- Dual Fourier–contragredient linear combination
`∑_{r < R} c_r Ψ(Φ̂_r, φ̃_{1,r}, φ̃_{2,r}, s)`. -/
def globalRankinSelbergDualSpan {p : ℕ} {M : Type*} [Field M] [NumberField M]
    {R : ℕ} (c : Fin R → ℂ)
    (Φ : Fin R → (Fin p → Adele M) → ℂ)
    (φ₁ φ₂ : Fin R → RapidDecayAutomorphicForm p M) (s : ℂ) : ℂ :=
  ∑ r : Fin R, c r *
    globalRankinSelberg (vecFourier (Fin p) M (Φ r))
      (φ₁ r).contragredient (φ₂ r).contragredient s

theorem analyticAt_globalRankinSelbergSpan
    {p : ℕ} {M : Type*} [Field M] [NumberField M] (hp : 1 ≤ p)
    {R : ℕ} (c : Fin R → ℂ)
    (Φ : Fin R → (Fin p → Adele M) → ℂ)
    (hΦ : ∀ r : Fin R, Φ r ∈ SchwartzBruhat (Fin p) M)
    (φ₁ φ₂ : Fin R → RapidDecayAutomorphicForm p M)
    {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    AnalyticAt ℂ (globalRankinSelbergSpan c Φ φ₁ φ₂) s := by
  unfold globalRankinSelbergSpan
  have hsum : (fun z : ℂ => ∑ r : Fin R, c r * globalRankinSelberg (Φ r) (φ₁ r) (φ₂ r) z) =
      ∑ r ∈ (Finset.univ : Finset (Fin R)),
        fun z : ℂ => c r * globalRankinSelberg (Φ r) (φ₁ r) (φ₂ r) z := by
    funext z; simp
  rw [hsum]
  refine Finset.analyticAt_sum Finset.univ fun r _ => ?_
  exact analyticAt_const.mul (analyticAt_globalRankinSelberg hp (hΦ r) (φ₁ r) (φ₂ r) hs0 hs1)

theorem meromorphicOn_globalRankinSelbergSpan
    {p : ℕ} {M : Type*} [Field M] [NumberField M]
    {R : ℕ} (c : Fin R → ℂ)
    (Φ : Fin R → (Fin p → Adele M) → ℂ)
    (φ₁ φ₂ : Fin R → RapidDecayAutomorphicForm p M) :
    MeromorphicOn (globalRankinSelbergSpan c Φ φ₁ φ₂) Set.univ := by
  have hfin : ∀ S : Finset (Fin R),
      MeromorphicOn
        (fun z : ℂ => ∑ r ∈ S, c r * globalRankinSelberg (Φ r) (φ₁ r) (φ₂ r) z) Set.univ := by
    intro S
    induction S using Finset.cons_induction with
    | empty =>
      have h0 : MeromorphicOn (fun _ : ℂ => (0 : ℂ)) Set.univ :=
        fun z _ => (analyticAt_const (𝕜 := ℂ) (v := (0 : ℂ)) (x := z)).meromorphicAt
      simpa using h0
    | cons a t hat ih =>
      have hconst : MeromorphicOn (fun _ : ℂ => c a) Set.univ :=
        fun z _ => (analyticAt_const (𝕜 := ℂ) (v := c a) (x := z)).meromorphicAt
      have hterm : MeromorphicOn
          (fun z : ℂ => c a * globalRankinSelberg (Φ a) (φ₁ a) (φ₂ a) z) Set.univ :=
        hconst.mul (globalRankinSelberg_meromorphicNFOn (Φ a) (φ₁ a) (φ₂ a)).meromorphicOn
      have hadd := hterm.add ih
      refine fun z hz => (hadd z hz).congr (.of_forall fun w => ?_)
      simp only [Pi.add_apply, Finset.sum_cons]
  exact hfin Finset.univ

theorem globalRankinSelbergSpan_functional_equation
    {p : ℕ} {M : Type*} [Field M] [NumberField M] (hp : 1 ≤ p)
    {R : ℕ} (c : Fin R → ℂ)
    (Φ : Fin R → (Fin p → Adele M) → ℂ)
    (hΦ : ∀ r : Fin R, Φ r ∈ SchwartzBruhat (Fin p) M)
    (φ₁ φ₂ : Fin R → RapidDecayAutomorphicForm p M) (s : ℂ) :
    globalRankinSelbergSpan c Φ φ₁ φ₂ s =
      globalRankinSelbergDualSpan c Φ φ₁ φ₂ (1 - s) := by
  unfold globalRankinSelbergSpan globalRankinSelbergDualSpan
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [globalRankinSelberg_functional_equation hp (hΦ r) (φ₁ r) (φ₂ r) s]

theorem globalRankinSelbergSpan_residue_tendsto_at_one
    {p : ℕ} {M : Type*} [Field M] [NumberField M] (hp : 1 ≤ p)
    {R : ℕ} (c : Fin R → ℂ)
    (Φ : Fin R → (Fin p → Adele M) → ℂ)
    (hΦ : ∀ r : Fin R, Φ r ∈ SchwartzBruhat (Fin p) M)
    (φ₁ φ₂ : Fin R → RapidDecayAutomorphicForm p M) :
    Tendsto (fun s : ℂ => (s - 1) * globalRankinSelbergSpan c Φ φ₁ φ₂ s) (𝓝[≠] (1 : ℂ))
      (𝓝 ((((Idele.classSlice M).real (ideleShell (mirabolicBaseIdele M)) / (p : ℝ) : ℝ) : ℂ) *
        (∑ r : Fin R, c r * vecFourier (Fin p) M (Φ r) 0 *
          normOneInner (φ₁ r) (φ₂ r)))) := by
  let V : ℂ :=
    (((Idele.classSlice M).real (ideleShell (mirabolicBaseIdele M)) / (p : ℝ) : ℝ) : ℂ)
  have hsum_tend : Tendsto
      (fun s : ℂ => ∑ r : Fin R, c r * ((s - 1) * globalRankinSelberg (Φ r) (φ₁ r) (φ₂ r) s))
      (𝓝[≠] (1 : ℂ))
      (𝓝 (∑ r : Fin R, c r *
        (V * vecFourier (Fin p) M (Φ r) 0 * normOneInner (φ₁ r) (φ₂ r)))) :=
    tendsto_finsetSum Finset.univ fun r _ =>
      tendsto_const_nhds.mul
        (globalRankinSelberg_residue_tendsto_at_one hp (hΦ r) (φ₁ r) (φ₂ r))
  have hlim_eq :
      (∑ r : Fin R, c r *
        (V * vecFourier (Fin p) M (Φ r) 0 * normOneInner (φ₁ r) (φ₂ r))) =
      V * (∑ r : Fin R, c r * vecFourier (Fin p) M (Φ r) 0 * normOneInner (φ₁ r) (φ₂ r)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    ring
  rw [hlim_eq] at hsum_tend
  refine hsum_tend.congr fun s => ?_
  dsimp only [globalRankinSelbergSpan]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  ring

/-- Entireness of `z ↦ (Complex.Gammaℝ (z + ν))⁻¹` across all of `ℂ`. -/
theorem analyticAt_inv_gammaR_shift (ν s : ℂ) :
    AnalyticAt ℂ (fun z : ℂ => (Complex.Gammaℝ (z + ν))⁻¹) s := by
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hdiff : Differentiable ℂ (fun z : ℂ => (Complex.Gammaℝ (z + ν))⁻¹) := by
    have heq : (fun z : ℂ => (Complex.Gammaℝ (z + ν))⁻¹) =
        fun z : ℂ =>
          Complex.exp (-(Complex.log (Real.pi : ℂ) * (-(z + ν) / 2))) *
            (Complex.Gamma ((z + ν) / 2))⁻¹ := by
      funext z
      rw [Complex.Gammaℝ_def (z + ν), mul_inv,
        Complex.cpow_def_of_ne_zero hpi_ne (-(z + ν) / 2), ← Complex.exp_neg]
    rw [heq]
    have hlin1 : Differentiable ℂ
        (fun z : ℂ => -(Complex.log (Real.pi : ℂ) * (-(z + ν) / 2))) :=
      (((differentiable_id.add (differentiable_const ν)).neg.div_const (2 : ℂ)).const_mul
        (Complex.log (Real.pi : ℂ))).neg
    have hlin2 : Differentiable ℂ (fun z : ℂ => (z + ν) / 2) :=
      (differentiable_id.add (differentiable_const ν)).div_const (2 : ℂ)
    exact (hlin1.cexp).mul (Complex.differentiable_one_div_Gamma.comp hlin2)
  exact Differentiable.analyticAt hdiff s

theorem analyticAt_inv_gammaR_multiset_prod (ν_N : Multiset ℂ) (s : ℂ) :
    AnalyticAt ℂ (fun z : ℂ => (ν_N.map (fun ν => (Complex.Gammaℝ (z + ν))⁻¹)).prod) s := by
  induction ν_N using Multiset.induction_on with
  | empty =>
    simpa using (analyticAt_const (v := (1 : ℂ)) (x := s))
  | @cons ν₀ M' ih =>
    have heq : (fun z : ℂ => ((ν₀ ::ₘ M').map (fun ν => (Complex.Gammaℝ (z + ν))⁻¹)).prod) =
        fun z : ℂ => (Complex.Gammaℝ (z + ν₀))⁻¹ *
          (M'.map (fun ν => (Complex.Gammaℝ (z + ν))⁻¹)).prod := by
      funext z
      simp
    rw [heq]
    exact (analyticAt_inv_gammaR_shift ν₀ s).mul ih

/-- Entireness of any finite bad-place inverse-Euler polynomial
`∏ j : Fin J, (1 - c_bad j * q_j^{-f_j (z - 1/2)})` across all of `ℂ`. -/
theorem analyticAt_badLinearFactor_prod {J : ℕ}
    (q : Fin J → Nat.Primes) (f : Fin J → ℕ) (c_bad : Fin J → ℂ) (s : ℂ) :
    AnalyticAt ℂ
      (fun z : ℂ =>
        ∏ j : Fin J,
          (1 - c_bad j * (((q j).val : ℝ) : ℂ) ^ (-(f j : ℂ) * (z - 1 / 2)))) s := by
  have hfin : ∀ S : Finset (Fin J),
      AnalyticAt ℂ
        (fun z : ℂ =>
          ∏ j ∈ S,
            (1 - c_bad j * (((q j).val : ℝ) : ℂ) ^ (-(f j : ℂ) * (z - 1 / 2)))) s := by
    intro S
    induction S using Finset.cons_induction with
    | empty =>
      simpa using (analyticAt_const (v := (1 : ℂ)) (x := s))
    | cons j t hjt ih =>
      have hq_ne : (((q j).val : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Nat.cast_ne_zero.mpr (q j).prop.ne_zero)
      have hfac_eq :
          (fun z : ℂ => 1 - c_bad j * (((q j).val : ℝ) : ℂ) ^ (-(f j : ℂ) * (z - 1 / 2))) =
            fun z : ℂ => 1 - c_bad j *
              Complex.exp (Complex.log (((q j).val : ℝ) : ℂ) * (-(f j : ℂ) * (z - 1 / 2))) := by
        funext z
        rw [Complex.cpow_def_of_ne_zero hq_ne]
      have hfac_an : AnalyticAt ℂ
          (fun z : ℂ => 1 - c_bad j * (((q j).val : ℝ) : ℂ) ^ (-(f j : ℂ) * (z - 1 / 2))) s := by
        rw [hfac_eq]
        exact analyticAt_const.sub
          (analyticAt_const.mul
            ((analyticAt_const.mul
              (analyticAt_const.mul (analyticAt_id.sub analyticAt_const))).cexp))
      have hmul := hfac_an.mul ih
      refine hmul.congr (.of_forall fun z => ?_)
      simp only [Pi.mul_apply, Finset.prod_cons]
  exact hfin Finset.univ

/-- Convergence-half-plane global Rankin–Selberg realization of the self-convolution Euler product
of `(S_bad, B)` on `AdelicGL p M`: packages a finite global Rankin–Selberg span
`globalRankinSelbergSpan c Φ φ₁ φ₂` with nonvanishing `s = 1` pairing residue together with local
Euler factorizations of the forward and dual spans **only on the convergence half-plane
`σ₁ < z.re`**. -/
structure GlobalSelfRSEulerRealization
    {M : Type*} [Field M] [NumberField M]
    (S_bad : Finset Nat.Primes) {p : ℕ}
    (B : ∀ v : FinPlace M, v.resPrime ∉ S_bad → SatakeParameter p) where
  hp : 1 ≤ p
  σ₁ : ℝ
  hσ₁ : 1 ≤ σ₁
  R : ℕ
  c : Fin R → ℂ
  Φ : Fin R → (Fin p → Adele M) → ℂ
  hΦ : ∀ r : Fin R, Φ r ∈ SchwartzBruhat (Fin p) M
  φ₁ : Fin R → RapidDecayAutomorphicForm p M
  φ₂ : Fin R → RapidDecayAutomorphicForm p M
  h_res_ne :
    (∑ r : Fin R, c r * vecFourier (Fin p) M (Φ r) 0 *
      normOneInner (φ₁ r) (φ₂ r)) ≠ 0
  W_N : ℂ
  hW_N : ‖W_N‖ = 1
  b_N : ℝ
  ν_N : Multiset ℂ
  hν_card : ν_N.card = p ^ 2 * Module.finrank ℚ M
  hν_im : (ν_N.sum).im = 0
  hν_one : ∀ ν ∈ ν_N, Complex.Gammaℝ (1 + ν) ≠ 0
  J_N : ℕ
  q_N : Fin J_N → Nat.Primes
  hq_N : ∀ j : Fin J_N, q_N j ∈ S_bad
  f_N : Fin J_N → ℕ
  hf_N : ∀ j : Fin J_N, 0 < f_N j
  u_N : Fin J_N → ℂ
  hbad_one : ∀ j : Fin J_N,
    1 - starRingEnd ℂ (u_N j) *
      (((q_N j).val : ℝ) : ℂ) ^ (-(f_N j : ℂ) * ((1 : ℂ) - 1 / 2)) ≠ 0
  h_euler_conv : ∀ {z : ℂ}, σ₁ < z.re →
    ∃ E_z : ℂ,
      HasProd
        (fun v : FinPlace M =>
          if hv : v.resPrime ∈ S_bad then 1
          else (((B v hv).tensor (B v hv).conj).eulerDen v z)⁻¹)
        E_z ∧
      globalRankinSelbergSpan c Φ φ₁ φ₂ z *
        (ν_N.map (fun ν => (Complex.Gammaℝ (z + ν))⁻¹)).prod *
        (∏ j : Fin J_N,
          (1 - starRingEnd ℂ (u_N j) *
            (((q_N j).val : ℝ) : ℂ) ^ (-(f_N j : ℂ) * (z - 1 / 2)))) = E_z ∧
      W_N⁻¹ * Complex.exp ((b_N : ℂ) * (z - 1 / 2)) *
        globalRankinSelbergDualSpan c Φ φ₁ φ₂ z *
        (ν_N.map (fun ν => (Complex.Gammaℝ (z + starRingEnd ℂ ν))⁻¹)).prod *
        (∏ j : Fin J_N,
          (1 - u_N j *
            (((q_N j).val : ℝ) : ℂ) ^ (-(f_N j : ℂ) * (z - 1 / 2)))) = E_z

/-- Raw incomplete global self-Rankin–Selberg function stripped of archimedean and bad-place
factors via entire inverse multipliers. -/
def GlobalSelfRSEulerRealization.rawIncompleteL
    {M : Type*} [Field M] [NumberField M]
    {S_bad : Finset Nat.Primes} {p : ℕ}
    {B : ∀ v : FinPlace M, v.resPrime ∉ S_bad → SatakeParameter p}
    (G : GlobalSelfRSEulerRealization S_bad B) (z : ℂ) : ℂ :=
  globalRankinSelbergSpan G.c G.Φ G.φ₁ G.φ₂ z *
    (G.ν_N.map (fun ν => (Complex.Gammaℝ (z + ν))⁻¹)).prod *
    (∏ j : Fin G.J_N,
      (1 - starRingEnd ℂ (G.u_N j) *
        (((G.q_N j).val : ℝ) : ℂ) ^ (-(G.f_N j : ℂ) * (z - 1 / 2))))

/-- Normal-form meromorphic incomplete self-Rankin–Selberg `L`-function on `ℂ`. -/
def GlobalSelfRSEulerRealization.incompleteL
    {M : Type*} [Field M] [NumberField M]
    {S_bad : Finset Nat.Primes} {p : ℕ}
    {B : ∀ v : FinPlace M, v.resPrime ∉ S_bad → SatakeParameter p}
    (G : GlobalSelfRSEulerRealization S_bad B) : ℂ → ℂ :=
  toMeromorphicNFOn G.rawIncompleteL Set.univ

/-- **Global Rankin–Selberg Bridge to `CompletedSelfRSData`**:
any `GlobalSelfRSEulerRealization S_bad B` (specifying Euler factorization **only** on the
convergence half-plane `σ₁ < z.re`) automatically produces an unconditional
`CompletedSelfRSData S_bad B` via global Mirabolic continuation off `{0, 1}`, global functional
equation `Ψ(Φ, φ₁, φ₂, s) = Ψ(Φ̂, φ̃₁, φ̃₂, 1 - s)`, and exact `s = 1` inner-product residue. -/
def GlobalSelfRSEulerRealization.toCompletedSelfRSData
    {M : Type*} [Field M] [NumberField M]
    {S_bad : Finset Nat.Primes} {p : ℕ}
    {B : ∀ v : FinPlace M, v.resPrime ∉ S_bad → SatakeParameter p}
    (G : GlobalSelfRSEulerRealization S_bad B) :
    CompletedSelfRSData S_bad B := by
  let N₀ := G.rawIncompleteL
  let N := G.incompleteL
  let mult (z : ℂ) : ℂ :=
    (G.ν_N.map (fun ν => (Complex.Gammaℝ (z + ν))⁻¹)).prod *
      (∏ j : Fin G.J_N,
        (1 - starRingEnd ℂ (G.u_N j) *
          (((G.q_N j).val : ℝ) : ℂ) ^ (-(G.f_N j : ℂ) * (z - 1 / 2))))
  have hmult_an : ∀ s : ℂ, AnalyticAt ℂ mult s := fun s =>
    (analyticAt_inv_gammaR_multiset_prod G.ν_N s).mul
      (analyticAt_badLinearFactor_prod G.q_N G.f_N (fun j => starRingEnd ℂ (G.u_N j)) s)
  have hN₀_eq : ∀ z : ℂ, N₀ z = globalRankinSelbergSpan G.c G.Φ G.φ₁ G.φ₂ z * mult z := by
    intro z; dsimp only [N₀, GlobalSelfRSEulerRealization.rawIncompleteL, mult]; ring
  have hN₀_mero : MeromorphicOn N₀ Set.univ := by
    have hm := (meromorphicOn_globalRankinSelbergSpan G.c G.Φ G.φ₁ G.φ₂).mul
      (fun s _ => (hmult_an s).meromorphicAt)
    exact fun z hz => (hm z hz).congr (.of_forall fun w => (hN₀_eq w).symm)
  have hN_nf : MeromorphicNFOn N Set.univ :=
    meromorphicNFOn_toMeromorphicNFOn N₀ Set.univ
  have hev_N_N₀ : ∀ s : ℂ, N =ᶠ[𝓝[≠] s] N₀ := by
    intro s
    have hcod := (toMeromorphicNFOn_eqOn_codiscrete hN₀_mero).symm
    have hle : 𝓝[≠] s ≤ Filter.codiscreteWithin Set.univ := by
      rw [Filter.codiscreteWithin]
      have hset : (Set.univ \ {s} : Set ℂ) = {s}ᶜ := by ext y; simp
      rw [← hset]
      exact le_biSup (fun x : ℂ => 𝓝[Set.univ \ {x}] x) (Set.mem_univ s)
    exact hcod.filter_mono hle
  have hN₀_an : ∀ {s : ℂ}, s ≠ 0 → s ≠ 1 → AnalyticAt ℂ N₀ s := by
    intro s hs0 hs1
    have han := (analyticAt_globalRankinSelbergSpan G.hp G.c G.Φ G.hΦ G.φ₁ G.φ₂ hs0 hs1).mul
      (hmult_an s)
    exact han.congr (.of_forall fun w => (hN₀_eq w).symm)
  have hN_an_off : ∀ {s : ℂ}, s ≠ 0 → s ≠ 1 → AnalyticAt ℂ N s ∧ N s = N₀ s := by
    intro s hs0 hs1
    have hanN : AnalyticAt ℂ N s :=
      Thesis.mero_analytic (hN_nf (Set.mem_univ s)) (hN₀_an hs0 hs1) (hev_N_N₀ s)
    have hnhds : Filter.NeBot (𝓝[≠] s) := inferInstance
    have hval : N s = N₀ s :=
      tendsto_nhds_unique
        (hanN.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (((hN₀_an hs0 hs1).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
          (hev_N_N₀ s).symm)
    exact ⟨hanN, hval⟩
  have hpole1 : meromorphicOrderAt N 1 = ((-1 : ℤ) : WithTop ℤ) := by
    have hvol_pos : 0 < (Idele.classSlice M).real (ideleShell (mirabolicBaseIdele M)) :=
      (ideleShell_measure_pos_and_lt_top (one_lt_mirabolicBaseIdele_moduleCharacter M)).2.2
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one G.hp)
    have harch1_ne : (G.ν_N.map (fun ν => (Complex.Gammaℝ (1 + ν))⁻¹)).prod ≠ 0 := by
      intro h0
      rcases Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp h0) with ⟨ν, hν_mem, hx0⟩
      exact inv_ne_zero (G.hν_one ν hν_mem) hx0
    have hbad1_ne : (∏ j : Fin G.J_N,
        (1 - starRingEnd ℂ (G.u_N j) *
          (((G.q_N j).val : ℝ) : ℂ) ^ (-(G.f_N j : ℂ) * ((1 : ℂ) - 1 / 2)))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ => G.hbad_one j
    have hmult1_ne : mult 1 ≠ 0 := mul_ne_zero harch1_ne hbad1_ne
    let R_span : ℂ :=
      (((Idele.classSlice M).real (ideleShell (mirabolicBaseIdele M)) / (p : ℝ) : ℝ) : ℂ) *
        (∑ r : Fin G.R, G.c r * vecFourier (Fin p) M (G.Φ r) 0 *
          normOneInner (G.φ₁ r) (G.φ₂ r))
    have hR_span_ne : R_span ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr (div_pos hvol_pos hp_pos).ne') G.h_res_ne
    have htend_N₀ : Tendsto (fun s : ℂ => (s - 1) * N₀ s) (𝓝[≠] (1 : ℂ))
        (𝓝 (R_span * mult 1)) := by
      have ht1 := (globalRankinSelbergSpan_residue_tendsto_at_one
        G.hp G.c G.Φ G.hΦ G.φ₁ G.φ₂).mul
        ((hmult_an 1).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      refine ht1.congr fun s => ?_
      rw [hN₀_eq s, mul_assoc]
    have htend_N : Tendsto (fun s : ℂ => (s - 1) * N s) (𝓝[≠] (1 : ℂ))
        (𝓝 (R_span * mult 1)) := by
      refine htend_N₀.congr' ((hev_N_N₀ 1).symm.mono fun s hs => ?_)
      change (s - 1) * N₀ s = (s - 1) * N s
      rw [hs]
    exact meromorphicOrderAt_eq_neg_one_of_residue_tendsto
      (hN_nf (Set.mem_univ 1)) htend_N (mul_ne_zero hR_span_ne hmult1_ne)
  let N₀_dual (z : ℂ) : ℂ :=
    G.W_N⁻¹ * Complex.exp ((G.b_N : ℂ) * (z - 1 / 2)) *
      globalRankinSelbergDualSpan G.c G.Φ G.φ₁ G.φ₂ z *
      (G.ν_N.map (fun ν => (Complex.Gammaℝ (z + starRingEnd ℂ ν))⁻¹)).prod *
      (∏ j : Fin G.J_N,
        (1 - G.u_N j *
          (((G.q_N j).val : ℝ) : ℂ) ^ (-(G.f_N j : ℂ) * (z - 1 / 2))))
  have hΦ_dual : ∀ r : Fin G.R, vecFourier (Fin p) M (G.Φ r) ∈ SchwartzBruhat (Fin p) M :=
    fun r => vecFourier_mem (G.hΦ r)
  have hmult_dual_an : ∀ s : ℂ, AnalyticAt ℂ
      (fun z : ℂ =>
        G.W_N⁻¹ * Complex.exp ((G.b_N : ℂ) * (z - 1 / 2)) *
          ((G.ν_N.map (fun ν => (Complex.Gammaℝ (z + starRingEnd ℂ ν))⁻¹)).prod *
            (∏ j : Fin G.J_N,
              (1 - G.u_N j *
                (((G.q_N j).val : ℝ) : ℂ) ^ (-(G.f_N j : ℂ) * (z - 1 / 2)))))) s := by
    intro s
    have hexp_an : AnalyticAt ℂ (fun z : ℂ => Complex.exp ((G.b_N : ℂ) * (z - 1 / 2))) s :=
      (analyticAt_const.mul (analyticAt_id.sub analyticAt_const)).cexp
    have harch_dual_an : AnalyticAt ℂ
        (fun z : ℂ => (G.ν_N.map (fun ν => (Complex.Gammaℝ (z + starRingEnd ℂ ν))⁻¹)).prod) s := by
      have hmap_eq : ∀ z : ℂ,
          G.ν_N.map (fun ν => (Complex.Gammaℝ (z + starRingEnd ℂ ν))⁻¹) =
            (G.ν_N.map (starRingEnd ℂ)).map (fun ν => (Complex.Gammaℝ (z + ν))⁻¹) := by
        intro z; simp [Multiset.map_map]
      simpa only [hmap_eq] using
        analyticAt_inv_gammaR_multiset_prod (G.ν_N.map (starRingEnd ℂ)) s
    exact ((analyticAt_const.mul hexp_an).mul
      (harch_dual_an.mul (analyticAt_badLinearFactor_prod G.q_N G.f_N G.u_N s)))
  have hN₀_dual_an : ∀ {s : ℂ}, s ≠ 0 → s ≠ 1 → AnalyticAt ℂ N₀_dual s := by
    intro s hs0 hs1
    have hspan_dual_an : AnalyticAt ℂ
        (globalRankinSelbergDualSpan G.c G.Φ G.φ₁ G.φ₂) s :=
      analyticAt_globalRankinSelbergSpan G.hp G.c
        (fun r => vecFourier (Fin p) M (G.Φ r)) hΦ_dual
        (fun r => (G.φ₁ r).contragredient) (fun r => (G.φ₂ r).contragredient) hs0 hs1
    have han := hspan_dual_an.mul (hmult_dual_an s)
    refine han.congr (.of_forall fun z => ?_)
    dsimp only [Pi.mul_apply, N₀_dual]
    ring
  have hN₀_dual_mero : MeromorphicOn N₀_dual Set.univ := by
    have hm := (meromorphicOn_globalRankinSelbergSpan G.c
      (fun r => vecFourier (Fin p) M (G.Φ r))
      (fun r => (G.φ₁ r).contragredient) (fun r => (G.φ₂ r).contragredient)).mul
      (fun s _ => (hmult_dual_an s).meromorphicAt)
    refine fun z hz => (hm z hz).congr (.of_forall fun w => ?_)
    dsimp only [Pi.mul_apply, N₀_dual, globalRankinSelbergDualSpan, globalRankinSelbergSpan]
    ring
  have hN_eq_dual_off : ∀ {z : ℂ}, z ≠ 0 → z ≠ 1 → N z = N₀_dual z := by
    intro z hz0 hz1
    let z_base : ℂ := ((G.σ₁ + 1 : ℝ) : ℂ)
    have hz_base_gt : G.σ₁ < z_base.re := by
      simp only [z_base, Complex.ofReal_re]
      linarith
    have hev_base : N =ᶠ[𝓝[≠] z_base] N₀_dual := by
      have hopen : IsOpen {w : ℂ | G.σ₁ < w.re} :=
        isOpen_lt continuous_const Complex.continuous_re
      refine eventually_nhdsWithin_of_eventually_nhds
        (Filter.Eventually.mono (hopen.mem_nhds hz_base_gt) fun w hw => ?_)
      have hw0 : w ≠ 0 := by
        intro h0; rw [h0, Complex.zero_re] at hw; linarith [G.hσ₁]
      have hw1 : w ≠ 1 := by
        intro h1; rw [h1, Complex.one_re] at hw; linarith [G.hσ₁]
      obtain ⟨E_w, _, h1, h2⟩ := G.h_euler_conv hw
      rw [(hN_an_off hw0 hw1).2]
      exact h1.trans h2.symm
    have hev_z : N =ᶠ[𝓝[≠] z] N₀_dual :=
      Thesis.mero_eq_on isPreconnected_univ hN_nf.meromorphicOn hN₀_dual_mero
        (Set.mem_univ z_base) hev_base (Set.mem_univ z)
    have hnhds : Filter.NeBot (𝓝[≠] z) := inferInstance
    exact tendsto_nhds_unique
      ((hN_an_off hz0 hz1).1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (((hN₀_dual_an hz0 hz1).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
        hev_z.symm)
  refine
    { η := 1 / 4
      hη := by norm_num
      σ₁ := G.σ₁
      hσ₁ := G.hσ₁
      N := N
      hN_mero := fun s _ => hN_nf.meromorphicOn s (Set.mem_univ s)
      hN_ana := fun {s} hs hs1 => by
        have hs0 : s ≠ 0 := by
          intro h0; rw [h0, Complex.zero_re] at hs; linarith
        exact (hN_an_off hs0 hs1).1
      hN_pole1 := hpole1
      hN_euler := fun {s} hs => by
        have hs0 : s ≠ 0 := by
          intro h0; rw [h0, Complex.zero_re] at hs; linarith [G.hσ₁]
        have hs1 : s ≠ 1 := by
          intro h1; rw [h1, Complex.one_re] at hs; linarith [G.hσ₁]
        obtain ⟨E_s, hprod, h1, _⟩ := G.h_euler_conv hs
        rw [(hN_an_off hs0 hs1).2]
        dsimp only [N₀, GlobalSelfRSEulerRealization.rawIncompleteL]
        rw [h1]
        exact hprod
      W_N := G.W_N
      hW_N := G.hW_N
      b_N := G.b_N
      ν_N := G.ν_N
      hν_card := G.hν_card
      hν_im := G.hν_im
      J_N := G.J_N
      q_N := G.q_N
      hq_N := G.hq_N
      f_N := G.f_N
      hf_N := G.hf_N
      u_N := G.u_N
      hN_fe := ?_ }
  let S_exc : Finset ℝ :=
    insert (0 : ℝ) (G.ν_N.toFinset.image (fun ν : ℂ => -ν.im))
  have hnull : (volume : Measure ℝ) (S_exc : Set ℝ) = 0 :=
    (S_exc.finite_toSet).measure_zero volume
  rw [ae_iff]
  refine measure_mono_null (fun t ht => ?_) hnull
  by_contra ht_notMem
  apply ht
  have ht0 : t ≠ 0 := fun h0 =>
    ht_notMem (Finset.mem_coe.mpr (Finset.mem_insert.mpr (Or.inl h0)))
  have ht_im : ∀ ν ∈ G.ν_N, t + ν.im ≠ 0 := by
    intro ν hν hsum0
    apply ht_notMem
    refine Finset.mem_coe.mpr (Finset.mem_insert.mpr (Or.inr ?_))
    refine Finset.mem_image.mpr ⟨ν, Multiset.mem_toFinset.mpr hν, ?_⟩
    linarith
  let s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * Complex.I
  have hs0 : s ≠ 0 := by
    intro h0
    have him := congrArg Complex.im h0
    simp [s] at him
    exact ht0 him
  have hs1 : s ≠ 1 := by
    intro h1
    have him := congrArg Complex.im h1
    simp [s] at him
    exact ht0 him
  have h1s0 : 1 - s ≠ 0 := by
    intro h0
    apply hs1
    linear_combination -h0
  have h1s1 : 1 - s ≠ 1 := by
    intro h1
    apply hs0
    linear_combination -h1
  have hgamma_ne_of_im_ne : ∀ w : ℂ, w.im ≠ 0 → Complex.Gammaℝ w ≠ 0 := by
    intro w hw_im
    rw [Complex.Gammaℝ_def]
    have hpi_ne : (Real.pi : ℂ) ^ (-w / 2) ≠ 0 := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')]
      exact Complex.exp_ne_zero _
    refine mul_ne_zero hpi_ne (Complex.Gamma_ne_zero fun k hk => ?_)
    have him := congrArg Complex.im hk
    simp at him
    exact hw_im him
  have hprod_cancel : ∀ M_shift : Multiset ℂ,
      (∀ μ_s ∈ M_shift, Complex.Gammaℝ μ_s ≠ 0) →
        (M_shift.map Complex.Gammaℝ).prod *
          (M_shift.map (fun μ_s => (Complex.Gammaℝ μ_s)⁻¹)).prod = 1 := by
    intro M_shift
    induction M_shift using Multiset.induction_on with
    | empty => intro _; simp
    | @cons μ₀ M' ih =>
      intro hne
      have h0 : Complex.Gammaℝ μ₀ ≠ 0 := hne μ₀ (Multiset.mem_cons_self μ₀ M')
      have hrest := ih fun μ_s hμ => hne μ_s (Multiset.mem_cons_of_mem hμ)
      simp only [Multiset.map_cons, Multiset.prod_cons]
      calc (Complex.Gammaℝ μ₀ * (M'.map Complex.Gammaℝ).prod) *
              ((Complex.Gammaℝ μ₀)⁻¹ * (M'.map (fun μ_s => (Complex.Gammaℝ μ_s)⁻¹)).prod)
          = (Complex.Gammaℝ μ₀ * (Complex.Gammaℝ μ₀)⁻¹) *
              ((M'.map Complex.Gammaℝ).prod *
                (M'.map (fun μ_s => (Complex.Gammaℝ μ_s)⁻¹)).prod) := by ring
        _ = 1 * 1 := by rw [mul_inv_cancel₀ h0, hrest]
        _ = 1 := one_mul 1
  have harch_s_cancel :
      (G.ν_N.map (fun ν => Complex.Gammaℝ (s + ν))).prod *
        (G.ν_N.map (fun ν => (Complex.Gammaℝ (s + ν))⁻¹)).prod = 1 := by
    have h1 := hprod_cancel (G.ν_N.map (fun ν => s + ν)) (by
      intro μ_s hμ
      rcases Multiset.mem_map.mp hμ with ⟨ν, hν, rfl⟩
      refine hgamma_ne_of_im_ne (s + ν) ?_
      have him_eq : (s + ν).im = t + ν.im := by simp [s]
      rw [him_eq]
      exact ht_im ν hν)
    simpa only [Multiset.map_map, Function.comp_apply] using h1
  have harch_1s_cancel :
      (G.ν_N.map (fun ν => Complex.Gammaℝ (1 - s + starRingEnd ℂ ν))).prod *
        (G.ν_N.map (fun ν => (Complex.Gammaℝ (1 - s + starRingEnd ℂ ν))⁻¹)).prod = 1 := by
    have h1 := hprod_cancel (G.ν_N.map (fun ν => 1 - s + starRingEnd ℂ ν)) (by
      intro μ_s hμ
      rcases Multiset.mem_map.mp hμ with ⟨ν, hν, rfl⟩
      refine hgamma_ne_of_im_ne (1 - s + starRingEnd ℂ ν) ?_
      have him_eq : (1 - s + starRingEnd ℂ ν).im = -(t + ν.im) := by
        simp [s]; ring
      rw [him_eq]
      exact neg_ne_zero.mpr (ht_im ν hν))
    simpa only [Multiset.map_map, Function.comp_apply] using h1
  have hbad_s_eq :
      (∏ j : Fin G.J_N,
        (1 - starRingEnd ℂ (G.u_N j) *
          (((G.q_N j).val : ℝ) : ℂ) ^ (-(G.f_N j : ℂ) * (s - 1 / 2)))) =
      (∏ j : Fin G.J_N,
        (1 - starRingEnd ℂ (G.u_N j) *
          Complex.exp (↑(-(G.f_N j : ℝ) * Real.log ((G.q_N j).val : ℝ) * t) *
            Complex.I))) := by
    refine Finset.prod_congr rfl fun j _ => ?_
    have hq_pos : (0 : ℝ) < ((G.q_N j).val : ℝ) :=
      Nat.cast_pos.mpr (G.q_N j).prop.pos
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hq_pos.ne'),
      ← Complex.ofReal_log hq_pos.le]
    congr 3
    have hsub : s - 1 / 2 = (t : ℂ) * Complex.I := by dsimp only [s]; ring
    rw [hsub]
    simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_natCast]
    ring
  have hbad_1s_eq :
      (∏ j : Fin G.J_N,
        (1 - G.u_N j *
          (((G.q_N j).val : ℝ) : ℂ) ^ (-(G.f_N j : ℂ) * ((1 - s) - 1 / 2)))) =
      (∏ j : Fin G.J_N,
        (1 - G.u_N j *
          Complex.exp (↑((G.f_N j : ℝ) * Real.log ((G.q_N j).val : ℝ) * t) *
            Complex.I))) := by
    refine Finset.prod_congr rfl fun j _ => ?_
    have hq_pos : (0 : ℝ) < ((G.q_N j).val : ℝ) :=
      Nat.cast_pos.mpr (G.q_N j).prop.pos
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hq_pos.ne'),
      ← Complex.ofReal_log hq_pos.le]
    congr 3
    have hsub : (1 - s) - 1 / 2 = -(t : ℂ) * Complex.I := by dsimp only [s]; ring
    rw [hsub]
    simp only [Complex.ofReal_mul, Complex.ofReal_natCast]
    ring
  have hW_ne : G.W_N ≠ 0 := by
    intro h0; have := G.hW_N; rw [h0, norm_zero] at this; norm_num at this
  have hexp_cancel :
      Complex.exp (↑(G.b_N * t) * Complex.I) *
        Complex.exp ((G.b_N : ℂ) * ((1 - s) - 1 / 2)) = 1 := by
    rw [← Complex.exp_add]
    have hzero_exp :
        ↑(G.b_N * t) * Complex.I + (G.b_N : ℂ) * ((1 - s) - 1 / 2) = 0 := by
      dsimp only [s]
      push_cast
      ring
    rw [hzero_exp, Complex.exp_zero]
  have hNs : N s = N₀ s := (hN_an_off hs0 hs1).2
  have hN1s : N (1 - s) = N₀_dual (1 - s) := hN_eq_dual_off h1s0 h1s1
  dsimp only
  change (G.ν_N.map (fun ν => Complex.Gammaℝ (s + ν))).prod * N s * _ =
    G.W_N * Complex.exp (↑(G.b_N * t) * Complex.I) *
      (G.ν_N.map (fun ν => Complex.Gammaℝ (1 - s + starRingEnd ℂ ν))).prod *
      N (1 - s) * _
  rw [hNs, hN1s]
  dsimp only [N₀, GlobalSelfRSEulerRealization.rawIncompleteL, N₀_dual]
  rw [hbad_s_eq, hbad_1s_eq]
  let P_lhs := ∏ j : Fin G.J_N,
    (1 - G.u_N j *
      Complex.exp (↑((G.f_N j : ℝ) * Real.log ((G.q_N j).val : ℝ) * t) * Complex.I))
  let P_rhs := ∏ j : Fin G.J_N,
    (1 - starRingEnd ℂ (G.u_N j) *
      Complex.exp (↑(-(G.f_N j : ℝ) * Real.log ((G.q_N j).val : ℝ) * t) * Complex.I))
  calc (G.ν_N.map (fun ν => Complex.Gammaℝ (s + ν))).prod *
          (globalRankinSelbergSpan G.c G.Φ G.φ₁ G.φ₂ s *
            (G.ν_N.map (fun ν => (Complex.Gammaℝ (s + ν))⁻¹)).prod * P_rhs) * P_lhs
      = ((G.ν_N.map (fun ν => Complex.Gammaℝ (s + ν))).prod *
          (G.ν_N.map (fun ν => (Complex.Gammaℝ (s + ν))⁻¹)).prod) *
          globalRankinSelbergSpan G.c G.Φ G.φ₁ G.φ₂ s * P_rhs * P_lhs := by ring
    _ = globalRankinSelbergDualSpan G.c G.Φ G.φ₁ G.φ₂ (1 - s) * P_rhs * P_lhs := by
        rw [harch_s_cancel, one_mul,
          globalRankinSelbergSpan_functional_equation G.hp G.c G.Φ G.hΦ G.φ₁ G.φ₂ s]
    _ = (G.W_N * G.W_N⁻¹) *
          (Complex.exp (↑(G.b_N * t) * Complex.I) *
            Complex.exp ((G.b_N : ℂ) * ((1 - s) - 1 / 2))) *
          ((G.ν_N.map (fun ν => Complex.Gammaℝ (1 - s + starRingEnd ℂ ν))).prod *
            (G.ν_N.map (fun ν => (Complex.Gammaℝ (1 - s + starRingEnd ℂ ν))⁻¹)).prod) *
          globalRankinSelbergDualSpan G.c G.Φ G.φ₁ G.φ₂ (1 - s) * P_lhs * P_rhs := by
        rw [mul_inv_cancel₀ hW_ne, hexp_cancel, harch_1s_cancel]
        ring
    _ = G.W_N * Complex.exp (↑(G.b_N * t) * Complex.I) *
          (G.ν_N.map (fun ν => Complex.Gammaℝ (1 - s + starRingEnd ℂ ν))).prod *
          (G.W_N⁻¹ * Complex.exp ((G.b_N : ℂ) * (1 - s - 1 / 2)) *
            globalRankinSelbergDualSpan G.c G.Φ G.φ₁ G.φ₂ (1 - s) *
            (G.ν_N.map (fun ν => (Complex.Gammaℝ (1 - s + starRingEnd ℂ ν))⁻¹)).prod * P_lhs) *
          P_rhs := by ring

end GlobalRankinSelbergMirabolicUnfoldingAndBridge

end TruthMines.NonNormalPrimeAutomorphicInduction
