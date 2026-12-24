/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.MirabolicEisenstein.RowFourier
public import TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson.Translated
public import TruthMines.Core.NumberTheory.Automorphic.Global.ConstantTerm
public import TruthMines.Core.NumberTheory.Arith.Thesis.Zeta
public import TruthMines.Core.NumberTheory.Arith.Thesis.Standard
import TruthMines.Core.NumberTheory.Arith.Thesis.LTheory
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.MeasureTheory.Integral.Marginal
import Mathlib.MeasureTheory.Group.LIntegral

/-! # Uniform idelic height bounds for vector Schwartz–Bruhat functions

Recovered from the number-field mirabolic Eisenstein development. The adelic
determinant modulus and scalar center below are the canonical Core and Mathlib ones. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Filter Topology MeasureTheory MeasureTheory.Measure Set Matrix NumberField
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson
open scoped Classical BigOperators NNReal ENNReal Pointwise RestrictedProduct SchwartzMap

namespace TruthMines.Core.NumberTheory.Automorphic
/-- Right row-scaling factors through idelic dilation followed by matrix action:
`rowScaleRight t g x = rowScaleRight 1 g (rowScaleRight t 1 x)`. -/
theorem rowScaleRight_decomp {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (t : Idele K) (g : AdelicGL n K) (x : Fin n → Adele K) :
    rowScaleRight t g x = rowScaleRight 1 g (rowScaleRight t 1 x) := by
  funext j
  have h1 : rowScaleRight t 1 x = fun i => Idele.toAdele t * x i := by
    funext i
    simp [rowScaleRight, Matrix.vecMul, dotProduct, Matrix.one_apply]
  rw [h1]
  simp only [rowScaleRight, map_one, one_mul, Matrix.vecMul, dotProduct, Finset.mul_sum, mul_assoc]

/-- Left multiplication by `rationalGL n K γ` inside `rowScaleRight` translates into
right multiplication of the rational row vector `ξ : Fin n → K` by `γ.val`. -/
theorem rowScaleRight_rationalGL_mul {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (t : Idele K) (γ : Matrix.GeneralLinearGroup (Fin n) K) (g : AdelicGL n K)
    (ξ : Fin n → K) :
    rowScaleRight t (rationalGL n K γ * g) (diagVec (Fin n) K ξ) =
      rowScaleRight t g (diagVec (Fin n) K (ξ ᵥ* γ.val)) := by
  funext j
  simp only [rowScaleRight, Units.val_mul, ← Matrix.vecMul_vecMul]
  congr 1
  have h1 : diagVec (Fin n) K ξ ᵥ* (rationalGL n K γ).val = diagVec (Fin n) K (ξ ᵥ* γ.val) := by
    funext k
    simp only [Matrix.vecMul, dotProduct, diagVec, rationalGL_apply, _root_.map_sum, map_mul]
  rw [h1]

/-- Multiplying the idele `t` by a principal idele `Idele.diag a` scales the rational
row vector `ξ : Fin n → K` by `(a : K)`. -/
theorem rowScaleRight_mul_diag {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (t : Idele K) (a : Kˣ) (g : AdelicGL n K) (ξ : Fin n → K) :
    rowScaleRight (t * Idele.diag a) g (diagVec (Fin n) K ξ) =
      rowScaleRight t g (diagVec (Fin n) K ((a : K) • ξ)) := by
  funext j
  simp only [rowScaleRight, map_mul, Idele.toAdele_diag, Matrix.vecMul, dotProduct, diagVec,
    Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

/-- Left multiplication by `scalarAdelicGL n c` inside `rowScaleRight` shifts the idele `t`
to `c * t`. -/
theorem rowScaleRight_scalarAdelicGL_mul {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (t c : Idele K) (g : AdelicGL n K) (x : Fin n → Adele K) :
    rowScaleRight t (scalarAdelicGL n c * g) x = rowScaleRight (c * t) g x := by
  funext j
  have hsc : x ᵥ* (scalarAdelicGL n c).val = fun i => Idele.toAdele c * x i := by
    funext i
    change ∑ k : Fin n, x k * Matrix.diagonal (fun _ => Idele.toAdele c) k i = _
    simp [Matrix.diagonal_apply, mul_comm]
  unfold rowScaleRight
  rw [Units.val_mul, ← Matrix.vecMul_vecMul, hsc, map_mul]
  simp only [Matrix.vecMul, dotProduct, Finset.mul_sum, mul_assoc]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- Arbitrary-degree global height decay for every `Φ ∈ SchwartzBruhat (Fin n) K`:
for every `N : ℕ`, `(∏ i : Fin n, (x i).height ^ N) * ‖Φ x‖` is uniformly bounded on `(𝔸_K)^n`. -/
theorem schwartzBruhat_arbitrary_height_bound {n : ℕ} {K : Type*} [Field K] [NumberField K]
    {Φ : (Fin n → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin n) K) (N : ℕ) :
    ∃ C ≥ 0, ∀ x : Fin n → Adele K, (∏ i : Fin n, (x i).height ^ N) * ‖Φ x‖ ≤ C := by
  refine Submodule.span_induction
    (p := fun f _ => ∃ C ≥ 0, ∀ x : Fin n → Adele K,
      (∏ i : Fin n, (x i).height ^ N) * ‖f x‖ ≤ C)
    ?_ ?_ ?_ ?_ hΦ
  · rintro _ ⟨T, rfl⟩
    let F_fin (w : FinPlace K) (y : FiniteVector (Fin n) w) : ℝ :=
      (∏ i : Fin n, max 1 ((Place.fin w).moduleCharacter (y i)) ^ N) * ‖T.fin w y‖
    have hF_nonneg : ∀ w y, 0 ≤ F_fin w y := fun w y =>
      mul_nonneg (Finset.prod_nonneg fun i _ =>
        pow_nonneg (le_trans zero_le_one (le_max_left _ _)) _) (norm_nonneg _)
    have hF_basic : ∀ w : FinPlace K, T.fin w = basicVec (Fin n) w →
        ∀ y : FiniteVector (Fin n) w, F_fin w y ≤ 1 := by
      intro w hw y
      dsimp only [F_fin]
      rw [hw]
      by_cases hy : y ∈ integerVec (Fin n) K (Place.fin w)
      · have hmc : ∀ i : Fin n, max 1 ((Place.fin w).moduleCharacter (y i)) = 1 := by
          intro i
          have hmem : y i ∈ (Place.fin w).subring :=
            (AddSubgroup.mem_pi _).mp hy i (Set.mem_univ _)
          have hle : ‖y i‖ ≤ 1 := (Place.mem_subring_fin w (y i)).mp hmem
          exact max_eq_left (Place.mc_le_one (Place.fin w) hle)
        have hb : basicVec (Fin n) w y = 1 := indicator_of_mem hy _
        simp [hmc, hb]
      · have hb : basicVec (Fin n) w y = 0 := indicator_of_notMem hy _
        simp [hb]
    have hF_bdd : ∀ w : FinPlace K, ∃ M ≥ 1, ∀ y : FiniteVector (Fin n) w, F_fin w y ≤ M := by
      intro w
      have hcs : HasCompactSupport (F_fin w) :=
        ((T.finite_test w).2.norm).mul_left
      have hcont : Continuous (F_fin w) := by
        refine (continuous_finsetProd _ fun i _ => ?_).mul (T.finite_test w).1.continuous.norm
        exact (continuous_const.max
          ((Place.continuous_moduleCharacter (v := Place.fin w)).comp (continuous_apply i))).pow N
      obtain ⟨C₀, hC₀⟩ := hcs.exists_bound_of_continuous hcont
      refine ⟨max C₀ 1, le_max_right _ _, fun y => ?_⟩
      exact le_trans (le_abs_self _) (le_trans (by simpa [Real.norm_eq_abs] using hC₀ y)
        (le_max_left _ _))
    have hS_fin : {w : FinPlace K | T.fin w ≠ basicVec (Fin n) w}.Finite := T.standard
    let S : Finset (FinPlace K) := hS_fin.toFinset
    let M_fin (w : FinPlace K) : ℝ := if w ∈ S then Classical.choose (hF_bdd w) else 1
    have hM_ge_one : ∀ w : FinPlace K, 1 ≤ M_fin w := by
      intro w
      dsimp only [M_fin]
      split_ifs with hw
      · exact (Classical.choose_spec (hF_bdd w)).1
      · exact le_rfl
    have hF_le_M : ∀ (w : FinPlace K) (y : FiniteVector (Fin n) w), F_fin w y ≤ M_fin w := by
      intro w y
      dsimp only [M_fin]
      split_ifs with hw
      · exact (Classical.choose_spec (hF_bdd w)).2 y
      · have heq : T.fin w = basicVec (Fin n) w := by
          by_contra hne
          exact hw (hS_fin.mem_toFinset.mpr hne)
        exact hF_basic w heq y
    let D : ℕ := n * ∑ w : InfinitePlace K, (Place.inf w).deg * N
    let C_arch : ℝ :=
      (2 : ℝ) ^ D * ((Finset.Iic (D, 0)).sup fun m => SchwartzMap.seminorm ℝ m.1 m.2) T.arch
    have hC_arch_nn : 0 ≤ C_arch := by
      have h0 := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (D, 0))
        (k := D) (n := 0) le_rfl le_rfl T.arch 0
      exact le_trans (mul_nonneg (pow_nonneg (by positivity) _) (norm_nonneg _)) h0
    let C_tot : ℝ := C_arch * ∏ w ∈ S, M_fin w
    refine ⟨C_tot, mul_nonneg hC_arch_nn
      (Finset.prod_nonneg fun w _ => le_trans zero_le_one (hM_ge_one w)), fun x => ?_⟩
    let x_arch : ArchVector (Fin n) K := fun w i => x i (Place.inf w)
    have harch_bd :
        (∏ i : Fin n, ∏ w : InfinitePlace K,
            max 1 ((Place.inf w).moduleCharacter (x i (Place.inf w))) ^ N) *
          ‖T.arch x_arch‖ ≤ C_arch := by
      have hlocal : ∀ (i : Fin n) (w : InfinitePlace K),
          max 1 ((Place.inf w).moduleCharacter (x i (Place.inf w))) ^ N ≤
            (1 + ‖x_arch‖) ^ ((Place.inf w).deg * N) := by
        intro i w
        have h1 : 1 ≤ 1 + ‖x_arch‖ := le_add_of_nonneg_right (norm_nonneg _)
        have hnorm : ‖x i (Place.inf w)‖ ≤ 1 + ‖x_arch‖ := by
          have hw1 : ‖x_arch w i‖ ≤ ‖x_arch w‖ := norm_le_pi_norm (x_arch w) i
          have hw2 : ‖x_arch w‖ ≤ ‖x_arch‖ := norm_le_pi_norm x_arch w
          linarith [hw1, hw2]
        have hmc : max 1 ((Place.inf w).moduleCharacter (x i (Place.inf w))) ≤
            (1 + ‖x_arch‖) ^ (Place.inf w).deg := by
          rw [Place.moduleCharacter_def]
          exact max_le (one_le_pow₀ h1)
            (pow_le_pow_left₀ (norm_nonneg _) hnorm _)
        calc max 1 ((Place.inf w).moduleCharacter (x i (Place.inf w))) ^ N
            ≤ ((1 + ‖x_arch‖) ^ (Place.inf w).deg) ^ N :=
              pow_le_pow_left₀ (le_trans zero_le_one (le_max_left _ _)) hmc N
          _ = (1 + ‖x_arch‖) ^ ((Place.inf w).deg * N) := (pow_mul _ _ _).symm
      have hprod_le :
          (∏ i : Fin n, ∏ w : InfinitePlace K,
            max 1 ((Place.inf w).moduleCharacter (x i (Place.inf w))) ^ N) ≤
            (1 + ‖x_arch‖) ^ D := by
        calc (∏ i : Fin n, ∏ w : InfinitePlace K,
              max 1 ((Place.inf w).moduleCharacter (x i (Place.inf w))) ^ N)
            ≤ ∏ _i : Fin n, ∏ w : InfinitePlace K,
                (1 + ‖x_arch‖) ^ ((Place.inf w).deg * N) := by
              refine Finset.prod_le_prod₀ (s := Finset.univ) (fun i _ => Finset.prod_nonneg fun w _ =>
                pow_nonneg (le_trans zero_le_one (le_max_left _ _)) _) fun i _ => ?_
              exact Finset.prod_le_prod₀ (s := Finset.univ) (fun w _ =>
                pow_nonneg (le_trans zero_le_one (le_max_left _ _)) _) fun w _ => hlocal i w
          _ = ∏ _i : Fin n, (1 + ‖x_arch‖) ^ (∑ w : InfinitePlace K, (Place.inf w).deg * N) := by
              refine Finset.prod_congr rfl fun _ _ => ?_
              rw [Finset.prod_pow_eq_pow_sum]
          _ = (1 + ‖x_arch‖) ^ D := by
              rw [Finset.prod_const, Finset.card_fin, ← pow_mul, mul_comm]
      have hsch := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (D, 0))
        (k := D) (n := 0) le_rfl le_rfl T.arch x_arch
      rw [norm_iteratedFDeriv_zero] at hsch
      exact le_trans (mul_le_mul_of_nonneg_right hprod_le (norm_nonneg _)) hsch
    have hsupp_h : ∀ i : Fin n, Function.HasFiniteMulSupport
        (fun w : FinPlace K => max 1 ((Place.fin w).moduleCharacter (x i (Place.fin w)))) :=
      fun i => Place.eventually_iff_fin.mp (Adele.finite_height (x i))
    have hsupp_T : Function.HasFiniteMulSupport
        (fun w : FinPlace K => T.fin w (fun i => x i (Place.fin w))) := by
      have hx_int : ∀ᶠ w : FinPlace K in cofinite,
          (fun i => x i (Place.fin w)) ∈ integerVec (Fin n) K (Place.fin w) :=
        Place.eventually_iff_fin.mp (toLocal (Fin n) K x).2
      show ∀ᶠ w : FinPlace K in cofinite, T.fin w (fun i => x i (Place.fin w)) = 1
      filter_upwards [T.standard, hx_int] with w hw hx
      rw [hw]
      exact indicator_of_mem hx _
    let U : Finset (FinPlace K) :=
      S ∪ hsupp_T.toFinset ∪ Finset.univ.biUnion fun i : Fin n => (hsupp_h i).toFinset
    have hS_sub : S ⊆ U := Finset.subset_union_left.trans Finset.subset_union_left
    have hT_sub : Function.mulSupport
        (fun w : FinPlace K => T.fin w (fun i => x i (Place.fin w))) ⊆ (U : Set (FinPlace K)) := by
      intro w hw
      have hw1 : w ∈ hsupp_T.toFinset := hsupp_T.mem_toFinset.mpr hw
      exact Finset.mem_coe.mpr (Finset.subset_union_left (Finset.mem_union_right _ hw1))
    have hh_sub : ∀ i : Fin n, Function.mulSupport
        (fun w : FinPlace K => max 1 ((Place.fin w).moduleCharacter (x i (Place.fin w)))) ⊆
          (U : Set (FinPlace K)) := by
      intro i w hw
      have hw1 : w ∈ (hsupp_h i).toFinset := (hsupp_h i).mem_toFinset.mpr hw
      exact Finset.mem_coe.mpr (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hw1⟩))
    have hheight_split : ∀ i : Fin n,
        (x i).height ^ N =
          (∏ w : InfinitePlace K,
            max 1 ((Place.inf w).moduleCharacter (x i (Place.inf w))) ^ N) *
          (∏ w ∈ U, max 1 ((Place.fin w).moduleCharacter (x i (Place.fin w))) ^ N) := by
      intro i
      change (∏ᶠ v : Place K, max 1 (v.moduleCharacter (x i v))) ^ N = _
      rw [Place.finprod_split (Adele.finite_height (x i)),
        finprod_eq_prod_of_mulSupport_subset _ (hh_sub i),
        mul_pow, Finset.prod_pow, Finset.prod_pow]
    have heval_norm : ‖T.eval x‖ =
        ‖T.arch x_arch‖ * ∏ w ∈ U, ‖T.fin w (fun i => x i (Place.fin w))‖ := by
      simp only [RestrictedTest.eval, restrictedTensor, toLocal_apply]
      rw [finprod_eq_prod_of_mulSupport_subset _ hT_sub, norm_mul, norm_prod]
    have hfin_bd :
        (∏ i : Fin n, ∏ w ∈ U,
            max 1 ((Place.fin w).moduleCharacter (x i (Place.fin w))) ^ N) *
          (∏ w ∈ U, ‖T.fin w (fun i => x i (Place.fin w))‖) ≤ ∏ w ∈ S, M_fin w := by
      rw [Finset.prod_comm, ← Finset.prod_mul_distrib]
      calc ∏ w ∈ U, F_fin w (fun i => x i (Place.fin w))
          ≤ ∏ w ∈ U, M_fin w :=
            Finset.prod_le_prod₀ (s := U) (fun w _ => hF_nonneg w _) fun w _ => hF_le_M w _
        _ = ∏ w ∈ S, M_fin w := by
            symm
            refine Finset.prod_subset hS_sub fun w _ hwS => ?_
            simp [M_fin, hwS]
    simp_rw [hheight_split]
    rw [Finset.prod_mul_distrib, heval_norm]
    calc ((∏ i : Fin n, ∏ w : InfinitePlace K,
            max 1 ((Place.inf w).moduleCharacter (x i (Place.inf w))) ^ N) *
          (∏ i : Fin n, ∏ w ∈ U,
            max 1 ((Place.fin w).moduleCharacter (x i (Place.fin w))) ^ N)) *
          (‖T.arch x_arch‖ * ∏ w ∈ U, ‖T.fin w (fun i => x i (Place.fin w))‖)
        = ((∏ i : Fin n, ∏ w : InfinitePlace K,
            max 1 ((Place.inf w).moduleCharacter (x i (Place.inf w))) ^ N) * ‖T.arch x_arch‖) *
          ((∏ i : Fin n, ∏ w ∈ U,
            max 1 ((Place.fin w).moduleCharacter (x i (Place.fin w))) ^ N) *
            ∏ w ∈ U, ‖T.fin w (fun i => x i (Place.fin w))‖) := by ring
      _ ≤ C_arch * ∏ w ∈ S, M_fin w :=
          mul_le_mul harch_bd hfin_bd
            (mul_nonneg (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ =>
              pow_nonneg (le_trans zero_le_one (le_max_left _ _)) _)
              (Finset.prod_nonneg fun _ _ => norm_nonneg _))
            hC_arch_nn
  · exact ⟨0, le_rfl, fun x => by simp⟩
  · rintro f₁ f₂ _ _ ⟨C₁, hC₁, hf₁⟩ ⟨C₂, hC₂, hf₂⟩
    refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun x => ?_⟩
    have hnn : 0 ≤ ∏ i : Fin n, (x i).height ^ N :=
      Finset.prod_nonneg fun i _ => pow_nonneg (Adele.height_pos (x i)).le N
    calc (∏ i : Fin n, (x i).height ^ N) * ‖(f₁ + f₂) x‖
        ≤ (∏ i : Fin n, (x i).height ^ N) * (‖f₁ x‖ + ‖f₂ x‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) hnn
      _ = (∏ i : Fin n, (x i).height ^ N) * ‖f₁ x‖ +
            (∏ i : Fin n, (x i).height ^ N) * ‖f₂ x‖ := mul_add _ _ _
      _ ≤ C₁ + C₂ := add_le_add (hf₁ x) (hf₂ x)
  · rintro c f _ ⟨C, hC, hf⟩
    refine ⟨‖c‖ * C, mul_nonneg (norm_nonneg c) hC, fun x => ?_⟩
    rw [Pi.smul_apply, norm_smul, ← mul_assoc, mul_comm _ ‖c‖, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hf x) (norm_nonneg c)
/-- For every idele `u : Idele K`, the adelic height of `Idele.toAdele u` dominates
`Idele.moduleCharacter u`. -/
theorem moduleCharacter_le_height_toAdele {K : Type*} [Field K] [NumberField K]
    (u : Idele K) :
    Idele.moduleCharacter u ≤ (Idele.toAdele u).height := by
  have hfin_u : Function.HasFiniteMulSupport
      (fun v : Place K => v.moduleCharacter ((u v : v.Completionˣ) : v.Completion)) :=
    Idele.finite_moduleCharacter u
  have hfin_h : Function.HasFiniteMulSupport
      (fun v : Place K => max 1 (v.moduleCharacter ((Idele.toAdele u) v))) :=
    Adele.finite_height (Idele.toAdele u)
  let S : Finset (Place K) := hfin_u.toFinset ∪ hfin_h.toFinset
  have hu_sub : Function.mulSupport
      (fun v : Place K => v.moduleCharacter ((u v : v.Completionˣ) : v.Completion)) ⊆
        (S : Set (Place K)) :=
    fun v hv => Finset.mem_coe.mpr (Finset.mem_union_left _ (hfin_u.mem_toFinset.mpr hv))
  have hh_sub : Function.mulSupport
      (fun v : Place K => max 1 (v.moduleCharacter ((Idele.toAdele u) v))) ⊆
        (S : Set (Place K)) :=
    fun v hv => Finset.mem_coe.mpr (Finset.mem_union_right _ (hfin_h.mem_toFinset.mpr hv))
  rw [Idele.moduleCharacter_def u, Adele.height,
    finprod_eq_prod_of_mulSupport_subset _ hu_sub,
    finprod_eq_prod_of_mulSupport_subset _ hh_sub]
  exact Finset.prod_le_prod₀ (s := S)
    (fun v _ => Place.moduleCharacter_nonneg v _) fun v _ => le_max_right 1 _

/-- Uniform geometry-of-numbers lattice-sum bound for `Adele.decay`:
there exists `K₀ ≥ 0` such that for every idele `t ∈ 𝔸_K^×` with `|t|_{𝔸_K} ≥ 1`,
`∑' β : K, (Idele.toAdele t * algebraMap K (Adele K) β).decay ≤ K₀`. -/
theorem tsum_adele_decay_idele_le (K : Type*) [Field K] [NumberField K] :
    ∃ K₀ ≥ 0, ∀ t : Idele K, 1 ≤ Idele.moduleCharacter t →
      (Summable fun β : K => (Idele.toAdele t * algebraMap K (Adele K) β).decay) ∧
      (∑' β : K, (Idele.toAdele t * algebraMap K (Adele K) β).decay) ≤ K₀ := by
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
  have hC₁_pos : 0 < C₁ ^ 3 := pow_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) 3
  have hdec_lower : ∀ (x : Adele K), ∀ y ∈ B₀, x.decay ≤ C₁ ^ 3 * (x + y).decay := by
    intro x y hy
    have h1 := hdec_bd (x + y) (-y)
    rw [add_neg_cancel_right, Adele.height_neg, hy_height y hy, mul_one] at h1
    exact le_trans h1 (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hC_dec_nn (le_max_left _ _) 3) (Adele.decay_nonneg _))
  let I_dec : ℝ := ∫ z : Adele K, z.decay ∂Adele.dx K
  have hI_dec_nn : 0 ≤ I_dec :=
    integral_nonneg fun z => Adele.decay_nonneg z
  let K_strict : ℝ := (C₁ ^ 3 * I_dec) / (Adele.dx K).real B₀
  have hstrict : ∀ t : Idele K, 1 < Idele.moduleCharacter t →
      (Summable fun β : K => (Idele.toAdele t * algebraMap K (Adele K) β).decay) ∧
      (∑' β : K, (Idele.toAdele t * algebraMap K (Adele K) β).decay) ≤ K_strict := by
    intro t ht
    let U_tr (β : K) : Set (Adele K) :=
      (fun y => Idele.toAdele t * algebraMap K (Adele K) β + y) '' B₀
    have hU_pre : ∀ β : K, U_tr β =
        (fun z => -(Idele.toAdele t * algebraMap K (Adele K) β) + z) ⁻¹' B₀ := by
      intro β
      ext z
      constructor
      · rintro ⟨y, hy, rfl⟩
        simpa using hy
      · intro hz
        refine ⟨-(Idele.toAdele t * algebraMap K (Adele K) β) + z, hz, ?_⟩
        abel_nf
    have hU_meas : ∀ β : K, MeasurableSet (U_tr β) := by
      intro β
      rw [hU_pre β]
      exact hB_open.measurableSet.preimage (measurable_const.add measurable_id)
    have hU_vol : ∀ β : K, (Adele.dx K).real (U_tr β) = (Adele.dx K).real B₀ := by
      intro β
      simp only [measureReal_def, hU_pre β, measure_preimage_add]
    have hU_disj : Pairwise fun β₁ β₂ : K => Disjoint (U_tr β₁) (U_tr β₂) := by
      intro β₁ β₂ hne
      rw [Set.disjoint_left]
      rintro z ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, h2⟩
      let γ : Kˣ := Units.mk0 (β₁ - β₂) (sub_ne_zero.mpr hne)
      have hz_eq : Idele.toAdele (t * Idele.diag γ) = y₂ - y₁ := by
        dsimp only at h2
        rw [map_mul, Idele.toAdele_diag]
        change Idele.toAdele t * algebraMap K (Adele K) (β₁ - β₂) = y₂ - y₁
        rw [map_sub, mul_sub]
        calc Idele.toAdele t * algebraMap K (Adele K) β₁ -
              Idele.toAdele t * algebraMap K (Adele K) β₂
            = (Idele.toAdele t * algebraMap K (Adele K) β₁ + y₁) -
              (Idele.toAdele t * algebraMap K (Adele K) β₂ + y₁) := by abel
          _ = (Idele.toAdele t * algebraMap K (Adele K) β₂ + y₂) -
              (Idele.toAdele t * algebraMap K (Adele K) β₂ + y₁) := by rw [← h2]
          _ = y₂ - y₁ := by abel
      have hmc_le_one : ∀ v : Place K,
          v.moduleCharacter ((t * Idele.diag γ) v : v.Completion) ≤ 1 := by
        intro v
        have hv_eq : (((t * Idele.diag γ) v : v.Completionˣ) : v.Completion) = y₂ v - y₁ v := by
          have h := congrArg (Adele.eval v) hz_eq
          simpa using h
        rw [hv_eq]
        apply Place.mc_le_one v
        rw [Adele.mem_pi] at hy₁ hy₂
        have h1v := hy₁ v
        have h2v := hy₂ v
        dsimp only [U_open] at h1v h2v
        by_cases hinf : v.IsInf
        · simp only [hinf, ↓reduceIte, Metric.mem_ball, dist_zero_right] at h1v h2v
          calc ‖y₂ v - y₁ v‖ ≤ ‖y₂ v‖ + ‖y₁ v‖ := norm_sub_le _ _
            _ ≤ 1 := by linarith
        · cases v with
          | inf w => exact absurd (Place.isInf_inf w) hinf
          | fin w =>
            simp only [Place.not_isInf_fin, ↓reduceIte] at h1v h2v
            exact (Place.mem_subring_fin w _).mp ((Place.fin w).subring.sub_mem h2v h1v)
      have hprod_le : Idele.moduleCharacter (t * Idele.diag γ) ≤ 1 := by
        have hfin := Idele.finite_moduleCharacter (t * Idele.diag γ)
        rw [Idele.moduleCharacter_def, finprod_eq_prod_of_mulSupport_subset _
          (fun v hv => Finset.mem_coe.mpr (hfin.mem_toFinset.mpr hv))]
        exact Finset.prod_le_one₀ (s := hfin.toFinset)
          (fun v _ => Place.moduleCharacter_nonneg v _) fun v _ => hmc_le_one v
      rw [map_mul, Idele.moduleCharacter_diag, mul_one] at hprod_le
      exact (not_lt_of_ge hprod_le) ht
    have hfin_sum : ∀ F : Finset K,
        (∑ β ∈ F, (Idele.toAdele t * algebraMap K (Adele K) β).decay) ≤ K_strict := by
      intro F
      have hterm : ∀ β ∈ F,
          (Adele.dx K).real B₀ * (Idele.toAdele t * algebraMap K (Adele K) β).decay ≤
            C₁ ^ 3 * ∫ z in U_tr β, z.decay ∂Adele.dx K := by
        intro β _
        rw [← hU_vol β]
        have hconst : (Adele.dx K).real (U_tr β) *
            (Idele.toAdele t * algebraMap K (Adele K) β).decay =
              ∫ _z in U_tr β, (Idele.toAdele t * algebraMap K (Adele K) β).decay ∂Adele.dx K := by
          rw [setIntegral_const, smul_eq_mul]
        rw [hconst, ← integral_const_mul]
        refine setIntegral_mono_on (integrableOn_const (by
          rw [hU_pre β, measure_preimage_add]
          exact hμ_lt_top.ne))
          (Adele.integrable_decay.integrableOn.const_mul (C₁ ^ 3))
          (hU_meas β) fun z hz => ?_
        rcases hz with ⟨y, hy, rfl⟩
        exact hdec_lower _ y hy
      have hsum_le :
          (Adele.dx K).real B₀ *
              (∑ β ∈ F, (Idele.toAdele t * algebraMap K (Adele K) β).decay) ≤
            C₁ ^ 3 * I_dec := by
        rw [Finset.mul_sum]
        calc ∑ β ∈ F, (Adele.dx K).real B₀ *
                (Idele.toAdele t * algebraMap K (Adele K) β).decay
            ≤ ∑ β ∈ F, C₁ ^ 3 * ∫ z in U_tr β, z.decay ∂Adele.dx K :=
              Finset.sum_le_sum hterm
          _ = C₁ ^ 3 * ∑ β ∈ F, ∫ z in U_tr β, z.decay ∂Adele.dx K :=
              (Finset.mul_sum _ _ _).symm
          _ = C₁ ^ 3 * ∫ z in (⋃ β ∈ F, U_tr β), z.decay ∂Adele.dx K := by
              congr 1
              symm
              exact integral_biUnion_finset F (fun β _ => hU_meas β)
                (hU_disj.set_pairwise ↑F) (fun β _ => Adele.integrable_decay.integrableOn)
          _ ≤ C₁ ^ 3 * I_dec := by
              refine mul_le_mul_of_nonneg_left ?_ hC₁_pos.le
              exact setIntegral_le_integral Adele.integrable_decay
                (.of_forall fun z => Adele.decay_nonneg z)
      exact (le_div_iff₀' hvol_pos).mpr hsum_le
    have hsum : Summable (fun β : K => (Idele.toAdele t * algebraMap K (Adele K) β).decay) :=
      summable_of_sum_le (fun β => Adele.decay_nonneg _) hfin_sum
    exact ⟨hsum, hsum.tsum_le_of_sum_le hfin_sum⟩
  obtain ⟨a₀, ha₀_mod, _⟩ := Thesis.Tate.exists_exp (1 : CFT.Hecke K) 1
  let H₀ : ℝ := (Idele.toAdele a₀).height ^ 3
  have hH₀_nn : 0 ≤ H₀ := pow_nonneg (Adele.height_pos _).le 3
  refine ⟨H₀ * K_strict, mul_nonneg hH₀_nn
    (div_nonneg (mul_nonneg hC₁_pos.le hI_dec_nn) hvol_pos.le), fun t ht => ?_⟩
  have ha₀t : 1 < Idele.moduleCharacter (a₀ * t) := by
    rw [map_mul, ha₀_mod]
    have hexp : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
    nlinarith [ht, hexp]
  obtain ⟨hsum_at, htsum_at⟩ := hstrict (a₀ * t) ha₀t
  have hpt : ∀ β : K,
      (Idele.toAdele t * algebraMap K (Adele K) β).decay ≤
        H₀ * (Idele.toAdele (a₀ * t) * algebraMap K (Adele K) β).decay := by
    intro β
    have hmul_h : (Idele.toAdele (a₀ * t) * algebraMap K (Adele K) β).height ≤
        (Idele.toAdele a₀).height * (Idele.toAdele t * algebraMap K (Adele K) β).height := by
      rw [map_mul, mul_assoc]
      exact Adele.height_mul (Idele.toAdele a₀) (Idele.toAdele t * algebraMap K (Adele K) β)
    have hpow : (Idele.toAdele (a₀ * t) * algebraMap K (Adele K) β).height ^ 3 ≤
        H₀ * (Idele.toAdele t * algebraMap K (Adele K) β).height ^ 3 := by
      calc (Idele.toAdele (a₀ * t) * algebraMap K (Adele K) β).height ^ 3
          ≤ ((Idele.toAdele a₀).height *
              (Idele.toAdele t * algebraMap K (Adele K) β).height) ^ 3 :=
            pow_le_pow_left₀ (Adele.height_pos _).le hmul_h 3
        _ = H₀ * (Idele.toAdele t * algebraMap K (Adele K) β).height ^ 3 := mul_pow _ _ 3
    have hp1 : 0 < (Idele.toAdele t * algebraMap K (Adele K) β).height ^ 3 :=
      pow_pos (Adele.height_pos _) 3
    have hp2 : 0 < (Idele.toAdele (a₀ * t) * algebraMap K (Adele K) β).height ^ 3 :=
      pow_pos (Adele.height_pos _) 3
    change ((Idele.toAdele t * algebraMap K (Adele K) β).height ^ 3)⁻¹ ≤
      H₀ * ((Idele.toAdele (a₀ * t) * algebraMap K (Adele K) β).height ^ 3)⁻¹
    rw [inv_eq_one_div, inv_eq_one_div, mul_one_div, div_le_div_iff₀ hp1 hp2, one_mul]
    exact hpow
  have hsum_t : Summable (fun β : K => (Idele.toAdele t * algebraMap K (Adele K) β).decay) :=
    Summable.of_nonneg_of_le (fun β => Adele.decay_nonneg _) hpt (hsum_at.mul_left H₀)
  refine ⟨hsum_t, ?_⟩
  calc (∑' β : K, (Idele.toAdele t * algebraMap K (Adele K) β).decay)
      ≤ ∑' β : K, H₀ * (Idele.toAdele (a₀ * t) * algebraMap K (Adele K) β).decay :=
        hsum_t.tsum_le_tsum hpt (hsum_at.mul_left H₀)
    _ = H₀ * ∑' β : K, (Idele.toAdele (a₀ * t) * algebraMap K (Adele K) β).decay :=
        tsum_mul_left
    _ ≤ H₀ * K_strict := mul_le_mul_of_nonneg_left htsum_at hH₀_nn

end TruthMines.Core.NumberTheory.Automorphic
