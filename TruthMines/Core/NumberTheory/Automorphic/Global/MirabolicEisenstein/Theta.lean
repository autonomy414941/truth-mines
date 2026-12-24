/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.MirabolicEisenstein.Height
public import TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson.Translated
public import TruthMines.Core.NumberTheory.Automorphic.Global.ConstantTerm
public import TruthMines.Core.NumberTheory.Arith.Thesis.Zeta
public import TruthMines.Core.NumberTheory.Arith.Thesis.Standard
import TruthMines.Core.NumberTheory.Arith.Thesis.LTheory
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.MeasureTheory.Integral.Marginal
import Mathlib.MeasureTheory.Group.LIntegral

/-! # Poisson inversion and rapid decay for the full mirabolic theta kernel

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
private lemma single_le_prod_real {ι : Type*} (s : Finset ι) {f : ι → ℝ} {a : ι}
    (h1 : ∀ i ∈ s, 1 ≤ f i) (ha : a ∈ s) :
    f a ≤ ∏ i ∈ s, f i := by
  classical
  rw [← Finset.mul_prod_erase s f ha]
  exact le_mul_of_one_le_right (le_trans zero_le_one (h1 a ha))
    (Finset.one_le_prod₀ (s := s.erase a) fun i hi => h1 i (Finset.mem_of_mem_erase hi))

/-- Rank-`n` global Mirabolic theta series on `GL_n(𝔸_K) × 𝔸_K^×`:
`Θ(Φ, g, t) = ∑_{ξ ∈ K^n \ {0}} Φ(rowScaleRight t g (diagVec ξ))`. -/
def mirabolicTheta {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (Φ : (Fin n → Adele K) → ℂ) (g : AdelicGL n K) (t : Idele K) : ℂ :=
  ∑' ξ : {x : Fin n → K // x ≠ 0}, Φ (rowScaleRight t g (diagVec (Fin n) K ξ.1))

theorem mirabolicTheta_decomp_one {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (Φ : (Fin n → Adele K) → ℂ) (g : AdelicGL n K) (t : Idele K) :
    mirabolicTheta Φ g t = mirabolicTheta (fun y => Φ (rowScaleRight 1 g y)) 1 t := by
  unfold mirabolicTheta
  refine tsum_congr fun ξ => ?_
  rw [rowScaleRight_decomp]

/-- Adding the origin term `Φ(0)` to `mirabolicTheta Φ g t` recovers the full `K^n` lattice
sum `vecTraceSum (Fin n) K (fun x => Φ (rowScaleRight t g x))`. -/
theorem mirabolicTheta_add_zero {n : ℕ} {K : Type*} [Field K] [NumberField K]
    {Φ : (Fin n → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin n) K)
    (g : AdelicGL n K) (t : Idele K) :
    mirabolicTheta Φ g t + Φ 0 =
      vecTraceSum (Fin n) K (fun x => Φ (rowScaleRight t g x)) := by
  have hsum_norm := (vector_poisson (schwartzBruhat_rowScaleRight t g hΦ)).1
  have hsum : Summable (fun ξ : Fin n → K => Φ (rowScaleRight t g (diagVec (Fin n) K ξ))) :=
    hsum_norm.of_norm
  rw [vecTraceSum, ← hsum.tsum_subtype_add_tsum_subtype_compl {x : Fin n → K | x ≠ 0}]
  have hcompl : (∑' ξ : ({x : Fin n → K | x ≠ 0}ᶜ : Set (Fin n → K)),
      Φ (rowScaleRight t g (diagVec (Fin n) K ξ.1))) = Φ 0 := by
    let z0 : ({x : Fin n → K | x ≠ 0}ᶜ : Set (Fin n → K)) := ⟨0, by simp⟩
    rw [tsum_eq_single z0 fun ⟨x, hx⟩ hne =>
      absurd (Subtype.ext (by simpa [z0] using hx)) hne]
    have h0 : diagVec (Fin n) K (0 : Fin n → K) = 0 := by
      funext i
      simp [diagVec]
    change Φ (rowScaleRight t g (diagVec (Fin n) K 0)) = Φ 0
    rw [h0, rowScaleRight_zero]
  rw [hcompl]
  rfl

/-- Exact global Mirabolic Poisson summation identity on `(𝔸_K)^n`:
`Θ(Φ, g, t) + Φ(0) = (|t|^n |det g|)⁻¹ (Θ(Φ̂, (g⁻¹)ᵀ, t⁻¹) + Φ̂(0))`. -/
theorem mirabolicTheta_poisson {n : ℕ} {K : Type*} [Field K] [NumberField K]
    {Φ : (Fin n → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin n) K)
    (g : AdelicGL n K) (t : Idele K) :
    mirabolicTheta Φ g t + Φ 0 =
      (((Idele.moduleCharacter t) ^ n * (Global.determinantModulus _ _) g : ℝ) : ℂ)⁻¹ *
        (mirabolicTheta (vecFourier (Fin n) K Φ) (glContragredient g) t⁻¹ +
          vecFourier (Fin n) K Φ 0) := by
  rw [mirabolicTheta_add_zero hΦ g t,
    (vector_poisson (schwartzBruhat_rowScaleRight t g hΦ)).2.2,
    vecFourier_rowScaleRight t g hΦ,
    mirabolicTheta_add_zero (vecFourier_mem hΦ) (glContragredient g) t⁻¹]
  simp only [vecTraceSum, tsum_mul_left]

/-- Left `GL_n(K)`-invariance of the rank-`n` Mirabolic theta series. -/
theorem mirabolicTheta_rationalGL_left {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (Φ : (Fin n → Adele K) → ℂ) (γ : Matrix.GeneralLinearGroup (Fin n) K)
    (g : AdelicGL n K) (t : Idele K) :
    mirabolicTheta Φ (rationalGL n K γ * g) t = mirabolicTheta Φ g t := by
  let e : {x : Fin n → K // x ≠ 0} ≃ {x : Fin n → K // x ≠ 0} :=
    { toFun := fun ξ => ⟨ξ.1 ᵥ* γ.val, fun h0 => ξ.2 (by
        have h1 := congrArg (fun v => v ᵥ* (γ⁻¹ : Matrix.GeneralLinearGroup (Fin n) K).val) h0
        simpa [Matrix.vecMul_vecMul] using h1)⟩
      invFun := fun ξ => ⟨ξ.1 ᵥ* (γ⁻¹ : Matrix.GeneralLinearGroup (Fin n) K).val, fun h0 =>
        ξ.2 (by
          have h1 := congrArg (fun v => v ᵥ* γ.val) h0
          simpa [Matrix.vecMul_vecMul] using h1)⟩
      left_inv := fun ξ => Subtype.ext (by simp [Matrix.vecMul_vecMul])
      right_inv := fun ξ => Subtype.ext (by simp [Matrix.vecMul_vecMul]) }
  unfold mirabolicTheta
  simp_rw [rowScaleRight_rationalGL_mul]
  exact e.tsum_eq fun ξ => Φ (rowScaleRight t g (diagVec (Fin n) K ξ.1))

/-- Idelic periodicity `Θ(Φ, g, t · a) = Θ(Φ, g, t)` (`a ∈ K^×`) of `mirabolicTheta`. -/
theorem mirabolicTheta_periodic {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (Φ : (Fin n → Adele K) → ℂ) (g : AdelicGL n K) :
    Idele.Periodic (mirabolicTheta Φ g) := by
  intro t a
  let e : {x : Fin n → K // x ≠ 0} ≃ {x : Fin n → K // x ≠ 0} :=
    { toFun := fun ξ => ⟨(a : K) • ξ.1, fun h0 => ξ.2 (by
        have h1 := congrArg (((a⁻¹ : Kˣ) : K) • ·) h0
        rw [smul_zero, ← mul_smul, Units.inv_mul, one_smul] at h1
        exact h1)⟩
      invFun := fun ξ => ⟨((a⁻¹ : Kˣ) : K) • ξ.1, fun h0 => ξ.2 (by
        have h1 := congrArg ((a : K) • ·) h0
        rw [smul_zero, ← mul_smul, Units.mul_inv, one_smul] at h1
        exact h1)⟩
      left_inv := fun ξ => Subtype.ext (by dsimp only; rw [← mul_smul, Units.inv_mul, one_smul])
      right_inv := fun ξ => Subtype.ext (by dsimp only; rw [← mul_smul, Units.mul_inv, one_smul]) }
  unfold mirabolicTheta
  simp_rw [rowScaleRight_mul_diag]
  exact e.tsum_eq fun ξ => Φ (rowScaleRight t g (diagVec (Fin n) K ξ.1))

/-- Adelic center shift identity `Θ(Φ, c I_n · g, t) = Θ(Φ, g, c t)` for `c ∈ 𝔸_K^×`. -/
theorem mirabolicTheta_scalarAdelicGL {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (Φ : (Fin n → Adele K) → ℂ) (c : Idele K) (g : AdelicGL n K) (t : Idele K) :
    mirabolicTheta Φ (scalarAdelicGL n c * g) t = mirabolicTheta Φ g (c * t) := by
  unfold mirabolicTheta
  refine tsum_congr fun ξ => ?_
  rw [rowScaleRight_scalarAdelicGL_mul]

/-- Measurability of `t ↦ mirabolicTheta Φ g t` on `Idele K` for `Φ ∈ SchwartzBruhat (Fin n) K`. -/
theorem measurable_mirabolicTheta {n : ℕ} {K : Type*} [Field K] [NumberField K]
    {Φ : (Fin n → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin n) K) (g : AdelicGL n K) :
    Measurable (mirabolicTheta Φ g) := by
  have : Countable (Fin n → K) :=
    (principalEquivVec (Fin n) K).countable_iff.mpr (principalVec_countable (Fin n) K)
  have hΦ_cont : Continuous Φ := (schwartzBruhat_summation hΦ).1
  refine Measurable.tsum fun ξ => ?_
  refine (hΦ_cont.comp (continuous_pi fun j => ?_)).measurable
  exact Idele.continuous_toAdele.mul continuous_const

/-- Arbitrary-degree rapid decay of the rank-`n` Mirabolic theta series for `|t|_{𝔸_K} ≥ 1`:
for every `M : ℕ`, there exists `C ≥ 0` such that `‖Θ(Φ, g, t)‖ ≤ C · |t|_{𝔸_K}^{-M}` for all
`t ∈ 𝔸_K^×` with `1 ≤ |t|_{𝔸_K}`. -/
theorem mirabolicTheta_rapid_decay_ge_one {n : ℕ} {K : Type*} [Field K] [NumberField K]
    {Φ : (Fin n → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin n) K)
    (g : AdelicGL n K) (M : ℕ) :
    ∃ C ≥ 0, ∀ t : Idele K, 1 ≤ Idele.moduleCharacter t →
      ‖mirabolicTheta Φ g t‖ ≤ C * ((Idele.moduleCharacter t) ^ M)⁻¹ := by
  let Ψ : (Fin n → Adele K) → ℂ := fun y => Φ (rowScaleRight 1 g y)
  have hΨ : Ψ ∈ SchwartzBruhat (Fin n) K := schwartzBruhat_rowScaleRight 1 g hΦ
  obtain ⟨C₀, hC₀_nn, hΨ_bd⟩ := schwartzBruhat_arbitrary_height_bound hΨ (M + 3)
  obtain ⟨K₀, hK₀_nn, hdecay_bd⟩ := tsum_adele_decay_idele_le K
  refine ⟨C₀ * K₀ ^ n, mul_nonneg hC₀_nn (pow_nonneg hK₀_nn n), fun t ht => ?_⟩
  rw [mirabolicTheta_decomp_one]
  obtain ⟨hsum_d, htsum_d⟩ := hdecay_bd t ht
  have hterm_bd : ∀ ξ : {x : Fin n → K // x ≠ 0},
      ‖Ψ (rowScaleRight t 1 (diagVec (Fin n) K ξ.1))‖ ≤
        (C₀ * ((Idele.moduleCharacter t) ^ M)⁻¹) *
          ∏ i : Fin n, (Idele.toAdele t * algebraMap K (Adele K) (ξ.1 i)).decay := by
    intro ξ
    have hex : ∃ i₀ : Fin n, ξ.1 i₀ ≠ 0 := Function.ne_iff.mp ξ.2
    obtain ⟨i₀, hi₀⟩ := hex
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
        single_le_prod_real Finset.univ
          (fun i _ => one_le_pow₀ (Adele.one_le_height (y i)))
          (Finset.mem_univ i₀)
      exact le_trans (pow_le_pow_left₀ (Idele.moduleCharacter_pos t).le hi₀_h M) hsingle
    have hmain := le_trans
      (mul_le_mul_of_nonneg_right hpow_prod (norm_nonneg (Ψ y))) (hΨ_bd y)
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
  have hfin_pi : ∀ (m : ℕ) (F : Finset (Fin m → K)),
      (∑ ξ ∈ F, ∏ i : Fin m, d (ξ i)) ≤ K₀ ^ m := by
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
              Finset.prod_nonneg fun _ _ => Adele.decay_nonneg _
        _ = (∑ a ∈ S₀, d a) * (∑ η ∈ S_tail, ∏ i : Fin k, d (η i)) := by
            rw [Finset.sum_map, Finset.sum_product]
            have hcons : ∀ (a : K) (η : Fin k → K),
                (∏ i : Fin (k + 1), d (emb (a, η) i)) = d a * ∏ i : Fin k, d (η i) := by
              intro a η
              rw [Fin.prod_univ_succ]
              rfl
            simp_rw [hcons, ← Finset.mul_sum]
            rw [← Finset.sum_mul]
        _ ≤ K₀ * K₀ ^ k := by
            refine mul_le_mul ?_ (ih S_tail)
              (Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => Adele.decay_nonneg _)
              hK₀_nn
            exact le_trans (hsum_d.sum_le_tsum S₀ fun _ _ => Adele.decay_nonneg _) htsum_d
        _ = K₀ ^ (k + 1) := (pow_succ' _ _).symm
  have hsum_pi : Summable (fun ξ : Fin n → K => ∏ i : Fin n, d (ξ i)) :=
    summable_of_sum_le (fun _ => Finset.prod_nonneg fun _ _ => Adele.decay_nonneg _) (hfin_pi n)
  have hfin_sub : ∀ F : Finset {x : Fin n → K // x ≠ 0},
      (∑ ξ ∈ F, ∏ i : Fin n, (Idele.toAdele t * algebraMap K (Adele K) (ξ.1 i)).decay) ≤
        K₀ ^ n := by
    intro F
    let emb_sub : {x : Fin n → K // x ≠ 0} ↪ (Fin n → K) := ⟨Subtype.val, Subtype.val_injective⟩
    have heq : (∑ ξ ∈ F, ∏ i : Fin n, (Idele.toAdele t * algebraMap K (Adele K) (ξ.1 i)).decay) =
        ∑ ξ ∈ F.map emb_sub, ∏ i : Fin n, d (ξ i) := by
      rw [Finset.sum_map]
      rfl
    rw [heq]
    exact hfin_pi n (F.map emb_sub)
  have hsum_sub : Summable (fun ξ : {x : Fin n → K // x ≠ 0} =>
      ∏ i : Fin n, (Idele.toAdele t * algebraMap K (Adele K) (ξ.1 i)).decay) :=
    summable_of_sum_le
      (fun _ => Finset.prod_nonneg fun _ _ => Adele.decay_nonneg _) hfin_sub
  have hsub_le_full :
      (∑' ξ : {x : Fin n → K // x ≠ 0},
        ∏ i : Fin n, (Idele.toAdele t * algebraMap K (Adele K) (ξ.1 i)).decay) ≤ K₀ ^ n :=
    hsum_sub.tsum_le_of_sum_le hfin_sub
  have hC_fac_nn : 0 ≤ C₀ * ((Idele.moduleCharacter t) ^ M)⁻¹ :=
    mul_nonneg hC₀_nn (inv_nonneg.mpr (pow_pos (Idele.moduleCharacter_pos t) M).le)
  have hsum_norm : Summable (fun ξ : {x : Fin n → K // x ≠ 0} =>
      ‖Ψ (rowScaleRight t 1 (diagVec (Fin n) K ξ.1))‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_bd (hsum_sub.mul_left _)
  unfold mirabolicTheta
  calc ‖∑' ξ : {x : Fin n → K // x ≠ 0}, Ψ (rowScaleRight t 1 (diagVec (Fin n) K ξ.1))‖
      ≤ ∑' ξ : {x : Fin n → K // x ≠ 0}, ‖Ψ (rowScaleRight t 1 (diagVec (Fin n) K ξ.1))‖ :=
        norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' ξ : {x : Fin n → K // x ≠ 0},
          (C₀ * ((Idele.moduleCharacter t) ^ M)⁻¹) *
            ∏ i : Fin n, (Idele.toAdele t * algebraMap K (Adele K) (ξ.1 i)).decay :=
        hsum_norm.tsum_le_tsum hterm_bd (hsum_sub.mul_left _)
    _ = (C₀ * ((Idele.moduleCharacter t) ^ M)⁻¹) *
          ∑' ξ : {x : Fin n → K // x ≠ 0},
            ∏ i : Fin n, (Idele.toAdele t * algebraMap K (Adele K) (ξ.1 i)).decay :=
        tsum_mul_left
    _ ≤ (C₀ * ((Idele.moduleCharacter t) ^ M)⁻¹) * K₀ ^ n :=
        mul_le_mul_of_nonneg_left hsub_le_full hC_fac_nn
    _ = (C₀ * K₀ ^ n) * ((Idele.moduleCharacter t) ^ M)⁻¹ := by ring

/-- Small-idele polynomial growth bound for `mirabolicTheta` when `|t|_{𝔸_K} ≤ 1`:
there exists `C ≥ 0` such that `‖Θ(Φ, g, t)‖ ≤ C · |t|_{𝔸_K}^{-n}` for all `t ∈ 𝔸_K^×`
with `|t|_{𝔸_K} ≤ 1`. -/
theorem mirabolicTheta_bound_le_one {n : ℕ} {K : Type*} [Field K] [NumberField K]
    {Φ : (Fin n → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin n) K)
    (g : AdelicGL n K) :
    ∃ C ≥ 0, ∀ t : Idele K, Idele.moduleCharacter t ≤ 1 →
      ‖mirabolicTheta Φ g t‖ ≤ C * ((Idele.moduleCharacter t) ^ n)⁻¹ := by
  have hΦ_hat : vecFourier (Fin n) K Φ ∈ SchwartzBruhat (Fin n) K :=
    vecFourier_mem hΦ
  obtain ⟨C₁, hC₁_nn, hdual_bd⟩ :=
    mirabolicTheta_rapid_decay_ge_one hΦ_hat (glContragredient g) 0
  have hdet_pos0 : 0 < (Global.determinantModulus _ _) g :=
    Idele.moduleCharacter_pos (adelicGLDetIdele g)
  have hdet_pos : 0 < ((Global.determinantModulus _ _) g)⁻¹ := inv_pos.mpr hdet_pos0
  let C_tot : ℝ := ‖Φ 0‖ + ((Global.determinantModulus _ _) g)⁻¹ * (C₁ + ‖vecFourier (Fin n) K Φ 0‖)
  refine ⟨C_tot, by positivity, fun t ht => ?_⟩
  have ht_pos : 0 < Idele.moduleCharacter t := Idele.moduleCharacter_pos t
  have ht_inv_ge : 1 ≤ Idele.moduleCharacter t⁻¹ := by
    rw [map_inv]
    exact one_le_inv₀ ht_pos |>.mpr ht
  have hpoiss := mirabolicTheta_poisson hΦ g t
  have htheta_eq : mirabolicTheta Φ g t =
      (((Idele.moduleCharacter t) ^ n * (Global.determinantModulus _ _) g : ℝ) : ℂ)⁻¹ *
        (mirabolicTheta (vecFourier (Fin n) K Φ) (glContragredient g) t⁻¹ +
          vecFourier (Fin n) K Φ 0) - Φ 0 :=
    eq_sub_of_add_eq hpoiss
  have h1_le_inv : 1 ≤ ((Idele.moduleCharacter t) ^ n)⁻¹ :=
    one_le_inv₀ (pow_pos ht_pos n) |>.mpr (pow_le_one₀ ht_pos.le ht)
  have hd_bd : ‖mirabolicTheta (vecFourier (Fin n) K Φ) (glContragredient g) t⁻¹‖ ≤ C₁ := by
    simpa using hdual_bd t⁻¹ ht_inv_ge
  rw [htheta_eq]
  calc ‖(((Idele.moduleCharacter t) ^ n * (Global.determinantModulus _ _) g : ℝ) : ℂ)⁻¹ *
          (mirabolicTheta (vecFourier (Fin n) K Φ) (glContragredient g) t⁻¹ +
            vecFourier (Fin n) K Φ 0) - Φ 0‖
      ≤ ‖(((Idele.moduleCharacter t) ^ n * (Global.determinantModulus _ _) g : ℝ) : ℂ)⁻¹ *
          (mirabolicTheta (vecFourier (Fin n) K Φ) (glContragredient g) t⁻¹ +
            vecFourier (Fin n) K Φ 0)‖ + ‖Φ 0‖ := norm_sub_le _ _
    _ = ((Idele.moduleCharacter t) ^ n)⁻¹ * ((Global.determinantModulus _ _) g)⁻¹ *
          ‖mirabolicTheta (vecFourier (Fin n) K Φ) (glContragredient g) t⁻¹ +
            vecFourier (Fin n) K Φ 0‖ + ‖Φ 0‖ := by
        rw [norm_mul, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg (mul_nonneg (pow_pos ht_pos n).le hdet_pos0.le),
          mul_inv, mul_assoc]
    _ ≤ ((Idele.moduleCharacter t) ^ n)⁻¹ *
          (((Global.determinantModulus _ _) g)⁻¹ * (C₁ + ‖vecFourier (Fin n) K Φ 0‖)) +
        ‖Φ 0‖ * ((Idele.moduleCharacter t) ^ n)⁻¹ := by
        refine add_le_add ?_ (le_mul_of_one_le_right (norm_nonneg _) h1_le_inv)
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (pow_pos ht_pos n).le)
        refine mul_le_mul_of_nonneg_left ?_ hdet_pos.le
        exact le_trans (norm_add_le _ _) (add_le_add_left hd_bd _)
    _ = C_tot * ((Idele.moduleCharacter t) ^ n)⁻¹ := by
        dsimp only [C_tot]
        ring

end TruthMines.Core.NumberTheory.Automorphic
