module

public import TruthMines.Results.MerikoskiVirtanenProductCoefficients.Filter
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Root-Class Labels, First-Order Spectator Derivative, and Common `δ` Selection

Establishes Stage 1 of the perturbation transfer:
1. Injectivity of the root-class label `f(z) = z (1 - z)^{m - 1}` on `m`-th roots of unity (`m ≥ 2`).
2. Exact polynomial evaluation `x_i e_{m - 1}(x_{\neq i}) = f(x_i)` for the root-of-unity base
   configuration `x` on `Core ⊕ (Fin 2 × Fin (m - 1))`.
3. Exact complex first derivative at `z = 0` of `e_m(γ_σ(z))`, giving along positive real `z = δ > 0`
   the first-order real deficit `(1 / 2) ∑_i ‖f(x_i) - f(x_{σ(i)})‖² > 0` for every class-breaking
   permutation `σ`.
4. Existence of a single `δ > 0` strictly separating all class-breaking permutations simultaneously
   at `t = 0` while keeping all denominators `1 + δ conj(f(x_i))` nonzero.
-/

@[expose] public section

namespace TruthMines.Results.MerikoskiVirtanenProductCoefficients

open Matrix Polynomial Filter Topology
open scoped BigOperators

/-- Base root-of-unity configuration at `t = 0`: `1` on `Core` and `spectRoot m r` on spectators. -/
noncomputable def baseRoot (Core : Type*) (m : ℕ) : Core ⊕ (Fin 2 × Fin (m - 1)) → ℂ
  | Sum.inl _ => 1
  | Sum.inr p => spectVec m p

theorem baseRoot_pow_eq_one {Core : Type*} {m : ℕ} (hm : 1 ≤ m)
    (i : Core ⊕ (Fin 2 × Fin (m - 1))) :
    baseRoot Core m i ^ m = 1 := by
  cases i with
  | inl _ => exact one_pow m
  | inr p => exact spectRoot_pow_eq_one hm p.2

/-- Root-class label `f_m(z) = z (1 - z)^{m - 1}`. -/
def classLabel (m : ℕ) (z : ℂ) : ℂ :=
  z * (1 - z) ^ (m - 1)

theorem classLabel_one {m : ℕ} (hm : 2 ≤ m) : classLabel m 1 = 0 := by
  unfold classLabel
  rw [sub_self, zero_pow (by omega), mul_zero]

/-- On `m`-th roots of unity (`m ≥ 2`), `classLabel m` is injective. -/
theorem classLabel_inj_of_pow_eq_one {m : ℕ} (hm : 2 ≤ m) {z₁ z₂ : ℂ}
    (hz₁ : z₁ ^ m = 1) (hz₂ : z₂ ^ m = 1)
    (h : classLabel m z₁ = classLabel m z₂) :
    z₁ = z₂ := by
  have hm0 : m ≠ 0 := by omega
  have hnorm₁ : ‖z₁‖ = 1 := by
    have hp : ‖z₁‖ ^ m = 1 := by rw [← norm_pow, hz₁, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg z₁) hm0).mp hp
  have hnorm₂ : ‖z₂‖ = 1 := by
    have hp : ‖z₂‖ ^ m = 1 := by rw [← norm_pow, hz₂, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg z₂) hm0).mp hp
  have hsq₁ : z₁.re ^ 2 + z₁.im ^ 2 = 1 := by
    have h1 := congrArg (· ^ 2) hnorm₁
    rw [Complex.sq_norm, Complex.normSq_apply, one_pow] at h1
    linarith
  have hsq₂ : z₂.re ^ 2 + z₂.im ^ 2 = 1 := by
    have h2 := congrArg (· ^ 2) hnorm₂
    rw [Complex.sq_norm, Complex.normSq_apply, one_pow] at h2
    linarith
  have hsub_norm : ‖1 - z₁‖ = ‖1 - z₂‖ := by
    have h1 := congrArg norm h
    simp only [classLabel, norm_mul, norm_pow, hnorm₁, hnorm₂, one_mul] at h1
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by omega)).mp h1
  have hre : z₁.re = z₂.re := by
    have hnsq := congrArg (· ^ 2) hsub_norm
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im, zero_sub] at hnsq
    nlinarith [hsq₁, hsq₂, hnsq]
  have him_sq : z₁.im ^ 2 = z₂.im ^ 2 := by linarith [hsq₁, hsq₂, congrArg (· ^ 2) hre]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp him_sq with him | him
  · exact Complex.ext hre him
  · have hz₂_conj : z₂ = star z₁ := by
      apply Complex.ext
      · simp [hre]
      · simp [him]
    by_cases hz₁_one : z₁ = 1
    · subst hz₁_one
      simp [hz₂_conj]
    · have hmul_conj : z₁ * star z₁ = 1 := by
        rw [Complex.star_def, Complex.mul_conj', hnorm₁]
        norm_num
      have hsub_conj : 1 - star z₁ = -star z₁ * (1 - z₁) := by
        calc
          1 - star z₁ = z₁ * star z₁ - star z₁ := by rw [hmul_conj]
          _ = -star z₁ * (1 - z₁) := by ring
      have hstar_pow : star z₁ ^ m = 1 := by
        rw [← star_pow, hz₁, star_one]
      have hconj_label : classLabel m (star z₁) = (-1 : ℂ) ^ (m - 1) * (1 - z₁) ^ (m - 1) := by
        unfold classLabel
        rw [hsub_conj, neg_eq_neg_one_mul, mul_pow, mul_pow]
        calc
          star z₁ * (((-1 : ℂ) ^ (m - 1) * star z₁ ^ (m - 1)) * (1 - z₁) ^ (m - 1))
              = (-1 : ℂ) ^ (m - 1) * (star z₁ ^ ((m - 1) + 1)) * (1 - z₁) ^ (m - 1) := by
                rw [pow_succ']
                ring
          _ = (-1 : ℂ) ^ (m - 1) * (1 - z₁) ^ (m - 1) := by
                rw [show (m - 1) + 1 = m by omega, hstar_pow, mul_one]
      rw [hz₂_conj, hconj_label] at h
      have hnz : (1 - z₁) ^ (m - 1) ≠ 0 :=
        pow_ne_zero _ (sub_ne_zero.mpr (Ne.symm hz₁_one))
      have hz₁_real : z₁ = (-1 : ℂ) ^ (m - 1) :=
        mul_right_cancel₀ hnz h
      rw [hz₂_conj, hz₁_real, star_pow, star_neg, star_one]

/-- Twice the linearized support deficit equals the sum of squared label displacements. -/
theorem twice_exposure {ι : Type*} [Fintype ι] (f : ι → ℂ) (σ : Equiv.Perm ι) :
    2 * ∑ i, (star (f i) * (f i - f (σ i))).re = ∑ i, ‖f i - f (σ i)‖ ^ 2 := by
  have he (i : ι) : 2 * (star (f i) * (f i - f (σ i))).re =
      ‖f i - f (σ i)‖ ^ 2 + (‖f i‖ ^ 2 - ‖f (σ i)‖ ^ 2) := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.star_def,
      Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im]
    ring
  rw [Finset.mul_sum]
  simp_rw [he]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Equiv.sum_comp σ (fun i => ‖f i‖ ^ 2)]
  ring

/-- Moving at least one label produces strictly positive first-order real exposure. -/
theorem exposure_pos_of_moves {ι : Type*} [Fintype ι] (f : ι → ℂ) (σ : Equiv.Perm ι)
    (hm : ∃ i, f i ≠ f (σ i)) :
    0 < ∑ i, (star (f i) * (f i - f (σ i))).re := by
  obtain ⟨i, hi⟩ := hm
  have h : 0 < ∑ j, ‖f j - f (σ j)‖ ^ 2 :=
    Finset.sum_pos' (fun j _ => sq_nonneg ‖f j - f (σ j)‖)
      ⟨i, Finset.mem_univ i, sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hi))⟩
  linarith [twice_exposure f σ]

private theorem mul_alt_geom_sum (w : ℂ) :
    ∀ n : ℕ, (X + C w) * (∑ k ∈ Finset.range n, C ((-w) ^ k) * X ^ (n - 1 - k)) =
      X ^ n - C ((-w) ^ n)
  | 0 => by simp
  | n + 1 => by
    rw [Finset.sum_range_succ']
    simp only [pow_zero, C_1, one_mul, Nat.sub_zero]
    have hsum :
        (∑ k ∈ Finset.range n, C ((-w) ^ (k + 1)) * X ^ (n + 1 - 1 - (k + 1))) =
          -C w * (∑ k ∈ Finset.range n, C ((-w) ^ k) * X ^ (n - 1 - k)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk_lt : k < n := Finset.mem_range.mp hk
      have hexp : n + 1 - 1 - (k + 1) = n - 1 - k := by omega
      rw [hexp, pow_succ', map_mul, map_neg]
      ring
    rw [hsum, mul_add]
    calc
      (X + C w) * (-C w * ∑ k ∈ Finset.range n, C ((-w) ^ k) * X ^ (n - 1 - k)) +
          (X + C w) * X ^ n
          = -C w * ((X + C w) * ∑ k ∈ Finset.range n, C ((-w) ^ k) * X ^ (n - 1 - k)) +
              (X + C w) * X ^ n := by ring
      _ = -C w * (X ^ n - C ((-w) ^ n)) + (X + C w) * X ^ n := by rw [mul_alt_geom_sum w n]
      _ = X ^ (n + 1) - C ((-w) ^ (n + 1)) := by
          rw [pow_succ, pow_succ, map_mul, map_neg]
          ring

/-- Exact polynomial identity `x_i * e_{m - 1}(x_{\neq i}) = classLabel m (x_i)` for `baseRoot`. -/
theorem baseRoot_mul_esymm_erase {Core : Type*} [Fintype Core] [DecidableEq Core]
    {m : ℕ} (hm : 2 ≤ m) (hCore : Fintype.card Core = m + 1)
    (i : Core ⊕ (Fin 2 × Fin (m - 1))) :
    baseRoot Core m i *
      (∑ t ∈ (Finset.univ.erase i).powersetCard (m - 1), ∏ j ∈ t, baseRoot Core m j) =
      classLabel m (baseRoot Core m i) := by
  let Idx := Core ⊕ (Fin 2 × Fin (m - 1))
  let x : Idx → ℂ := baseRoot Core m
  let F : ℂ[X] := ∏ j : Idx, (X + C (x j))
  let Fi : ℂ[X] := ∏ j ∈ Finset.univ.erase i, (X + C (x j))
  have hcard_idx : Fintype.card Idx = 3 * m - 1 := by
    simp [Idx, Fintype.card_sum, Fintype.card_prod, hCore]
    omega
  have hcard_erase : (Finset.univ.erase i).card = 3 * m - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, hcard_idx]
    omega
  have hvieta :
      (∑ t ∈ (Finset.univ.erase i).powersetCard (m - 1), ∏ j ∈ t, x j) =
        Fi.coeff (2 * m - 1) := by
    have hv := Finset.prod_X_add_C_coeff (Finset.univ.erase i) x
      (show 2 * m - 1 ≤ (Finset.univ.erase i).card by omega)
    have hsub : (Finset.univ.erase i).card - (2 * m - 1) = m - 1 := by omega
    rw [hsub] at hv
    exact hv.symm
  change x i * (∑ t ∈ (Finset.univ.erase i).powersetCard (m - 1), ∏ j ∈ t, x j) =
    classLabel m (x i)
  rw [hvieta]
  have hF_split : (X + C (x i)) * Fi = F :=
    Finset.mul_prod_erase Finset.univ (fun j => X + C (x j)) (Finset.mem_univ i)
  have hF_eq : F = (X + C 1) ^ (m + 1) * spectPoly m ^ 2 := by
    dsimp [F, Idx, x, baseRoot]
    rw [Fintype.prod_sum_type]
    congr 1
    · simp [hCore]
    · rw [Fintype.prod_prod_type]
      simp only [spectVec, Fin.prod_univ_two]
      dsimp [spectPoly]
      ring
  cases i with
  | inl c₀ =>
    have hxi : x (Sum.inl c₀) = 1 := rfl
    rw [hxi, classLabel_one hm, one_mul]
    have hFi : Fi = (X + C 1) ^ m * spectPoly m ^ 2 := by
      apply mul_left_cancel₀ (monic_X_add_C (1 : ℂ)).ne_zero
      have hsplit' := hF_split
      rw [hxi] at hsplit'
      rw [hsplit', hF_eq, pow_succ']
      ring
    have hFi' : Fi = (X + C 1) ^ (m - 2) * (X ^ m - C ((-1 : ℂ) ^ m)) ^ 2 := by
      rw [hFi]
      have hpow : (X + C 1 : ℂ[X]) ^ m = (X + C 1) ^ (m - 2) * (X + C 1) ^ 2 := by
        conv_lhs => rw [show m = (m - 2) + 2 by omega]
        exact pow_add (X + C 1) (m - 2) 2
      calc
        (X + C 1) ^ m * spectPoly m ^ 2
            = (X + C 1) ^ (m - 2) * ((X + C 1) * spectPoly m) ^ 2 := by
              rw [hpow]
              ring
        _ = (X + C 1) ^ (m - 2) * (X ^ m - C ((-1 : ℂ) ^ m)) ^ 2 := by
              rw [mul_spectPoly hm]
    let P₀ : ℂ[X] := (X + C 1) ^ (m - 2)
    have hP₀_deg : P₀.natDegree = m - 2 := by
      dsimp [P₀]
      rw [(monic_X_add_C 1).natDegree_pow, natDegree_X_add_C, mul_one]
    have hexp : Fi =
        P₀ * X ^ (2 * m) - C (2 * (-1 : ℂ) ^ m) * (P₀ * X ^ m) +
          C (((-1 : ℂ) ^ m) ^ 2) * P₀ := by
      rw [hFi']
      dsimp [P₀]
      rw [show 2 * m = m + m by omega, pow_add]
      simp only [map_mul, map_ofNat, map_pow]
      ring
    rw [hexp]
    simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_mul_X_pow']
    rw [ite_eq_right (show ¬ 2 * m ≤ 2 * m - 1 by omega),
      ite_eq_left (show m ≤ 2 * m - 1 by omega),
      show 2 * m - 1 - m = m - 1 by omega,
      coeff_eq_zero_of_natDegree_lt (by omega : P₀.natDegree < m - 1),
      coeff_eq_zero_of_natDegree_lt (by omega : P₀.natDegree < 2 * m - 1)]
    ring
  | inr p₀ =>
    let τ : ℂ := spectRoot m p₀.2
    have hxi : x (Sum.inr p₀) = τ := rfl
    have hτm : τ ^ m = 1 := spectRoot_pow_eq_one (by omega) p₀.2
    let Rτ : ℂ[X] := ∑ k ∈ Finset.range m, C ((-τ) ^ k) * X ^ (m - 1 - k)
    have hRτ_mul : (X + C τ) * Rτ = X ^ m - C ((-1 : ℂ) ^ m) := by
      dsimp [Rτ]
      rw [mul_alt_geom_sum τ m]
      have hneg_pow : (-τ) ^ m = (-1 : ℂ) ^ m := by
        rw [neg_eq_neg_one_mul, mul_pow, hτm, mul_one]
      rw [hneg_pow]
    have hFi : Fi = (X + C 1) ^ (m - 1) * Rτ * X ^ m -
        C ((-1 : ℂ) ^ m) * ((X + C 1) ^ (m - 1) * Rτ) := by
      apply mul_left_cancel₀ (monic_X_add_C τ).ne_zero
      rw [← hxi]
      calc
        (X + C (x (Sum.inr p₀))) * Fi = F := hF_split
        _ = (X + C 1) ^ (m - 1) * ((X + C 1) * spectPoly m) * ((X + C 1) * spectPoly m) := by
              rw [hF_eq, show m + 1 = (m - 1) + 2 by omega, pow_add]
              ring
        _ = (X + C 1) ^ (m - 1) * (X ^ m - C ((-1 : ℂ) ^ m)) * ((X + C τ) * Rτ) := by
              rw [mul_spectPoly hm, hRτ_mul]
        _ = (X + C (x (Sum.inr p₀))) *
              ((X + C 1) ^ (m - 1) * Rτ * X ^ m -
                C ((-1 : ℂ) ^ m) * ((X + C 1) ^ (m - 1) * Rτ)) := by
              rw [hxi]
              ring
    have hRτ_deg : Rτ.natDegree ≤ m - 1 := by
      refine (natDegree_sum_le (Finset.range m) _).trans ?_
      rw [Finset.fold_max_le]
      refine ⟨by omega, fun k _ => ?_⟩
      refine (natDegree_C_mul_X_pow_le ((-τ) ^ k) (m - 1 - k)).trans ?_
      omega
    have hP1_deg : ((X + C 1 : ℂ[X]) ^ (m - 1)).natDegree = m - 1 := by
      rw [(monic_X_add_C 1).natDegree_pow, natDegree_X_add_C, mul_one]
    have hprod_deg : ((X + C 1) ^ (m - 1) * Rτ).natDegree ≤ 2 * m - 2 := by
      calc
        ((X + C 1) ^ (m - 1) * Rτ).natDegree
            ≤ ((X + C 1 : ℂ[X]) ^ (m - 1)).natDegree + Rτ.natDegree := natDegree_mul_le
        _ ≤ 2 * m - 2 := by rw [hP1_deg]; omega
    have hprod_zero : ((X + C 1) ^ (m - 1) * Rτ).coeff (2 * m - 1) = 0 :=
      coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hprod_deg (by omega))
    have hFi_coeff : Fi.coeff (2 * m - 1) = ((X + C 1) ^ (m - 1) * Rτ).coeff (m - 1) := by
      rw [hFi, coeff_sub, coeff_C_mul, hprod_zero, mul_zero, sub_zero, coeff_mul_X_pow',
        ite_eq_left (show m ≤ 2 * m - 1 by omega),
        show 2 * m - 1 - m = m - 1 by omega]
    have hbinom : ((X + C 1) ^ (m - 1) * Rτ).coeff (m - 1) = (1 - τ) ^ (m - 1) := by
      dsimp [Rτ]
      rw [Finset.mul_sum, Polynomial.finsetSum_coeff]
      have hterm : ∀ k ∈ Finset.range m,
          ((X + C 1) ^ (m - 1) * (C ((-τ) ^ k) * X ^ (m - 1 - k))).coeff (m - 1) =
            (-τ) ^ k * (1 : ℂ) ^ (m - 1 - k) * ((m - 1).choose k : ℂ) := by
        intro k hk
        have hk_lt : k < m := Finset.mem_range.mp hk
        have hrew : (X + C 1 : ℂ[X]) ^ (m - 1) * (C ((-τ) ^ k) * X ^ (m - 1 - k)) =
            C ((-τ) ^ k) * (((X + 1 : ℂ[X]) ^ (m - 1)) * X ^ (m - 1 - k)) := by
          simp only [C_1]
          ring
        rw [hrew, coeff_C_mul, coeff_mul_X_pow',
          ite_eq_left (show m - 1 - k ≤ m - 1 by omega),
          show m - 1 - (m - 1 - k) = k by omega,
          Polynomial.coeff_X_add_one_pow ℂ (m - 1) k, one_pow, mul_one]
      rw [Finset.sum_congr rfl hterm]
      have hm_succ : Finset.range m = Finset.range ((m - 1) + 1) := by
        congr 1; omega
      rw [hm_succ, ← add_pow (-τ) 1 (m - 1)]
      ring
    rw [hxi, hFi_coeff, hbinom]
    rfl

/-- Spectator diagonal factor `α_i(δ) = 1 + δ conj(f_i)`. -/
def spectFactorA {ι : Type*} (f : ι → ℂ) (δ : ℝ) (i : ι) : ℂ :=
  1 + (δ : ℂ) * star (f i)

/-- Companion spectator diagonal factor `β_i(δ) = x_i / (1 + δ conj(f_i))`. -/
noncomputable def spectFactorB {ι : Type*} (x f : ι → ℂ) (δ : ℝ) (i : ι) : ℂ :=
  x i / (1 + (δ : ℂ) * star (f i))

private theorem esymm_deriv_rearrange {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ℕ} (hm : 1 ≤ m) (g₀ g' : ι → ℂ) :
    (∑ s ∈ (Finset.univ : Finset ι).powersetCard m,
      ∑ i ∈ s, (∏ j ∈ s.erase i, g₀ j) * g' i) =
      ∑ i : ι, g' i *
        (∑ t ∈ (Finset.univ.erase i).powersetCard (m - 1), ∏ j ∈ t, g₀ j) := by
  have hswap :
      (∑ s ∈ (Finset.univ : Finset ι).powersetCard m,
        ∑ i ∈ s, (∏ j ∈ s.erase i, g₀ j) * g' i) =
        ∑ i ∈ (Finset.univ : Finset ι),
          ∑ s ∈ ((Finset.univ : Finset ι).powersetCard m).filter (i ∈ ·),
            (∏ j ∈ s.erase i, g₀ j) * g' i := by
    calc
      (∑ s ∈ (Finset.univ : Finset ι).powersetCard m,
          ∑ i ∈ s, (∏ j ∈ s.erase i, g₀ j) * g' i)
          = ∑ s ∈ (Finset.univ : Finset ι).powersetCard m,
              ∑ i ∈ (Finset.univ : Finset ι),
                if i ∈ s then (∏ j ∈ s.erase i, g₀ j) * g' i else 0 := by
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      _ = ∑ i ∈ (Finset.univ : Finset ι),
            ∑ s ∈ (Finset.univ : Finset ι).powersetCard m,
              if i ∈ s then (∏ j ∈ s.erase i, g₀ j) * g' i else 0 :=
            Finset.sum_comm
      _ = ∑ i ∈ (Finset.univ : Finset ι),
            ∑ s ∈ ((Finset.univ : Finset ι).powersetCard m).filter (i ∈ ·),
              (∏ j ∈ s.erase i, g₀ j) * g' i := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_filter]
  rw [hswap]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine (Finset.sum_bij (fun (t : Finset ι) _ => insert i t) ?_ ?_ ?_ ?_).symm
  · intro t ht
    rw [Finset.mem_powersetCard] at ht
    have hi_not : i ∉ t := fun hit => (Finset.mem_erase.mp (ht.1 hit)).1 rfl
    rw [Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨Finset.subset_univ _, ?_⟩, Finset.mem_insert_self i t⟩
    rw [Finset.card_insert_of_notMem hi_not, ht.2]
    omega
  · intro t₁ ht₁ t₂ ht₂ hEq
    rw [Finset.mem_powersetCard] at ht₁ ht₂
    have h1 : i ∉ t₁ := fun hit => (Finset.mem_erase.mp (ht₁.1 hit)).1 rfl
    have h2 : i ∉ t₂ := fun hit => (Finset.mem_erase.mp (ht₂.1 hit)).1 rfl
    have herase := congrArg (fun s => s.erase i) hEq
    simpa [Finset.erase_insert h1, Finset.erase_insert h2] using herase
  · intro s hs
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hs
    refine ⟨s.erase i, ?_, Finset.insert_erase hs.2⟩
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.erase_subset_erase i hs.1.1, ?_⟩
    rw [Finset.card_erase_of_mem hs.2, hs.1.2]
  · intro t ht
    rw [Finset.mem_powersetCard] at ht
    have hi_not : i ∉ t := fun hit => (Finset.mem_erase.mp (ht.1 hit)).1 rfl
    rw [Finset.erase_insert hi_not, mul_comm]

private theorem sum_powersetCard_erase_perm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k : ℕ) (x : ι → ℂ) (σ : Equiv.Perm ι) (i : ι) :
    (∑ t ∈ (Finset.univ.erase i).powersetCard k, ∏ j ∈ t, x (σ j)) =
      ∑ t' ∈ (Finset.univ.erase (σ i)).powersetCard k, ∏ j ∈ t', x j := by
  refine Finset.sum_bij (fun (t : Finset ι) _ => t.map σ.toEmbedding) ?_ ?_ ?_ ?_
  · intro t ht
    rw [Finset.mem_powersetCard] at ht ⊢
    refine ⟨?_, by rw [Finset.card_map, ht.2]⟩
    intro y hy
    rcases Finset.mem_map.mp hy with ⟨j, hj, rfl⟩
    have hj_ne : j ≠ i := (Finset.mem_erase.mp (ht.1 hj)).1
    exact Finset.mem_erase.mpr ⟨σ.injective.ne hj_ne, Finset.mem_univ _⟩
  · intro t₁ _ t₂ _ hEq
    exact Finset.map_inj.mp hEq
  · intro t' ht'
    rw [Finset.mem_powersetCard] at ht'
    refine ⟨t'.map σ.symm.toEmbedding, ?_, ?_⟩
    · rw [Finset.mem_powersetCard]
      refine ⟨?_, by rw [Finset.card_map, ht'.2]⟩
      intro j hj
      rcases Finset.mem_map.mp hj with ⟨y, hy, rfl⟩
      have hy_ne : y ≠ σ i := (Finset.mem_erase.mp (ht'.1 hy)).1
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      intro hji
      apply hy_ne
      simp [← hji]
    · ext y
      simp
  · intro t _
    rw [Finset.prod_map]
    rfl

/-- Exact complex derivative at `z = 0` of the matched elementary symmetric polynomial at `t = 0`. -/
theorem hasDerivAt_esymm_spectMatched_complex {Core : Type*} [Fintype Core] [DecidableEq Core]
    {m : ℕ} (hm : 2 ≤ m) (hCore : Fintype.card Core = m + 1)
    (σ : Equiv.Perm (Core ⊕ (Fin 2 × Fin (m - 1)))) :
    let x := baseRoot Core m
    let f := fun i => classLabel m (x i)
    HasDerivAt
      (fun z : ℂ => esymm m (fun i =>
        (1 + z * star (f i)) * (x (σ i) / (1 + z * star (f (σ i))))))
      (∑ i, (star (f i) - star (f (σ i))) * f (σ i)) 0 := by
  intro x f
  let Idx := Core ⊕ (Fin 2 × Fin (m - 1))
  let γ : Idx → ℂ → ℂ := fun i z =>
    (1 + z * star (f i)) * (x (σ i) / (1 + z * star (f (σ i))))
  let γ' : Idx → ℂ := fun i => x (σ i) * (star (f i) - star (f (σ i)))
  have hγ0 : ∀ i : Idx, γ i 0 = x (σ i) := by
    intro i
    simp [γ]
  have hγ_deriv : ∀ i : Idx, HasDerivAt (γ i) (γ' i) 0 := by
    intro i
    have hlin : ∀ c : ℂ, HasDerivAt (fun z : ℂ => 1 + z * c) c 0 := by
      intro c
      simpa using ((hasDerivAt_id (0 : ℂ)).mul_const c).const_add (1 : ℂ)
    have hA : HasDerivAt (fun z : ℂ => 1 + z * star (f i)) (star (f i)) 0 :=
      hlin (star (f i))
    have hden : HasDerivAt (fun z : ℂ => 1 + z * star (f (σ i))) (star (f (σ i))) 0 :=
      hlin (star (f (σ i)))
    have hB : HasDerivAt (fun z : ℂ => x (σ i) / (1 + z * star (f (σ i))))
        (x (σ i) * (-star (f (σ i)))) 0 := by
      have hB' := (hasDerivAt_const (0 : ℂ) (x (σ i))).div hden
        (by norm_num : (1 + (0 : ℂ) * star (f (σ i))) ≠ 0)
      have hval' : (0 * (1 + (0 : ℂ) * star (f (σ i))) - x (σ i) * star (f (σ i))) /
          (1 + (0 : ℂ) * star (f (σ i))) ^ 2 = x (σ i) * (-star (f (σ i))) := by ring
      rwa [hval'] at hB'
    have hAB := hA.mul hB
    have hvalAB : star (f i) * (x (σ i) / (1 + 0 * star (f (σ i)))) +
        (1 + 0 * star (f i)) * (x (σ i) * -star (f (σ i))) = γ' i := by
      dsimp only [γ']
      ring
    rwa [hvalAB] at hAB
  have hprod : ∀ s ∈ (Finset.univ : Finset Idx).powersetCard m,
      HasDerivAt (fun z : ℂ => ∏ i ∈ s, γ i z)
        (∑ i ∈ s, (∏ j ∈ s.erase i, x (σ j)) * γ' i) 0 := by
    intro s _
    have hp := HasDerivAt.finsetProd (u := s) (f := γ) (f' := γ') (x := (0 : ℂ))
      (fun i _ => hγ_deriv i)
    have hfn : (∏ i ∈ s, γ i) = (fun z : ℂ => ∏ i ∈ s, γ i z) := by
      funext z; simp
    have hsum_eq : (∑ i ∈ s, (∏ j ∈ s.erase i, γ j 0) • γ' i) =
        (∑ i ∈ s, (∏ j ∈ s.erase i, x (σ j)) * γ' i) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [hγ0, smul_eq_mul]
    rwa [hfn, hsum_eq] at hp
  have hsum := HasDerivAt.sum hprod
  have hfn_sum : (∑ s ∈ (Finset.univ : Finset Idx).powersetCard m, fun z : ℂ => ∏ i ∈ s, γ i z) =
      (fun z : ℂ => esymm m (fun i =>
        (1 + z * star (f i)) * (x (σ i) / (1 + z * star (f (σ i)))))) := by
    funext z
    simp only [esymm, Finset.sum_apply, γ]
    rfl
  have hval :
      (∑ s ∈ (Finset.univ : Finset Idx).powersetCard m,
        ∑ i ∈ s, (∏ j ∈ s.erase i, x (σ j)) * γ' i) =
        ∑ i : Idx, (star (f i) - star (f (σ i))) * f (σ i) := by
    rw [esymm_deriv_rearrange (by omega) (fun j => x (σ j)) γ']
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sum_powersetCard_erase_perm (m - 1) x σ i]
    calc
      γ' i * (∑ t' ∈ (Finset.univ.erase (σ i)).powersetCard (m - 1), ∏ j ∈ t', x j)
          = (star (f i) - star (f (σ i))) *
              (x (σ i) * ∑ t' ∈ (Finset.univ.erase (σ i)).powersetCard (m - 1),
                ∏ j ∈ t', x j) := by
              dsimp only [γ']
              ring
      _ = (star (f i) - star (f (σ i))) * f (σ i) := by
              rw [baseRoot_mul_esymm_erase hm hCore (σ i)]
  rwa [hfn_sum, hval] at hsum

private theorem eventually_re_pos_of_complex_deriv_zero {G : ℂ → ℂ} {D : ℂ}
    (h0 : G 0 = 0) (hd : 0 < D.re) (hderiv : HasDerivAt G D 0) :
    ∀ᶠ (δ : ℝ) in nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ)), 0 < (G (δ : ℂ)).re := by
  have htend_c := hasDerivAt_iff_tendsto.mp hderiv
  have hcont_r : Tendsto (fun δ : ℝ => (δ : ℂ)) (𝓝 (0 : ℝ)) (𝓝 (0 : ℂ)) := by
    have h0c : ((0 : ℝ) : ℂ) = 0 := Complex.ofReal_zero
    simpa [h0c] using (Complex.continuous_ofReal.tendsto (0 : ℝ))
  have htend : Tendsto
      (fun δ : ℝ => ‖(δ : ℂ) - 0‖⁻¹ * ‖G (δ : ℂ) - G 0 - ((δ : ℂ) - 0) • D‖)
      (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ))) (𝓝 (0 : ℝ)) :=
    (htend_c.comp hcont_r).mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ (δ : ℝ) in nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ)),
      ‖(δ : ℂ) - 0‖⁻¹ * ‖G (δ : ℂ) - G 0 - ((δ : ℂ) - 0) • D‖ < D.re / 2 := by
    filter_upwards [htend.eventually (gt_mem_nhds (half_pos hd))] with δ hδ
    exact hδ
  filter_upwards [hev, self_mem_nhdsWithin] with δ hδ hpos
  have hpos' : 0 < δ := hpos
  have hnorm_δ : ‖(δ : ℂ) - 0‖ = δ := by
    rw [sub_zero, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos']
  rw [hnorm_δ, h0, sub_zero, sub_zero, smul_eq_mul] at hδ
  have hmul : ‖G (δ : ℂ) - (δ : ℂ) * D‖ < δ * (D.re / 2) := by
    have := mul_lt_mul_of_pos_left hδ hpos'
    rwa [mul_inv_cancel_left₀ hpos'.ne'] at this
  have hre_le : |(G (δ : ℂ) - (δ : ℂ) * D).re| ≤ ‖G (δ : ℂ) - (δ : ℂ) * D‖ :=
    Complex.abs_re_le_norm _
  have habs : |(G (δ : ℂ)).re - δ * D.re| < δ * (D.re / 2) := by
    have hre_eq : (G (δ : ℂ) - (δ : ℂ) * D).re = (G (δ : ℂ)).re - δ * D.re := by
      simp [Complex.mul_re]
    rw [← hre_eq]
    exact lt_of_le_of_lt hre_le hmul
  have hlow := (abs_lt.mp habs).1
  nlinarith

/-- **Stage 1 (Common positive `δ` for all class-breaking permutations)**: there exists a single
`δ > 0` keeping every spectator denominator nonzero and making the real part of every
class-breaking matched `e_m` strictly smaller than `Re(e_m(baseRoot))`. -/
theorem exists_common_delta {Core : Type*} [Fintype Core] [DecidableEq Core]
    {m : ℕ} (hm : 2 ≤ m) (hCore : Fintype.card Core = m + 1) :
    let x := baseRoot Core m
    let f := fun i => classLabel m (x i)
    ∃ δ : ℝ, 0 < δ ∧
      (∀ i, spectFactorA f δ i ≠ 0) ∧
      (∀ σ : Equiv.Perm (Core ⊕ (Fin 2 × Fin (m - 1))),
        (∃ i, x i ≠ x (σ i)) →
          (esymm m (fun i => spectFactorA f δ i * spectFactorB x f δ (σ i))).re <
            (esymm m x).re) := by
  intro x f
  let Idx := Core ⊕ (Fin 2 × Fin (m - 1))
  have hden_ev : ∀ᶠ δ in nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ)),
      ∀ i : Idx, spectFactorA f δ i ≠ 0 := by
    rw [Filter.eventually_all]
    intro i
    have hcont : Continuous (fun δ : ℝ => spectFactorA f δ i) := by
      unfold spectFactorA
      exact continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have hne0 : spectFactorA f 0 i ≠ 0 := by simp [spectFactorA]
    exact (hcont.continuousAt.eventually_ne hne0).filter_mono nhdsWithin_le_nhds
  have hbreak_ev : ∀ᶠ δ in nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ)), ∀ σ : Equiv.Perm Idx,
      (∃ i, x i ≠ x (σ i)) →
        (esymm m (fun i => spectFactorA f δ i * spectFactorB x f δ (σ i))).re <
          (esymm m x).re := by
    rw [Filter.eventually_all]
    intro σ
    by_cases hmove : ∃ i, x i ≠ x (σ i)
    · have hfmove : ∃ i, f i ≠ f (σ i) := by
        rcases hmove with ⟨i, hi⟩
        refine ⟨i, fun hfeq => hi ?_⟩
        exact classLabel_inj_of_pow_eq_one hm
          (baseRoot_pow_eq_one (by omega) i)
          (baseRoot_pow_eq_one (by omega) (σ i)) hfeq
      let G : ℂ → ℂ := fun z =>
        esymm m x - esymm m (fun i =>
          (1 + z * star (f i)) * (x (σ i) / (1 + z * star (f (σ i)))))
      let D : ℂ := -(∑ i, (star (f i) - star (f (σ i))) * f (σ i))
      have hG_deriv : HasDerivAt G D 0 := by
        simpa [G, D] using
          (hasDerivAt_esymm_spectMatched_complex hm hCore σ).const_sub (esymm m x)
      have hG0 : G 0 = 0 := by
        dsimp only [G]
        have h0 : (fun i => (1 + (0 : ℂ) * star (f i)) *
            (x (σ i) / (1 + (0 : ℂ) * star (f (σ i))))) = fun i => x (σ i) := by
          funext i; simp
        rw [h0, esymm_comp_equiv σ m x, sub_self]
      have hDre_eq : D.re = ∑ i, (star (f i) * (f i - f (σ i))).re := by
        dsimp only [D]
        rw [Complex.neg_re, Complex.re_sum]
        have h1 : ∀ i : Idx, ((star (f i) - star (f (σ i))) * f (σ i)).re =
            (star (f i) * f (σ i)).re - ‖f (σ i)‖ ^ 2 := by
          intro i
          simp only [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.sub_re,
            Complex.sub_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
          ring
        have h2 : ∀ i : Idx, (star (f i) * (f i - f (σ i))).re =
            ‖f i‖ ^ 2 - (star (f i) * f (σ i)).re := by
          intro i
          simp only [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.sub_re,
            Complex.sub_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
          ring
        simp_rw [h1, h2]
        rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib,
          Equiv.sum_comp σ (fun i => ‖f i‖ ^ 2)]
        ring
      have hDre_pos : 0 < D.re := by
        rw [hDre_eq]
        exact exposure_pos_of_moves f σ hfmove
      filter_upwards [eventually_re_pos_of_complex_deriv_zero hG0 hDre_pos hG_deriv] with δ hδ
      intro _
      dsimp only [G, spectFactorA, spectFactorB] at hδ ⊢
      rw [Complex.sub_re] at hδ
      exact sub_pos.mp hδ
    · exact Filter.Eventually.of_forall fun _ h => False.elim (hmove h)
  have hall : ∀ᶠ δ in nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ)),
      0 < δ ∧
      (∀ i : Idx, spectFactorA f δ i ≠ 0) ∧
      (∀ σ : Equiv.Perm Idx, (∃ i, x i ≠ x (σ i)) →
        (esymm m (fun i => spectFactorA f δ i * spectFactorB x f δ (σ i))).re <
          (esymm m x).re) := by
    filter_upwards [self_mem_nhdsWithin, hden_ev, hbreak_ev] with δ h1 h2 h3
    exact ⟨h1, h2, h3⟩
  have hnebot : (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ))).NeBot := nhdsWithin_Ioi_neBot le_rfl
  exact hall.exists

end TruthMines.Results.MerikoskiVirtanenProductCoefficients
