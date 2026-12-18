import TruthMines.HigherMahlerMeasure.SchurDilogIdentity

/-!
# Full Newton–Girard Recurrences, `2d`-Mode Exponential Truncation, and Edge-Gap Autocorrelation Duality

This module formalizes the exact finite-degree Newton–Girard and Toeplitz exponential identities
underlying the `2d`-mode lower bound on the subgolden unbalanced window of Remark 17 of
M. N. Lalín and K. Sinha, *Ramanujan J.* **26** (2011), 257–294 (DOI `10.1007/s11139-010-9278-6`):

1. **All-degree Newton–Girard recurrences for `outerPoly` and `conjOuterPoly`
   (`mul_outerPoly_coeff_newtonGirard`, `mul_conjOuterPoly_coeff_newtonGirard`)**: for every
   `d : ℕ`, `lam : Fin d → ℂ`, and `1 ≤ r` (including `r > d`, where `(outerPoly d lam).coeff r = 0`),
   `(r : ℂ) * (outerPoly d lam).coeff r =
     - ∑ s ∈ Finset.range r, powerSum d lam (s + 1) * (outerPoly d lam).coeff (r - (s + 1))`.
2. **Truncated exponential sequence `truncExpSeq` and `2d`-mode convolution identity
   (`sum_conjOuterPoly_mul_truncExpSeq_eq_zero`,
   `mul_sum_conjOuterPoly_mul_truncExpSeq_eq_neg_conj_powerSum`)**: defining `truncExpSeq d lam`
   recursively from the first `d` conjugate power sums (`1 ≤ u ≤ d`), the convolution of
   `G = conjOuterPoly d lam` with `truncExpSeq d lam` vanishes identically at degrees `1 ≤ n ≤ d`
   and satisfies `(n : ℂ) * ∑_{j=0}^d G.coeff j * truncExpSeq d lam (n - j) = - conj (powerSum d lam n)`
   for every `d + 1 ≤ n ≤ 2 * d`, giving `G(z) exp(Ψ_1(z)) = 1 - Ψ_2(z) + O(z^{2d + 1})` purely
   algebraically without infinite power series or logarithmic branch cuts.
3. **Edge-gap autocorrelation duality and `2d`-mode `m_2` lower bound
   (`conj_conjOuterPoly_coeff_sub_eq_sum_mul_truncExpSeq`,
   `conj_conjOuterPoly_coeff_sub_of_edgeGap`,
   `intHigherMahlerMeasure_two_ge_log_sq_add_half_sum_range_two_mul_deg`)**: expresses the top
   coefficients `conj (G.coeff (d - m))` (`m ≤ k`) directly in terms of `truncExpSeq d lam` and the
   integer edge sum `N_k = c_0 c_k + c_d c_{d - k}`, and links the `2d`-mode power-sum energy
   directly to `intHigherMahlerMeasure 2 P₀`.
-/

set_option autoImplicit false

namespace TruthMines.HigherMahlerMeasure

open Polynomial Real Finset

/-! ## Section 1: All-degree Newton–Girard recurrences for `outerPoly` and `conjOuterPoly` -/

private lemma coeff_eq_sum_pow_mul_of_one_sub_C_mul_X_mul {a : ℂ} {G F : ℂ[X]}
    (hmul : (1 - C a * X) * G = F) :
    ∀ m : ℕ, G.coeff m = ∑ s ∈ Finset.range (m + 1), a ^ s * F.coeff (m - s)
  | 0 => by
      have h0 := congr_arg (fun q : ℂ[X] ↦ q.coeff 0) hmul
      rw [Polynomial.mul_coeff_zero] at h0
      have h1 : (1 - C a * X).coeff 0 = 1 := by simp
      rw [h1, one_mul] at h0
      simp [h0]
  | m + 1 => by
      have hm := congr_arg (fun q : ℂ[X] ↦ q.coeff (m + 1)) hmul
      have hexp : ((1 - C a * X) * G).coeff (m + 1) = G.coeff (m + 1) - a * G.coeff m := by
        rw [sub_mul, one_mul, mul_assoc, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_mul]
      rw [hexp] at hm
      have hG_succ : G.coeff (m + 1) = F.coeff (m + 1) + a * G.coeff m := by
        linear_combination hm
      rw [hG_succ, coeff_eq_sum_pow_mul_of_one_sub_C_mul_X_mul hmul m, Finset.mul_sum]
      conv_rhs => rw [Finset.sum_range_succ', pow_zero, one_mul, Nat.sub_zero]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hsub : m + 1 - (s + 1) = m - s := by omega
      rw [hsub, pow_succ']
      ring

/-- **All-degree Newton–Girard recurrence for `outerPoly`**: for every `d : ℕ`, `lam : Fin d → ℂ`,
and `1 ≤ r` (including `r > d`, where `(outerPoly d lam).coeff r = 0`),
`(r : ℂ) * (outerPoly d lam).coeff r =
  - ∑ s ∈ Finset.range r, powerSum d lam (s + 1) * (outerPoly d lam).coeff (r - (s + 1))`. -/
theorem mul_outerPoly_coeff_newtonGirard (d : ℕ) (lam : Fin d → ℂ) {r : ℕ} (hr : 1 ≤ r) :
    ((r : ℂ)) * (outerPoly d lam).coeff r =
      - ∑ s ∈ Finset.range r,
          powerSum d lam (s + 1) * (outerPoly d lam).coeff (r - (s + 1)) := by
  set F : ℂ[X] := outerPoly d lam
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, r = m + 1 := ⟨r - 1, (Nat.sub_add_cancel hr).symm⟩
  have hderiv_coeff : (derivative F).coeff m = ((m + 1 : ℕ) : ℂ) * F.coeff (m + 1) := by
    have h := Polynomial.coeff_derivative F m
    push_cast at h ⊢
    linear_combination h
  have hderiv_prod : derivative F =
      ∑ j : Fin d, (-C (lam j)) * ∏ i ∈ Finset.univ.erase j, (1 - C (lam i) * X) := by
    dsimp [F, outerPoly]
    rw [Polynomial.derivative_prod_finset]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hd1 : derivative (1 - C (lam j) * X) = -C (lam j) := by
      rw [derivative_sub, derivative_one, zero_sub, derivative_C_mul_X]
    rw [hd1]
    ring
  have hterm : ∀ j : Fin d,
      ((-C (lam j)) * ∏ i ∈ Finset.univ.erase j, (1 - C (lam i) * X)).coeff m =
        - ∑ s ∈ Finset.range (m + 1), (lam j) ^ (s + 1) * F.coeff (m - s) := by
    intro j
    let G_j : ℂ[X] := ∏ i ∈ Finset.univ.erase j, (1 - C (lam i) * X)
    have hmul : (1 - C (lam j) * X) * G_j = F := by
      dsimp [G_j, F, outerPoly]
      exact Finset.mul_prod_erase Finset.univ (fun i : Fin d ↦ 1 - C (lam i) * X)
        (Finset.mem_univ j)
    have hGm := coeff_eq_sum_pow_mul_of_one_sub_C_mul_X_mul hmul m
    change ((-C (lam j)) * G_j).coeff m = _
    rw [neg_mul, Polynomial.coeff_neg, Polynomial.coeff_C_mul, hGm, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← mul_assoc, ← pow_succ']
  have hc := congr_arg (fun q : ℂ[X] ↦ q.coeff m) hderiv_prod
  rw [hderiv_coeff, Polynomial.finsetSum_coeff] at hc
  have hrhs : (∑ j : Fin d,
      ((-C (lam j)) * ∏ i ∈ Finset.univ.erase j, (1 - C (lam i) * X)).coeff m) =
      - ∑ s ∈ Finset.range (m + 1), powerSum d lam (s + 1) * F.coeff (m + 1 - (s + 1)) := by
    calc
      (∑ j : Fin d,
          ((-C (lam j)) * ∏ i ∈ Finset.univ.erase j, (1 - C (lam i) * X)).coeff m)
        = ∑ j : Fin d, - ∑ s ∈ Finset.range (m + 1), (lam j) ^ (s + 1) * F.coeff (m - s) :=
            Finset.sum_congr rfl fun j _ ↦ hterm j
      _ = - ∑ j : Fin d, ∑ s ∈ Finset.range (m + 1), (lam j) ^ (s + 1) * F.coeff (m - s) := by
            rw [Finset.sum_neg_distrib]
      _ = - ∑ s ∈ Finset.range (m + 1), ∑ j : Fin d, (lam j) ^ (s + 1) * F.coeff (m - s) := by
            rw [Finset.sum_comm]
      _ = - ∑ s ∈ Finset.range (m + 1), powerSum d lam (s + 1) * F.coeff (m + 1 - (s + 1)) := by
            congr 1
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            have hsub : m + 1 - (s + 1) = m - s := by omega
            rw [hsub, ← Finset.sum_mul]
            rfl
  rw [hrhs] at hc
  exact hc

/-- **All-degree Newton–Girard recurrence for `conjOuterPoly`**: for every `d : ℕ`,
`lam : Fin d → ℂ`, and `1 ≤ r` (including `r > d`, where `(conjOuterPoly d lam).coeff r = 0`),
`(r : ℂ) * (conjOuterPoly d lam).coeff r =
  - ∑ s ∈ Finset.range r,
      starRingEnd ℂ (powerSum d lam (s + 1)) * (conjOuterPoly d lam).coeff (r - (s + 1))`. -/
theorem mul_conjOuterPoly_coeff_newtonGirard (d : ℕ) (lam : Fin d → ℂ) {r : ℕ} (hr : 1 ≤ r) :
    ((r : ℂ)) * (conjOuterPoly d lam).coeff r =
      - ∑ s ∈ Finset.range r,
          starRingEnd ℂ (powerSum d lam (s + 1)) *
            (conjOuterPoly d lam).coeff (r - (s + 1)) := by
  have h := mul_outerPoly_coeff_newtonGirard d (fun j ↦ starRingEnd ℂ (lam j)) hr
  have hps : ∀ n : ℕ,
      powerSum d (fun j ↦ starRingEnd ℂ (lam j)) n = starRingEnd ℂ (powerSum d lam n) := by
    intro n
    dsimp [powerSum]
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ (map_pow (starRingEnd ℂ) (lam j) n).symm
  simpa [conjOuterPoly, hps] using h

/-! ## Section 2: Degree-`d` truncated exponential sequence `truncExpSeq` and `2d`-mode identity -/

/-- Degree-`d` truncated conjugate power sum: `conj (powerSum d lam u)` for `1 ≤ u ≤ d`,
and `0` for `u = 0` or `d < u`. -/
noncomputable def truncConjPowerSum (d : ℕ) (lam : Fin d → ℂ) (u : ℕ) : ℂ :=
  if 1 ≤ u ∧ u ≤ d then starRingEnd ℂ (powerSum d lam u) else 0

/-- Coefficient sequence `e_m = [z^m] exp(∑_{u=1}^d (conj (S_u) / u) z^u)` defined recursively by
`e_0 = 1` and `(m + 1) e_{m + 1} = ∑_{s=0}^m truncConjPowerSum d lam (s + 1) * e_{m - s}`. -/
noncomputable def truncExpSeq (d : ℕ) (lam : Fin d → ℂ) : ℕ → ℂ
  | 0 => 1
  | m + 1 =>
      (((m + 1 : ℕ) : ℂ))⁻¹ *
        ∑ s ∈ Finset.range (m + 1),
          truncConjPowerSum d lam (s + 1) *
            have : m - s < m + 1 := Nat.lt_succ_of_le (Nat.sub_le m s)
            truncExpSeq d lam (m - s)

@[simp]
lemma truncExpSeq_zero (d : ℕ) (lam : Fin d → ℂ) :
    truncExpSeq d lam 0 = 1 := by
  rw [truncExpSeq]

lemma mul_truncExpSeq_eq_sum (d : ℕ) (lam : Fin d → ℂ) {r : ℕ} (hr : 1 ≤ r) :
    ((r : ℂ)) * truncExpSeq d lam r =
      ∑ s ∈ Finset.range r,
        truncConjPowerSum d lam (s + 1) * truncExpSeq d lam (r - (s + 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, r = m + 1 := ⟨r - 1, (Nat.sub_add_cancel hr).symm⟩
  have hne : ((m + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  rw [truncExpSeq, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hsub : m + 1 - (s + 1) = m - s := by omega
  rw [hsub]

/-- Convolution sequence `c_n = [z^n] (conjOuterPoly d lam * exp(Ψ_1))`. -/
noncomputable def outerTruncExpConv (d : ℕ) (lam : Fin d → ℂ) (n : ℕ) : ℂ :=
  ∑ j ∈ Finset.range (n + 1), (conjOuterPoly d lam).coeff j * truncExpSeq d lam (n - j)

@[simp]
lemma outerTruncExpConv_zero (d : ℕ) (lam : Fin d → ℂ) :
    outerTruncExpConv d lam 0 = 1 := by
  simp [outerTruncExpConv, conjOuterPoly_coeff, outerPoly_coeff_zero]

/-- Master Cauchy derivative recurrence for `outerTruncExpConv`:
`(n : ℂ) * c_n = - ∑ u ∈ Finset.range n, (conj (S_{u+1}) - s₁(u+1)) * c_{n - 1 - u}`. -/
private lemma mul_outerTruncExpConv_recurrence (d : ℕ) (lam : Fin d → ℂ) (n : ℕ) :
    ((n : ℂ)) * outerTruncExpConv d lam n =
      - ∑ u ∈ Finset.range n,
          (starRingEnd ℂ (powerSum d lam (u + 1)) - truncConjPowerSum d lam (u + 1)) *
            outerTruncExpConv d lam (n - 1 - u) := by
  set G : ℂ[X] := conjOuterPoly d lam
  set e : ℕ → ℂ := truncExpSeq d lam
  set s : ℕ → ℂ := fun u ↦ starRingEnd ℂ (powerSum d lam u)
  set s₁ : ℕ → ℂ := truncConjPowerSum d lam
  have hsplit : ((n : ℂ)) * outerTruncExpConv d lam n =
      (∑ j ∈ Finset.range (n + 1), (((j : ℂ)) * G.coeff j) * e (n - j)) +
        ∑ j ∈ Finset.range (n + 1), G.coeff j * ((((n - j : ℕ) : ℂ)) * e (n - j)) := by
    dsimp [outerTruncExpConv]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hnat : ((j + (n - j) : ℕ) : ℂ) = (n : ℂ) := by rw [Nat.add_sub_of_le hj_le]
    rw [Nat.cast_add] at hnat
    rw [← hnat]
    dsimp [G, e]
    ring
  -- Sum 1: reindex `(j, u)` (`j < n`, `u ≤ j`) to `(u, v)` (`u < n`, `v ≤ n - 1 - u`) via `j = u + v`
  have hsum1 : (∑ j ∈ Finset.range (n + 1), (((j : ℂ)) * G.coeff j) * e (n - j)) =
      - ∑ u ∈ Finset.range n, s (u + 1) * outerTruncExpConv d lam (n - 1 - u) := by
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero]
    have h1 : (∑ j ∈ Finset.range n, ((((j + 1 : ℕ) : ℂ)) * G.coeff (j + 1)) * e (n - (j + 1))) =
        - ∑ j ∈ Finset.range n,
            ∑ u ∈ Finset.range (j + 1),
              s (u + 1) * (G.coeff (j - u) * e (n - 1 - j)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_conjOuterPoly_coeff_newtonGirard d lam (Nat.succ_le_succ (Nat.zero_le j))]
      change (- ∑ u ∈ Finset.range (j + 1), s (u + 1) * G.coeff (j + 1 - (u + 1))) *
          e (n - (j + 1)) = _
      rw [neg_mul, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      have h1' : j + 1 - (u + 1) = j - u := by omega
      have h2' : n - (j + 1) = n - 1 - j := by omega
      rw [h1', h2', mul_assoc]
    rw [h1]
    congr 1
    have hrhs1 : (∑ u ∈ Finset.range n, s (u + 1) * outerTruncExpConv d lam (n - 1 - u)) =
        ∑ u ∈ Finset.range n,
          ∑ v ∈ Finset.range (n - 1 - u + 1),
            s (u + 1) * (G.coeff v * e (n - 1 - u - v)) := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      dsimp [outerTruncExpConv, G, e]
      rw [Finset.mul_sum]
    rw [hrhs1, Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij
      (fun (p : Σ j : ℕ, ℕ) _ ↦ (⟨p.2, p.1 - p.2⟩ : Σ u : ℕ, ℕ))
      (fun p hp ↦ ?_)
      (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_)
      (fun q hq ↦ ?_)
      (fun p hp ↦ ?_)
    · rcases Finset.mem_sigma.mp hp with ⟨hj, hu⟩
      have hj' : p.1 < n := Finset.mem_range.mp hj
      have hu' : p.2 < p.1 + 1 := Finset.mem_range.mp hu
      refine Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (by dsimp; omega),
        Finset.mem_range.mpr (by dsimp; omega)⟩
    · rcases Finset.mem_sigma.mp hp₁ with ⟨_, hu₁⟩
      rcases Finset.mem_sigma.mp hp₂ with ⟨_, hu₂⟩
      have hle₁ : p₁.2 ≤ p₁.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu₁)
      have hle₂ : p₂.2 ≤ p₂.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu₂)
      have heq2 : p₁.2 = p₂.2 := congr_arg Sigma.fst heq
      have heq1 : p₁.1 - p₁.2 = p₂.1 - p₂.2 := congr_arg Sigma.snd heq
      rcases p₁ with ⟨j₁, u₁⟩
      rcases p₂ with ⟨j₂, u₂⟩
      dsimp at hle₁ hle₂ heq2 heq1
      have hj_eq : j₁ = j₂ := by omega
      subst heq2 hj_eq
      rfl
    · rcases Finset.mem_sigma.mp hq with ⟨hu, hv⟩
      have hu' : q.1 < n := Finset.mem_range.mp hu
      have hv' : q.2 < n - 1 - q.1 + 1 := Finset.mem_range.mp hv
      refine ⟨⟨q.1 + q.2, q.1⟩, Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (by dsimp; omega),
        Finset.mem_range.mpr (by dsimp; omega)⟩, ?_⟩
      rcases q with ⟨u, v⟩
      simp
    · rcases Finset.mem_sigma.mp hp with ⟨hj, hu⟩
      have hj' : p.1 < n := Finset.mem_range.mp hj
      have hu' : p.2 ≤ p.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
      have hsub : n - 1 - p.1 = n - 1 - p.2 - (p.1 - p.2) := by omega
      dsimp
      rw [hsub]
  -- Sum 2: reindex `(j, u)` (`j < n`, `u < n - j`) to `(u, j)` (`u < n`, `j ≤ n - 1 - u`)
  have hsum2 : (∑ j ∈ Finset.range (n + 1), G.coeff j * ((((n - j : ℕ) : ℂ)) * e (n - j))) =
      ∑ u ∈ Finset.range n, s₁ (u + 1) * outerTruncExpConv d lam (n - 1 - u) := by
    rw [Finset.sum_range_succ]
    simp only [Nat.sub_self, Nat.cast_zero, zero_mul, mul_zero, add_zero]
    have h2 : (∑ j ∈ Finset.range n, G.coeff j * ((((n - j : ℕ) : ℂ)) * e (n - j))) =
        ∑ j ∈ Finset.range n,
          ∑ u ∈ Finset.range (n - j),
            s₁ (u + 1) * (G.coeff j * e (n - 1 - u - j)) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj' : j < n := Finset.mem_range.mp hj
      rw [mul_truncExpSeq_eq_sum d lam (by omega : 1 ≤ n - j), Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      have hsub : n - j - (u + 1) = n - 1 - u - j := by omega
      dsimp [s₁, e]
      rw [hsub]
      ring
    have hrhs2 : (∑ u ∈ Finset.range n, s₁ (u + 1) * outerTruncExpConv d lam (n - 1 - u)) =
        ∑ u ∈ Finset.range n,
          ∑ v ∈ Finset.range (n - 1 - u + 1),
            s₁ (u + 1) * (G.coeff v * e (n - 1 - u - v)) := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      dsimp [outerTruncExpConv, G, e]
      rw [Finset.mul_sum]
    rw [h2, hrhs2, Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij
      (fun (p : Σ j : ℕ, ℕ) _ ↦ (⟨p.2, p.1⟩ : Σ u : ℕ, ℕ))
      (fun p hp ↦ ?_)
      (fun p₁ _ p₂ _ heq ↦ ?_)
      (fun q hq ↦ ?_)
      (fun _ _ ↦ rfl)
    · rcases Finset.mem_sigma.mp hp with ⟨hj, hu⟩
      have hj' : p.1 < n := Finset.mem_range.mp hj
      have hu' : p.2 < n - p.1 := Finset.mem_range.mp hu
      refine Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (by dsimp; omega),
        Finset.mem_range.mpr (by dsimp; omega)⟩
    · rcases p₁ with ⟨j₁, u₁⟩
      rcases p₂ with ⟨j₂, u₂⟩
      have h1' : u₁ = u₂ := congr_arg Sigma.fst heq
      have h2' : j₁ = j₂ := congr_arg Sigma.snd heq
      subst h1' h2'
      rfl
    · rcases Finset.mem_sigma.mp hq with ⟨hu, hj⟩
      have hu' : q.1 < n := Finset.mem_range.mp hu
      have hj' : q.2 < n - 1 - q.1 + 1 := Finset.mem_range.mp hj
      refine ⟨⟨q.2, q.1⟩, Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (by dsimp; omega),
        Finset.mem_range.mpr (by dsimp; omega)⟩, ?_⟩
      rcases q with ⟨u, j⟩
      rfl
  rw [hsplit, hsum1, hsum2]
  have halg : ∀ a b : ℂ, -a + b = -(a - b) := fun a b ↦ by ring
  rw [halg, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  dsimp [s, s₁]
  ring

/-- **Exact vanishing at degrees `1 ≤ n ≤ d`**:
`(conjOuterPoly d lam * exp(Ψ_1)).coeff n = 0` for all `1 ≤ n ≤ d`. -/
theorem sum_conjOuterPoly_mul_truncExpSeq_eq_zero (d : ℕ) (lam : Fin d → ℂ) {n : ℕ}
    (hn1 : 1 ≤ n) (hnd : n ≤ d) :
    ∑ j ∈ Finset.range (n + 1), (conjOuterPoly d lam).coeff j * truncExpSeq d lam (n - j) = 0 := by
  change outerTruncExpConv d lam n = 0
  have hrec := mul_outerTruncExpConv_recurrence d lam n
  have hsum0 : (∑ u ∈ Finset.range n,
      (starRingEnd ℂ (powerSum d lam (u + 1)) - truncConjPowerSum d lam (u + 1)) *
        outerTruncExpConv d lam (n - 1 - u)) = 0 := by
    refine Finset.sum_eq_zero fun u hu ↦ ?_
    have hu_lt : u < n := Finset.mem_range.mp hu
    have hs1 : truncConjPowerSum d lam (u + 1) = starRingEnd ℂ (powerSum d lam (u + 1)) := by
      have hcond : 1 ≤ u + 1 ∧ u + 1 ≤ d := ⟨by omega, by omega⟩
      simp [truncConjPowerSum, hcond]
    rw [hs1, sub_self, zero_mul]
  rw [hsum0, neg_zero] at hrec
  have hne : ((n : ℂ)) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  exact (mul_eq_zero.mp hrec).resolve_left hne

/-- **`2d`-mode exponential remainder identity (`G(z) exp(Ψ_1(z)) = 1 - Ψ_2(z) + O(z^{2d + 1})`)**:
for every `d : ℕ`, `lam : Fin d → ℂ`, and `d + 1 ≤ n ≤ 2 * d`,
`(n : ℂ) * ∑ j ∈ Finset.range (d + 1), (conjOuterPoly d lam).coeff j * truncExpSeq d lam (n - j) =
  - starRingEnd ℂ (powerSum d lam n)`. -/
theorem mul_sum_conjOuterPoly_mul_truncExpSeq_eq_neg_conj_powerSum (d : ℕ) (lam : Fin d → ℂ)
    {n : ℕ} (hgt : d + 1 ≤ n) (hle : n ≤ 2 * d) :
    ((n : ℂ)) *
        (∑ j ∈ Finset.range (d + 1),
          (conjOuterPoly d lam).coeff j * truncExpSeq d lam (n - j)) =
      - starRingEnd ℂ (powerSum d lam n) := by
  have hn1 : 1 ≤ n := by omega
  have hconv_eq :
      (∑ j ∈ Finset.range (d + 1),
        (conjOuterPoly d lam).coeff j * truncExpSeq d lam (n - j)) =
      outerTruncExpConv d lam n := by
    dsimp [outerTruncExpConv]
    refine Finset.sum_subset (Finset.range_mono (by omega : d + 1 ≤ n + 1)) fun j _ hnot ↦ ?_
    have hjd : d < j := by
      rw [Finset.mem_range] at hnot
      omega
    have hG_deg : (conjOuterPoly d lam).natDegree ≤ d := by
      dsimp [conjOuterPoly]; exact natDegree_outerPoly_le d _
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hG_deg.trans_lt hjd), zero_mul]
  rw [hconv_eq, mul_outerTruncExpConv_recurrence d lam n]
  congr 1
  rw [Finset.sum_eq_single (n - 1)]
  · have hsub1 : n - 1 + 1 = n := Nat.sub_add_cancel hn1
    rw [hsub1, Nat.sub_self, outerTruncExpConv_zero, mul_one]
    have hs1_0 : truncConjPowerSum d lam n = 0 := by
      have hnot : ¬ (n ≤ d) := by omega
      simp [truncConjPowerSum, hnot]
    rw [hs1_0, sub_zero]
  · intro u hu hne_u
    have hu_lt : u < n := Finset.mem_range.mp hu
    by_cases hud : u + 1 ≤ d
    · have hs1 : truncConjPowerSum d lam (u + 1) = starRingEnd ℂ (powerSum d lam (u + 1)) := by
        have hcond : 1 ≤ u + 1 ∧ u + 1 ≤ d := ⟨by omega, hud⟩
        simp [truncConjPowerSum, hcond]
      rw [hs1, sub_self, zero_mul]
    · have hc0 : outerTruncExpConv d lam (n - 1 - u) = 0 :=
        sum_conjOuterPoly_mul_truncExpSeq_eq_zero d lam (by omega) (by omega)
      rw [hc0, mul_zero]
  · intro hnot
    exact absurd (Finset.mem_range.mpr (by omega)) hnot

/-! ## Section 3: Edge-gap autocorrelation duality and `2d`-mode `m_2` lower bound -/

/-- **Autocorrelation–exponential inversion identity**: for every `d : ℕ`, `lam : Fin d → ℂ`,
and `m ≤ d`, setting `G := conjOuterPoly d lam`,
`conj (G.coeff (d - m)) = ∑ r ∈ Finset.range (m + 1), (G * conjReflect d G).coeff r * truncExpSeq d lam (m - r)`. -/
theorem conj_conjOuterPoly_coeff_sub_eq_sum_mul_truncExpSeq (d : ℕ) (lam : Fin d → ℂ)
    {m : ℕ} (hmd : m ≤ d) :
    let G := conjOuterPoly d lam
    starRingEnd ℂ (G.coeff (d - m)) =
      ∑ r ∈ Finset.range (m + 1),
        (G * conjReflect d G).coeff r * truncExpSeq d lam (m - r) := by
  intro G
  set e : ℕ → ℂ := truncExpSeq d lam
  have hexpand :
      (∑ r ∈ Finset.range (m + 1), (G * conjReflect d G).coeff r * e (m - r)) =
      ∑ r ∈ Finset.range (m + 1),
        ∑ i ∈ Finset.range (r + 1),
          starRingEnd ℂ (G.coeff (d - (r - i))) * (G.coeff i * e (m - r)) := by
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hr_le : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rw [Polynomial.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ G.coeff i * (conjReflect d G).coeff j) r,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_le : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [conjReflect_coeff G (by omega : r - i ≤ d)]
    ring
  rw [hexpand]
  have hbij :
      (∑ r ∈ Finset.range (m + 1),
        ∑ i ∈ Finset.range (r + 1),
          starRingEnd ℂ (G.coeff (d - (r - i))) * (G.coeff i * e (m - r))) =
      ∑ t ∈ Finset.range (m + 1),
        starRingEnd ℂ (G.coeff (d - t)) * outerTruncExpConv d lam (m - t) := by
    have hrhs_t :
        (∑ t ∈ Finset.range (m + 1),
          starRingEnd ℂ (G.coeff (d - t)) * outerTruncExpConv d lam (m - t)) =
        ∑ t ∈ Finset.range (m + 1),
          ∑ i ∈ Finset.range (m - t + 1),
            starRingEnd ℂ (G.coeff (d - t)) * (G.coeff i * e (m - t - i)) := by
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      dsimp [outerTruncExpConv, G, e]
      rw [Finset.mul_sum]
    rw [hrhs_t, Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij
      (fun (p : Σ r : ℕ, ℕ) _ ↦ (⟨p.1 - p.2, p.2⟩ : Σ t : ℕ, ℕ))
      (fun p hp ↦ ?_)
      (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_)
      (fun q hq ↦ ?_)
      (fun p hp ↦ ?_)
    · rcases Finset.mem_sigma.mp hp with ⟨hr, hi⟩
      have hr' : p.1 ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hi' : p.2 ≤ p.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      refine Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (by dsimp; omega),
        Finset.mem_range.mpr (by dsimp; omega)⟩
    · rcases Finset.mem_sigma.mp hp₁ with ⟨_, hi₁⟩
      rcases Finset.mem_sigma.mp hp₂ with ⟨_, hi₂⟩
      have hle₁ : p₁.2 ≤ p₁.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi₁)
      have hle₂ : p₂.2 ≤ p₂.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi₂)
      have ht_eq : p₁.1 - p₁.2 = p₂.1 - p₂.2 := congr_arg Sigma.fst heq
      have hi_eq : p₁.2 = p₂.2 := congr_arg Sigma.snd heq
      rcases p₁ with ⟨r₁, i₁⟩
      rcases p₂ with ⟨r₂, i₂⟩
      dsimp at hle₁ hle₂ ht_eq hi_eq
      have hr_eq : r₁ = r₂ := by omega
      subst hi_eq hr_eq
      rfl
    · rcases Finset.mem_sigma.mp hq with ⟨ht, hi⟩
      have ht' : q.1 ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
      have hi' : q.2 ≤ m - q.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      refine ⟨⟨q.1 + q.2, q.2⟩, Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (by dsimp; omega),
        Finset.mem_range.mpr (by dsimp; omega)⟩, ?_⟩
      rcases q with ⟨t, i⟩
      simp
    · rcases Finset.mem_sigma.mp hp with ⟨hr, hi⟩
      have hr' : p.1 ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hi' : p.2 ≤ p.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hsub : m - p.1 = m - (p.1 - p.2) - p.2 := by omega
      dsimp
      rw [hsub]
  rw [hbij, Finset.sum_eq_single m]
  · rw [Nat.sub_self, outerTruncExpConv_zero, mul_one]
  · intro t ht htm
    have ht_le : t ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    have hc0 : outerTruncExpConv d lam (m - t) = 0 :=
      sum_conjOuterPoly_mul_truncExpSeq_eq_zero d lam (by omega) (by omega)
    rw [hc0, mul_zero]
  · intro hnot
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) hnot

/-- **Edge-gap top-coefficient formulas for `conjOuterPoly`**: for every `p : ℂ[X]` with
`1 ≤ p.natDegree`, `‖p.leadingCoeff‖ = 1`, `1 ≤ k`, `2 * k < p.natDegree`, and two-sided edge gap
`k`, setting `d := p.natDegree`, `lam := fun j ↦ diskRoot (polyRoots p j)`, and
`G := conjOuterPoly d lam`:
1. For `m < k`, `conj (G.coeff (d - m)) = conj (G.coeff d) * truncExpSeq d lam m`.
2. At `m = k`,
   `((p.mahlerMeasure ^ 2 : ℝ) : ℂ) * conj (G.coeff (d - k)) =
     (p.coeff 0 * conj p.leadingCoeff) * truncExpSeq d lam k +
       (p.coeff 0 * conj (p.coeff (d - k)) + p.coeff k * conj p.leadingCoeff)`. -/
theorem conj_conjOuterPoly_coeff_sub_of_edgeGap {p : ℂ[X]}
    (hd : 1 ≤ p.natDegree) (hcd : ‖p.leadingCoeff‖ = 1)
    {k : ℕ} (hk1 : 1 ≤ k) (h2k : 2 * k < p.natDegree)
    (hgap : ∀ i : ℕ, 1 ≤ i → i < k → p.coeff i = 0 ∧ p.coeff (p.natDegree - i) = 0) :
    let d : ℕ := p.natDegree
    let lam : Fin d → ℂ := fun j ↦ diskRoot (polyRoots p j)
    let G : ℂ[X] := conjOuterPoly d lam
    (∀ m : ℕ, m < k →
      starRingEnd ℂ (G.coeff (d - m)) =
        starRingEnd ℂ (G.coeff d) * truncExpSeq d lam m) ∧
    (((p.mahlerMeasure ^ 2 : ℝ) : ℂ) * starRingEnd ℂ (G.coeff (d - k)) =
      (p.coeff 0 * starRingEnd ℂ p.leadingCoeff) * truncExpSeq d lam k +
        (p.coeff 0 * starRingEnd ℂ (p.coeff (d - k)) +
          p.coeff k * starRingEnd ℂ p.leadingCoeff)) := by
  intro d lam G
  obtain ⟨hGG0, hrel0, hlt, hk_eq⟩ :=
    conjOuterPoly_mul_conjReflect_coeff_edgeGap hd hcd hk1 h2k hgap
  refine ⟨fun m hmk ↦ ?_, ?_⟩
  · rw [conj_conjOuterPoly_coeff_sub_eq_sum_mul_truncExpSeq d lam (by omega : m ≤ d)]
    rw [Finset.sum_eq_single 0]
    · rw [Nat.sub_zero, hGG0]
    · intro r hr hr0
      have hr_le : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      rw [hlt r (by omega) (by omega), zero_mul]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ m)) hnot
  · rw [conj_conjOuterPoly_coeff_sub_eq_sum_mul_truncExpSeq d lam (by omega : k ≤ d)]
    have hpair : ({0, k} : Finset ℕ) ⊆ Finset.range (k + 1) := by
      intro r hr
      rcases Finset.mem_insert.mp hr with rfl | hr'
      · exact Finset.mem_range.mpr (by omega)
      · rcases Finset.mem_singleton.mp hr' with rfl
        exact Finset.mem_range.mpr (by omega)
    rw [← Finset.sum_subset hpair]
    · rw [Finset.sum_pair (by omega : (0 : ℕ) ≠ k)]
      simp only [Nat.sub_zero, Nat.sub_self, truncExpSeq_zero, mul_one]
      have hGG0' : (G * conjReflect d G).coeff 0 = starRingEnd ℂ (G.coeff d) := hGG0
      have hrel0' : ((p.mahlerMeasure ^ 2 : ℝ) : ℂ) * starRingEnd ℂ (G.coeff d) =
          p.coeff 0 * starRingEnd ℂ p.leadingCoeff := hrel0
      have hk_eq' : ((p.mahlerMeasure ^ 2 : ℝ) : ℂ) * (G * conjReflect d G).coeff k =
          p.coeff 0 * starRingEnd ℂ (p.coeff (d - k)) +
            p.coeff k * starRingEnd ℂ p.leadingCoeff := hk_eq
      rw [hGG0', mul_add, ← mul_assoc, hrel0', hk_eq']
    · intro r hr hnot
      have hr_le : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hr0 : r ≠ 0 := fun h0 ↦ hnot (by simp [h0])
      have hrk : r ≠ k := fun hk ↦ hnot (by simp [hk])
      rw [hlt r (by omega) (by omega), zero_mul]

/-- Any finite prefix sum `∑ n ∈ Finset.range N, ‖S_{n+1}‖^2 / (n + 1)^2` is bounded above by
`outerPowerSumEnergy d lam` whenever `∀ j, ‖lam j‖ ≤ 1`. -/
theorem sum_range_le_outerPowerSumEnergy {d : ℕ} {lam : Fin d → ℂ}
    (hlam : ∀ j : Fin d, ‖lam j‖ ≤ 1) (N : ℕ) :
    (∑ n ∈ Finset.range N, ‖powerSum d lam (n + 1)‖ ^ 2 / ((n + 1 : ℝ) ^ 2)) ≤
      outerPowerSumEnergy d lam := by
  have hsum : Summable (fun n : ℕ ↦ ‖powerSum d lam (n + 1)‖ ^ 2 / ((n + 1 : ℝ) ^ 2)) := by
    have h0 : ∀ i : Fin 0, ‖(Fin.elim0 i : ℂ)‖ ≤ 1 := fun i ↦ Fin.elim0 i
    have h := summable_translatedOuterEnergy_term hlam h0
    have hps0 : ∀ k : ℕ, powerSum 0 Fin.elim0 k = 0 := fun _ ↦ by simp [powerSum]
    simpa [hps0] using h
  exact hsum.sum_le_tsum (Finset.range N) (fun _ _ ↦ by positivity)

/-- **`2d`-mode power-sum lower bound on `higherMahlerMeasure 2 p`**:
for every nonzero complex polynomial `p : ℂ[X]`, setting `d := p.natDegree` and
`lam := fun j ↦ diskRoot (polyRoots p j)`,
`(Real.log p.mahlerMeasure) ^ 2 +
  (1 / 2) * ∑ n ∈ Finset.range (2 * d), ‖powerSum d lam (n + 1)‖ ^ 2 / ((n + 1 : ℝ) ^ 2) ≤
    higherMahlerMeasure 2 p`. -/
theorem higherMahlerMeasure_two_ge_log_sq_add_half_sum_range_two_mul_deg {p : ℂ[X]}
    (hp : p ≠ 0) :
    let d : ℕ := p.natDegree
    let lam : Fin d → ℂ := fun j ↦ diskRoot (polyRoots p j)
    (Real.log p.mahlerMeasure) ^ 2 +
        (1 / 2) *
          (∑ n ∈ Finset.range (2 * d),
            ‖powerSum d lam (n + 1)‖ ^ 2 / ((n + 1 : ℝ) ^ 2)) ≤
      higherMahlerMeasure 2 p := by
  intro d lam
  have hlam_le1 : ∀ j : Fin d, ‖lam j‖ ≤ 1 := fun j ↦ norm_diskRoot_le_one _
  have hvar : higherMahlerMeasure 2 p =
      p.logMahlerMeasure ^ 2 + (1 / 2) * outerPowerSumEnergy d lam :=
    higherMahlerMeasure_two_eq_add_half_outerPowerSumEnergy hp
  have hlog : p.logMahlerMeasure = Real.log p.mahlerMeasure :=
    Polynomial.logMahlerMeasure_eq_log_MahlerMeasure
  have htrunc := sum_range_le_outerPowerSumEnergy hlam_le1 (2 * d)
  rw [hvar, hlog]
  linarith

/-- **`2d`-mode power-sum lower bound on `intHigherMahlerMeasure 2 P₀`**:
for every nonzero integer polynomial `P₀ : ℤ[X]`, setting `p := P₀.map (Int.castRingHom ℂ)`,
`d := p.natDegree`, and `lam := fun j ↦ diskRoot (polyRoots p j)`,
`(Real.log p.mahlerMeasure) ^ 2 +
  (1 / 2) * ∑ n ∈ Finset.range (2 * d), ‖powerSum d lam (n + 1)‖ ^ 2 / ((n + 1 : ℝ) ^ 2) ≤
    intHigherMahlerMeasure 2 P₀`. -/
theorem intHigherMahlerMeasure_two_ge_log_sq_add_half_sum_range_two_mul_deg {P₀ : ℤ[X]}
    (hP₀ : P₀ ≠ 0) :
    let p : ℂ[X] := P₀.map (Int.castRingHom ℂ)
    let d : ℕ := p.natDegree
    let lam : Fin d → ℂ := fun j ↦ diskRoot (polyRoots p j)
    (Real.log p.mahlerMeasure) ^ 2 +
        (1 / 2) *
          (∑ n ∈ Finset.range (2 * d),
            ‖powerSum d lam (n + 1)‖ ^ 2 / ((n + 1 : ℝ) ^ 2)) ≤
      intHigherMahlerMeasure 2 P₀ := by
  intro p d lam
  have hp_ne : p ≠ 0 :=
    fun h0 ↦ hP₀ ((Polynomial.map_eq_zero_iff Int.cast_injective).mp h0)
  exact higherMahlerMeasure_two_ge_log_sq_add_half_sum_range_two_mul_deg hp_ne

end TruthMines.HigherMahlerMeasure
