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
2. **Truncated exponential sequence `truncExpSeq` and degree-`d` convolution identity
   (`sum_conjOuterPoly_mul_truncExpSeq_eq_zero`)**: defining `truncExpSeq d lam`
   recursively from the first `d` conjugate power sums (`1 ≤ u ≤ d`), the convolution of
   `G = conjOuterPoly d lam` with `truncExpSeq d lam` vanishes identically at degrees `1 ≤ n ≤ d`,
   purely algebraically without infinite power series or logarithmic branch cuts.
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

end TruthMines.HigherMahlerMeasure
