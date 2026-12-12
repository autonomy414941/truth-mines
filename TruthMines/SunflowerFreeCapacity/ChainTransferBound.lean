import TruthMines.SunflowerFreeCapacity.Gluing
import Mathlib.Data.Fintype.Card

/-!
# Fekete Limit Convergence and 2×2 Symmetric Transfer-Matrix Chain Theorem

1. Proves via uniform-layer supermultiplicativity (`g(m + n) ≥ g(m) g(n)`) and
   the polynomial sandwich `g(n) ≤ f(n) ≤ (n + 1) g(n)` that `sunflowerFreeRate n = f(n)^{1/n}`
   converges as `n → ∞` to `sunflowerFreeCapacity3 = sSup {g(m)^{1/m} | 1 ≤ m}`, so
   `limsup`, `liminf`, and `Tendsto` all coincide.
2. Formalizes the iterated DEGKM opposite-port chain `R₀, R₁, R₂, …` of any valid
   2-ported block `(𝒢, p, q)` on `m + 2` points with symmetric transfer counts
   `N₀₁ = N₁₀ = A`, `N₀₀ = B ≥ 1`, `N₁₁ = C ≥ 1`, and proves via the exact positive
   eigenvector `(√B, √C)` that `|R_t| ≥ (A + √(B C))^t` on `m(t + 1) + 2` points,
   yielding `(A + √(B C))^{1/m} ≤ sunflowerFreeCapacity3`.
-/

set_option autoImplicit false

namespace TruthMines.SunflowerFreeCapacity

open Filter Topology

/-- Supremum `sup_{m ≥ 1} g(m)^{1/m}` of uniform 3-sunflower-free rates. -/
noncomputable def uniformCapacitySup : ℝ :=
  sSup (Set.range fun k : ℕ =>
    (maxUniformSunflowerFreeSize (k + 1) : ℝ) ^ ((1 : ℝ) / ((k + 1 : ℕ) : ℝ)))

lemma uniformRate_le_two (m : ℕ) (hm : 1 ≤ m) :
    (maxUniformSunflowerFreeSize m : ℝ) ^ ((1 : ℝ) / (m : ℝ)) ≤ 2 := by
  have hle : (maxUniformSunflowerFreeSize m : ℝ) ≤ (2 : ℝ) ^ m := by
    exact_mod_cast le_trans (maxUniform_le_maxSunflowerFreeSize m) (maxSunflowerFreeSize_le_two_pow m)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hm)
  calc (maxUniformSunflowerFreeSize m : ℝ) ^ ((1 : ℝ) / (m : ℝ))
      ≤ ((2 : ℝ) ^ m) ^ ((1 : ℝ) / (m : ℝ)) := by
        apply Real.rpow_le_rpow (by positivity) hle (by positivity)
    _ = 2 := by
        rw [← Real.rpow_natCast 2 m, ← Real.rpow_mul (by norm_num)]
        rw [mul_one_div_cancel (ne_of_gt hm_pos), Real.rpow_one]

lemma one_le_sunflowerFreeRate (n : ℕ) : 1 ≤ sunflowerFreeRate n := by
  unfold sunflowerFreeRate
  have h1 : (1 : ℝ) ≤ (maxSunflowerFreeSize n : ℝ) := by
    exact_mod_cast maxSunflowerFreeSize_pos n
  exact Real.one_le_rpow h1 (by positivity)

lemma uniformCapacitySup_bddAbove :
    BddAbove (Set.range fun k : ℕ =>
      (maxUniformSunflowerFreeSize (k + 1) : ℝ) ^ ((1 : ℝ) / ((k + 1 : ℕ) : ℝ))) := by
  refine ⟨2, ?_⟩
  rintro _ ⟨k, rfl⟩
  exact uniformRate_le_two (k + 1) (Nat.succ_le_succ (Nat.zero_le k))

lemma le_uniformCapacitySup (m : ℕ) (hm : 1 ≤ m) :
    (maxUniformSunflowerFreeSize m : ℝ) ^ ((1 : ℝ) / (m : ℝ)) ≤ uniformCapacitySup := by
  unfold uniformCapacitySup
  apply le_csSup uniformCapacitySup_bddAbove
  refine ⟨m - 1, ?_⟩
  have hm' : m - 1 + 1 = m := Nat.sub_add_cancel hm
  simp [hm']

lemma one_le_uniformCapacitySup : 1 ≤ uniformCapacitySup := by
  have h := le_uniformCapacitySup 1 (le_refl 1)
  have h1 : (1 : ℝ) ≤ (maxUniformSunflowerFreeSize 1 : ℝ) := by
    exact_mod_cast maxUniformSunflowerFreeSize_pos 1
  exact le_trans (Real.one_le_rpow h1 (by positivity)) h

lemma uniformCapacitySup_le_two : uniformCapacitySup ≤ 2 := by
  unfold uniformCapacitySup
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨k, rfl⟩
  exact uniformRate_le_two (k + 1) (Nat.succ_le_succ (Nat.zero_le k))

lemma maxUniformSunflowerFreeSize_pow_le (m k : ℕ) :
    (maxUniformSunflowerFreeSize m) ^ k ≤ maxUniformSunflowerFreeSize (k * m) := by
  induction k with
  | zero =>
    simpa using maxUniformSunflowerFreeSize_pos 0
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    calc (maxUniformSunflowerFreeSize m) ^ k * maxUniformSunflowerFreeSize m
        ≤ maxUniformSunflowerFreeSize (k * m) * maxUniformSunflowerFreeSize m :=
          Nat.mul_le_mul_right _ ih
      _ ≤ maxUniformSunflowerFreeSize (k * m + m) :=
          maxUniformSunflowerFreeSize_supermul (k * m) m

/-! ## Elementary Binomial Bounds and Fekete Convergence -/

lemma one_add_mul_le_pow {y : ℝ} (hy : 0 ≤ y) (n : ℕ) :
    1 + (n : ℝ) * y ≤ (1 + y) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ]
    have hmul : (1 + (n : ℝ) * y) * (1 + y) ≤ (1 + y) ^ n * (1 + y) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    have hnonneg : 0 ≤ (n : ℝ) * y ^ 2 := by positivity
    linarith

lemma nat_mul_sub_one_nonneg (n : ℕ) : (0 : ℝ) ≤ (n : ℝ) * ((n : ℝ) - 1) := by
  cases n with
  | zero => simp
  | succ k =>
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have h1 : ((k + 1 : ℕ) : ℝ) - 1 = (k : ℝ) := by push_cast; ring
    rw [h1]
    positivity

lemma one_add_quad_le_pow {y : ℝ} (hy : 0 ≤ y) (n : ℕ) :
    1 + (n : ℝ) * y + ((n : ℝ) * ((n : ℝ) - 1) / 2) * y ^ 2 ≤ (1 + y) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hcube : 0 ≤ ((n : ℝ) * ((n : ℝ) - 1) / 2) * (y * y * y) :=
      mul_nonneg (div_nonneg (nat_mul_sub_one_nonneg n) (by norm_num)) (by positivity)
    have hid :
        1 + ((n + 1 : ℕ) : ℝ) * y +
            (((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) - 1) / 2) * y ^ 2 +
          ((n : ℝ) * ((n : ℝ) - 1) / 2) * (y * y * y) =
        (1 + (n : ℝ) * y + ((n : ℝ) * ((n : ℝ) - 1) / 2) * y ^ 2) * (1 + y) := by
      push_cast; ring
    calc 1 + ((n + 1 : ℕ) : ℝ) * y +
            (((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) - 1) / 2) * y ^ 2
        ≤ (1 + (n : ℝ) * y + ((n : ℝ) * ((n : ℝ) - 1) / 2) * y ^ 2) * (1 + y) := by linarith
      _ ≤ (1 + y) ^ n * (1 + y) := mul_le_mul_of_nonneg_right ih (by linarith)
      _ = (1 + y) ^ (n + 1) := (pow_succ (1 + y) n).symm

lemma nat_succ_rpow_inv_le {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ n ≥ N, ((n + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / (n : ℝ)) ≤ 1 + δ := by
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / δ ^ 2 + 1)
  refine ⟨N + 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans (Nat.le_add_left 1 N) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hn_gt : 2 / δ ^ 2 + 1 < (n : ℝ) := by
    calc 2 / δ ^ 2 + 1 < (N : ℝ) := hN
      _ ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ N
      _ ≤ (n : ℝ) := by exact_mod_cast hn
  have hsub : 2 / δ ^ 2 ≤ (n : ℝ) - 1 := by linarith
  have hquad : (n : ℝ) ≤ ((n : ℝ) * ((n : ℝ) - 1) / 2) * δ ^ 2 := by
    have h1 : 2 ≤ ((n : ℝ) - 1) * δ ^ 2 := by
      have := mul_le_mul_of_nonneg_right hsub (sq_nonneg δ)
      rwa [div_mul_cancel₀ 2 (ne_of_gt (sq_pos_of_pos hδ))] at this
    have h2 : (n : ℝ) * 2 ≤ (n : ℝ) * (((n : ℝ) - 1) * δ ^ 2) :=
      mul_le_mul_of_nonneg_left h1 (le_of_lt hn_pos)
    linarith
  have hpow : ((n + 1 : ℕ) : ℝ) ≤ (1 + δ) ^ n := by
    have hq := one_add_quad_le_pow (le_of_lt hδ) n
    have hny : 0 ≤ (n : ℝ) * δ := by positivity
    push_cast
    linarith
  calc ((n + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / (n : ℝ))
      ≤ ((1 + δ) ^ n) ^ ((1 : ℝ) / (n : ℝ)) := by
        apply Real.rpow_le_rpow (by positivity) hpow (by positivity)
    _ = 1 + δ := by
        rw [← Real.rpow_natCast (1 + δ) n, ← Real.rpow_mul (by linarith)]
        rw [mul_one_div_cancel (ne_of_gt hn_pos), Real.rpow_one]

lemma const_rpow_inv_le {C δ : ℝ} (hC : 1 ≤ C) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ n ≥ N, C ^ ((1 : ℝ) / (n : ℝ)) ≤ 1 + δ := by
  obtain ⟨N, hN⟩ := exists_nat_gt (C / δ)
  refine ⟨N + 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans (Nat.le_add_left 1 N) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hn_gt : C / δ < (n : ℝ) := by
    calc C / δ < (N : ℝ) := hN
      _ ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ N
      _ ≤ (n : ℝ) := by exact_mod_cast hn
  have hC_le : C ≤ 1 + (n : ℝ) * δ := by
    have h1 : C < (n : ℝ) * δ := (div_lt_iff₀ hδ).mp hn_gt
    linarith
  have hpow : C ≤ (1 + δ) ^ n := le_trans hC_le (one_add_mul_le_pow (le_of_lt hδ) n)
  calc C ^ ((1 : ℝ) / (n : ℝ))
      ≤ ((1 + δ) ^ n) ^ ((1 : ℝ) / (n : ℝ)) := by
        apply Real.rpow_le_rpow (by linarith) hpow (by positivity)
    _ = 1 + δ := by
        rw [← Real.rpow_natCast (1 + δ) n, ← Real.rpow_mul (by linarith)]
        rw [mul_one_div_cancel (ne_of_gt hn_pos), Real.rpow_one]

theorem tendsto_sunflowerFreeRate_uniformCapacitySup :
    Tendsto sunflowerFreeRate atTop (nhds uniformCapacitySup) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := nat_succ_rpow_inv_le (show 0 < ε / 4 by linarith)
  have hUpper : ∀ n ≥ max 1 N₁, sunflowerFreeRate n < uniformCapacitySup + ε := by
    intro n hn
    have hn1 : 1 ≤ n := le_trans (le_max_left 1 N₁) hn
    have hnN₁ : N₁ ≤ n := le_trans (le_max_right 1 N₁) hn
    have hfn : (maxSunflowerFreeSize n : ℝ) ≤
        ((n + 1 : ℕ) : ℝ) * (maxUniformSunflowerFreeSize n : ℝ) := by
      exact_mod_cast maxSunflowerFreeSize_le_mul_uniform n
    have hrate : sunflowerFreeRate n ≤
        ((n + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / (n : ℝ)) *
          (maxUniformSunflowerFreeSize n : ℝ) ^ ((1 : ℝ) / (n : ℝ)) := by
      unfold sunflowerFreeRate
      calc (maxSunflowerFreeSize n : ℝ) ^ ((1 : ℝ) / (n : ℝ))
          ≤ (((n + 1 : ℕ) : ℝ) * (maxUniformSunflowerFreeSize n : ℝ)) ^ ((1 : ℝ) / (n : ℝ)) :=
            Real.rpow_le_rpow (by positivity) hfn (by positivity)
        _ = ((n + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / (n : ℝ)) *
              (maxUniformSunflowerFreeSize n : ℝ) ^ ((1 : ℝ) / (n : ℝ)) :=
            Real.mul_rpow (by positivity) (by positivity)
    have h1 : ((n + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / (n : ℝ)) ≤ 1 + ε / 4 := hN₁ n hnN₁
    have h2 : (maxUniformSunflowerFreeSize n : ℝ) ^ ((1 : ℝ) / (n : ℝ)) ≤ uniformCapacitySup :=
      le_uniformCapacitySup n hn1
    have hM2 : uniformCapacitySup ≤ 2 := uniformCapacitySup_le_two
    have hM1 : 1 ≤ uniformCapacitySup := one_le_uniformCapacitySup
    have hprod : ((n + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / (n : ℝ)) *
        (maxUniformSunflowerFreeSize n : ℝ) ^ ((1 : ℝ) / (n : ℝ)) ≤
        (1 + ε / 4) * uniformCapacitySup :=
      mul_le_mul h1 h2 (by positivity) (by linarith)
    nlinarith
  by_cases hMε : uniformCapacitySup - ε ≤ 0
  · refine ⟨max 1 N₁, fun n hn => ?_⟩
    rw [Real.dist_eq, abs_lt]
    refine ⟨?_, ?_⟩
    · have h1 : 1 ≤ sunflowerFreeRate n := one_le_sunflowerFreeRate n
      linarith
    · have := hUpper n hn
      linarith
  · have hMε' : 0 < uniformCapacitySup - ε := lt_of_not_ge hMε
    have hlt_sup : uniformCapacitySup - ε / 2 < uniformCapacitySup := by linarith
    obtain ⟨y, ⟨k₀, rfl⟩, hy⟩ := exists_lt_of_lt_csSup (Set.range_nonempty _) hlt_sup
    set m : ℕ := k₀ + 1
    have hm1 : 1 ≤ m := Nat.succ_le_succ (Nat.zero_le k₀)
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    set L : ℝ := (maxUniformSunflowerFreeSize m : ℝ) ^ ((1 : ℝ) / (m : ℝ))
    have hgm1 : (1 : ℝ) ≤ (maxUniformSunflowerFreeSize m : ℝ) := by
      exact_mod_cast maxUniformSunflowerFreeSize_pos m
    have hL1 : 1 ≤ L := Real.one_le_rpow hgm1 (by positivity)
    have hLm : L ^ m = (maxUniformSunflowerFreeSize m : ℝ) := by
      dsimp [L]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      rw [one_div_mul_cancel (ne_of_gt hm_pos), Real.rpow_one]
    set δ' : ℝ := ε / (2 * (uniformCapacitySup - ε))
    have hδ' : 0 < δ' := div_pos hε (by linarith)
    obtain ⟨N₂, hN₂⟩ := const_rpow_inv_le hgm1 hδ'
    refine ⟨max (max 1 N₁) (max m N₂), fun n hn => ?_⟩
    have hn_left : max 1 N₁ ≤ n := le_trans (le_max_left _ _) hn
    have hn_right : max m N₂ ≤ n := le_trans (le_max_right _ _) hn
    have hn1 : 1 ≤ n := le_trans (le_max_left 1 N₁) hn_left
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hnN₂ : N₂ ≤ n := le_trans (le_max_right m N₂) hn_right
    set q : ℕ := n / m
    have hdiv : n < (q + 1) * m := by
      have hmod : n % m < m := Nat.mod_lt n hm1
      have hdm : m * q + n % m = n := Nat.div_add_mod n m
      have hmc : m * q = q * m := mul_comm m q
      have ham : (q + 1) * m = q * m + m := by ring
      omega
    have hpow_le : L ^ n ≤ (maxSunflowerFreeSize n : ℝ) * (maxUniformSunflowerFreeSize m : ℝ) := by
      have h1 : L ^ n ≤ L ^ ((q + 1) * m) := pow_le_pow_right₀ hL1 (le_of_lt hdiv)
      have h2 : L ^ ((q + 1) * m) = (L ^ m) ^ (q + 1) := by
        rw [mul_comm (q + 1) m, pow_mul]
      have h3 : (maxUniformSunflowerFreeSize m) ^ q ≤ maxSunflowerFreeSize n := by
        calc (maxUniformSunflowerFreeSize m) ^ q
            ≤ maxUniformSunflowerFreeSize (q * m) := maxUniformSunflowerFreeSize_pow_le m q
          _ ≤ maxUniformSunflowerFreeSize n :=
              maxUniformSunflowerFreeSize_mono (by
                rw [mul_comm q m]
                exact Nat.mul_div_le n m)
          _ ≤ maxSunflowerFreeSize n := maxUniform_le_maxSunflowerFreeSize n
      have h3' : ((maxUniformSunflowerFreeSize m : ℝ) ^ q) ≤ (maxSunflowerFreeSize n : ℝ) := by
        exact_mod_cast h3
      rw [h2, hLm, pow_succ] at h1
      exact le_trans h1 (mul_le_mul_of_nonneg_right h3' (by positivity))
    have hL_le : L ≤ sunflowerFreeRate n *
        (maxUniformSunflowerFreeSize m : ℝ) ^ ((1 : ℝ) / (n : ℝ)) := by
      have hr := Real.rpow_le_rpow (by positivity) hpow_le (show 0 ≤ (1 : ℝ) / (n : ℝ) by positivity)
      have hLHS : (L ^ n) ^ ((1 : ℝ) / (n : ℝ)) = L := by
        rw [← Real.rpow_natCast L n, ← Real.rpow_mul (by linarith)]
        rw [mul_one_div_cancel (ne_of_gt hn_pos), Real.rpow_one]
      rw [hLHS, Real.mul_rpow (by positivity) (by positivity)] at hr
      exact hr
    have hgm_inv : (maxUniformSunflowerFreeSize m : ℝ) ^ ((1 : ℝ) / (n : ℝ)) ≤ 1 + δ' :=
      hN₂ n hnN₂
    have hL_le' : L ≤ sunflowerFreeRate n * (1 + δ') :=
      le_trans hL_le (mul_le_mul_of_nonneg_left hgm_inv (by
        have := one_le_sunflowerFreeRate n; linarith))
    have htarget : (uniformCapacitySup - ε) * (1 + δ') < L := by
      have hcalc : (uniformCapacitySup - ε) * (1 + δ') = uniformCapacitySup - ε / 2 := by
        dsimp [δ']
        have hne : uniformCapacitySup - ε ≠ 0 := ne_of_gt hMε'
        field_simp [hne]
        ring
      rw [hcalc]
      exact hy
    have hLower : uniformCapacitySup - ε < sunflowerFreeRate n := by
      have hlt : (uniformCapacitySup - ε) * (1 + δ') < sunflowerFreeRate n * (1 + δ') :=
        lt_of_lt_of_le htarget hL_le'
      exact lt_of_mul_lt_mul_right hlt (by linarith)
    have hUp := hUpper n hn_left
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩

theorem sunflowerFreeCapacity3_eq_uniformCapacitySup :
    sunflowerFreeCapacity3 = uniformCapacitySup :=
  tendsto_sunflowerFreeRate_uniformCapacitySup.limsup_eq

theorem tendsto_sunflowerFreeRate :
    Tendsto sunflowerFreeRate atTop (nhds sunflowerFreeCapacity3) := by
  rw [sunflowerFreeCapacity3_eq_uniformCapacitySup]
  exact tendsto_sunflowerFreeRate_uniformCapacitySup

lemma one_le_sunflowerFreeCapacity3 : 1 ≤ sunflowerFreeCapacity3 := by
  rw [sunflowerFreeCapacity3_eq_uniformCapacitySup]
  exact one_le_uniformCapacitySup

/-! ## 2×2 Symmetric Transfer-Matrix Chain Theorem -/

lemma mapFamily_filter_mem_card {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : α ↪ β) (ℱ : Finset (Finset α)) (x : α) :
    ((mapFamily e ℱ).filter (fun S => e x ∈ S)).card =
      (ℱ.filter (fun A => x ∈ A)).card := by
  have hEq : (mapFamily e ℱ).filter (fun S => e x ∈ S) =
      mapFamily e (ℱ.filter (fun A => x ∈ A)) := by
    ext S
    simp only [mapFamily, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨A, hA, rfl⟩, hx⟩
      exact ⟨A, ⟨hA, by simpa using hx⟩, rfl⟩
    · rintro ⟨A, ⟨hA, hx⟩, rfl⟩
      exact ⟨⟨A, hA, rfl⟩, by simpa using hx⟩
  rw [hEq, mapFamily_card]

lemma mapFamily_filter_not_mem_card {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : α ↪ β) (ℱ : Finset (Finset α)) (x : α) :
    ((mapFamily e ℱ).filter (fun S => e x ∉ S)).card =
      (ℱ.filter (fun A => x ∉ A)).card := by
  have hEq : (mapFamily e ℱ).filter (fun S => e x ∉ S) =
      mapFamily e (ℱ.filter (fun A => x ∉ A)) := by
    ext S
    simp only [mapFamily, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨A, hA, rfl⟩, hx⟩
      exact ⟨A, ⟨hA, by simpa using hx⟩, rfl⟩
    · rintro ⟨A, ⟨hA, hx⟩, rfl⟩
      exact ⟨⟨A, hA, rfl⟩, by simpa using hx⟩
  rw [hEq, mapFamily_card]

lemma card_subtype_ne_add_one {α : Type*} [Fintype α] [DecidableEq α] (a : α) :
    Fintype.card {x : α // x ≠ a} + 1 = Fintype.card α := by
  rw [Fintype.card_subtype]
  have h1 : (Finset.univ : Finset α).filter (fun x => x ≠ a) = Finset.univ.erase a := by
    ext x
    simp [Finset.mem_erase]
  rw [h1, Finset.card_erase_of_mem (Finset.mem_univ a)]
  have hpos : 1 ≤ Fintype.card α := Fintype.card_pos_iff.mpr ⟨a⟩
  exact Nat.sub_add_cancel hpos

lemma chain_eigenvector_pow_le_maxSunflowerFreeSize
    {β : Type*} [Fintype β] [DecidableEq β]
    {m A B C : ℕ} (hcard : Fintype.card β = m + 2)
    (𝒢 : Finset (Finset β)) (hV : IsValidFamily 𝒢)
    (p q : β) (hpq : p ≠ q)
    (hA01 : (𝒢.filter (fun S => p ∉ S ∧ q ∈ S)).card = A)
    (hA10 : (𝒢.filter (fun S => p ∈ S ∧ q ∉ S)).card = A)
    (hB00 : (𝒢.filter (fun S => p ∉ S ∧ q ∉ S)).card = B)
    (hC11 : (𝒢.filter (fun S => p ∈ S ∧ q ∈ S)).card = C)
    (hB : 1 ≤ B) (hC : 1 ≤ C) (t : ℕ) :
    ((A : ℝ) + Real.sqrt ((B : ℝ) * (C : ℝ))) ^ t ≤
      (maxSunflowerFreeSize (m * (t + 1) + 2) : ℝ) := by
  set v0 : ℝ := Real.sqrt (B : ℝ)
  set v1 : ℝ := Real.sqrt (C : ℝ)
  set lam : ℝ := (A : ℝ) + Real.sqrt ((B : ℝ) * (C : ℝ))
  set W0 : ℝ :=
    v0 * ((𝒢.filter (fun S => q ∈ S)).card : ℝ) +
    v1 * ((𝒢.filter (fun S => q ∉ S)).card : ℝ)
  have hv0_pos : 0 < v0 := Real.sqrt_pos.mpr (by exact_mod_cast hB)
  have hv1_pos : 0 < v1 := Real.sqrt_pos.mpr (by exact_mod_cast hC)
  have hv0_sq : v0 * v0 = (B : ℝ) := Real.mul_self_sqrt (by positivity)
  have hv1_sq : v1 * v1 = (C : ℝ) := Real.mul_self_sqrt (by positivity)
  have hsqrt_mul : v0 * v1 = Real.sqrt ((B : ℝ) * (C : ℝ)) :=
    (Real.sqrt_mul (by positivity) (C : ℝ)).symm
  have heig0 : (A : ℝ) * v0 + (B : ℝ) * v1 = lam * v0 := by
    calc (A : ℝ) * v0 + (B : ℝ) * v1
        = (A : ℝ) * v0 + (v0 * v0) * v1 := by rw [hv0_sq]
      _ = v0 * ((A : ℝ) + v0 * v1) := by ring
      _ = lam * v0 := by dsimp [lam]; rw [hsqrt_mul]; ring
  have heig1 : (C : ℝ) * v0 + (A : ℝ) * v1 = lam * v1 := by
    calc (C : ℝ) * v0 + (A : ℝ) * v1
        = (v1 * v1) * v0 + (A : ℝ) * v1 := by rw [hv1_sq]
      _ = v1 * ((A : ℝ) + v0 * v1) := by ring
      _ = lam * v1 := by dsimp [lam]; rw [hsqrt_mul]; ring
  have hIter : ∀ s : ℕ,
      ∃ (ℛ : Finset (Finset (Fin (m * (s + 1) + 2)))) (r : Fin (m * (s + 1) + 2)),
        IsValidFamily ℛ ∧
        v0 * ((ℛ.filter (fun S => r ∈ S)).card : ℝ) +
          v1 * ((ℛ.filter (fun S => r ∉ S)).card : ℝ) = W0 * lam ^ s := by
    intro s
    induction s with
    | zero =>
      have hcard0 : Fintype.card β = m * (0 + 1) + 2 := by simpa using hcard
      let e0 : β ≃ Fin (m * (0 + 1) + 2) := Fintype.equivOfCardEq (by simpa using hcard0)
      refine ⟨mapFamily e0.toEmbedding 𝒢, e0.toEmbedding q, mapFamily_isValid e0.toEmbedding hV, ?_⟩
      rw [mapFamily_filter_mem_card, mapFamily_filter_not_mem_card]
      dsimp [W0]
      ring
    | succ s ih =>
      rcases ih with ⟨ℛ, r, hVℛ, hW⟩
      let ℛ' := degkmGlue ℛ r 𝒢 p
      let q' : {y : β // y ≠ p} := ⟨q, hpq.symm⟩
      let r' : {x : Fin (m * (s + 1) + 2) // x ≠ r} ⊕ {y : β // y ≠ p} := Sum.inr q'
      have hcard_sum :
          Fintype.card ({x : Fin (m * (s + 1) + 2) // x ≠ r} ⊕ {y : β // y ≠ p}) =
            m * (s + 1 + 1) + 2 := by
        rw [Fintype.card_sum]
        have hc1 := card_subtype_ne_add_one r
        rw [Fintype.card_fin] at hc1
        have hc2 := card_subtype_ne_add_one p
        rw [hcard] at hc2
        have hmul_step : m * (s + 1 + 1) = m * (s + 1) + m := by ring
        omega
      let e' : ({x : Fin (m * (s + 1) + 2) // x ≠ r} ⊕ {y : β // y ≠ p}) ≃
          Fin (m * (s + 1 + 1) + 2) :=
        Fintype.equivOfCardEq (by simpa using hcard_sum)
      refine ⟨mapFamily e'.toEmbedding ℛ', e'.toEmbedding r',
        mapFamily_isValid e'.toEmbedding (degkmGlue_isValid hVℛ hV), ?_⟩
      rw [mapFamily_filter_mem_card, mapFamily_filter_not_mem_card]
      have hmem := degkmGlue_right_port_mem_card r 𝒢 p q' hVℛ.1
      have hnmem := degkmGlue_right_port_not_mem_card r 𝒢 p q' hVℛ.1
      change ((ℛ'.filter (fun S => r' ∈ S)).card) = _ at hmem
      change ((ℛ'.filter (fun S => r' ∉ S)).card) = _ at hnmem
      dsimp [q'] at hmem hnmem
      rw [hA01, hC11] at hmem
      rw [hB00, hA10] at hnmem
      rw [hmem, hnmem]
      push_cast
      set X1 : ℝ := ((ℛ.filter (fun S => r ∈ S)).card : ℝ)
      set X0 : ℝ := ((ℛ.filter (fun S => r ∉ S)).card : ℝ)
      calc v0 * (X1 * (A : ℝ) + X0 * (C : ℝ)) + v1 * (X1 * (B : ℝ) + X0 * (A : ℝ))
          = ((A : ℝ) * v0 + (B : ℝ) * v1) * X1 + ((C : ℝ) * v0 + (A : ℝ) * v1) * X0 := by ring
        _ = (lam * v0) * X1 + (lam * v1) * X0 := by rw [heig0, heig1]
        _ = (v0 * X1 + v1 * X0) * lam := by ring
        _ = (W0 * lam ^ s) * lam := by rw [hW]
        _ = W0 * lam ^ (s + 1) := by rw [pow_succ]; ring
  rcases hIter t with ⟨ℛ, r, hVℛ, hWt⟩
  have hq1 : 1 ≤ (𝒢.filter (fun S => q ∈ S)).card := by
    calc 1 ≤ C := hC
      _ = (𝒢.filter (fun S => p ∈ S ∧ q ∈ S)).card := hC11.symm
      _ ≤ (𝒢.filter (fun S => q ∈ S)).card :=
          Finset.card_le_card (fun S hS =>
            Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hS).1, (Finset.mem_filter.mp hS).2.2⟩)
  have hq0 : 1 ≤ (𝒢.filter (fun S => q ∉ S)).card := by
    calc 1 ≤ B := hB
      _ = (𝒢.filter (fun S => p ∉ S ∧ q ∉ S)).card := hB00.symm
      _ ≤ (𝒢.filter (fun S => q ∉ S)).card :=
          Finset.card_le_card (fun S hS =>
            Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hS).1, (Finset.mem_filter.mp hS).2.2⟩)
  have hW0_ge : v0 + v1 ≤ W0 := by
    dsimp [W0]
    have hq1' : (1 : ℝ) ≤ ((𝒢.filter (fun S => q ∈ S)).card : ℝ) := by exact_mod_cast hq1
    have hq0' : (1 : ℝ) ≤ ((𝒢.filter (fun S => q ∉ S)).card : ℝ) := by exact_mod_cast hq0
    nlinarith
  have hpart : (ℛ.filter (fun S => r ∈ S)).card + (ℛ.filter (fun S => r ∉ S)).card = ℛ.card := by
    have hdisj : Disjoint (ℛ.filter (fun S => r ∈ S)) (ℛ.filter (fun S => r ∉ S)) :=
      Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
    have hunion : ℛ.filter (fun S => r ∈ S) ∪ ℛ.filter (fun S => r ∉ S) = ℛ := by
      ext S
      simp only [Finset.mem_union, Finset.mem_filter]
      exact ⟨fun h => h.elim (·.1) (·.1), fun h => by
        by_cases hr : r ∈ S
        · exact Or.inl ⟨h, hr⟩
        · exact Or.inr ⟨h, hr⟩⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hWt_le : v0 * ((ℛ.filter (fun S => r ∈ S)).card : ℝ) +
      v1 * ((ℛ.filter (fun S => r ∉ S)).card : ℝ) ≤ (v0 + v1) * (ℛ.card : ℝ) := by
    have hpart' : ((ℛ.filter (fun S => r ∈ S)).card : ℝ) +
        ((ℛ.filter (fun S => r ∉ S)).card : ℝ) = (ℛ.card : ℝ) := by exact_mod_cast hpart
    have hX1_nn : (0 : ℝ) ≤ ((ℛ.filter (fun S => r ∈ S)).card : ℝ) := Nat.cast_nonneg _
    have hX0_nn : (0 : ℝ) ≤ ((ℛ.filter (fun S => r ∉ S)).card : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hlam_nn : 0 ≤ lam ^ t := by
    apply pow_nonneg
    dsimp [lam]
    positivity
  have hmul : (v0 + v1) * lam ^ t ≤ (v0 + v1) * (ℛ.card : ℝ) := by
    calc (v0 + v1) * lam ^ t
        ≤ W0 * lam ^ t := mul_le_mul_of_nonneg_right hW0_ge hlam_nn
      _ = v0 * ((ℛ.filter (fun S => r ∈ S)).card : ℝ) +
            v1 * ((ℛ.filter (fun S => r ∉ S)).card : ℝ) := hWt.symm
      _ ≤ (v0 + v1) * (ℛ.card : ℝ) := hWt_le
  have hcard_le : lam ^ t ≤ (ℛ.card : ℝ) :=
    le_of_mul_le_mul_left hmul (by linarith)
  have hmax : (ℛ.card : ℝ) ≤ (maxSunflowerFreeSize (m * (t + 1) + 2) : ℝ) := by
    exact_mod_cast le_maxSunflowerFreeSize ℛ hVℛ.2
  exact le_trans hcard_le hmax

/-- **2×2 Symmetric Transfer-Matrix Chain Bound**:
For any valid 2-ported family `(𝒢, p, q)` on `m + 2` points (`m ≥ 1`) with symmetric
opposite-port counts `N₀₁ = N₁₀ = A`, `N₀₀ = B ≥ 1`, `N₁₁ = C ≥ 1`, the Perron eigenvalue
`A + √(B C)` of the transfer matrix `[[A, B], [C, A]]` satisfies
`(A + √(B C))^{1/m} ≤ sunflowerFreeCapacity3`. -/
theorem chain_perron_lower_bound
    {β : Type*} [Fintype β] [DecidableEq β]
    {m A B C : ℕ} (hm : 1 ≤ m) (hcard : Fintype.card β = m + 2)
    (𝒢 : Finset (Finset β)) (hV : IsValidFamily 𝒢)
    (p q : β) (hpq : p ≠ q)
    (hA01 : (𝒢.filter (fun S => p ∉ S ∧ q ∈ S)).card = A)
    (hA10 : (𝒢.filter (fun S => p ∈ S ∧ q ∉ S)).card = A)
    (hB00 : (𝒢.filter (fun S => p ∉ S ∧ q ∉ S)).card = B)
    (hC11 : (𝒢.filter (fun S => p ∈ S ∧ q ∈ S)).card = C)
    (hB : 1 ≤ B) (hC : 1 ≤ C) :
    ((A : ℝ) + Real.sqrt ((B : ℝ) * (C : ℝ))) ^ ((1 : ℝ) / (m : ℝ)) ≤
      sunflowerFreeCapacity3 := by
  set lam : ℝ := (A : ℝ) + Real.sqrt ((B : ℝ) * (C : ℝ))
  set L : ℝ := lam ^ ((1 : ℝ) / (m : ℝ))
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hBC1 : (1 : ℝ) ≤ (B : ℝ) * (C : ℝ) := by
    have hB' : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
    have hC' : (1 : ℝ) ≤ (C : ℝ) := by exact_mod_cast hC
    nlinarith
  have hlam1 : 1 ≤ lam := by
    dsimp [lam]
    have hsq : 1 ≤ Real.sqrt ((B : ℝ) * (C : ℝ)) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt hBC1
    have hA' : (0 : ℝ) ≤ (A : ℝ) := Nat.cast_nonneg A
    linarith
  have hLm : L ^ m = lam := by
    dsimp [L]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    rw [one_div_mul_cancel (ne_of_gt hm_pos), Real.rpow_one]
  by_contra hlt_not
  have hlt : sunflowerFreeCapacity3 < L := lt_of_not_ge hlt_not
  set M : ℝ := sunflowerFreeCapacity3
  have hM1 : 1 ≤ M := one_le_sunflowerFreeCapacity3
  set ε : ℝ := (L - M) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  set U : ℝ := M + ε
  have hU1 : 1 ≤ U := by dsimp [U]; linarith
  have hUL : U < L := by dsimp [U, ε]; linarith
  have hUm_lt_lam : U ^ m < lam := by
    rw [← hLm]
    exact pow_lt_pow_left₀ hUL (by linarith) (Nat.ne_of_gt hm)
  have hUm_pos : 0 < U ^ m := pow_pos (by linarith) m
  set δ : ℝ := lam / U ^ m - 1
  have hδ : 0 < δ := by
    dsimp [δ]
    have : 1 < lam / U ^ m := (one_lt_div hUm_pos).mpr hUm_lt_lam
    linarith
  have htend := Metric.tendsto_atTop.mp tendsto_sunflowerFreeRate ε hε
  rcases htend with ⟨N₀, hN₀⟩
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (U ^ (m + 2) / δ)
  set t : ℕ := max N₀ (N₁ + 1)
  set nt : ℕ := m * (t + 1) + 2
  have hnt_ge : N₀ ≤ nt := by
    have ht0 : N₀ ≤ t := le_max_left _ _
    have hmt : t ≤ m * (t + 1) := by
      calc t ≤ 1 * (t + 1) := by omega
        _ ≤ m * (t + 1) := Nat.mul_le_mul_right (t + 1) hm
    dsimp [nt]
    omega
  have hnt_pos : (0 : ℝ) < (nt : ℝ) := by dsimp [nt]; positivity
  have hrate_lt : sunflowerFreeRate nt < U := by
    have hd := hN₀ nt hnt_ge
    rw [Real.dist_eq, abs_lt] at hd
    dsimp [U]
    linarith
  have hf_le_U : (maxSunflowerFreeSize nt : ℝ) ≤ U ^ nt := by
    have hr := Real.rpow_le_rpow (by
      have := one_le_sunflowerFreeRate nt; linarith) (le_of_lt hrate_lt) (Nat.cast_nonneg nt)
    have hLHS : (sunflowerFreeRate nt) ^ (nt : ℝ) = (maxSunflowerFreeSize nt : ℝ) := by
      unfold sunflowerFreeRate
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (ne_of_gt hnt_pos), Real.rpow_one]
    rw [hLHS, Real.rpow_natCast] at hr
    exact hr
  have hchain : lam ^ t ≤ U ^ nt :=
    le_trans (chain_eigenvector_pow_le_maxSunflowerFreeSize hcard 𝒢 hV p q hpq
      hA01 hA10 hB00 hC11 hB hC t) hf_le_U
  have hUnt : U ^ nt = (U ^ m) ^ t * U ^ (m + 2) := by
    dsimp [nt]
    have hEq : m * (t + 1) + 2 = m * t + (m + 2) := by ring
    rw [hEq, pow_add, pow_mul]
  rw [hUnt] at hchain
  have h1add : (1 + δ) ^ t ≤ U ^ (m + 2) := by
    have hEq : 1 + δ = lam / U ^ m := by dsimp [δ]; ring
    rw [hEq, div_pow]
    exact (div_le_iff₀' (pow_pos hUm_pos t)).mpr hchain
  have ht_gt : U ^ (m + 2) / δ < (t : ℝ) := by
    have ht1 : N₁ + 1 ≤ t := le_max_right _ _
    calc U ^ (m + 2) / δ < (N₁ : ℝ) := hN₁
      _ ≤ ((N₁ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ N₁
      _ ≤ (t : ℝ) := by exact_mod_cast ht1
  have hbern : U ^ (m + 2) < (1 + δ) ^ t := by
    have h1 : U ^ (m + 2) < (t : ℝ) * δ := (div_lt_iff₀ hδ).mp ht_gt
    have h2 := one_add_mul_le_pow (le_of_lt hδ) t
    linarith
  linarith

end TruthMines.SunflowerFreeCapacity
