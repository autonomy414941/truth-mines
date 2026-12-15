import TruthMines.UnconditionalPrimeGaps.HyperbolicBlockLargeSieve

/-!
# Divisor Moments, Boundary Strip L² Bounds, and Elementary Type I Character Bounds

Provides the three elementary analytic ingredients that turn `hyperbolic_bilinear_large_sieve`
and `vaughan_identity` into the unconditional large-moduli Bombieri–Vinogradov theorem:
1. Elementary divisor-power moment bounds:
   `∑_{k=1}^X τ(k)^r ≤ X * H(X)^(2^r)` and `H(X) ≤ 1 + log X`.
2. Boundary strip `L^2` bound `stripCoeff_l2_le` for the `L`-block hyperbolic split, showing
   `∑_{k=1}^X ‖stripCoeff k‖^2 ≤ sqrt(M₂ * (X * B / M₁^2 + 1)) * (A * B_val)^2 * sqrt(X * H(X)^256)`.
3. Elementary periodicity + Abel summation bound for non-principal Dirichlet characters:
   `‖∑_{m=1}^M (f m) * χ(m)‖ ≤ 2 * f M * q` for any monotone non-negative `f : ℕ → ℝ`.
-/

set_option autoImplicit false

open scoped BigOperators
open DirichletCharacter Classical

namespace TruthMines.UnconditionalPrimeGaps

/-! ### 1. Divisor submultiplicativity and divisor-power moments -/

/-- The divisor-counting function `τ(n) = (Nat.divisors n).card` is submultiplicative. -/
lemma card_divisors_mul_le (a b : ℕ) :
    (Nat.divisors (a * b)).card ≤ (Nat.divisors a).card * (Nat.divisors b).card := by
  by_cases ha : a = 0
  · subst ha; simp
  by_cases hb : b = 0
  · subst hb; simp
  have hsub : Nat.divisors (a * b) ⊆
      (Nat.divisors a ×ˢ Nat.divisors b).image (fun p => p.1 * p.2) := by
    intro d hd
    rw [Nat.mem_divisors] at hd
    rcases hd with ⟨hdab, _⟩
    set d₁ := Nat.gcd d a
    set d₂ := d / d₁
    have hd₁_dvd_d : d₁ ∣ d := Nat.gcd_dvd_left d a
    have hd₁_dvd_a : d₁ ∣ a := Nat.gcd_dvd_right d a
    have hd₁_pos : 0 < d₁ := Nat.gcd_pos_of_pos_right d (Nat.pos_of_ne_zero ha)
    have hprod : d₁ * d₂ = d := Nat.mul_div_cancel' hd₁_dvd_d
    have hd₂_dvd_b : d₂ ∣ b := by
      have hcop : Nat.Coprime d₂ (a / d₁) := by
        simpa [d₁, d₂] using Nat.coprime_div_gcd_div_gcd hd₁_pos
      have hdvd : d₂ ∣ (a / d₁) * b := by
        rcases hdab with ⟨c, hc⟩
        refine ⟨c, ?_⟩
        have h1 : d₁ * ((a / d₁) * b) = d₁ * (d₂ * c) := by
          calc d₁ * ((a / d₁) * b) = (d₁ * (a / d₁)) * b := by ring
            _ = a * b := by rw [Nat.mul_div_cancel' hd₁_dvd_a]
            _ = d * c := hc
            _ = (d₁ * d₂) * c := by rw [hprod]
            _ = d₁ * (d₂ * c) := by ring
        exact Nat.eq_of_mul_eq_mul_left hd₁_pos h1
      exact hcop.dvd_of_dvd_mul_left hdvd
    rw [Finset.mem_image]
    refine ⟨(d₁, d₂), Finset.mem_product.mpr ⟨?_, ?_⟩, hprod⟩
    · exact Nat.mem_divisors.mpr ⟨hd₁_dvd_a, ha⟩
    · exact Nat.mem_divisors.mpr ⟨hd₂_dvd_b, hb⟩
  calc (Nat.divisors (a * b)).card
      ≤ ((Nat.divisors a ×ˢ Nat.divisors b).image (fun p => p.1 * p.2)).card :=
        Finset.card_le_card hsub
    _ ≤ (Nat.divisors a ×ˢ Nat.divisors b).card := Finset.card_image_le
    _ = (Nat.divisors a).card * (Nat.divisors b).card := Finset.card_product _ _

/-- Harmonic sum `H(X) = ∑_{n=1}^X 1/n`. -/
noncomputable def harmonicSum (X : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 X, (1 : ℝ) / (n : ℝ)

lemma harmonicSum_nonneg (X : ℕ) : 0 ≤ harmonicSum X :=
  Finset.sum_nonneg fun _ _ => by positivity

/-- Elementary bound `H(X) ≤ 1 + log X` for all `X ≥ 1`. -/
lemma harmonicSum_le_one_add_log (X : ℕ) (hX : 1 ≤ X) :
    harmonicSum X ≤ 1 + Real.log (X : ℝ) := by
  induction X, hX using Nat.le_induction with
  | base =>
      simp [harmonicSum]
  | succ k hk ih =>
      unfold harmonicSum at ih ⊢
      have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k + 1)
      have hstep : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤
          Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
        have hpos : (0 : ℝ) < (k : ℝ) / ((k + 1 : ℕ) : ℝ) := div_pos hk_pos hk1_pos
        have hlog := Real.log_le_sub_one_of_pos hpos
        rw [Real.log_div hk_pos.ne' hk1_pos.ne'] at hlog
        have hsub : (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = -(1 / ((k + 1 : ℕ) : ℝ)) := by
          push_cast; field_simp [hk1_pos.ne']; ring
        linarith
      linarith

/-- Weighted divisor-power moment bound:
`∑_{d=1}^X τ(d)^r / d ≤ H(X)^(2^r)` for all `r, X : ℕ`. -/
lemma sum_divisors_pow_div_le (r X : ℕ) :
    (∑ d ∈ Finset.Icc 1 X, ((Nat.divisors d).card : ℝ) ^ r / (d : ℝ)) ≤
      (harmonicSum X) ^ (2 ^ r) := by
  induction r with
  | zero =>
      simp [harmonicSum]
  | succ r ih =>
      have hstep : (∑ d ∈ Finset.Icc 1 X, ((Nat.divisors d).card : ℝ) ^ (r + 1) / (d : ℝ)) ≤
          (∑ d ∈ Finset.Icc 1 X, ((Nat.divisors d).card : ℝ) ^ r / (d : ℝ)) ^ 2 := by
        have hrew : ∀ d ∈ Finset.Icc 1 X,
            ((Nat.divisors d).card : ℝ) ^ (r + 1) / (d : ℝ) ≤
            ∑ p ∈ Nat.divisorsAntidiagonal d,
              (((Nat.divisors p.1).card : ℝ) ^ r / (p.1 : ℝ)) *
              (((Nat.divisors p.2).card : ℝ) ^ r / (p.2 : ℝ)) := by
          intro d _
          have hcard_eq : (Nat.divisorsAntidiagonal d).card = (Nat.divisors d).card := by
            simpa using Nat.sum_divisorsAntidiagonal (n := d) (f := fun _ _ => (1 : ℕ))
          have hsplit : ((Nat.divisors d).card : ℝ) ^ (r + 1) / (d : ℝ) =
              ∑ _p ∈ Nat.divisorsAntidiagonal d, ((Nat.divisors d).card : ℝ) ^ r / (d : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, hcard_eq, ← mul_div_assoc, pow_succ']
          rw [hsplit]
          refine Finset.sum_le_sum fun p hp => ?_
          rw [Nat.mem_divisorsAntidiagonal] at hp
          rcases hp with ⟨hp_mul, _⟩
          have htau : ((Nat.divisors d).card : ℝ) ≤
              ((Nat.divisors p.1).card : ℝ) * ((Nat.divisors p.2).card : ℝ) := by
            rw [← hp_mul]
            exact_mod_cast card_divisors_mul_le p.1 p.2
          have hpow : ((Nat.divisors d).card : ℝ) ^ r ≤
              ((Nat.divisors p.1).card : ℝ) ^ r * ((Nat.divisors p.2).card : ℝ) ^ r := by
            rw [← mul_pow]
            exact pow_le_pow_left₀ (Nat.cast_nonneg _) htau r
          have hd_cast : (d : ℝ) = (p.1 : ℝ) * (p.2 : ℝ) := by exact_mod_cast hp_mul.symm
          rw [hd_cast]
          calc ((Nat.divisors d).card : ℝ) ^ r / ((p.1 : ℝ) * (p.2 : ℝ))
              ≤ (((Nat.divisors p.1).card : ℝ) ^ r * ((Nat.divisors p.2).card : ℝ) ^ r) /
                  ((p.1 : ℝ) * (p.2 : ℝ)) :=
                div_le_div_of_nonneg_right hpow (by positivity)
            _ = (((Nat.divisors p.1).card : ℝ) ^ r / (p.1 : ℝ)) *
                  (((Nat.divisors p.2).card : ℝ) ^ r / (p.2 : ℝ)) := by ring
        have hsum1 := Finset.sum_le_sum hrew
        have hsq : (∑ d ∈ Finset.Icc 1 X, ((Nat.divisors d).card : ℝ) ^ r / (d : ℝ)) ^ 2 =
            ∑ p ∈ (Finset.Icc 1 X) ×ˢ (Finset.Icc 1 X),
              (((Nat.divisors p.1).card : ℝ) ^ r / (p.1 : ℝ)) *
              (((Nat.divisors p.2).card : ℝ) ^ r / (p.2 : ℝ)) := by
          rw [sq, Finset.sum_product, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
        rw [hsq]
        have hdisj : ((Finset.Icc 1 X) : Set ℕ).PairwiseDisjoint
            (fun d => Nat.divisorsAntidiagonal d) := by
          intro d₁ _ d₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          rw [Nat.mem_divisorsAntidiagonal] at hp1 hp2
          exact hne (hp1.1.symm.trans hp2.1)
        rw [← Finset.sum_biUnion hdisj] at hsum1
        refine hsum1.trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity))
        intro p hp
        rw [Finset.mem_biUnion] at hp
        rcases hp with ⟨d, hd, hp_mem⟩
        rw [Finset.mem_Icc] at hd
        rw [Nat.mem_divisorsAntidiagonal] at hp_mem
        rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
        have hp1_pos : 1 ≤ p.1 := by
          rcases Nat.eq_zero_or_pos p.1 with h0 | hpos
          · rw [h0, zero_mul] at hp_mem; exact absurd hp_mem.1.symm hp_mem.2
          · exact hpos
        have hp2_pos : 1 ≤ p.2 := by
          rcases Nat.eq_zero_or_pos p.2 with h0 | hpos
          · rw [h0, mul_zero] at hp_mem; exact absurd hp_mem.1.symm hp_mem.2
          · exact hpos
        exact ⟨⟨hp1_pos, by nlinarith⟩, ⟨hp2_pos, by nlinarith⟩⟩
      calc (∑ d ∈ Finset.Icc 1 X, ((Nat.divisors d).card : ℝ) ^ (r + 1) / (d : ℝ))
          ≤ (∑ d ∈ Finset.Icc 1 X, ((Nat.divisors d).card : ℝ) ^ r / (d : ℝ)) ^ 2 := hstep
        _ ≤ ((harmonicSum X) ^ (2 ^ r)) ^ 2 :=
            pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) ih 2
        _ = (harmonicSum X) ^ (2 ^ (r + 1)) := by
            rw [← pow_mul, pow_succ]

/-- Unweighted divisor-power moment bound:
`∑_{k=1}^X τ(k)^r ≤ X * H(X)^(2^r)` for all `r, X : ℕ`. -/
lemma sum_divisors_pow_le (r X : ℕ) :
    (∑ k ∈ Finset.Icc 1 X, ((Nat.divisors k).card : ℝ) ^ r) ≤
      (X : ℝ) * (harmonicSum X) ^ (2 ^ r) := by
  have hle : (∑ k ∈ Finset.Icc 1 X, ((Nat.divisors k).card : ℝ) ^ r) ≤
      (X : ℝ) * (∑ k ∈ Finset.Icc 1 X, ((Nat.divisors k).card : ℝ) ^ r / (k : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    rw [Finset.mem_Icc] at hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hk_le : (k : ℝ) ≤ (X : ℝ) := by exact_mod_cast hk.2
    rw [mul_div_assoc', le_div_iff₀ hk_pos, mul_comm (X : ℝ)]
    exact mul_le_mul_of_nonneg_left hk_le (by positivity)
  exact hle.trans (mul_le_mul_of_nonneg_left (sum_divisors_pow_div_le r X) (Nat.cast_nonneg X))

/-! ### 2. Boundary strip support cardinality and L² bound -/

/-- Support of the boundary strip in `[1, X]`. -/
def stripSupport (M₁ M₂ N₁ N₂ X L : ℕ) : Finset ℕ :=
  (Finset.Icc 1 X).filter fun k =>
    ∃ j ∈ Finset.range L,
      ∃ m ∈ Finset.Icc (blockLo M₁ M₂ L j + 1) (blockHi M₁ M₂ L j),
        ∃ n ∈ Finset.Icc (N₁ + 1) (N₁ + N₂),
          blockNLim M₁ M₂ N₁ N₂ X L j < n ∧ m * n = k

lemma stripCoeff_eq_zero_of_not_mem_stripSupport (M₁ M₂ N₁ N₂ X L : ℕ)
    (a b : ℕ → ℂ) {k : ℕ} (hk : k ∈ Finset.Icc 1 X)
    (hnot : k ∉ stripSupport M₁ M₂ N₁ N₂ X L) :
    stripCoeff M₁ M₂ N₁ N₂ X L a b k = 0 := by
  unfold stripCoeff
  refine Finset.sum_eq_zero fun j hj => ?_
  refine Finset.sum_eq_zero fun m hm => ?_
  refine Finset.sum_eq_zero fun n hn => ?_
  rw [Finset.mem_filter] at hn
  exfalso
  apply hnot
  unfold stripSupport
  rw [Finset.mem_filter]
  exact ⟨hk, j, hj, m, hm, n, hn.1, hn.2.1, hn.2.2⟩

/-- Cardinality of the boundary strip support is `O(M₂ * (X * B / M₁^2 + 1))`. -/
lemma card_stripSupport_le (M₁ M₂ N₁ N₂ X L : ℕ) (hM₁ : 1 ≤ M₁) (hL : 1 ≤ L) :
    ((stripSupport M₁ M₂ N₁ N₂ X L).card : ℝ) ≤
      (M₂ : ℝ) * ((X : ℝ) * (blockWidth M₂ L : ℝ) / ((M₁ : ℝ) ^ 2) + 1) := by
  let S_jm : ℕ → ℕ → Finset ℕ := fun j m =>
    (Finset.Icc (X / blockHi M₁ M₂ L j + 1) (X / m)).image (fun n => m * n)
  have hsub : stripSupport M₁ M₂ N₁ N₂ X L ⊆
      (Finset.range L).biUnion fun j =>
        (Finset.Icc (blockLo M₁ M₂ L j + 1) (blockHi M₁ M₂ L j)).biUnion fun m => S_jm j m := by
    intro k hk
    unfold stripSupport at hk
    rw [Finset.mem_filter] at hk
    rcases hk with ⟨hkX, j, hj, m, hm, n, hn, hgt, hmul⟩
    rw [Finset.mem_Icc] at hkX hm hn
    rw [Finset.mem_biUnion]
    refine ⟨j, hj, Finset.mem_biUnion.mpr ⟨m, Finset.mem_Icc.mpr hm, ?_⟩⟩
    dsimp [S_jm]
    rw [Finset.mem_image]
    refine ⟨n, ?_, hmul⟩
    rw [Finset.mem_Icc]
    have hhi_pos : 0 < blockHi M₁ M₂ L j := by omega
    have hlim_eq : blockNLim M₁ M₂ N₁ N₂ X L j = min (N₁ + N₂) (X / blockHi M₁ M₂ L j) := by
      unfold blockNLim; simp [hhi_pos.ne']
    rw [hlim_eq] at hgt
    have hn_gt_div : X / blockHi M₁ M₂ L j < n := by
      by_contra hle
      push Not at hle
      have : min (N₁ + N₂) (X / blockHi M₁ M₂ L j) ≥ n := le_min hn.2 hle
      omega
    have hm_pos : 0 < m := by omega
    have hn_le_div : n ≤ X / m := (Nat.le_div_iff_mul_le hm_pos).mpr (by rw [mul_comm]; omega)
    exact ⟨by omega, hn_le_div⟩
  have hcard_nat : (stripSupport M₁ M₂ N₁ N₂ X L).card ≤
      ∑ j ∈ Finset.range L,
        ∑ m ∈ Finset.Icc (blockLo M₁ M₂ L j + 1) (blockHi M₁ M₂ L j),
          (X / m - X / blockHi M₁ M₂ L j) := by
    calc (stripSupport M₁ M₂ N₁ N₂ X L).card
        ≤ ((Finset.range L).biUnion fun j =>
            (Finset.Icc (blockLo M₁ M₂ L j + 1) (blockHi M₁ M₂ L j)).biUnion
              fun m => S_jm j m).card := Finset.card_le_card hsub
      _ ≤ ∑ j ∈ Finset.range L,
            ((Finset.Icc (blockLo M₁ M₂ L j + 1) (blockHi M₁ M₂ L j)).biUnion
              fun m => S_jm j m).card := Finset.card_biUnion_le
      _ ≤ ∑ j ∈ Finset.range L,
            ∑ m ∈ Finset.Icc (blockLo M₁ M₂ L j + 1) (blockHi M₁ M₂ L j), (S_jm j m).card :=
          Finset.sum_le_sum fun j _ => Finset.card_biUnion_le
      _ ≤ ∑ j ∈ Finset.range L,
            ∑ m ∈ Finset.Icc (blockLo M₁ M₂ L j + 1) (blockHi M₁ M₂ L j),
              (X / m - X / blockHi M₁ M₂ L j) := by
          refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun m _ => ?_
          calc (S_jm j m).card
              ≤ (Finset.Icc (X / blockHi M₁ M₂ L j + 1) (X / m)).card := Finset.card_image_le
            _ = X / m + 1 - (X / blockHi M₁ M₂ L j + 1) := Nat.card_Icc _ _
            _ = X / m - X / blockHi M₁ M₂ L j := by omega
  have hcard_R : ((stripSupport M₁ M₂ N₁ N₂ X L).card : ℝ) ≤
      ∑ j ∈ Finset.range L,
        ∑ m ∈ Finset.Icc (blockLo M₁ M₂ L j + 1) (blockHi M₁ M₂ L j),
          ((X / m - X / blockHi M₁ M₂ L j : ℕ) : ℝ) := by
    exact_mod_cast hcard_nat
  have hterm : ∀ j ∈ Finset.range L,
      ∀ m ∈ Finset.Icc (blockLo M₁ M₂ L j + 1) (blockHi M₁ M₂ L j),
        ((X / m - X / blockHi M₁ M₂ L j : ℕ) : ℝ) ≤
          (X : ℝ) * (blockWidth M₂ L : ℝ) / ((M₁ : ℝ) ^ 2) + 1 := by
    intro j _ m hm
    rw [Finset.mem_Icc] at hm
    have hM₁_le_lo : M₁ ≤ blockLo M₁ M₂ L j := by unfold blockLo; omega
    have hm_ge_M₁ : M₁ ≤ m := by omega
    have hhi_ge_M₁ : M₁ ≤ blockHi M₁ M₂ L j := by omega
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hhi_pos : (0 : ℝ) < (blockHi M₁ M₂ L j : ℝ) := by exact_mod_cast (by omega : 0 < blockHi M₁ M₂ L j)
    have hM₁_pos : (0 : ℝ) < (M₁ : ℝ) := by exact_mod_cast (by omega : 0 < M₁)
    have hdiv_le : ((X / m : ℕ) : ℝ) ≤ (X : ℝ) / (m : ℝ) := by
      rw [le_div_iff₀ hm_pos]
      exact_mod_cast Nat.div_mul_le_self X m
    have hdiv_ge : (X : ℝ) / (blockHi M₁ M₂ L j : ℝ) - 1 ≤ ((X / blockHi M₁ M₂ L j : ℕ) : ℝ) := by
      have h1 : X < (X / blockHi M₁ M₂ L j + 1) * blockHi M₁ M₂ L j := by
        have hpos : 0 < blockHi M₁ M₂ L j := by omega
        have := Nat.div_add_mod X (blockHi M₁ M₂ L j)
        have := Nat.mod_lt X hpos
        nlinarith
      have h1R : (X : ℝ) < (((X / blockHi M₁ M₂ L j : ℕ) : ℝ) + 1) * (blockHi M₁ M₂ L j : ℝ) := by
        exact_mod_cast h1
      have h2 := (div_lt_iff₀ hhi_pos).mpr h1R
      linarith
    have hmono : X / blockHi M₁ M₂ L j ≤ X / m := Nat.div_le_div_left hm.2 (by omega)
    have hcast_sub : ((X / m - X / blockHi M₁ M₂ L j : ℕ) : ℝ) =
        ((X / m : ℕ) : ℝ) - ((X / blockHi M₁ M₂ L j : ℕ) : ℝ) := Nat.cast_sub hmono
    rw [hcast_sub]
    have hdiff_le : (blockHi M₁ M₂ L j : ℝ) - (m : ℝ) ≤ (blockWidth M₂ L : ℝ) := by
      have hsub_nat : blockHi M₁ M₂ L j - m ≤ blockWidth M₂ L :=
        (Nat.sub_le_sub_left (by omega : blockLo M₁ M₂ L j ≤ m) _).trans
          (blockHi_sub_blockLo_le M₁ M₂ L j)
      have hcast : ((blockHi M₁ M₂ L j - m : ℕ) : ℝ) = (blockHi M₁ M₂ L j : ℝ) - (m : ℝ) :=
        Nat.cast_sub hm.2
      rw [← hcast]
      exact_mod_cast hsub_nat
    have hprod_ge : (M₁ : ℝ) ^ 2 ≤ (m : ℝ) * (blockHi M₁ M₂ L j : ℝ) := by
      have h1 : (M₁ : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge_M₁
      have h2 : (M₁ : ℝ) ≤ (blockHi M₁ M₂ L j : ℝ) := by exact_mod_cast hhi_ge_M₁
      nlinarith
    have hfrac : (X : ℝ) / (m : ℝ) - (X : ℝ) / (blockHi M₁ M₂ L j : ℝ) ≤
        (X : ℝ) * (blockWidth M₂ L : ℝ) / ((M₁ : ℝ) ^ 2) := by
      have heq : (X : ℝ) / (m : ℝ) - (X : ℝ) / (blockHi M₁ M₂ L j : ℝ) =
          (X : ℝ) * ((blockHi M₁ M₂ L j : ℝ) - (m : ℝ)) / ((m : ℝ) * (blockHi M₁ M₂ L j : ℝ)) := by
        field_simp [hm_pos.ne', hhi_pos.ne']
      rw [heq]
      calc (X : ℝ) * ((blockHi M₁ M₂ L j : ℝ) - (m : ℝ)) / ((m : ℝ) * (blockHi M₁ M₂ L j : ℝ))
          ≤ (X : ℝ) * (blockWidth M₂ L : ℝ) / ((m : ℝ) * (blockHi M₁ M₂ L j : ℝ)) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdiff_le (Nat.cast_nonneg X))
              (by positivity)
        _ ≤ (X : ℝ) * (blockWidth M₂ L : ℝ) / ((M₁ : ℝ) ^ 2) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hprod_ge
    linarith
  calc ((stripSupport M₁ M₂ N₁ N₂ X L).card : ℝ)
      ≤ ∑ j ∈ Finset.range L,
          ∑ m ∈ Finset.Icc (blockLo M₁ M₂ L j + 1) (blockHi M₁ M₂ L j),
            ((X / m - X / blockHi M₁ M₂ L j : ℕ) : ℝ) := hcard_R
    _ ≤ ∑ j ∈ Finset.range L,
          ∑ _m ∈ Finset.Icc (blockLo M₁ M₂ L j + 1) (blockHi M₁ M₂ L j),
            ((X : ℝ) * (blockWidth M₂ L : ℝ) / ((M₁ : ℝ) ^ 2) + 1) :=
        Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun m hm => hterm j hj m hm
    _ = ∑ _m ∈ Finset.Icc (M₁ + 1) (M₁ + M₂),
          ((X : ℝ) * (blockWidth M₂ L : ℝ) / ((M₁ : ℝ) ^ 2) + 1) :=
        (sum_Icc_eq_sum_blocks M₁ M₂ L hL _).symm
    _ = (M₂ : ℝ) * ((X : ℝ) * (blockWidth M₂ L : ℝ) / ((M₁ : ℝ) ^ 2) + 1) := by
        rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]
        have : M₁ + M₂ + 1 - (M₁ + 1) = M₂ := by omega
        rw [this]

/-- Pointwise divisor bound on `stripCoeff k` when `‖a m‖ ≤ A * τ(m)` and `‖b n‖ ≤ B`. -/
lemma norm_stripCoeff_le (M₁ M₂ N₁ N₂ X L : ℕ) (hL : 1 ≤ L)
    (a b : ℕ → ℂ) (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : ∀ m ∈ Finset.Icc (M₁ + 1) (M₁ + M₂), ‖a m‖ ≤ A * ((Nat.divisors m).card : ℝ))
    (hb : ∀ n ∈ Finset.Icc (N₁ + 1) (N₁ + N₂), ‖b n‖ ≤ B)
    {k : ℕ} (hk : 1 ≤ k) :
    ‖stripCoeff M₁ M₂ N₁ N₂ X L a b k‖ ≤ A * B * ((Nat.divisors k).card : ℝ) ^ 2 := by
  unfold stripCoeff
  have h1 : ‖∑ j ∈ Finset.range L,
      ∑ m ∈ Finset.Icc (blockLo M₁ M₂ L j + 1) (blockHi M₁ M₂ L j),
        ∑ n ∈ (Finset.Icc (N₁ + 1) (N₁ + N₂)).filter
            (fun n => blockNLim M₁ M₂ N₁ N₂ X L j < n ∧ m * n = k),
          a m * b n‖ ≤
      ∑ j ∈ Finset.range L,
        ∑ m ∈ Finset.Icc (blockLo M₁ M₂ L j + 1) (blockHi M₁ M₂ L j),
          if m ∣ k then A * B * ((Nat.divisors k).card : ℝ) else 0 := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm => ?_)
    have hm_in : m ∈ Finset.Icc (M₁ + 1) (M₁ + M₂) := by
      rw [Finset.mem_Icc] at hm ⊢
      unfold blockLo blockHi at hm
      omega
    have hm_pos : 0 < m := by rw [Finset.mem_Icc] at hm_in; omega
    by_cases hdvd : m ∣ k
    · rw [ite_eq_left_iff.mpr (fun h => absurd hdvd h)]
      refine (norm_sum_le _ _).trans ?_
      have hsub_single : (Finset.Icc (N₁ + 1) (N₁ + N₂)).filter
          (fun n => blockNLim M₁ M₂ N₁ N₂ X L j < n ∧ m * n = k) ⊆ {k / m} := by
        intro n hn
        rw [Finset.mem_filter] at hn
        rw [Finset.mem_singleton]
        exact (Nat.eq_div_of_mul_eq_right hm_pos.ne' hn.2.2)
      have hle_single : (∑ n ∈ (Finset.Icc (N₁ + 1) (N₁ + N₂)).filter
            (fun n => blockNLim M₁ M₂ N₁ N₂ X L j < n ∧ m * n = k), ‖a m * b n‖) ≤
          ∑ n ∈ (Finset.Icc (N₁ + 1) (N₁ + N₂)).filter
            (fun n => blockNLim M₁ M₂ N₁ N₂ X L j < n ∧ m * n = k),
            (A * B * ((Nat.divisors k).card : ℝ)) := by
        refine Finset.sum_le_sum fun n hn => ?_
        rw [Finset.mem_filter] at hn
        rw [norm_mul]
        have htau_le : ((Nat.divisors m).card : ℝ) ≤ ((Nat.divisors k).card : ℝ) := by
          exact_mod_cast Finset.card_le_card (Nat.divisors_subset_of_dvd (by omega) hdvd)
        calc ‖a m‖ * ‖b n‖
            ≤ (A * ((Nat.divisors m).card : ℝ)) * B :=
              mul_le_mul (ha m hm_in) (hb n hn.1) (norm_nonneg _) (by positivity)
          _ ≤ (A * ((Nat.divisors k).card : ℝ)) * B :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htau_le hA) hB
          _ = A * B * ((Nat.divisors k).card : ℝ) := by ring
      calc (∑ n ∈ (Finset.Icc (N₁ + 1) (N₁ + N₂)).filter
              (fun n => blockNLim M₁ M₂ N₁ N₂ X L j < n ∧ m * n = k), ‖a m * b n‖)
          ≤ ∑ _n ∈ (Finset.Icc (N₁ + 1) (N₁ + N₂)).filter
              (fun n => blockNLim M₁ M₂ N₁ N₂ X L j < n ∧ m * n = k),
              (A * B * ((Nat.divisors k).card : ℝ)) := hle_single
        _ ≤ ∑ _n ∈ ({k / m} : Finset ℕ), (A * B * ((Nat.divisors k).card : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_single (fun _ _ _ => by positivity)
        _ = A * B * ((Nat.divisors k).card : ℝ) := by simp
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hdvd)]
      have hempty : (Finset.Icc (N₁ + 1) (N₁ + N₂)).filter
          (fun n => blockNLim M₁ M₂ N₁ N₂ X L j < n ∧ m * n = k) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro n _ h
        exact hdvd ⟨n, h.2.symm⟩
      rw [hempty, Finset.sum_empty, norm_zero]
  rw [← sum_Icc_eq_sum_blocks M₁ M₂ L hL] at h1
  rw [← Finset.sum_filter] at h1
  have hsub_div : (Finset.Icc (M₁ + 1) (M₁ + M₂)).filter (fun m => m ∣ k) ⊆ Nat.divisors k := by
    intro m hm
    rw [Finset.mem_filter] at hm
    exact Nat.mem_divisors.mpr ⟨hm.2, by omega⟩
  calc ‖stripCoeff M₁ M₂ N₁ N₂ X L a b k‖
      ≤ ∑ _m ∈ (Finset.Icc (M₁ + 1) (M₁ + M₂)).filter (fun m => m ∣ k),
          (A * B * ((Nat.divisors k).card : ℝ)) := h1
    _ ≤ ∑ _m ∈ Nat.divisors k, (A * B * ((Nat.divisors k).card : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_div (fun _ _ _ => by positivity)
    _ = A * B * ((Nat.divisors k).card : ℝ) ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring

/-- **Boundary Strip `L^2` Bound**:
If `‖a m‖ ≤ A * τ(m)` and `‖b n‖ ≤ B`, then the `L^2` energy of `stripCoeff` over `[1, X]`
decays like `O(L^(-1/2))` times `X * H(X)^128`. -/
theorem stripCoeff_l2_le (M₁ M₂ N₁ N₂ X L : ℕ) (hM₁ : 1 ≤ M₁) (hL : 1 ≤ L)
    (a b : ℕ → ℂ) (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : ∀ m ∈ Finset.Icc (M₁ + 1) (M₁ + M₂), ‖a m‖ ≤ A * ((Nat.divisors m).card : ℝ))
    (hb : ∀ n ∈ Finset.Icc (N₁ + 1) (N₁ + N₂), ‖b n‖ ≤ B) :
    (∑ k ∈ Finset.Icc 1 X, ‖stripCoeff M₁ M₂ N₁ N₂ X L a b k‖ ^ 2) ≤
      Real.sqrt ((M₂ : ℝ) * ((X : ℝ) * (blockWidth M₂ L : ℝ) / ((M₁ : ℝ) ^ 2) + 1)) *
        ((A * B) ^ 2 * Real.sqrt ((X : ℝ) * (harmonicSum X) ^ 256)) := by
  have hrestrict : (∑ k ∈ Finset.Icc 1 X, ‖stripCoeff M₁ M₂ N₁ N₂ X L a b k‖ ^ 2) =
      ∑ k ∈ stripSupport M₁ M₂ N₁ N₂ X L, ‖stripCoeff M₁ M₂ N₁ N₂ X L a b k‖ ^ 2 := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun k hk hnot => ?_
    rw [stripCoeff_eq_zero_of_not_mem_stripSupport M₁ M₂ N₁ N₂ X L a b hk hnot, norm_zero, zero_pow two_ne_zero]
  rw [hrestrict]
  have hcs := weighted_cauchy_schwarz (stripSupport M₁ M₂ N₁ N₂ X L)
    (w := fun _ => (1 : ℝ)) (x := fun _ => (1 : ℝ))
    (y := fun k => ‖stripCoeff M₁ M₂ N₁ N₂ X L a b k‖ ^ 2)
    (fun _ _ => zero_le_one) (fun _ _ => zero_le_one) (fun _ _ => sq_nonneg _)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  have h4 : (∑ k ∈ stripSupport M₁ M₂ N₁ N₂ X L, (‖stripCoeff M₁ M₂ N₁ N₂ X L a b k‖ ^ 2) ^ 2) ≤
      (A * B) ^ 4 * ((X : ℝ) * (harmonicSum X) ^ 256) := by
    have hsub : (∑ k ∈ stripSupport M₁ M₂ N₁ N₂ X L, (‖stripCoeff M₁ M₂ N₁ N₂ X L a b k‖ ^ 2) ^ 2) ≤
        ∑ k ∈ Finset.Icc 1 X, (A * B) ^ 4 * ((Nat.divisors k).card : ℝ) ^ 8 := by
      calc (∑ k ∈ stripSupport M₁ M₂ N₁ N₂ X L, (‖stripCoeff M₁ M₂ N₁ N₂ X L a b k‖ ^ 2) ^ 2)
          ≤ ∑ k ∈ Finset.Icc 1 X, (‖stripCoeff M₁ M₂ N₁ N₂ X L a b k‖ ^ 2) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ => sq_nonneg _)
        _ ≤ ∑ k ∈ Finset.Icc 1 X, (A * B) ^ 4 * ((Nat.divisors k).card : ℝ) ^ 8 := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hpt := norm_stripCoeff_le M₁ M₂ N₁ N₂ X L hL a b A B hA hB ha hb (Finset.mem_Icc.mp hk).1
            have hpow : ‖stripCoeff M₁ M₂ N₁ N₂ X L a b k‖ ^ 4 ≤
                (A * B * ((Nat.divisors k).card : ℝ) ^ 2) ^ 4 :=
              pow_le_pow_left₀ (norm_nonneg _) hpt 4
            calc (‖stripCoeff M₁ M₂ N₁ N₂ X L a b k‖ ^ 2) ^ 2
                = ‖stripCoeff M₁ M₂ N₁ N₂ X L a b k‖ ^ 4 := by ring
              _ ≤ (A * B * ((Nat.divisors k).card : ℝ) ^ 2) ^ 4 := hpow
              _ = (A * B) ^ 4 * ((Nat.divisors k).card : ℝ) ^ 8 := by ring
    rw [← Finset.mul_sum] at hsub
    have hmom := sum_divisors_pow_le 8 X
    have h256 : (2 : ℕ) ^ 8 = 256 := by norm_num
    rw [h256] at hmom
    exact hsub.trans (mul_le_mul_of_nonneg_left hmom (by positivity))
  have hsqrt4 : Real.sqrt (∑ k ∈ stripSupport M₁ M₂ N₁ N₂ X L,
      (‖stripCoeff M₁ M₂ N₁ N₂ X L a b k‖ ^ 2) ^ 2) ≤
      (A * B) ^ 2 * Real.sqrt ((X : ℝ) * (harmonicSum X) ^ 256) := by
    calc Real.sqrt (∑ k ∈ stripSupport M₁ M₂ N₁ N₂ X L,
            (‖stripCoeff M₁ M₂ N₁ N₂ X L a b k‖ ^ 2) ^ 2)
        ≤ Real.sqrt ((A * B) ^ 4 * ((X : ℝ) * (harmonicSum X) ^ 256)) :=
          Real.sqrt_le_sqrt h4
      _ = Real.sqrt (((A * B) ^ 2) ^ 2 * ((X : ℝ) * (harmonicSum X) ^ 256)) := by ring_nf
      _ = (A * B) ^ 2 * Real.sqrt ((X : ℝ) * (harmonicSum X) ^ 256) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (sq_nonneg _)]
  exact hcs.trans (mul_le_mul (Real.sqrt_le_sqrt (card_stripSupport_le M₁ M₂ N₁ N₂ X L hM₁ hL))
    hsqrt4 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

/-! ### 3. Elementary periodicity and Abel summation bounds for non-principal characters -/

/-- Every value of a complex Dirichlet character has norm at most `1`. -/
lemma norm_dirichletChar_le_one {q : ℕ} (hq : 1 ≤ q) (χ : DirichletCharacter ℂ q) (x : ZMod q) :
    ‖χ x‖ ≤ 1 := by
  have : NeZero q := ⟨by omega⟩
  by_cases hx : IsUnit x
  · rcases hx with ⟨u, rfl⟩
    have hpow : χ (u : ZMod q) ^ Fintype.card (ZMod q)ˣ = 1 := by
      rw [← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one, map_one]
    have hnorm_pow : ‖χ (u : ZMod q)‖ ^ Fintype.card (ZMod q)ˣ = 1 := by
      rw [← norm_pow, hpow, norm_one]
    have hcard_pos : 0 < Fintype.card (ZMod q)ˣ := Fintype.card_pos
    have h1 : ‖χ (u : ZMod q)‖ = 1 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hlt' : ‖χ (u : ZMod q)‖ ^ Fintype.card (ZMod q)ˣ < 1 ^ Fintype.card (ZMod q)ˣ :=
          pow_lt_pow_left₀ hlt (norm_nonneg _) hcard_pos.ne'
        rw [hnorm_pow, one_pow] at hlt'
        exact lt_irrefl 1 hlt'
      · have hgt' : (1 : ℝ) ^ Fintype.card (ZMod q)ˣ < ‖χ (u : ZMod q)‖ ^ Fintype.card (ZMod q)ˣ :=
          pow_lt_pow_left₀ hgt zero_le_one hcard_pos.ne'
        rw [hnorm_pow, one_pow] at hgt'
        exact lt_irrefl 1 hgt'
    exact h1.le
  · rw [MulChar.map_nonunit _ hx, norm_zero]
    exact zero_le_one

/-- A non-principal Dirichlet character mod `q ≥ 1` has zero sum over `ZMod q`. -/
lemma sum_dirichletChar_eq_zero_of_ne_one {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    (∑ x : ZMod q, χ x) = 0 := by
  have hex : ∃ u : (ZMod q)ˣ, χ (u : ZMod q) ≠ 1 := by
    by_contra hall
    push Not at hall
    apply hχ
    ext u
    rw [hall u, MulChar.one_apply (Units.isUnit u)]
  rcases hex with ⟨u, hu⟩
  have hshift : χ (u : ZMod q) * (∑ x : ZMod q, χ x) = ∑ x : ZMod q, χ x := by
    rw [Finset.mul_sum]
    simp_rw [← map_mul]
    exact Fintype.sum_equiv (MulAction.toPerm u) _ _ (fun _ => rfl)
  have hsub : (χ (u : ZMod q) - 1) * (∑ x : ZMod q, χ x) = 0 := by
    linear_combination hshift
  exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hu)

/-- Any partial sum `∑_{m=1}^M χ(m)` of a non-principal Dirichlet character mod `q ≥ 1`
has norm at most `q`. -/
lemma norm_sum_Icc_dirichletChar_le {q : ℕ} (hq : 1 ≤ q)
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (M : ℕ) :
    ‖∑ m ∈ Finset.Icc 1 M, χ (m : ZMod q)‖ ≤ (q : ℝ) := by
  have : NeZero q := ⟨by omega⟩
  have hblock : ∀ k : ℕ, (∑ m ∈ Finset.Icc (k * q + 1) (k * q + q), χ (m : ZMod q)) = 0 := by
    intro k
    have hbij : (∑ m ∈ Finset.Icc (k * q + 1) (k * q + q), χ (m : ZMod q)) =
        ∑ r ∈ Finset.range q, χ (((k * q + 1 + r : ℕ) : ZMod q)) := by
      refine Finset.sum_bij (fun m _ => m - (k * q + 1)) ?_ ?_ ?_ ?_
      · intro m hm; rw [Finset.mem_Icc] at hm; rw [Finset.mem_range]; omega
      · intro m₁ hm₁ m₂ hm₂ heq; rw [Finset.mem_Icc] at hm₁ hm₂; omega
      · intro r hr; rw [Finset.mem_range] at hr
        refine ⟨k * q + 1 + r, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro m hm; rw [Finset.mem_Icc] at hm
        have hm_eq : m = k * q + 1 + (m - (k * q + 1)) := by omega
        conv_lhs => rw [hm_eq]
    rw [hbij]
    have hshift : (∑ r ∈ Finset.range q, χ (((k * q + 1 + r : ℕ) : ZMod q))) =
        ∑ x : ZMod q, χ x := by
      have h1 : (∑ r ∈ Finset.range q, χ (((k * q + 1 + r : ℕ) : ZMod q))) =
          ∑ r : Fin q, χ (((k * q + 1 + (r : ℕ) : ℕ) : ZMod q)) :=
        (Fin.sum_univ_eq_sum_range (fun r => χ (((k * q + 1 + r : ℕ) : ZMod q))) q).symm
      rw [h1]
      refine Fintype.sum_equiv
        ((ZMod.finEquiv q).toEquiv.trans (Equiv.addLeft ((k * q + 1 : ℕ) : ZMod q))) _ _ ?_
      intro r
      simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add, Nat.cast_one]
      change χ (1 + ((r : ℕ) : ZMod q)) = χ (1 + (ZMod.finEquiv q) r)
      congr 2
      cases q with
      | zero => exact absurd rfl (NeZero.ne 0)
      | succ m =>
          exact ZMod.natCast_zmod_val (ZMod.finEquiv (m + 1) r)
    rw [hshift]
    exact sum_dirichletChar_eq_zero_of_ne_one χ hχ
  have hfull : ∀ t : ℕ, (∑ m ∈ Finset.Icc 1 (t * q), χ (m : ZMod q)) = 0 := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
        have hdisj : Disjoint (Finset.Icc 1 (t * q)) (Finset.Icc (t * q + 1) (t * q + q)) := by
          rw [Finset.disjoint_left]; intro m hm1 hm2
          rw [Finset.mem_Icc] at hm1 hm2; omega
        have hunion : Finset.Icc 1 ((t + 1) * q) =
            Finset.Icc 1 (t * q) ∪ Finset.Icc (t * q + 1) (t * q + q) := by
          ext m; simp only [Finset.mem_Icc, Finset.mem_union]
          have : (t + 1) * q = t * q + q := by ring
          omega
        rw [hunion, Finset.sum_union hdisj, ih, hblock t, add_zero]
  set t := M / q
  have hle : t * q ≤ M := by
    have := Nat.div_mul_le_self M q; simpa [t, mul_comm] using this
  have hlt : M - t * q < q := by
    have h1 := Nat.div_add_mod M q
    have h2 := Nat.mod_lt M (by omega : 0 < q)
    have : t * q + M % q = M := by simpa [t, mul_comm] using h1
    omega
  have hdisj : Disjoint (Finset.Icc 1 (t * q)) (Finset.Icc (t * q + 1) M) := by
    rw [Finset.disjoint_left]; intro m hm1 hm2
    rw [Finset.mem_Icc] at hm1 hm2; omega
  have hunion : Finset.Icc 1 M = Finset.Icc 1 (t * q) ∪ Finset.Icc (t * q + 1) M := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  rw [hunion, Finset.sum_union hdisj, hfull t, zero_add]
  calc ‖∑ m ∈ Finset.Icc (t * q + 1) M, χ (m : ZMod q)‖
      ≤ ∑ m ∈ Finset.Icc (t * q + 1) M, ‖χ (m : ZMod q)‖ := norm_sum_le _ _
    _ ≤ ∑ _m ∈ Finset.Icc (t * q + 1) M, (1 : ℝ) :=
        Finset.sum_le_sum fun m _ => norm_dirichletChar_le_one hq χ _
    _ = ((Finset.Icc (t * q + 1) M).card : ℝ) := by simp
    _ ≤ (q : ℝ) := by
        rw [Nat.card_Icc]
        exact_mod_cast (by omega : M + 1 - (t * q + 1) ≤ q)

/-- Elementary Abel summation bound for any monotone non-negative weight `f : ℕ → ℝ`
twisted by a non-principal Dirichlet character `χ` mod `q ≥ 1`. -/
theorem norm_sum_Icc_monotone_mul_dirichletChar_le {q : ℕ} (hq : 1 ≤ q)
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (f : ℕ → ℝ)
    (hf_nn : ∀ n, 0 ≤ f n) (hf_mono : Monotone f) (M : ℕ) :
    ‖∑ m ∈ Finset.Icc 1 M, (f m : ℂ) * χ (m : ZMod q)‖ ≤ 2 * f M * (q : ℝ) := by
  by_cases hM : M = 0
  · subst hM; simp; exact mul_nonneg (mul_nonneg zero_le_two (hf_nn 0)) (Nat.cast_nonneg q)
  let S : ℕ → ℂ := fun k => ∑ m ∈ Finset.Icc 1 k, χ (m : ZMod q)
  have habel : (∑ m ∈ Finset.Icc 1 M, (f m : ℂ) * χ (m : ZMod q)) =
      (f M : ℂ) * S M - ∑ m ∈ Finset.Icc 1 (M - 1), ((f (m + 1) - f m : ℝ) : ℂ) * S m := by
    induction M with
    | zero => exact absurd rfl hM
    | succ k ih =>
        by_cases hk : k = 0
        · subst hk; simp [S]
        · have ih' := ih hk
          have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
            ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hsplit2 : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
            ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hk_not : k ∉ Finset.Icc 1 (k - 1) := by simp; omega
          have hS_succ : S (k + 1) = S k + χ ((k + 1 : ℕ) : ZMod q) := by
            dsimp [S]; rw [hsplit, Finset.sum_insert (by simp)]; ring
          rw [hsplit, Finset.sum_insert (by simp), ih', Nat.add_sub_cancel,
            hsplit2, Finset.sum_insert hk_not, hS_succ]
          push_cast
          ring
  rw [habel]
  have hS_le : ∀ k : ℕ, ‖S k‖ ≤ (q : ℝ) := fun k => norm_sum_Icc_dirichletChar_le hq χ hχ k
  have hdiff_sum : (∑ m ∈ Finset.Icc 1 (M - 1), (f (m + 1) - f m)) = f M - f 1 := by
    have hrec : ∀ t : ℕ, 1 ≤ t → (∑ m ∈ Finset.Icc 1 (t - 1), (f (m + 1) - f m)) = f t - f 1 := by
      intro t ht
      induction t, ht using Nat.le_induction with
      | base => simp
      | succ k hk ih =>
          rw [Nat.add_sub_cancel]
          have hsplit : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
            ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hk_not : k ∉ Finset.Icc 1 (k - 1) := by simp; omega
          rw [hsplit, Finset.sum_insert hk_not, ih]
          ring
    exact hrec M (by omega)
  calc ‖(f M : ℂ) * S M - ∑ m ∈ Finset.Icc 1 (M - 1), ((f (m + 1) - f m : ℝ) : ℂ) * S m‖
      ≤ ‖(f M : ℂ) * S M‖ +
          ‖∑ m ∈ Finset.Icc 1 (M - 1), ((f (m + 1) - f m : ℝ) : ℂ) * S m‖ := norm_sub_le _ _
    _ ≤ f M * (q : ℝ) +
          ∑ m ∈ Finset.Icc 1 (M - 1), (f (m + 1) - f m) * (q : ℝ) := by
        refine add_le_add ?_ ?_
        · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hf_nn M)]
          exact mul_le_mul_of_nonneg_left (hS_le M) (hf_nn M)
        · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
          have hdiff_nn : 0 ≤ f (m + 1) - f m := sub_nonneg.mpr (hf_mono (Nat.le_succ m))
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hdiff_nn]
          exact mul_le_mul_of_nonneg_left (hS_le m) hdiff_nn
    _ = f M * (q : ℝ) + (f M - f 1) * (q : ℝ) := by
        rw [← Finset.sum_mul, hdiff_sum]
    _ ≤ 2 * f M * (q : ℝ) := by
        have := hf_nn 1
        nlinarith [Nat.cast_nonneg (α := ℝ) q]

end TruthMines.UnconditionalPrimeGaps
