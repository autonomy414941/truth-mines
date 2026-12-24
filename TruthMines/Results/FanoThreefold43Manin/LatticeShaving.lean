module

public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import TruthMines.Results.FanoThreefold43Manin.PolyaVinogradov

/-!
# Boundary Shavings and Möbius Truncation for Smooth Fano Threefold No. 4-3

This module reduces the open torsor point count `(openTriplesFinset B).card` (`B ≥ exp 32`)
up to `O(B (log B)² (log log B)²)` to `2` times the truncated Möbius congruence sum
`∑_{e = 1}^{4 ⌊B⌋} ∑_{k = 1}^{⌊(log B)²⁰⌋} μ(k) · #(mainCongruenceTriples B e k)` on the shaved
folded domain `Z > ⌊32 (log B)¹⁶⁰⌋`, `X > ⌊32 (log B)¹⁰⁰⌋`, `Y > ⌊(log B)²⁰⌋ X`,
`|F₁(x, y)| > ⌊(log B)²⁰⌋ e`.
-/

open Finset
open scoped Classical

@[expose] public noncomputable section

namespace TruthMines.Results.FanoThreefold43Manin

/-! ### Section 1: Shaving Cutoffs, Main Congruence Domain, and General `τ(n)^m` Bound -/

/-- Small-`z` slab cutoff `⌊32 (log B)¹⁶⁰⌋₊`. -/
def Z_cut (B : ℝ) : ℕ :=
  Nat.floor (32 * (Real.log B) ^ 160)

/-- Small-`x` cutoff `⌊32 (log B)¹⁰⁰⌋₊`. -/
def X_cut (B : ℝ) : ℕ :=
  Nat.floor (32 * (Real.log B) ^ 100)

/-- Near-diagonal `Y / X` shaving ratio `⌊(log B)⁶⁰⌋₊`. -/
def K_diag (B : ℝ) : ℕ :=
  Nat.floor ((Real.log B) ^ 60)

/-- Small normalized `|F₁(x, y)| / e` cutoff `⌊(log B)⁶⁰⌋₊`. -/
def K_w (B : ℝ) : ℕ :=
  Nat.floor ((Real.log B) ^ 60)

/-- Möbius `k = gcd(F₁, F₂) / e` truncation cutoff `⌊(log B)²⁰⌋₊`. -/
def K_mob (B : ℝ) : ℕ :=
  Nat.floor ((Real.log B) ^ 20)

/-- Unnormalized torsor anticanonical height numerator
`‖x‖_∞ · ‖y‖_∞ · ‖z‖_∞ · max(|F₁(x, y)| · ‖z‖_∞, |F₂(x, y, z)|)`. -/
def chartHeightNumer (x y z : ℤ × ℤ) : ℕ :=
  MaxNorm2 x * MaxNorm2 y * MaxNorm2 z *
    max ((F1Int x y).natAbs * MaxNorm2 z) (F2Int x y z).natAbs

lemma chartHeightNumer_eq_gcd_mul (x y z : ℤ × ℤ) :
    chartHeightNumer x y z =
      Int.gcd (F1Int x y) (F2Int x y z) * chartHeightNat x y z :=
  (Nat.mul_div_cancel' (gcd_F1Int_F2Int_dvd_chartHeightNumer x y z)).symm

/-- Symmetry-folded shaved main open-triple set (`X < K_diag B * X < Y`). -/
def mainShavedTriples (B : ℝ) : Finset ((ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ)) :=
  (openTriplesFinset B).filter fun t =>
    Z_cut B < MaxNorm2 t.2.2 ∧
    X_cut B < MaxNorm2 t.1 ∧
    K_diag B * MaxNorm2 t.1 < MaxNorm2 t.2.1 ∧
    K_w B * Int.gcd (F1Int t.1 t.2.1) (F2Int t.1 t.2.1 t.2.2) < (F1Int t.1 t.2.1).natAbs

/-- Möbius-expanded congruence triple set at torsor scale `e` and divisor multiple `e * k`. -/
def mainCongruenceTriples (B : ℝ) (e k : ℕ) : Finset ((ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ)) :=
  (openTriplesFinset B).filter fun t =>
    Z_cut B < MaxNorm2 t.2.2 ∧
    X_cut B < MaxNorm2 t.1 ∧
    K_diag B * MaxNorm2 t.1 < MaxNorm2 t.2.1 ∧
    K_w B * e < (F1Int t.1 t.2.1).natAbs ∧
    chartHeightNumer t.1 t.2.1 t.2.2 ≤ e * Nat.floor B ∧
    (e * k) ∣ Int.gcd (F1Int t.1 t.2.1) (F2Int t.1 t.2.1 t.2.2)

private lemma nat_prod_primeFactors_pow_local {n : ℕ} (hn : n ≠ 0) :
    (∏ p ∈ n.primeFactors, p ^ (n.factorization p)) = n := by
  simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn

private lemma card_divisors_mul_coprime_local {a b : ℕ} (h : Nat.Coprime a b) :
    (a * b).divisors.card = a.divisors.card * b.divisors.card := by
  simpa using h.card_divisors_mul

/-- For every exponent `m ≥ 1`, there exists `C ≥ 1` such that `(τ(n))^m ≤ C · n` for all `n ≥ 1`. -/
lemma exists_divisors_pow_le_real (m : ℕ) (hm : 1 ≤ m) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → ((n.divisors.card : ℝ) ^ m) ≤ C * (n : ℝ) := by
  have hu : ∀ u : ℕ, u + 1 ≤ 2 ^ u := by
    intro u; induction u with
    | zero => norm_num
    | succ u ih => rw [pow_succ]; omega
  have hk_large : ∀ k : ℕ, 4 * m ^ 2 ≤ k → (k + 1) ^ m ≤ 2 ^ k := by
    intro k hk
    let q := k / (2 * m)
    have h2m_pos : 0 < 2 * m := by omega
    have hq_ge : 2 * m ≤ q := by
      dsimp [q]
      rw [Nat.le_div_iff_mul_le h2m_pos]
      nlinarith
    have hk_lt : k < 2 * m * (q + 1) := by
      dsimp [q]; have := Nat.lt_div_mul_add (a := k) h2m_pos; linarith
    have hk1_le : k + 1 ≤ (q + 1) * (q + 1) := by
      have h1 : k + 1 ≤ 2 * m * (q + 1) := by omega
      have h2 : 2 * m * (q + 1) ≤ (q + 1) * (q + 1) :=
        Nat.mul_le_mul_right (q + 1) (by omega)
      exact h1.trans h2
    have hqq_pow : (q + 1) * (q + 1) ≤ 2 ^ (2 * q) := by
      calc (q + 1) * (q + 1) ≤ 2 ^ q * 2 ^ q := Nat.mul_le_mul (hu q) (hu q)
        _ = 2 ^ (2 * q) := by rw [← pow_add, two_mul]
    have h2qm_le : 2 * q * m ≤ k := by
      have : 2 * m * q ≤ k := Nat.mul_div_le k (2 * m)
      linarith
    calc (k + 1) ^ m ≤ (2 ^ (2 * q)) ^ m := Nat.pow_le_pow_left (hk1_le.trans hqq_pow) m
      _ = 2 ^ (2 * q * m) := by rw [← pow_mul]
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) h2qm_le
  let P_small : Finset ℕ := (Finset.range (2 ^ m)).filter Nat.Prime
  let bVal : ℝ := ((4 * m ^ 2 : ℕ) : ℝ) ^ m
  have hb_ge1 : (1 : ℝ) ≤ bVal := by
    dsimp [bVal]
    have h4 : (1 : ℝ) ≤ ((4 * m ^ 2 : ℕ) : ℝ) := by
      have : 1 ≤ 4 * m ^ 2 := by nlinarith
      exact_mod_cast this
    exact one_le_pow₀ h4
  let C_val : ℝ := bVal ^ P_small.card
  refine ⟨C_val, one_le_pow₀ hb_ge1, ?_⟩
  intro n hn
  have hn0 : n ≠ 0 := by omega
  have hprod_n : (∏ p ∈ n.primeFactors, p ^ (n.factorization p)) = n :=
    nat_prod_primeFactors_pow_local hn0
  have hdiv_prod : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) →
      (∏ p ∈ S, p ^ (n.factorization p)).divisors.card =
        ∏ p ∈ S, (n.factorization p + 1) := by
    intro S hS
    induction S using Finset.cons_induction with
    | empty => simp
    | cons q s hq ih =>
      have hq_pr : q.Prime := hS q (Finset.mem_cons_self q s)
      have hs_pr : ∀ p ∈ s, p.Prime := fun p hp => hS p (Finset.mem_cons_of_mem hp)
      have hcop : Nat.Coprime (q ^ (n.factorization q)) (∏ p ∈ s, p ^ (n.factorization p)) :=
        Nat.Coprime.prod_right fun p hp =>
          Nat.Coprime.pow _ _ (hq_pr.coprime_iff_not_dvd.mpr fun hdv =>
            hq (((Nat.prime_dvd_prime_iff_eq hq_pr (hs_pr p hp)).mp hdv) ▸ hp))
      rw [Finset.prod_cons, Finset.prod_cons, card_divisors_mul_coprime_local hcop,
        ih hs_pr, Nat.divisors_prime_pow hq_pr, Finset.card_map, Finset.card_range]
  have hcard_eq : n.divisors.card = ∏ p ∈ n.primeFactors, (n.factorization p + 1) := by
    have h := hdiv_prod n.primeFactors fun p hp => Nat.prime_of_mem_primeFactors hp
    rwa [hprod_n] at h
  let cFactor (p : ℕ) : ℝ := if p < 2 ^ m then bVal else 1
  have hpp_bound : ∀ p ∈ n.primeFactors,
      (((n.factorization p + 1 : ℕ) : ℝ) ^ m) ≤
        cFactor p * ((p ^ (n.factorization p) : ℕ) : ℝ) := by
    intro p hp
    have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp
    set k := n.factorization p
    by_cases hlt : p < 2 ^ m
    · dsimp [cFactor]; simp only [hlt, ↓reduceIte]
      rcases lt_or_ge k (4 * m ^ 2) with hk1 | hk2
      · have h1 : (((k + 1 : ℕ) : ℝ) ^ m) ≤ bVal := by
          dsimp [bVal]
          have : ((k + 1 : ℕ) : ℝ) ≤ ((4 * m ^ 2 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : k + 1 ≤ 4 * m ^ 2)
          exact pow_le_pow_left₀ (Nat.cast_nonneg _) this m
        have h2 : (1 : ℝ) ≤ ((p ^ k : ℕ) : ℝ) := by
          exact_mod_cast Nat.one_le_pow k p hp_pr.pos
        calc (((k + 1 : ℕ) : ℝ) ^ m) ≤ bVal * 1 := by linarith
          _ ≤ bVal * ((p ^ k : ℕ) : ℝ) :=
              mul_le_mul_of_nonneg_left h2 (zero_le_one.trans hb_ge1)
      · have h1 : (k + 1) ^ m ≤ p ^ k :=
          (hk_large k hk2).trans (Nat.pow_le_pow_left hp_pr.two_le k)
        have h1r : (((k + 1 : ℕ) : ℝ) ^ m) ≤ ((p ^ k : ℕ) : ℝ) := by exact_mod_cast h1
        calc (((k + 1 : ℕ) : ℝ) ^ m) ≤ 1 * ((p ^ k : ℕ) : ℝ) := by linarith
          _ ≤ bVal * ((p ^ k : ℕ) : ℝ) := mul_le_mul_of_nonneg_right hb_ge1 (Nat.cast_nonneg _)
    · dsimp [cFactor]; simp only [hlt, ↓reduceIte, one_mul]
      have hge : 2 ^ m ≤ p := not_lt.mp hlt
      have hnat : (k + 1) ^ m ≤ p ^ k := by
        calc (k + 1) ^ m ≤ (2 ^ k) ^ m := Nat.pow_le_pow_left (hu k) m
          _ = (2 ^ m) ^ k := by rw [← pow_mul, mul_comm, pow_mul]
          _ ≤ p ^ k := Nat.pow_le_pow_left hge k
      exact_mod_cast hnat
  have hprod_le :
      (∏ p ∈ n.primeFactors, (((n.factorization p + 1 : ℕ) : ℝ) ^ m)) ≤
        (∏ p ∈ n.primeFactors, cFactor p) *
          (∏ p ∈ n.primeFactors, ((p ^ (n.factorization p) : ℕ) : ℝ)) := by
    rw [← Finset.prod_mul_distrib]
    suffices haux : ∀ S : Finset ℕ, S ⊆ n.primeFactors →
        0 ≤ (∏ p ∈ S, (((n.factorization p + 1 : ℕ) : ℝ) ^ m)) ∧
        (∏ p ∈ S, (((n.factorization p + 1 : ℕ) : ℝ) ^ m)) ≤
          ∏ p ∈ S, (cFactor p * ((p ^ (n.factorization p) : ℕ) : ℝ)) from
      (haux n.primeFactors Finset.Subset.rfl).2
    intro S hS
    induction S using Finset.cons_induction with
    | empty => simp
    | cons q s hq ih =>
      rw [Finset.prod_cons, Finset.prod_cons]
      have h1 := hpp_bound q (hS (Finset.mem_cons_self q s))
      obtain ⟨hs_nn, h2⟩ := ih fun p hp => hS (Finset.mem_cons_of_mem hp)
      have hq_nn : (0 : ℝ) ≤ (((n.factorization q + 1 : ℕ) : ℝ) ^ m) :=
        pow_nonneg (Nat.cast_nonneg _) m
      exact ⟨mul_nonneg hq_nn hs_nn, mul_le_mul h1 h2 hs_nn (hq_nn.trans h1)⟩
  have hc_sub : (∏ p ∈ n.primeFactors, cFactor p) ≤ C_val := by
    let S₁ := n.primeFactors.filter (fun p => p < 2 ^ m)
    let S₂ := n.primeFactors.filter (fun p => ¬ p < 2 ^ m)
    have hunion : n.primeFactors = S₁ ∪ S₂ := by
      ext p; simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter]
      by_cases h : p < 2 ^ m
      · exact ⟨fun hp => Or.inl ⟨hp, h⟩, fun h' => h'.elim And.left And.left⟩
      · exact ⟨fun hp => Or.inr ⟨hp, h⟩, fun h' => h'.elim And.left And.left⟩
    have hdisj : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]; intro p h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    rw [hunion, Finset.prod_union hdisj]
    have hS₂_one : (∏ p ∈ S₂, cFactor p) = 1 :=
      Finset.prod_eq_one fun p hp => by
        have hnlt := (Finset.mem_filter.mp hp).2
        dsimp [cFactor]; simp only [hnlt, ↓reduceIte]
    rw [hS₂_one, mul_one]
    have hS₁_eq : (∏ p ∈ S₁, cFactor p) = bVal ^ S₁.card := by
      calc (∏ p ∈ S₁, cFactor p) = ∏ _p ∈ S₁, bVal :=
            Finset.prod_congr rfl fun p hp => by
              have hlt := (Finset.mem_filter.mp hp).2
              dsimp [cFactor]; simp only [hlt, ↓reduceIte]
        _ = bVal ^ S₁.card := Finset.prod_const bVal
    rw [hS₁_eq]
    have hsub_P : S₁ ⊆ P_small := by
      intro p hp
      obtain ⟨hpf, hlt⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, Nat.prime_of_mem_primeFactors hpf⟩
    exact pow_le_pow_right₀ hb_ge1 (Finset.card_le_card hsub_P)
  have hcast_lhs : ((n.divisors.card : ℝ) ^ m) =
      ∏ p ∈ n.primeFactors, (((n.factorization p + 1 : ℕ) : ℝ) ^ m) := by
    rw [hcard_eq, Nat.cast_prod, Finset.prod_pow]
  have hcast_rhs : (∏ p ∈ n.primeFactors, ((p ^ (n.factorization p) : ℕ) : ℝ)) = (n : ℝ) := by
    rw [← Nat.cast_prod, hprod_n]
  rw [hcast_lhs]
  rw [hcast_rhs] at hprod_le
  exact hprod_le.trans (mul_le_mul_of_nonneg_right hc_sub (Nat.cast_nonneg n))

private def divisorsPow700Const : ℝ :=
  (exists_divisors_pow_le_real 700 (by omega)).choose

private lemma divisorsPow700Const_ge_one : 1 ≤ divisorsPow700Const :=
  (exists_divisors_pow_le_real 700 (by omega)).choose_spec.1

private lemma divisors_card_pow700_le {n : ℕ} (hn : 1 ≤ n) :
    ((n.divisors.card : ℝ) ^ 700) ≤ divisorsPow700Const * (n : ℝ) :=
  (exists_divisors_pow_le_real 700 (by omega)).choose_spec.2 n hn

/-! ### Section 2: Extended Small-`z` Slab (`MaxNorm2 z ≤ Z_cut B = ⌊32 (log B)¹⁶⁰⌋₊`) -/

private lemma small_x_yFiberFolded_z160_le
    {B L LL : ℝ} {B_nat : ℕ} {z x : ℤ × ℤ}
    (hL_ge32 : 32 ≤ L) (hLL_le_2sqrtL : LL ≤ 2 * Real.sqrt L)
    (hlog2_le1 : Real.log 2 ≤ 1) (hLL_eq : Real.log L = LL)
    (hBnat_le : (B_nat : ℝ) ≤ B) (hBnat_pos : 1 ≤ B_nat)
    (hz_can : IsCanon2 z) (hx_can : IsCanon2 x) (hnsq : ¬ IsSquare (z.1 * z.2))
    (hZ_le : (MaxNorm2 z : ℝ) ≤ 32 * L ^ 160) (hX_le : (MaxNorm2 x : ℝ) ≤ L ^ 90) :
    ((yFiberFolded x z B_nat).card : ℝ) ≤
      (160000 * divisorsPow700Const * B * L ^ 2) *
        ((1 : ℝ) / ((MaxNorm2 x : ℝ) ^ 2)) * ((1 : ℝ) / ((MaxNorm2 z : ℝ) ^ 2)) := by
  have hL_pos : 0 < L := by linarith
  have hsx : sQuad z x ≠ 0 := sQuad_ne_zero_of_not_isSquare hx_can.ne_zero hnsq
  have hS1 : 1 ≤ (sQuad z x).natAbs := Int.natAbs_pos.mpr hsx
  have hS_le_nat : (sQuad z x).natAbs ≤ 2 * (MaxNorm2 x) ^ 2 * MaxNorm2 z := by
    unfold sQuad
    have hx1 : x.1.natAbs ≤ MaxNorm2 x := le_max_left _ _
    have hx2 : x.2.natAbs ≤ MaxNorm2 x := le_max_right _ _
    have hz1 : z.1.natAbs ≤ MaxNorm2 z := le_max_left _ _
    have hz2 : z.2.natAbs ≤ MaxNorm2 z := le_max_right _ _
    calc (z.2 * x.1 ^ 2 - z.1 * x.2 ^ 2).natAbs
        ≤ (z.2 * x.1 ^ 2).natAbs + (z.1 * x.2 ^ 2).natAbs := Int.natAbs_sub_le _ _
      _ = z.2.natAbs * x.1.natAbs ^ 2 + z.1.natAbs * x.2.natAbs ^ 2 := by
          simp [Int.natAbs_mul, Int.natAbs_pow]
      _ ≤ MaxNorm2 z * (MaxNorm2 x) ^ 2 + MaxNorm2 z * (MaxNorm2 x) ^ 2 :=
          Nat.add_le_add (Nat.mul_le_mul hz2 (Nat.pow_le_pow_left hx1 2))
            (Nat.mul_le_mul hz1 (Nat.pow_le_pow_left hx2 2))
      _ = 2 * (MaxNorm2 x) ^ 2 * MaxNorm2 z := by ring
  have hS_le_L350 : ((sQuad z x).natAbs : ℝ) ≤ 64 * L ^ 350 := by
    have h1 : ((sQuad z x).natAbs : ℝ) ≤ 2 * (MaxNorm2 x : ℝ) ^ 2 * (MaxNorm2 z : ℝ) := by
      exact_mod_cast hS_le_nat
    have h2 : 2 * (MaxNorm2 x : ℝ) ^ 2 * (MaxNorm2 z : ℝ) ≤
        2 * (L ^ 90) ^ 2 * (32 * L ^ 160) := by
      have hx2 : (MaxNorm2 x : ℝ) ^ 2 ≤ (L ^ 90) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hX_le 2
      exact mul_le_mul (by linarith) hZ_le (Nat.cast_nonneg _) (by positivity)
    have h3 : 2 * (L ^ 90) ^ 2 * (32 * L ^ 160) ≤ 64 * L ^ 350 := by
      have hpow : L ^ 340 ≤ L ^ 350 :=
        pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ L) (by omega)
      linarith [show 2 * (L ^ 90) ^ 2 * (32 * L ^ 160) = 64 * L ^ 340 by ring]
    exact h1.trans (h2.trans h3)
  have htau_le : (((sQuad z x).natAbs.divisors.card : ℝ)) ≤
      2 * divisorsPow700Const * Real.sqrt L := by
    have hp700 := divisors_card_pow700_le hS1
    have hC1 : 1 ≤ divisorsPow700Const := divisorsPow700Const_ge_one
    have hbase_nn : 0 ≤ 2 * divisorsPow700Const * Real.sqrt L := by positivity
    have hpow_le : (((sQuad z x).natAbs.divisors.card : ℝ) ^ 700) ≤
        (2 * divisorsPow700Const * Real.sqrt L) ^ 700 := by
      have h64_le : (64 : ℝ) ≤ (2 : ℝ) ^ 700 := by
        have h64 : (64 : ℝ) = (2 : ℝ) ^ 6 := by norm_num
        rw [h64]; exact pow_le_pow_right₀ (by norm_num) (by omega)
      have hC_pow : divisorsPow700Const ≤ divisorsPow700Const ^ 700 := by
        simpa using pow_le_pow_right₀ hC1 (by omega : 1 ≤ 700)
      have hc_pow : 64 * divisorsPow700Const ≤ (2 * divisorsPow700Const) ^ 700 := by
        rw [mul_pow]
        exact mul_le_mul h64_le hC_pow (by linarith) (by positivity)
      have hL_pow : (Real.sqrt L) ^ 700 = L ^ 350 := by
        have h2 : (Real.sqrt L) ^ 700 = ((Real.sqrt L) ^ 2) ^ 350 := by
          rw [← pow_mul]
        rw [h2, Real.sq_sqrt hL_pos.le]
      calc (((sQuad z x).natAbs.divisors.card : ℝ) ^ 700)
          ≤ divisorsPow700Const * (64 * L ^ 350) :=
            hp700.trans (mul_le_mul_of_nonneg_left hS_le_L350 (by linarith))
        _ = (64 * divisorsPow700Const) * L ^ 350 := by ring
        _ ≤ ((2 * divisorsPow700Const) ^ 700) * (Real.sqrt L) ^ 700 := by
            rw [hL_pow]; exact mul_le_mul_of_nonneg_right hc_pow (by positivity)
        _ = (2 * divisorsPow700Const * Real.sqrt L) ^ 700 := by rw [← mul_pow]
    exact le_of_pow_le_pow_left₀ (by omega : 700 ≠ 0) hbase_nn hpow_le
  have hlog_fac :
      1 + Real.log (max ((4 * (MaxNorm2 x : ℝ) ^ 2 * (MaxNorm2 z : ℝ)) /
        ((sQuad z x).natAbs : ℝ)) 1) ≤ 2000 * L * Real.sqrt L := by
    have hS_ge1 : (1 : ℝ) ≤ ((sQuad z x).natAbs : ℝ) := by exact_mod_cast hS1
    have hmax_le : max ((4 * (MaxNorm2 x : ℝ) ^ 2 * (MaxNorm2 z : ℝ)) /
        ((sQuad z x).natAbs : ℝ)) 1 ≤ 128 * L ^ 340 := by
      refine max_le ?_ (by
        have : (1 : ℝ) ≤ L ^ 340 := one_le_pow₀ (by linarith)
        linarith)
      calc (4 * (MaxNorm2 x : ℝ) ^ 2 * (MaxNorm2 z : ℝ)) / ((sQuad z x).natAbs : ℝ)
          ≤ (4 * (MaxNorm2 x : ℝ) ^ 2 * (MaxNorm2 z : ℝ)) / 1 :=
            div_le_div_of_nonneg_left (by positivity) zero_lt_one hS_ge1
        _ ≤ 4 * (L ^ 90) ^ 2 * (32 * L ^ 160) := by
            rw [div_one]
            have hx2 : (MaxNorm2 x : ℝ) ^ 2 ≤ (L ^ 90) ^ 2 :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) hX_le 2
            exact mul_le_mul (by linarith) hZ_le (Nat.cast_nonneg _) (by positivity)
        _ = 128 * L ^ 340 := by ring
    have hLL_ge1 : 1 ≤ LL := by
      rw [← hLL_eq, Real.le_log_iff_exp_le hL_pos]
      linarith [exp_one_lt_three]
    have hlog128 : Real.log 128 ≤ 7 := by
      have h128 : (128 : ℝ) = (2 : ℝ) ^ 7 := by norm_num
      rw [h128, Real.log_pow]; push_cast; linarith
    have hlog340 : 1 + Real.log (128 * L ^ 340) ≤ 1000 * LL := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, hLL_eq]
      push_cast; linarith
    calc 1 + Real.log (max ((4 * (MaxNorm2 x : ℝ) ^ 2 * (MaxNorm2 z : ℝ)) /
            ((sQuad z x).natAbs : ℝ)) 1)
        ≤ 1 + Real.log (128 * L ^ 340) :=
          add_le_add_right
            (Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) hmax_le) 1
      _ ≤ 1000 * LL := hlog340
      _ ≤ 1000 * (2 * Real.sqrt L) := mul_le_mul_of_nonneg_left hLL_le_2sqrtL (by norm_num)
      _ = (2000 * Real.sqrt L) * 1 := by ring
      _ ≤ (2000 * Real.sqrt L) * L := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 2000 * L * Real.sqrt L := by ring
  have hfib := card_y_fiber_folded_le hx_can hz_can hsx hBnat_pos
  have hB_pos : 0 < B := lt_of_lt_of_le (by exact_mod_cast hBnat_pos) hBnat_le
  calc ((yFiberFolded x z B_nat).card : ℝ)
      ≤ 40 * (2 * divisorsPow700Const * Real.sqrt L) *
          (B / ((MaxNorm2 x : ℝ) ^ 2 * (MaxNorm2 z : ℝ) ^ 2)) *
          (2000 * L * Real.sqrt L) := by
        have hB_div : (B_nat : ℝ) / ((MaxNorm2 x : ℝ) ^ 2 * (MaxNorm2 z : ℝ) ^ 2) ≤
            B / ((MaxNorm2 x : ℝ) ^ 2 * (MaxNorm2 z : ℝ) ^ 2) :=
          div_le_div_of_nonneg_right hBnat_le (by positivity)
        have h1 : 40 * (((sQuad z x).natAbs.divisors.card : ℝ)) ≤
            40 * (2 * divisorsPow700Const * Real.sqrt L) :=
          mul_le_mul_of_nonneg_left htau_le (by norm_num)
        have h2 := mul_le_mul h1 hB_div (by positivity)
          (by have := divisorsPow700Const_ge_one; positivity)
        exact hfib.trans (mul_le_mul h2 hlog_fac
          (add_nonneg zero_le_one (Real.log_nonneg (le_max_right _ _)))
          (by have := divisorsPow700Const_ge_one; positivity))
    _ = (160000 * divisorsPow700Const * B * (L * (Real.sqrt L ^ 2))) *
          ((1 : ℝ) / ((MaxNorm2 x : ℝ) ^ 2)) * ((1 : ℝ) / ((MaxNorm2 z : ℝ) ^ 2)) := by
        ring
    _ = (160000 * divisorsPow700Const * B * L ^ 2) *
          ((1 : ℝ) / ((MaxNorm2 x : ℝ) ^ 2)) * ((1 : ℝ) / ((MaxNorm2 z : ℝ) ^ 2)) := by
        rw [Real.sq_sqrt hL_pos.le]; ring

private lemma large_x_per_z_yFiberFolded_z160_sum_le
    {B L LL : ℝ} {B_nat X_sm : ℕ} {z : ℤ × ℤ}
    (hB_pos : 0 < B) (hL_ge32 : 32 ≤ L) (hLL_ge2 : 2 ≤ LL)
    (hlog2_le1 : Real.log 2 ≤ 1)
    (hL_eq : Real.log B = L) (hLL_eq : Real.log L = LL)
    (hBnat_le : (B_nat : ℝ) ≤ B) (hBnat_pos : 1 ≤ B_nat)
    (hXsm_half : (L ^ 90) / 2 ≤ (X_sm : ℝ))
    (hz_can : IsCanon2 z) (hnsq : ¬ IsSquare (z.1 * z.2))
    (hZ_le : (MaxNorm2 z : ℝ) ≤ 32 * L ^ 160) :
    (∑ x ∈ (intBox2 B_nat).filter
        (fun x => IsCanon2 x ∧ X_sm < MaxNorm2 x ∧ MaxNorm2 x * MaxNorm2 z ≤ B_nat),
      ((yFiberFolded x z B_nat).card : ℝ)) ≤
      (7852032000 * B * L ^ 2 * LL) * (badDivZ z / ((MaxNorm2 z : ℝ) ^ 2)) +
      (21626880 * B) * ((1 : ℝ) / ((MaxNorm2 z : ℝ) ^ 2)) := by
  have hL_pos : 0 < L := by linarith
  have hLL_pos : 0 < LL := by linarith
  have hz1_ne : z.1 ≠ 0 := fun h0 => hnsq ⟨0, by simp [h0]⟩
  have hz2_ne : z.2 ≠ 0 := fun h0 => hnsq ⟨0, by simp [h0]⟩
  let Z := MaxNorm2 z
  have hZ1 : 1 ≤ Z := hz_can.maxNorm2_pos
  have hZ_ne : (Z : ℝ) ≠ 0 := by
    have : (0 : ℝ) < (Z : ℝ) := by exact_mod_cast hZ1
    exact this.ne'
  have hlog4_le2 : Real.log 4 ≤ 2 := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
    rw [h4, Real.log_pow]; push_cast; linarith
  have hlog8_le3 : Real.log 8 ≤ 3 := by
    have h8 : (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
    rw [h8, Real.log_pow]; push_cast; linarith
  let M_X : ℕ := Nat.floor (2 * Real.log (B_nat : ℝ)) + 2
  have hMX_le : (M_X : ℝ) ≤ 3 * L := by
    have hfl : (Nat.floor (2 * Real.log (B_nat : ℝ)) : ℝ) ≤ 2 * Real.log (B_nat : ℝ) :=
      Nat.floor_le (mul_nonneg (by norm_num)
        (Real.log_nonneg (by exact_mod_cast hBnat_pos)))
    have hlogB : Real.log (B_nat : ℝ) ≤ L :=
      hL_eq ▸ Real.log_le_log (by exact_mod_cast hBnat_pos) hBnat_le
    have hcast : (M_X : ℝ) = (Nat.floor (2 * Real.log (B_nat : ℝ)) : ℝ) + 2 := Nat.cast_add _ _
    rw [hcast]; linarith
  have hLog4B_le : 1 + Real.log (4 * (B_nat : ℝ)) ≤ 4 * L := by
    have hBnat_ne : (B_nat : ℝ) ≠ 0 := by
      have : (0 : ℝ) < (B_nat : ℝ) := by exact_mod_cast hBnat_pos
      exact this.ne'
    rw [Real.log_mul (by norm_num) hBnat_ne]
    have hlogB : Real.log (B_nat : ℝ) ≤ L :=
      hL_eq ▸ Real.log_le_log (by exact_mod_cast hBnat_pos) hBnat_le
    linarith
  have hLogZ_le : 5 + Real.log (4 * ((z.1 * z.2).natAbs : ℝ)) ≤ 355 * LL := by
    have hprod_pos : 1 ≤ (z.1 * z.2).natAbs := Int.natAbs_pos.mpr (mul_ne_zero hz1_ne hz2_ne)
    have hprod_le : ((z.1 * z.2).natAbs : ℝ) ≤ 1024 * L ^ 320 := by
      have hnat : (z.1 * z.2).natAbs ≤ Z ^ 2 := by
        rw [Int.natAbs_mul, sq]
        exact Nat.mul_le_mul (le_max_left _ _) (le_max_right _ _)
      calc ((z.1 * z.2).natAbs : ℝ) ≤ (Z : ℝ) ^ 2 := by exact_mod_cast hnat
        _ ≤ (32 * L ^ 160) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hZ_le 2
        _ = 1024 * L ^ 320 := by ring
    have hlog4096 : Real.log 4096 ≤ 12 := by
      have h4096 : (4096 : ℝ) = (2 : ℝ) ^ 12 := by norm_num
      rw [h4096, Real.log_pow]; push_cast; linarith
    calc 5 + Real.log (4 * ((z.1 * z.2).natAbs : ℝ))
        ≤ 5 + Real.log (4096 * L ^ 320) := by
          refine add_le_add_right (Real.log_le_log
            (by exact_mod_cast Nat.mul_pos (by norm_num) hprod_pos) ?_) 5
          linarith
      _ = 5 + Real.log 4096 + 320 * LL := by
          rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, hLL_eq]
          push_cast; ring
      _ ≤ 355 * LL := by linarith
  let XZ := (intBox2 B_nat).filter
    fun x => IsCanon2 x ∧ X_sm < MaxNorm2 x ∧ MaxNorm2 x * Z ≤ B_nat
  let M_filt := (Finset.range M_X).filter fun m => X_sm < 2 ^ (m + 1) ∧ 2 ^ m * Z ≤ B_nat
  let XShell (m : ℕ) := XZ.filter fun x => 2 ^ m ≤ MaxNorm2 x ∧ MaxNorm2 x < 2 ^ (m + 1)
  have hcover_m : XZ ⊆ M_filt.biUnion XShell := by
    intro x hx
    obtain ⟨hx_box, _, hx_gt, hxz⟩ := Finset.mem_filter.mp hx
    obtain ⟨m, hm_r, hm_lo, hm_hi⟩ :=
      exists_dyadic_nat_shell (Nat.zero_lt_of_lt hx_gt) (mem_intBox2_iff.mp hx_box)
    exact Finset.mem_biUnion.mpr
      ⟨m, Finset.mem_filter.mpr ⟨hm_r, hx_gt.trans hm_hi,
        (Nat.mul_le_mul_right Z hm_lo).trans hxz⟩,
       Finset.mem_filter.mpr ⟨hx, hm_lo, hm_hi⟩⟩
  have hdisj_m : Set.PairwiseDisjoint (↑M_filt) XShell := by
    intro m₁ _ m₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx1 hx2
    obtain ⟨_, hlo1, hhi1⟩ := Finset.mem_filter.mp hx1
    obtain ⟨_, hlo2, hhi2⟩ := Finset.mem_filter.mp hx2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : 2 ^ (m₁ + 1) ≤ 2 ^ m₂ := Nat.pow_le_pow_right (by norm_num) hlt
      omega
    · have : 2 ^ (m₂ + 1) ≤ 2 ^ m₁ := Nat.pow_le_pow_right (by norm_num) hgt
      omega
  have hshell_m_bound : ∀ m ∈ M_filt,
      (∑ x ∈ XShell m, ((yFiberFolded x z B_nat).card : ℝ)) ≤
        (2617344000 * B * L * LL) * (badDivZ z / (Z : ℝ) ^ 2) +
        (7208960 * B / L ^ 2) * ((1 : ℝ) / (Z : ℝ) ^ 2) := by
    intro m hm
    obtain ⟨_, hm_gt, hm_XZ⟩ := Finset.mem_filter.mp hm
    let X₀ : ℕ := 2 ^ m
    have hX₀_pos : 1 ≤ X₀ := Nat.one_le_pow m 2 (by norm_num)
    have hX₀_ne : (X₀ : ℝ) ≠ 0 := by
      have : (0 : ℝ) < (X₀ : ℝ) := by exact_mod_cast hX₀_pos
      exact this.ne'
    have hX₀_r_ge : (L ^ 90) / 4 ≤ (X₀ : ℝ) := by
      have h1 : (X_sm : ℝ) < 2 * (X₀ : ℝ) := by
        have : X_sm < 2 * X₀ := by simpa [X₀, pow_succ'] using hm_gt
        exact_mod_cast this
      linarith
    have hinv_X₀ : (1 : ℝ) / (X₀ : ℝ) ≤ 4 / L ^ 90 := by
      have hX₀_pos_r : (0 : ℝ) < (X₀ : ℝ) := by exact_mod_cast hX₀_pos
      rw [div_le_div_iff₀ hX₀_pos_r (by positivity)]
      linarith
    let K_m := Nat.floor (2 * Real.log ((8 * X₀ ^ 2 * Z : ℕ) : ℝ)) + 2
    have hKm_le : (K_m : ℝ) ≤ 6 * L := by
      have h8_pos : 1 ≤ 8 * X₀ ^ 2 * Z :=
        Nat.mul_pos (Nat.mul_pos (by norm_num) (Nat.pow_pos hX₀_pos)) hZ1
      have h8_le : ((8 * X₀ ^ 2 * Z : ℕ) : ℝ) ≤ 8 * B ^ 2 := by
        have hnat : 8 * X₀ ^ 2 * Z ≤ 8 * B_nat ^ 2 := by
          have hX₀_le_B : X₀ ≤ B_nat := (Nat.le_mul_of_pos_right _ hZ1).trans hm_XZ
          calc 8 * X₀ ^ 2 * Z = 8 * X₀ * (X₀ * Z) := by ring
            _ ≤ 8 * B_nat * B_nat :=
                Nat.mul_le_mul (Nat.mul_le_mul_left 8 hX₀_le_B) hm_XZ
            _ = 8 * B_nat ^ 2 := by ring
        calc ((8 * X₀ ^ 2 * Z : ℕ) : ℝ) ≤ 8 * (B_nat : ℝ) ^ 2 := by exact_mod_cast hnat
          _ ≤ 8 * B ^ 2 := mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (Nat.cast_nonneg _) hBnat_le 2) (by norm_num)
      have hlog_m : Real.log ((8 * X₀ ^ 2 * Z : ℕ) : ℝ) ≤ 3 + 2 * L := by
        calc Real.log ((8 * X₀ ^ 2 * Z : ℕ) : ℝ)
            ≤ Real.log (8 * B ^ 2) :=
              Real.log_le_log (by exact_mod_cast h8_pos) h8_le
          _ = Real.log 8 + 2 * L := by
              rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, hL_eq]
              push_cast; rfl
          _ ≤ 3 + 2 * L := by linarith
      have hfl : (Nat.floor (2 * Real.log ((8 * X₀ ^ 2 * Z : ℕ) : ℝ)) : ℝ) ≤
          2 * Real.log ((8 * X₀ ^ 2 * Z : ℕ) : ℝ) :=
        Nat.floor_le (mul_nonneg (by norm_num)
          (Real.log_nonneg (by exact_mod_cast h8_pos)))
      have hKm_cast : (K_m : ℝ) =
          (Nat.floor (2 * Real.log ((8 * X₀ ^ 2 * Z : ℕ) : ℝ)) : ℝ) + 2 := Nat.cast_add _ _
      rw [hKm_cast]; linarith
    have hKm_prod : (K_m : ℝ) * ((K_m : ℝ) + 2) ≤ 64 * L ^ 2 := by
      calc (K_m : ℝ) * ((K_m : ℝ) + 2)
          ≤ (6 * L) * (6 * L + 2 * L) :=
            mul_le_mul hKm_le (by linarith) (by positivity) (by positivity)
        _ ≤ 64 * L ^ 2 := by nlinarith
    have hsub_prim : XShell m ⊆ (intBox2 (2 * X₀)).filter (fun x => Int.gcd x.1 x.2 = 1) := by
      intro x hx
      obtain ⟨hxL, _, hhi⟩ := Finset.mem_filter.mp hx
      obtain ⟨_, hx_can, _, _⟩ := Finset.mem_filter.mp hxL
      have hle2 : MaxNorm2 x ≤ 2 * X₀ := by
        have : 2 ^ (m + 1) = 2 * X₀ := by dsimp [X₀]; rw [pow_succ']
        omega
      exact Finset.mem_filter.mpr ⟨mem_intBox2_iff.mpr hle2, hx_can.1⟩
    have hpt_m : ∀ x ∈ XShell m,
        ((yFiberFolded x z B_nat).card : ℝ) ≤
          (40 * B / ((X₀ : ℝ) ^ 2 * (Z : ℝ) ^ 2)) *
            (((sQuad z x).natAbs.divisors.card : ℝ) *
              (1 + Real.log (max ((16 * (X₀ : ℝ) ^ 2 * (Z : ℝ)) /
                ((sQuad z x).natAbs : ℝ)) 1))) := by
      intro x hx
      obtain ⟨hxL, hlo, hhi⟩ := Finset.mem_filter.mp hx
      obtain ⟨_, hx_can, _, _⟩ := Finset.mem_filter.mp hxL
      have hsx : sQuad z x ≠ 0 := sQuad_ne_zero_of_not_isSquare hx_can.ne_zero hnsq
      have hfib := card_y_fiber_folded_le hx_can hz_can hsx hBnat_pos
      have hX_lo_r : (X₀ : ℝ) ≤ (MaxNorm2 x : ℝ) := by exact_mod_cast hlo
      have hX_hi_r : (MaxNorm2 x : ℝ) ≤ 2 * (X₀ : ℝ) := by
        have : MaxNorm2 x ≤ 2 * X₀ := by
          have : 2 ^ (m + 1) = 2 * X₀ := by dsimp [X₀]; rw [pow_succ']
          omega
        exact_mod_cast this
      have hdiv_le : (B_nat : ℝ) / ((MaxNorm2 x : ℝ) ^ 2 * (Z : ℝ) ^ 2) ≤
          B / ((X₀ : ℝ) ^ 2 * (Z : ℝ) ^ 2) := by
        calc (B_nat : ℝ) / ((MaxNorm2 x : ℝ) ^ 2 * (Z : ℝ) ^ 2)
            ≤ B / ((MaxNorm2 x : ℝ) ^ 2 * (Z : ℝ) ^ 2) :=
              div_le_div_of_nonneg_right hBnat_le (by positivity)
          _ ≤ B / ((X₀ : ℝ) ^ 2 * (Z : ℝ) ^ 2) := by
              refine div_le_div_of_nonneg_left hB_pos.le (by positivity) ?_
              exact mul_le_mul_of_nonneg_right
                (pow_le_pow_left₀ (by positivity) hX_lo_r 2) (by positivity)
      have hlog_le :
          1 + Real.log (max ((4 * (MaxNorm2 x : ℝ) ^ 2 * (Z : ℝ)) /
            ((sQuad z x).natAbs : ℝ)) 1) ≤
          1 + Real.log (max ((16 * (X₀ : ℝ) ^ 2 * (Z : ℝ)) /
            ((sQuad z x).natAbs : ℝ)) 1) := by
        refine add_le_add_right (Real.log_le_log
          (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) (max_le_max_right 1 ?_)) 1
        refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
        have hx2 : (MaxNorm2 x : ℝ) ^ 2 ≤ 4 * (X₀ : ℝ) ^ 2 := by
          calc (MaxNorm2 x : ℝ) ^ 2 ≤ (2 * (X₀ : ℝ)) ^ 2 :=
                pow_le_pow_left₀ (Nat.cast_nonneg _) hX_hi_r 2
            _ = 4 * (X₀ : ℝ) ^ 2 := by ring
        have hx2Z := mul_le_mul_of_nonneg_right hx2 (Nat.cast_nonneg Z)
        linarith
      calc ((yFiberFolded x z B_nat).card : ℝ)
          ≤ 40 * (((sQuad z x).natAbs.divisors.card : ℝ)) *
              (B / ((X₀ : ℝ) ^ 2 * (Z : ℝ) ^ 2)) *
              (1 + Real.log (max ((16 * (X₀ : ℝ) ^ 2 * (Z : ℝ)) /
                ((sQuad z x).natAbs : ℝ)) 1)) := by
            have hc_nn : 0 ≤ 40 * (((sQuad z x).natAbs.divisors.card : ℝ)) :=
              mul_nonneg (by norm_num) (Nat.cast_nonneg ((sQuad z x).natAbs.divisors.card))
            have h1 := mul_le_mul_of_nonneg_left hdiv_le hc_nn
            have h1_nn : 0 ≤ 40 * (((sQuad z x).natAbs.divisors.card : ℝ)) *
                (B / ((X₀ : ℝ) ^ 2 * (Z : ℝ) ^ 2)) :=
              mul_nonneg hc_nn (div_nonneg hB_pos.le (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
            exact hfib.trans (mul_le_mul h1 hlog_le
              (add_nonneg zero_le_one (Real.log_nonneg (le_max_right _ _))) h1_nn)
        _ = (40 * B / ((X₀ : ℝ) ^ 2 * (Z : ℝ) ^ 2)) *
              (((sQuad z x).natAbs.divisors.card : ℝ) *
                (1 + Real.log (max ((16 * (X₀ : ℝ) ^ 2 * (Z : ℝ)) /
                  ((sQuad z x).natAbs : ℝ)) 1))) := by ring
    have hprim : (∑ x ∈ (intBox2 (2 * X₀)).filter (fun x => Int.gcd x.1 x.2 = 1),
          ((sQuad z x).natAbs.divisors.card : ℝ) *
            (1 + Real.log (max ((16 * (X₀ : ℝ) ^ 2 * (Z : ℝ)) /
              ((sQuad z x).natAbs : ℝ)) 1))) ≤
        46080 * (X₀ : ℝ) ^ 2 * badDivZ z *
          (5 + Real.log (4 * ((z.1 * z.2).natAbs : ℝ))) *
          (1 + Real.log (4 * (B_nat : ℝ))) +
        1536 * (X₀ : ℝ) * Real.sqrt (Z : ℝ) * (1 + Real.log (4 * (B_nat : ℝ))) +
        32 * ((K_m : ℝ) * ((K_m : ℝ) + 2)) * (1 + Real.log (4 * (B_nat : ℝ))) := by
      simpa only [badDivZ] using
        large_x_dyadic_shell_prim_le hz_can.1 hz1_ne hz2_ne hnsq hX₀_pos hBnat_pos hm_XZ
    have hsum_prim :
        (∑ x ∈ XShell m,
          (((sQuad z x).natAbs.divisors.card : ℝ) *
            (1 + Real.log (max ((16 * (X₀ : ℝ) ^ 2 * (Z : ℝ)) /
              ((sQuad z x).natAbs : ℝ)) 1)))) ≤
        (65433600 * (X₀ : ℝ) ^ 2 * badDivZ z * L * LL) +
        (45056 * (X₀ : ℝ) * L ^ 81) := by
      have hsub_sum := Finset.sum_le_sum_of_subset_of_nonneg hsub_prim fun x _ _ =>
        mul_nonneg (Nat.cast_nonneg ((sQuad z x).natAbs.divisors.card))
          (add_nonneg zero_le_one (Real.log_nonneg (le_max_right
            ((16 * (X₀ : ℝ) ^ 2 * (Z : ℝ)) / ((sQuad z x).natAbs : ℝ)) 1)))
      have hBad_nn : 0 ≤ badDivZ z := badDivZ_nonneg z
      have hsqrtZ_le : Real.sqrt (Z : ℝ) ≤ 6 * L ^ 80 := by
        rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 6 * L ^ 80)]
        refine Real.sqrt_le_sqrt ?_
        have : (32 : ℝ) * L ^ 160 ≤ (6 * L ^ 80) ^ 2 := by
          have hnn : (0 : ℝ) ≤ L ^ 160 := by positivity
          linarith [show (6 * L ^ 80) ^ 2 = 36 * L ^ 160 by ring]
        exact hZ_le.trans this
      have hX₀_ge1 : (1 : ℝ) ≤ (X₀ : ℝ) := by exact_mod_cast hX₀_pos
      have hLog4B_nn : 0 ≤ 1 + Real.log (4 * (B_nat : ℝ)) := by
        have hc : (1 : ℝ) ≤ (B_nat : ℝ) := by exact_mod_cast hBnat_pos
        linarith [Real.log_nonneg (show (1 : ℝ) ≤ 4 * (B_nat : ℝ) by linarith)]
      have hterm1 :
          46080 * (X₀ : ℝ) ^ 2 * badDivZ z *
            (5 + Real.log (4 * ((z.1 * z.2).natAbs : ℝ))) *
            (1 + Real.log (4 * (B_nat : ℝ))) ≤
          65433600 * (X₀ : ℝ) ^ 2 * badDivZ z * L * LL := by
        have h1 : (5 + Real.log (4 * ((z.1 * z.2).natAbs : ℝ))) *
            (1 + Real.log (4 * (B_nat : ℝ))) ≤ (355 * LL) * (4 * L) :=
          mul_le_mul hLogZ_le hLog4B_le hLog4B_nn (by positivity)
        have h2 := mul_le_mul_of_nonneg_left h1
          (mul_nonneg (by positivity : (0 : ℝ) ≤ 46080 * (X₀ : ℝ) ^ 2) hBad_nn)
        linarith
      have hterm2 :
          1536 * (X₀ : ℝ) * Real.sqrt (Z : ℝ) * (1 + Real.log (4 * (B_nat : ℝ))) ≤
          36864 * (X₀ : ℝ) * L ^ 81 := by
        have h1 : Real.sqrt (Z : ℝ) * (1 + Real.log (4 * (B_nat : ℝ))) ≤
            (6 * L ^ 80) * (4 * L) :=
          mul_le_mul hsqrtZ_le hLog4B_le hLog4B_nn (by positivity)
        have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 1536 * (X₀ : ℝ))
        linarith
      have hterm3 :
          32 * ((K_m : ℝ) * ((K_m : ℝ) + 2)) * (1 + Real.log (4 * (B_nat : ℝ))) ≤
          8192 * (X₀ : ℝ) * L ^ 81 := by
        have h1 : ((K_m : ℝ) * ((K_m : ℝ) + 2)) * (1 + Real.log (4 * (B_nat : ℝ))) ≤
            (64 * L ^ 2) * (4 * L) :=
          mul_le_mul hKm_prod hLog4B_le hLog4B_nn (by positivity)
        have hL3_81 : L ^ 3 ≤ L ^ 81 :=
          pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ L) (by omega)
        calc 32 * ((K_m : ℝ) * ((K_m : ℝ) + 2)) * (1 + Real.log (4 * (B_nat : ℝ)))
            ≤ 32 * ((64 * L ^ 2) * (4 * L)) := by linarith
          _ = 8192 * L ^ 3 := by ring
          _ ≤ 8192 * L ^ 81 := mul_le_mul_of_nonneg_left hL3_81 (by norm_num)
          _ = (8192 * L ^ 81) * 1 := by ring
          _ ≤ (8192 * L ^ 81) * (X₀ : ℝ) :=
              mul_le_mul_of_nonneg_left hX₀_ge1 (by positivity)
          _ = 8192 * (X₀ : ℝ) * L ^ 81 := by ring
      exact hsub_sum.trans (hprim.trans (by linarith))
    have hL2_9 : L ^ 2 ≤ L ^ 9 := pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ L) (by omega)
    have hdiv_L : (4 / L ^ 90) * L ^ 81 ≤ 4 / L ^ 2 := by
      have h1 : (4 / L ^ 90) * L ^ 81 = 4 / L ^ 9 := by
        field_simp [hL_pos.ne']
      rw [h1]
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hL2_9
    calc (∑ x ∈ XShell m, ((yFiberFolded x z B_nat).card : ℝ))
        ≤ (40 * B / ((X₀ : ℝ) ^ 2 * (Z : ℝ) ^ 2)) *
            ((65433600 * (X₀ : ℝ) ^ 2 * badDivZ z * L * LL) +
              (45056 * (X₀ : ℝ) * L ^ 81)) := by
          calc (∑ x ∈ XShell m, ((yFiberFolded x z B_nat).card : ℝ))
              ≤ ∑ x ∈ XShell m,
                  ((40 * B / ((X₀ : ℝ) ^ 2 * (Z : ℝ) ^ 2)) *
                    (((sQuad z x).natAbs.divisors.card : ℝ) *
                      (1 + Real.log (max ((16 * (X₀ : ℝ) ^ 2 * (Z : ℝ)) /
                        ((sQuad z x).natAbs : ℝ)) 1)))) :=
                Finset.sum_le_sum hpt_m
            _ = (40 * B / ((X₀ : ℝ) ^ 2 * (Z : ℝ) ^ 2)) *
                  (∑ x ∈ XShell m,
                    (((sQuad z x).natAbs.divisors.card : ℝ) *
                      (1 + Real.log (max ((16 * (X₀ : ℝ) ^ 2 * (Z : ℝ)) /
                        ((sQuad z x).natAbs : ℝ)) 1)))) := by
                rw [← Finset.mul_sum]
            _ ≤ (40 * B / ((X₀ : ℝ) ^ 2 * (Z : ℝ) ^ 2)) *
                  ((65433600 * (X₀ : ℝ) ^ 2 * badDivZ z * L * LL) +
                    (45056 * (X₀ : ℝ) * L ^ 81)) :=
                mul_le_mul_of_nonneg_left hsum_prim (by positivity)
      _ = (2617344000 * B * L * LL) * (badDivZ z / (Z : ℝ) ^ 2) +
          (1802240 * B / (Z : ℝ) ^ 2) * (((1 : ℝ) / (X₀ : ℝ)) * L ^ 81) := by
          field_simp [hX₀_ne, hZ_ne]; ring
      _ ≤ (2617344000 * B * L * LL) * (badDivZ z / (Z : ℝ) ^ 2) +
          (1802240 * B / (Z : ℝ) ^ 2) * (4 / L ^ 2) := by
          have hx_step : ((1 : ℝ) / (X₀ : ℝ)) * L ^ 81 ≤ 4 / L ^ 2 :=
            (mul_le_mul_of_nonneg_right hinv_X₀ (by positivity)).trans hdiv_L
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hx_step (by positivity))
      _ = (2617344000 * B * L * LL) * (badDivZ z / (Z : ℝ) ^ 2) +
          (7208960 * B / L ^ 2) * ((1 : ℝ) / (Z : ℝ) ^ 2) := by ring
  have hMF_card : (M_filt.card : ℝ) ≤ 3 * L := by
    calc (M_filt.card : ℝ) ≤ ((Finset.range M_X).card : ℝ) := by
          exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
      _ = (M_X : ℝ) := by simp
      _ ≤ 3 * L := hMX_le
  have hBad_nn : 0 ≤ badDivZ z := badDivZ_nonneg z
  calc (∑ x ∈ XZ, ((yFiberFolded x z B_nat).card : ℝ))
      ≤ ∑ x ∈ M_filt.biUnion XShell, ((yFiberFolded x z B_nat).card : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hcover_m fun _ _ _ => Nat.cast_nonneg _
    _ = ∑ m ∈ M_filt, ∑ x ∈ XShell m, ((yFiberFolded x z B_nat).card : ℝ) :=
        Finset.sum_biUnion hdisj_m
    _ ≤ ∑ _m ∈ M_filt,
          ((2617344000 * B * L * LL) * (badDivZ z / (Z : ℝ) ^ 2) +
            (7208960 * B / L ^ 2) * ((1 : ℝ) / (Z : ℝ) ^ 2)) :=
        Finset.sum_le_sum hshell_m_bound
    _ = (M_filt.card : ℝ) *
          ((2617344000 * B * L * LL) * (badDivZ z / (Z : ℝ) ^ 2) +
            (7208960 * B / L ^ 2) * ((1 : ℝ) / (Z : ℝ) ^ 2)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (3 * L) *
          ((2617344000 * B * L * LL) * (badDivZ z / (Z : ℝ) ^ 2) +
            (7208960 * B / L ^ 2) * ((1 : ℝ) / (Z : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_right hMF_card (by positivity)
    _ = (7852032000 * B * L ^ 2 * LL) * (badDivZ z / (Z : ℝ) ^ 2) +
          ((21626880 * B) / L) * ((1 : ℝ) / (Z : ℝ) ^ 2) := by
        field_simp [hL_pos.ne']; ring
    _ ≤ (7852032000 * B * L ^ 2 * LL) * (badDivZ z / (Z : ℝ) ^ 2) +
          (21626880 * B) * ((1 : ℝ) / (Z : ℝ) ^ 2) := by
        have hdivL : (21626880 * B) / L ≤ 21626880 * B :=
          div_le_self (by positivity) (by linarith)
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hdivL (by positivity))

private lemma sum_badDivZ_div_maxNorm2_sq_z160_le
    {L LL : ℝ} {Z_hi : ℕ}
    (hL_pos : 0 < L) (hLL_ge2 : 2 ≤ LL) (hlog2_le1 : Real.log 2 ≤ 1) (hLL_eq : Real.log L = LL)
    (hZhi_pos : 1 ≤ Z_hi) (hZhi_le : (Z_hi : ℝ) ≤ 32 * L ^ 160) :
    (∑ z ∈ (intBox2 Z_hi).filter (fun z => IsCanon2 z ∧ ¬ IsSquare (z.1 * z.2)),
      badDivZ z / ((MaxNorm2 z : ℝ) ^ 2)) ≤
      48960 * divisorsPow10Const * LL := by
  let Z_set := (intBox2 Z_hi).filter fun z => IsCanon2 z ∧ ¬ IsSquare (z.1 * z.2)
  let N_Z : ℕ := Nat.floor (2 * Real.log (Z_hi : ℝ)) + 2
  have hNZ_le : (N_Z : ℝ) ≤ 340 * LL := by
    have hfl : (Nat.floor (2 * Real.log (Z_hi : ℝ)) : ℝ) ≤ 2 * Real.log (Z_hi : ℝ) :=
      Nat.floor_le (mul_nonneg (by norm_num)
        (Real.log_nonneg (by exact_mod_cast hZhi_pos)))
    have hlog32 : Real.log 32 ≤ 5 := by
      have h32 : (32 : ℝ) = (2 : ℝ) ^ 5 := by norm_num
      rw [h32, Real.log_pow]; push_cast; linarith
    have hlogZ : Real.log (Z_hi : ℝ) ≤ 5 + 160 * LL := by
      calc Real.log (Z_hi : ℝ) ≤ Real.log (32 * L ^ 160) :=
            Real.log_le_log (by exact_mod_cast hZhi_pos) hZhi_le
        _ = Real.log 32 + 160 * LL := by
            rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, hLL_eq]
            push_cast; ring
        _ ≤ 5 + 160 * LL := by linarith
    have hcast : (N_Z : ℝ) = (Nat.floor (2 * Real.log (Z_hi : ℝ)) : ℝ) + 2 := Nat.cast_add _ _
    rw [hcast]; linarith
  let ZShell (n : ℕ) := Z_set.filter fun z => 2 ^ n ≤ MaxNorm2 z ∧ MaxNorm2 z < 2 ^ (n + 1)
  have hcover_n : Z_set ⊆ (Finset.range N_Z).biUnion ZShell := by
    intro z hz
    obtain ⟨hz_box, hz_can, _⟩ := Finset.mem_filter.mp hz
    obtain ⟨n, hn_r, hn_lo, hn_hi⟩ :=
      exists_dyadic_nat_shell hz_can.maxNorm2_pos (mem_intBox2_iff.mp hz_box)
    exact Finset.mem_biUnion.mpr ⟨n, hn_r, Finset.mem_filter.mpr ⟨hz, hn_lo, hn_hi⟩⟩
  have hdisj_n : Set.PairwiseDisjoint (↑(Finset.range N_Z)) ZShell := by
    intro n₁ _ n₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro z hz1 hz2
    obtain ⟨_, hlo1, hhi1⟩ := Finset.mem_filter.mp hz1
    obtain ⟨_, hlo2, hhi2⟩ := Finset.mem_filter.mp hz2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : 2 ^ (n₁ + 1) ≤ 2 ^ n₂ := Nat.pow_le_pow_right (by norm_num) hlt
      omega
    · have : 2 ^ (n₂ + 1) ≤ 2 ^ n₁ := Nat.pow_le_pow_right (by norm_num) hgt
      omega
  have hshell_n_bound : ∀ n ∈ Finset.range N_Z,
      (∑ z ∈ ZShell n, badDivZ z / ((MaxNorm2 z : ℝ) ^ 2)) ≤
        144 * divisorsPow10Const := by
    intro n _
    have h2n_pos : (0 : ℝ) < ((2 ^ n : ℕ) : ℝ) := by
      exact_mod_cast Nat.one_le_pow n 2 (by norm_num)
    have hsub_n : ZShell n ⊆
        (intBox2 (2 ^ (n + 1))).filter (fun z => Int.gcd z.1 z.2 = 1 ∧ z.1 ≠ 0 ∧ z.2 ≠ 0) := by
      intro z hz
      obtain ⟨hz_s, _, hhi⟩ := Finset.mem_filter.mp hz
      obtain ⟨_, hz_can, hnsq⟩ := Finset.mem_filter.mp hz_s
      have hz1_ne : z.1 ≠ 0 := fun h0 => hnsq ⟨0, by simp [h0]⟩
      have hz2_ne : z.2 ≠ 0 := fun h0 => hnsq ⟨0, by simp [h0]⟩
      exact Finset.mem_filter.mpr ⟨mem_intBox2_iff.mpr hhi.le, hz_can.1, hz1_ne, hz2_ne⟩
    calc (∑ z ∈ ZShell n, badDivZ z / ((MaxNorm2 z : ℝ) ^ 2))
        ≤ ∑ z ∈ ZShell n, badDivZ z / (((2 ^ n : ℕ) : ℝ) ^ 2) := by
          refine Finset.sum_le_sum fun z hz => ?_
          have hlo : ((2 ^ n : ℕ) : ℝ) ≤ (MaxNorm2 z : ℝ) := by
            exact_mod_cast (Finset.mem_filter.mp hz).2.1
          exact div_le_div_of_nonneg_left (badDivZ_nonneg z) (pow_pos h2n_pos 2)
            (pow_le_pow_left₀ h2n_pos.le hlo 2)
      _ = (∑ z ∈ ZShell n, badDivZ z) / (((2 ^ n : ℕ) : ℝ) ^ 2) := by
          rw [← Finset.sum_div]
      _ ≤ (36 * divisorsPow10Const * ((2 ^ (n + 1) : ℕ) : ℝ) ^ 2) /
            (((2 ^ n : ℕ) : ℝ) ^ 2) := by
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub_n fun z _ _ => badDivZ_nonneg z
          exact h1.trans (by simpa only [badDivZ] using sum_badDivSum_box_le (2 ^ (n + 1)))
      _ = 144 * divisorsPow10Const := by
          have h2ne : ((2 : ℝ) ^ n) ≠ 0 := pow_ne_zero n (by norm_num)
          push_cast; rw [pow_succ]; field_simp [h2ne]; ring
  calc (∑ z ∈ Z_set, badDivZ z / ((MaxNorm2 z : ℝ) ^ 2))
      ≤ ∑ z ∈ (Finset.range N_Z).biUnion ZShell, badDivZ z / ((MaxNorm2 z : ℝ) ^ 2) :=
        Finset.sum_le_sum_of_subset_of_nonneg hcover_n fun z _ _ =>
          div_nonneg (badDivZ_nonneg z) (by positivity)
    _ = ∑ n ∈ Finset.range N_Z, ∑ z ∈ ZShell n, badDivZ z / ((MaxNorm2 z : ℝ) ^ 2) :=
        Finset.sum_biUnion hdisj_n
    _ ≤ ∑ _n ∈ Finset.range N_Z, (144 * divisorsPow10Const) :=
        Finset.sum_le_sum hshell_n_bound
    _ = (N_Z : ℝ) * (144 * divisorsPow10Const) := by simp
    _ ≤ (340 * LL) * (144 * divisorsPow10Const) := by
        refine mul_le_mul_of_nonneg_right hNZ_le ?_
        have := divisorsPow10Const_ge_one; positivity
    _ = 48960 * divisorsPow10Const * LL := by ring

/-- **Folded Extended Small-`z` Slab Bound (`MaxNorm2 z ≤ Z_cut B`)**:
For all `B ≥ exp 32`, folded open triples `(x, y, z)` (`MaxNorm2 x ≤ MaxNorm2 y`) in the extended
slab `MaxNorm2 z ≤ ⌊32 (log B)¹⁶⁰⌋₊` contribute `O(B (log B)² (log log B)²)`. -/
theorem card_small_z_cut_folded_le :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, Real.exp 32 ≤ B →
      (((openTriplesFinset B).filter fun t =>
          MaxNorm2 t.1 ≤ MaxNorm2 t.2.1 ∧ MaxNorm2 t.2.2 ≤ Z_cut B).card : ℝ) ≤
        C * B * (Real.log B) ^ 2 * (Real.log (Real.log B)) ^ 2 := by
  let C_small : ℝ := 355520000000 * divisorsPow700Const
  let C_main : ℝ := 384435486720000 * divisorsPow10Const
  let C_bdy : ℝ := 43686297600
  refine ⟨C_small + C_main + C_bdy + 1, ?_, ?_⟩
  · have h1 := divisorsPow700Const_ge_one
    have h2 := divisorsPow10Const_ge_one
    dsimp [C_small, C_main, C_bdy]; positivity
  intro B hB_exp
  have hB_ge33 : 33 ≤ B := by linarith [Real.add_one_le_exp (32 : ℝ)]
  have hB_pos : 0 < B := by linarith
  let L : ℝ := Real.log B
  have hL_ge32 : 32 ≤ L := by
    dsimp [L]; rw [← Real.log_exp 32]; exact Real.log_le_log (Real.exp_pos 32) hB_exp
  have hL_pos : 0 < L := by linarith
  let LL : ℝ := Real.log L
  have hLL_ge2 : 2 ≤ LL := by
    dsimp [LL]; rw [Real.le_log_iff_exp_le hL_pos]
    have hexp2 : Real.exp 2 < 9 := by
      have hsq : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      rw [hsq]; nlinarith [exp_one_lt_three, Real.exp_pos 1]
    linarith
  have hLL_pos : 0 < LL := by linarith
  have hLL_le_2sqrtL : LL ≤ 2 * Real.sqrt L := by
    have hsqrt_pos : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL_pos
    have hlog_sq : LL = 2 * Real.log (Real.sqrt L) := by
      dsimp [LL]
      conv_lhs => rw [← Real.sq_sqrt hL_pos.le, Real.log_pow]
      norm_num
    have hsub1 : Real.log (Real.sqrt L) ≤ Real.sqrt L - 1 :=
      Real.log_le_sub_one_of_pos hsqrt_pos
    linarith
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    linarith [Real.add_one_le_exp (1 : ℝ)]
  let B_nat : ℕ := Nat.floor B
  have hBnat_le : (B_nat : ℝ) ≤ B := Nat.floor_le hB_pos.le
  have hBnat_pos : 1 ≤ B_nat := Nat.le_floor (by norm_num; linarith)
  have hZcut_le : (Z_cut B : ℝ) ≤ 32 * L ^ 160 := by
    unfold Z_cut; exact Nat.floor_le (by positivity)
  have hZcut_pos : 1 ≤ Z_cut B := by
    unfold Z_cut
    refine Nat.le_floor ?_
    have : (1 : ℝ) ≤ (Real.log B) ^ 160 := one_le_pow₀ (by dsimp [L] at hL_ge32; linarith)
    push_cast; linarith
  let X_sm : ℕ := Nat.floor (L ^ 90)
  have hXsm_le : (X_sm : ℝ) ≤ L ^ 90 := Nat.floor_le (by positivity)
  have hXsm_pos : 1 ≤ X_sm :=
    Nat.le_floor (by simpa using (one_le_pow₀ (by linarith : (1 : ℝ) ≤ L) (n := 90)))
  have hXsm_half : (L ^ 90) / 2 ≤ (X_sm : ℝ) := by
    have hgt : L ^ 90 - 1 < (X_sm : ℝ) := by
      dsimp [X_sm]; linarith [Nat.lt_floor_add_one (L ^ 90)]
    have hL90_ge : (2 : ℝ) ≤ L ^ 90 := by
      have h1 : (32 : ℝ) ^ 1 ≤ L ^ 90 := by
        calc (32 : ℝ) ^ 1 ≤ L ^ 1 := pow_le_pow_left₀ (by norm_num) hL_ge32 1
          _ ≤ L ^ 90 := pow_le_pow_right₀ (by linarith) (by omega)
      linarith
    linarith
  let T_fold := (openTriplesFinset B).filter fun t =>
    MaxNorm2 t.1 ≤ MaxNorm2 t.2.1 ∧ MaxNorm2 t.2.2 ≤ Z_cut B
  let Z_set := (intBox2 (Z_cut B)).filter fun z => IsCanon2 z ∧ ¬ IsSquare (z.1 * z.2)
  let X_small := (intBox2 X_sm).filter fun x => IsCanon2 x
  let XZ_large (z : ℤ × ℤ) := (intBox2 B_nat).filter fun x =>
    IsCanon2 x ∧ X_sm < MaxNorm2 x ∧ MaxNorm2 x * MaxNorm2 z ≤ B_nat
  let triplesOf (z x : ℤ × ℤ) : Finset ((ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ)) :=
    (yFiberFolded x z B_nat).image fun y => (x, y, z)
  have hT_fold_sub : T_fold ⊆
      (Z_set.biUnion fun z => X_small.biUnion fun x => triplesOf z x) ∪
      (Z_set.biUnion fun z => (XZ_large z).biUnion fun x => triplesOf z x) := by
    intro ⟨x, y, z⟩ ht
    obtain ⟨hopB, hxy_le, hz_cut⟩ := Finset.mem_filter.mp ht
    obtain ⟨⟨hx, hy, hz, hF1, hnsq⟩, hchart_r⟩ := mem_openTriplesFinset_iff.mp hopB
    dsimp at hxy_le hz_cut
    have hchart_nat : chartHeightNat x y z ≤ B_nat := Nat.le_floor hchart_r
    have hz_mem : z ∈ Z_set :=
      Finset.mem_filter.mpr ⟨mem_intBox2_iff.mpr hz_cut, hz, hnsq⟩
    have hprod_le : MaxNorm2 x * MaxNorm2 y * (MaxNorm2 z) ^ 2 ≤ B_nat :=
      (prod_maxNorm2_le_chartHeightNat hF1).trans hchart_nat
    have hx1 : 1 ≤ MaxNorm2 x := hx.maxNorm2_pos
    have hy1 : 1 ≤ MaxNorm2 y := hy.maxNorm2_pos
    have hz1 : 1 ≤ MaxNorm2 z := hz.maxNorm2_pos
    have hy_max : MaxNorm2 y ≤ B_nat := by
      have : MaxNorm2 y ≤ MaxNorm2 x * MaxNorm2 y * (MaxNorm2 z) ^ 2 := by
        calc MaxNorm2 y = 1 * MaxNorm2 y * 1 := by ring
          _ ≤ MaxNorm2 x * MaxNorm2 y * (MaxNorm2 z) ^ 2 :=
              Nat.mul_le_mul (Nat.mul_le_mul_right _ hx1) (Nat.one_le_pow 2 _ hz1)
      exact this.trans hprod_le
    have hy_fib : y ∈ yFiberFolded x z B_nat :=
      Finset.mem_filter.mpr ⟨mem_intBox2_iff.mpr hy_max, hy, hxy_le, hF1, hchart_nat⟩
    have ht_mem : (x, y, z) ∈ triplesOf z x := Finset.mem_image.mpr ⟨y, hy_fib, rfl⟩
    have hxz_le : MaxNorm2 x * MaxNorm2 z ≤ B_nat := by
      have : MaxNorm2 x * MaxNorm2 z ≤ MaxNorm2 x * MaxNorm2 y * (MaxNorm2 z) ^ 2 := by
        calc MaxNorm2 x * MaxNorm2 z = (MaxNorm2 x * 1) * (MaxNorm2 z * 1) := by ring
          _ ≤ (MaxNorm2 x * MaxNorm2 y) * (MaxNorm2 z * MaxNorm2 z) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ hy1) (Nat.mul_le_mul_left _ hz1)
          _ = MaxNorm2 x * MaxNorm2 y * (MaxNorm2 z) ^ 2 := by ring
      exact this.trans hprod_le
    have hx_max : MaxNorm2 x ≤ B_nat := (Nat.le_mul_of_pos_right _ hz1).trans hxz_le
    by_cases hx_sm : MaxNorm2 x ≤ X_sm
    · apply Finset.mem_union_left
      exact Finset.mem_biUnion.mpr ⟨z, hz_mem, Finset.mem_biUnion.mpr
        ⟨x, Finset.mem_filter.mpr ⟨mem_intBox2_iff.mpr hx_sm, hx⟩, ht_mem⟩⟩
    · apply Finset.mem_union_right
      exact Finset.mem_biUnion.mpr ⟨z, hz_mem, Finset.mem_biUnion.mpr
        ⟨x, Finset.mem_filter.mpr
          ⟨mem_intBox2_iff.mpr hx_max, hx, lt_of_not_ge hx_sm, hxz_le⟩, ht_mem⟩⟩
  have hT_fold_bound : (T_fold.card : ℝ) ≤
      (∑ z ∈ Z_set, ∑ x ∈ X_small, ((yFiberFolded x z B_nat).card : ℝ)) +
      (∑ z ∈ Z_set, ∑ x ∈ XZ_large z, ((yFiberFolded x z B_nat).card : ℝ)) := by
    have hnat : T_fold.card ≤
        (∑ z ∈ Z_set, ∑ x ∈ X_small, (yFiberFolded x z B_nat).card) +
        (∑ z ∈ Z_set, ∑ x ∈ XZ_large z, (yFiberFolded x z B_nat).card) := by
      calc T_fold.card
          ≤ ((Z_set.biUnion fun z => X_small.biUnion fun x => triplesOf z x) ∪
              (Z_set.biUnion fun z => (XZ_large z).biUnion fun x => triplesOf z x)).card :=
            Finset.card_le_card hT_fold_sub
        _ ≤ (Z_set.biUnion fun z => X_small.biUnion fun x => triplesOf z x).card +
            (Z_set.biUnion fun z => (XZ_large z).biUnion fun x => triplesOf z x).card :=
            Finset.card_union_le _ _
        _ ≤ (∑ z ∈ Z_set, (X_small.biUnion fun x => triplesOf z x).card) +
            (∑ z ∈ Z_set, ((XZ_large z).biUnion fun x => triplesOf z x).card) :=
            Nat.add_le_add Finset.card_biUnion_le Finset.card_biUnion_le
        _ ≤ (∑ z ∈ Z_set, ∑ x ∈ X_small, (yFiberFolded x z B_nat).card) +
            (∑ z ∈ Z_set, ∑ x ∈ XZ_large z, (yFiberFolded x z B_nat).card) := by
            refine Nat.add_le_add (Finset.sum_le_sum fun z _ => ?_) (Finset.sum_le_sum fun z _ => ?_)
            · exact Finset.card_biUnion_le.trans (Finset.sum_le_sum fun x _ => Finset.card_image_le)
            · exact Finset.card_biUnion_le.trans (Finset.sum_le_sum fun x _ => Finset.card_image_le)
    exact_mod_cast hnat
  have hsum_X_inv : (∑ x ∈ X_small, (1 : ℝ) / ((MaxNorm2 x : ℝ) ^ 2)) ≤ 1100 * LL := by
    have hsub : X_small ⊆ (intBox2 X_sm).filter (fun x => 1 ≤ MaxNorm2 x) := fun x hx => by
      obtain ⟨hb, hc⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hb, hc.maxNorm2_pos⟩
    have hlogX : 1 + Real.log (X_sm : ℝ) ≤ 91 * LL := by
      have hX_pos : (0 : ℝ) < (X_sm : ℝ) := by exact_mod_cast hXsm_pos
      calc 1 + Real.log (X_sm : ℝ)
          ≤ 1 + Real.log (L ^ 90) := add_le_add_right (Real.log_le_log hX_pos hXsm_le) 1
        _ = 1 + 90 * LL := by rw [Real.log_pow]; push_cast; rfl
        _ ≤ 91 * LL := by linarith
    calc (∑ x ∈ X_small, (1 : ℝ) / ((MaxNorm2 x : ℝ) ^ 2))
        ≤ ∑ x ∈ (intBox2 X_sm).filter (fun x => 1 ≤ MaxNorm2 x),
            (1 : ℝ) / ((MaxNorm2 x : ℝ) ^ 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ ≤ 12 * (1 + Real.log (X_sm : ℝ)) := sum_inv_maxNorm2_sq_box_le hXsm_pos
      _ ≤ 12 * (91 * LL) := mul_le_mul_of_nonneg_left hlogX (by norm_num)
      _ ≤ 1100 * LL := by linarith
  have hsum_Z_inv : (∑ z ∈ Z_set, (1 : ℝ) / ((MaxNorm2 z : ℝ) ^ 2)) ≤ 2020 * LL := by
    have hsub : Z_set ⊆ (intBox2 (Z_cut B)).filter (fun z => 1 ≤ MaxNorm2 z) := fun z hz => by
      obtain ⟨hb, hc, _⟩ := Finset.mem_filter.mp hz
      exact Finset.mem_filter.mpr ⟨hb, hc.maxNorm2_pos⟩
    have hlog32 : Real.log 32 ≤ 5 := by
      have h32 : (32 : ℝ) = (2 : ℝ) ^ 5 := by norm_num
      rw [h32, Real.log_pow]; push_cast; linarith
    have hlogZ : 1 + Real.log (Z_cut B : ℝ) ≤ 168 * LL := by
      have hZ_pos : (0 : ℝ) < (Z_cut B : ℝ) := by exact_mod_cast hZcut_pos
      calc 1 + Real.log (Z_cut B : ℝ)
          ≤ 1 + Real.log (32 * L ^ 160) := add_le_add_right (Real.log_le_log hZ_pos hZcut_le) 1
        _ = 1 + Real.log 32 + 160 * LL := by
            rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
            push_cast; ring
        _ ≤ 168 * LL := by linarith
    calc (∑ z ∈ Z_set, (1 : ℝ) / ((MaxNorm2 z : ℝ) ^ 2))
        ≤ ∑ z ∈ (intBox2 (Z_cut B)).filter (fun z => 1 ≤ MaxNorm2 z),
            (1 : ℝ) / ((MaxNorm2 z : ℝ) ^ 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ ≤ 12 * (1 + Real.log (Z_cut B : ℝ)) := sum_inv_maxNorm2_sq_box_le hZcut_pos
      _ ≤ 12 * (168 * LL) := mul_le_mul_of_nonneg_left hlogZ (by norm_num)
      _ ≤ 2020 * LL := by linarith
  have hSmall_X_total :
      (∑ z ∈ Z_set, ∑ x ∈ X_small, ((yFiberFolded x z B_nat).card : ℝ)) ≤
        C_small * B * L ^ 2 * LL ^ 2 := by
    have hpt : ∀ z ∈ Z_set, ∀ x ∈ X_small,
        ((yFiberFolded x z B_nat).card : ℝ) ≤
          (160000 * divisorsPow700Const * B * L ^ 2) *
            ((1 : ℝ) / ((MaxNorm2 x : ℝ) ^ 2)) * ((1 : ℝ) / ((MaxNorm2 z : ℝ) ^ 2)) := by
      intro z hz x hx
      obtain ⟨hz_box, hz_can, hnsq⟩ := Finset.mem_filter.mp hz
      obtain ⟨hx_box, hx_can⟩ := Finset.mem_filter.mp hx
      exact small_x_yFiberFolded_z160_le hL_ge32 hLL_le_2sqrtL hlog2_le1 rfl
        hBnat_le hBnat_pos hz_can hx_can hnsq
        ((show (MaxNorm2 z : ℝ) ≤ (Z_cut B : ℝ) by exact_mod_cast mem_intBox2_iff.mp hz_box).trans hZcut_le)
        ((show (MaxNorm2 x : ℝ) ≤ (X_sm : ℝ) by exact_mod_cast mem_intBox2_iff.mp hx_box).trans hXsm_le)
    calc (∑ z ∈ Z_set, ∑ x ∈ X_small, ((yFiberFolded x z B_nat).card : ℝ))
        ≤ ∑ z ∈ Z_set, ∑ x ∈ X_small,
            ((160000 * divisorsPow700Const * B * L ^ 2) *
              ((1 : ℝ) / ((MaxNorm2 x : ℝ) ^ 2)) * ((1 : ℝ) / ((MaxNorm2 z : ℝ) ^ 2))) :=
          Finset.sum_le_sum fun z hz => Finset.sum_le_sum fun x hx => hpt z hz x hx
      _ = ∑ z ∈ Z_set,
            (((160000 * divisorsPow700Const * B * L ^ 2) *
              (∑ x ∈ X_small, (1 : ℝ) / ((MaxNorm2 x : ℝ) ^ 2))) *
              ((1 : ℝ) / ((MaxNorm2 z : ℝ) ^ 2))) := by
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
      _ = ((160000 * divisorsPow700Const * B * L ^ 2) *
            (∑ x ∈ X_small, (1 : ℝ) / ((MaxNorm2 x : ℝ) ^ 2))) *
            (∑ z ∈ Z_set, (1 : ℝ) / ((MaxNorm2 z : ℝ) ^ 2)) := by
          rw [← Finset.mul_sum]
      _ ≤ ((160000 * divisorsPow700Const * B * L ^ 2) * (1100 * LL)) * (2020 * LL) := by
          have hc_nn : 0 ≤ 160000 * divisorsPow700Const * B * L ^ 2 := by
            have := divisorsPow700Const_ge_one; positivity
          exact mul_le_mul (mul_le_mul_of_nonneg_left hsum_X_inv hc_nn) hsum_Z_inv
            (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
      _ = C_small * B * L ^ 2 * LL ^ 2 := by dsimp [C_small]; ring
  have hLarge_X_total :
      (∑ z ∈ Z_set, ∑ x ∈ XZ_large z, ((yFiberFolded x z B_nat).card : ℝ)) ≤
        (C_main + C_bdy) * B * L ^ 2 * LL ^ 2 := by
    have hpt_z : ∀ z ∈ Z_set,
        (∑ x ∈ XZ_large z, ((yFiberFolded x z B_nat).card : ℝ)) ≤
          (7852032000 * B * L ^ 2 * LL) * (badDivZ z / ((MaxNorm2 z : ℝ) ^ 2)) +
          (21626880 * B) * ((1 : ℝ) / ((MaxNorm2 z : ℝ) ^ 2)) := by
      intro z hz
      obtain ⟨hz_box, hz_can, hnsq⟩ := Finset.mem_filter.mp hz
      exact large_x_per_z_yFiberFolded_z160_sum_le hB_pos hL_ge32 hLL_ge2 hlog2_le1
        rfl rfl hBnat_le hBnat_pos hXsm_half hz_can hnsq
        ((show (MaxNorm2 z : ℝ) ≤ (Z_cut B : ℝ) by exact_mod_cast mem_intBox2_iff.mp hz_box).trans hZcut_le)
    have hsum_bad := sum_badDivZ_div_maxNorm2_sq_z160_le hL_pos hLL_ge2 hlog2_le1 rfl hZcut_pos hZcut_le
    have h1_le_L2LL : (1 : ℝ) ≤ L ^ 2 * LL := by
      have h1 : (1 : ℝ) ≤ L ^ 2 := one_le_pow₀ (by linarith)
      nlinarith
    calc (∑ z ∈ Z_set, ∑ x ∈ XZ_large z, ((yFiberFolded x z B_nat).card : ℝ))
        ≤ ∑ z ∈ Z_set,
            ((7852032000 * B * L ^ 2 * LL) * (badDivZ z / ((MaxNorm2 z : ℝ) ^ 2)) +
              (21626880 * B) * ((1 : ℝ) / ((MaxNorm2 z : ℝ) ^ 2))) :=
          Finset.sum_le_sum hpt_z
      _ = (7852032000 * B * L ^ 2 * LL) *
            (∑ z ∈ Z_set, badDivZ z / ((MaxNorm2 z : ℝ) ^ 2)) +
          (21626880 * B) * (∑ z ∈ Z_set, (1 : ℝ) / ((MaxNorm2 z : ℝ) ^ 2)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ (7852032000 * B * L ^ 2 * LL) * (48960 * divisorsPow10Const * LL) +
          (21626880 * B) * (2020 * LL) :=
          add_le_add
            (mul_le_mul_of_nonneg_left hsum_bad (by positivity))
            (mul_le_mul_of_nonneg_left hsum_Z_inv (by positivity))
      _ = C_main * B * L ^ 2 * LL ^ 2 + (C_bdy * B * LL) * 1 := by
          dsimp [C_main, C_bdy]; ring
      _ ≤ C_main * B * L ^ 2 * LL ^ 2 + (C_bdy * B * LL) * (L ^ 2 * LL) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left h1_le_L2LL (by dsimp [C_bdy]; positivity))
      _ = (C_main + C_bdy) * B * L ^ 2 * LL ^ 2 := by ring
  calc (T_fold.card : ℝ)
      ≤ C_small * B * L ^ 2 * LL ^ 2 + (C_main + C_bdy) * B * L ^ 2 * LL ^ 2 :=
        hT_fold_bound.trans (add_le_add hSmall_X_total hLarge_X_total)
    _ ≤ (C_small + C_main + C_bdy + 1) * B * L ^ 2 * LL ^ 2 := by
        have : 0 ≤ B * L ^ 2 * LL ^ 2 := by positivity
        linarith

/-! ### Section 3: Dyadic `(x, z, e)` Divisor Shells and Remaining Folded Boundary Shavings -/

/-- Dyadic `(x, z, e)` divisor-shell triples:
canonical `x` (`X₀ ≤ ‖x‖_∞ < 2 X₀`), canonical non-square `z` (`Z₀ ≤ ‖z‖_∞ < 2 Z₀`,
`¬ IsSquare (z₁ z₂)`), and divisor `e ∣ |sQuad z x|` with `E₀ ≤ e < 2 E₀` and
`A₀ ≤ |sQuad z x| / e < 2 A₀`. -/
def s5Triples (X₀ Z₀ E₀ A₀ : ℕ) : Finset ((ℤ × ℤ) × (ℤ × ℤ) × ℕ) :=
  (((intBox2 (2 * X₀)).filter fun x =>
      IsCanon2 x ∧ X₀ ≤ MaxNorm2 x ∧ MaxNorm2 x < 2 * X₀) ×ˢ
    ((intBox2 (2 * Z₀)).filter fun z =>
      IsCanon2 z ∧ ¬ IsSquare (z.1 * z.2) ∧ Z₀ ≤ MaxNorm2 z ∧ MaxNorm2 z < 2 * Z₀) ×ˢ
    Finset.Ico E₀ (2 * E₀)).filter fun t =>
      t.2.2 ∣ (sQuad t.2.1 t.1).natAbs ∧
      A₀ ≤ (sQuad t.2.1 t.1).natAbs / t.2.2 ∧
      (sQuad t.2.1 t.1).natAbs / t.2.2 < 2 * A₀

def s5MinTriples (X₀ Z₀ E₀ A₀ : ℕ) : Finset ((ℤ × ℤ) × (ℤ × ℤ) × ℕ) :=
  let D₀ := min E₀ A₀
  (((intBox2 (2 * X₀)).filter fun x =>
      Int.gcd x.1 x.2 = 1 ∧ X₀ ≤ MaxNorm2 x ∧ MaxNorm2 x < 2 * X₀) ×ˢ
    ((intBox2 (2 * Z₀)).filter fun z =>
      Int.gcd z.1 z.2 = 1 ∧ z.1 ≠ 0 ∧ z.2 ≠ 0 ∧ ¬ IsSquare (z.1 * z.2) ∧
        Z₀ ≤ MaxNorm2 z ∧ MaxNorm2 z < 2 * Z₀) ×ˢ
    Finset.Ico D₀ (2 * D₀)).filter fun t =>
      (t.2.2 : ℤ) ∣ sQuad t.2.1 t.1 ∧
      (sQuad t.2.1 t.1).natAbs ≤ 4 * E₀ * A₀

lemma card_intBox2_le_nine_sq {N : ℕ} (hN : 1 ≤ N) :
    (intBox2 N).card ≤ 9 * N ^ 2 := by
  have h1 : (Finset.Icc (-(N : ℤ)) (N : ℤ)).card = 2 * N + 1 := by
    rw [Int.card_Icc]; omega
  have hprod : (intBox2 N).card = (2 * N + 1) * (2 * N + 1) := by
    unfold intBox2; rw [Finset.card_product, h1]
  rw [hprod]
  nlinarith

lemma card_s5Triples_le_two_s5MinTriples (X₀ Z₀ E₀ A₀ : ℕ) :
    (s5Triples X₀ Z₀ E₀ A₀).card ≤ 2 * (s5MinTriples X₀ Z₀ E₀ A₀).card := by
  let fib (u : (ℤ × ℤ) × (ℤ × ℤ) × ℕ) : Finset ((ℤ × ℤ) × (ℤ × ℤ) × ℕ) :=
    {(u.1, u.2.1, u.2.2), (u.1, u.2.1, (sQuad u.2.1 u.1).natAbs / u.2.2)}
  have hsub : s5Triples X₀ Z₀ E₀ A₀ ⊆ (s5MinTriples X₀ Z₀ E₀ A₀).biUnion fib := by
    intro ⟨x, z, e⟩ ht
    obtain ⟨hprod, he_dvd, ha_lo, ha_hi⟩ := Finset.mem_filter.mp ht
    obtain ⟨hx_f, hprod2⟩ := Finset.mem_product.mp hprod
    obtain ⟨hz_f, he_ico⟩ := Finset.mem_product.mp hprod2
    obtain ⟨hx_box, hx_can, hx_lo, hx_hi⟩ := Finset.mem_filter.mp hx_f
    obtain ⟨hz_box, hz_can, hnsq, hz_lo, hz_hi⟩ := Finset.mem_filter.mp hz_f
    obtain ⟨he_lo, he_hi⟩ := Finset.mem_Ico.mp he_ico
    dsimp only at he_dvd ha_lo ha_hi
    have hsx : sQuad z x ≠ 0 := sQuad_ne_zero_of_not_isSquare hx_can.ne_zero hnsq
    have hz1 : z.1 ≠ 0 := fun h0 => hnsq ⟨0, by simp [h0]⟩
    have hz2 : z.2 ≠ 0 := fun h0 => hnsq ⟨0, by simp [h0]⟩
    set S := (sQuad z x).natAbs
    have hS_pos : 1 ≤ S := Int.natAbs_pos.mpr hsx
    have he_pos : 1 ≤ e := Nat.pos_of_dvd_of_pos he_dvd hS_pos
    set a' := S / e
    have hea' : e * a' = S := Nat.mul_div_cancel' he_dvd
    have ha'_dvd : a' ∣ S := ⟨e, by rw [mul_comm]; exact hea'.symm⟩
    have hS_le : S ≤ 4 * E₀ * A₀ := by
      calc S = e * a' := hea'.symm
        _ ≤ (2 * E₀) * (2 * A₀) := Nat.mul_le_mul he_hi.le ha_hi.le
        _ = 4 * E₀ * A₀ := by ring
    set d := min e a'
    have hd_lo : min E₀ A₀ ≤ d := le_min (le_trans (min_le_left _ _) he_lo)
      (le_trans (min_le_right _ _) ha_lo)
    have hd_hi : d < 2 * min E₀ A₀ := by
      rcases le_total E₀ A₀ with hEA | hAE
      · rw [min_eq_left hEA]; exact lt_of_le_of_lt (min_le_left _ _) he_hi
      · rw [min_eq_right hAE]; exact lt_of_le_of_lt (min_le_right _ _) ha_hi
    have hd_dvd_S : d ∣ S := by
      rcases min_choice e a' with h | h <;> dsimp [d] <;> rw [h]
      · exact he_dvd
      · exact ha'_dvd
    have hd_dvd_int : (d : ℤ) ∣ sQuad z x :=
      Int.dvd_natAbs.mp (Int.ofNat_dvd.mpr hd_dvd_S)
    have hu_mem : (x, z, d) ∈ s5MinTriples X₀ Z₀ E₀ A₀ := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, Finset.mem_product.mpr ⟨?_, ?_⟩⟩,
        hd_dvd_int, hS_le⟩
      · exact Finset.mem_filter.mpr ⟨hx_box, hx_can.1, hx_lo, hx_hi⟩
      · exact Finset.mem_filter.mpr ⟨hz_box, hz_can.1, hz1, hz2, hnsq, hz_lo, hz_hi⟩
      · exact Finset.mem_Ico.mpr ⟨hd_lo, hd_hi⟩
    refine Finset.mem_biUnion.mpr ⟨(x, z, d), hu_mem, ?_⟩
    dsimp [fib]
    rcases min_choice e a' with h | h
    · have hde : d = e := h
      exact Finset.mem_insert.mpr (Or.inl (Prod.ext rfl (Prod.ext rfl hde.symm)))
    · have hda : d = a' := h
      have ha'_pos : 1 ≤ a' := Nat.pos_of_dvd_of_pos ha'_dvd hS_pos
      have hdiv_eq : (sQuad z x).natAbs / d = e := by
        change S / d = e
        rw [hda]
        exact Nat.eq_of_mul_eq_mul_right ha'_pos (by rw [Nat.div_mul_cancel ha'_dvd, hea'])
      exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr
        (Prod.ext rfl (Prod.ext rfl hdiv_eq.symm))))
  calc (s5Triples X₀ Z₀ E₀ A₀).card
      ≤ ((s5MinTriples X₀ Z₀ E₀ A₀).biUnion fib).card := Finset.card_le_card hsub
    _ ≤ ∑ u ∈ s5MinTriples X₀ Z₀ E₀ A₀, (fib u).card := Finset.card_biUnion_le
    _ ≤ ∑ _u ∈ s5MinTriples X₀ Z₀ E₀ A₀, 2 :=
        Finset.sum_le_sum fun u _ => Finset.card_le_two
    _ = 2 * (s5MinTriples X₀ Z₀ E₀ A₀).card := by simp [mul_comm]

/-- **4-Line Bézout Linear `z`-Lattice Determinant Divisibility**:
For primitive `x` (`Int.gcd x₁ x₂ = 1`), any two vectors `u, w ∈ ℤ²` satisfying
`(d : ℤ) ∣ sQuad u x` and `(d : ℤ) ∣ sQuad w x` satisfy `(d : ℤ) ∣ F1Int u w`. -/
lemma sQuad_sublattice_det_dvd {x u w : ℤ × ℤ} {d : ℕ}
    (hx_cop : Int.gcd x.1 x.2 = 1)
    (hu : (d : ℤ) ∣ sQuad u x) (hw : (d : ℤ) ∣ sQuad w x) :
    (d : ℤ) ∣ F1Int u w := by
  have hid1 : u.1 * sQuad w x - w.1 * sQuad u x = x.1 ^ 2 * F1Int u w := by
    unfold sQuad F1Int; ring
  have hid2 : u.2 * sQuad w x - w.2 * sQuad u x = x.2 ^ 2 * F1Int u w := by
    unfold sQuad F1Int; ring
  have hd1 : (d : ℤ) ∣ x.1 ^ 2 * F1Int u w := by
    rw [← hid1]; exact dvd_sub (dvd_mul_of_dvd_right hw u.1) (dvd_mul_of_dvd_right hu w.1)
  have hd2 : (d : ℤ) ∣ x.2 ^ 2 * F1Int u w := by
    rw [← hid2]; exact dvd_sub (dvd_mul_of_dvd_right hw u.2) (dvd_mul_of_dvd_right hu w.2)
  have hd1_nat : d ∣ x.1.natAbs ^ 2 * (F1Int u w).natAbs := by
    have := Int.ofNat_dvd.mp (Int.dvd_natAbs.mpr hd1)
    simpa [Int.natAbs_mul, Int.natAbs_pow] using this
  have hd2_nat : d ∣ x.2.natAbs ^ 2 * (F1Int u w).natAbs := by
    have := Int.ofNat_dvd.mp (Int.dvd_natAbs.mpr hd2)
    simpa [Int.natAbs_mul, Int.natAbs_pow] using this
  have hcop_sq : Nat.Coprime (x.1.natAbs ^ 2) (x.2.natAbs ^ 2) :=
    Nat.Coprime.pow 2 2 hx_cop
  have hd_gcd : d ∣ Nat.gcd (x.1.natAbs ^ 2 * (F1Int u w).natAbs)
      (x.2.natAbs ^ 2 * (F1Int u w).natAbs) := Nat.dvd_gcd hd1_nat hd2_nat
  rw [Nat.gcd_mul_right, hcop_sq.gcd_eq_one, one_mul] at hd_gcd
  exact Int.dvd_natAbs.mp (Int.ofNat_dvd.mpr hd_gcd)

/-- **Linear `z`-Sublattice Bound on `s5Triples` (Optimal for `X₀ ≤ Z₀`)**:
For all `X₀, Z₀, E₀, A₀ ≥ 1`, fixing `(x, d)` and counting primitive `z` in the sheared strip
`|sQuad z x| ≤ 4 E₀ A₀`, `‖z‖_∞ < 2 Z₀` yields
`#(s5Triples X₀ Z₀ E₀ A₀) ≤ 13824 · E₀ · A₀ · Z₀ + 288 · X₀² · min(E₀, A₀)`. -/
lemma card_s5Triples_le_linear_z {X₀ Z₀ E₀ A₀ : ℕ}
    (hX₀ : 1 ≤ X₀) (hZ₀ : 1 ≤ Z₀) (hE₀ : 1 ≤ E₀) (hA₀ : 1 ≤ A₀) :
    ((s5Triples X₀ Z₀ E₀ A₀).card : ℝ) ≤
      13824 * (E₀ : ℝ) * (A₀ : ℝ) * (Z₀ : ℝ) +
        288 * (X₀ : ℝ) ^ 2 * (min E₀ A₀ : ℝ) := by
  set D₀ := min E₀ A₀
  have hD₀ : 1 ≤ D₀ := le_min hE₀ hA₀
  let S_min := s5MinTriples X₀ Z₀ E₀ A₀
  let S_x2 := S_min.filter fun t => X₀ ≤ t.1.2.natAbs
  let S_x1 := S_min.filter fun t => ¬ X₀ ≤ t.1.2.natAbs
  have hpart : S_min.card = S_x2.card + S_x1.card :=
    (Finset.card_filter_add_card_filter_not (s := S_min) (fun t => X₀ ≤ t.1.2.natAbs)).symm
  have hx1_le_x2 : S_x1.card ≤ S_x2.card := by
    refine Finset.card_le_card_of_injOn
      (fun t => ((t.1.2, t.1.1), (t.2.1.2, t.2.1.1), t.2.2)) ?_ ?_
    · intro ⟨x, z, d⟩ ht
      obtain ⟨htM, hnot2⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp ht)
      obtain ⟨hprod, hd_dvd, hS_le⟩ := Finset.mem_filter.mp htM
      obtain ⟨hx_f, hprod2⟩ := Finset.mem_product.mp hprod
      obtain ⟨hz_f, hd_ico⟩ := Finset.mem_product.mp hprod2
      obtain ⟨hx_box, hx_cop, hx_lo, hx_hi⟩ := Finset.mem_filter.mp hx_f
      obtain ⟨hz_box, hz_cop, hz1, hz2, hnsq, hz_lo, hz_hi⟩ := Finset.mem_filter.mp hz_f
      dsimp only at hnot2 hd_dvd hS_le hx_lo hx_hi hz_lo hz_hi
      have hx1_ge : X₀ ≤ x.1.natAbs := by
        unfold MaxNorm2 at hx_lo
        rcases max_choice x.1.natAbs x.2.natAbs with hm | hm <;> omega
      have hMx : MaxNorm2 (x.2, x.1) = MaxNorm2 x := max_comm _ _
      have hMz : MaxNorm2 (z.2, z.1) = MaxNorm2 z := max_comm _ _
      have hs_sw : sQuad (z.2, z.1) (x.2, x.1) = -sQuad z x := by
        unfold sQuad; dsimp; ring
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨?_, Finset.mem_product.mpr ⟨?_, hd_ico⟩⟩, ?_, ?_⟩, hx1_ge⟩)
      · refine Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩
        · rw [mem_intBox2_iff] at hx_box ⊢; rwa [hMx]
        · dsimp; rw [Int.gcd_comm]; exact hx_cop
        · rwa [hMx]
        · rwa [hMx]
      · refine Finset.mem_filter.mpr ⟨?_, ?_, hz2, hz1, ?_, ?_, ?_⟩
        · rw [mem_intBox2_iff] at hz_box ⊢; rwa [hMz]
        · dsimp; rw [Int.gcd_comm]; exact hz_cop
        · dsimp; rw [mul_comm]; exact hnsq
        · rwa [hMz]
        · rwa [hMz]
      · dsimp; rw [hs_sw]; exact dvd_neg.mpr hd_dvd
      · dsimp; rw [hs_sw, Int.natAbs_neg]; exact hS_le
    · intro ⟨⟨x₁, x₂⟩, ⟨z₁, z₂⟩, d₁⟩ _ ⟨⟨y₁, y₂⟩, ⟨w₁, w₂⟩, d₂⟩ _ heq
      dsimp at heq
      rcases Prod.mk.inj heq with ⟨hx_eq, hzd_eq⟩
      rcases Prod.mk.inj hx_eq with ⟨rfl, rfl⟩
      rcases Prod.mk.inj hzd_eq with ⟨hz_eq, rfl⟩
      rcases Prod.mk.inj hz_eq with ⟨rfl, rfl⟩
      rfl
  have hS_le_4 : (s5Triples X₀ Z₀ E₀ A₀).card ≤ 4 * S_x2.card := by
    have h2 := card_s5Triples_le_two_s5MinTriples X₀ Z₀ E₀ A₀
    change (s5Triples X₀ Z₀ E₀ A₀).card ≤ 2 * S_min.card at h2
    omega
  let X_set := (intBox2 (2 * X₀)).filter fun x => Int.gcd x.1 x.2 = 1 ∧ X₀ ≤ x.2.natAbs
  let D_set := Finset.Ico D₀ (2 * D₀)
  let Z_fib (x : ℤ × ℤ) (d : ℕ) : Finset (ℤ × ℤ) :=
    (intBox2 (2 * Z₀)).filter fun z =>
      Int.gcd z.1 z.2 = 1 ∧ (d : ℤ) ∣ sQuad z x ∧ (sQuad z x).natAbs ≤ 4 * E₀ * A₀
  have hS_x2_sub : S_x2 ⊆
      X_set.biUnion fun x => D_set.biUnion fun d =>
        (Z_fib x d).image fun z => (x, z, d) := by
    intro ⟨x, z, d⟩ ht
    obtain ⟨htM, hx2_ge⟩ := Finset.mem_filter.mp ht
    obtain ⟨hprod, hd_dvd, hS_le⟩ := Finset.mem_filter.mp htM
    obtain ⟨hx_f, hprod2⟩ := Finset.mem_product.mp hprod
    obtain ⟨hz_f, hd_ico⟩ := Finset.mem_product.mp hprod2
    obtain ⟨hx_box, hx_cop, _, _⟩ := Finset.mem_filter.mp hx_f
    obtain ⟨hz_box, hz_cop, _, _, _, _, _⟩ := Finset.mem_filter.mp hz_f
    refine Finset.mem_biUnion.mpr ⟨x, Finset.mem_filter.mpr ⟨hx_box, hx_cop, hx2_ge⟩,
      Finset.mem_biUnion.mpr ⟨d, hd_ico, Finset.mem_image.mpr
        ⟨z, Finset.mem_filter.mpr ⟨hz_box, hz_cop, hd_dvd, hS_le⟩, rfl⟩⟩⟩
  have hX₀_pos_r : (0 : ℝ) < (X₀ : ℝ) := by exact_mod_cast hX₀
  have hX₀_sq_pos : (0 : ℝ) < (X₀ : ℝ) ^ 2 := sq_pos_of_pos hX₀_pos_r
  have hZ_fib_bound : ∀ x ∈ X_set, ∀ d ∈ D_set,
      ((Z_fib x d).card : ℝ) ≤
        (96 * (E₀ : ℝ) * (A₀ : ℝ) * (Z₀ : ℝ)) / ((D₀ : ℝ) * (X₀ : ℝ) ^ 2) + 2 := by
    intro x hx d hd
    obtain ⟨_, hx_cop, hx2_ge⟩ := Finset.mem_filter.mp hx
    obtain ⟨hd_lo, _⟩ := Finset.mem_Ico.mp hd
    have hd_pos : 1 ≤ d := hD₀.trans hd_lo
    let α : ℝ := ((x.1 : ℝ) ^ 2) / ((x.2 : ℝ) ^ 2)
    let W₁ : ℝ := (4 * (E₀ : ℝ) * (A₀ : ℝ)) / ((X₀ : ℝ) ^ 2)
    let W₂ : ℝ := 2 * (Z₀ : ℝ)
    have hW₁_pos : 0 < W₁ := by
      dsimp [W₁]
      have : (0 : ℝ) < (E₀ : ℝ) := by exact_mod_cast hE₀
      have : (0 : ℝ) < (A₀ : ℝ) := by exact_mod_cast hA₀
      positivity
    have hW₂_pos : 0 < W₂ := by
      dsimp [W₂]
      have : (0 : ℝ) < (Z₀ : ℝ) := by exact_mod_cast hZ₀
      positivity
    let L : Set (ℤ × ℤ) := { z | (d : ℤ) ∣ sQuad z x }
    have hsub_shear : Z_fib x d ⊆
        (intShearRect2 α W₁ W₂).filter fun z => z ∈ L ∧ Int.gcd z.1 z.2 = 1 := by
      intro z hz
      obtain ⟨hz_box, hz_cop, hd_dvd, hS_le⟩ := Finset.mem_filter.mp hz
      refine Finset.mem_filter.mpr ⟨mem_intShearRect2_iff.mpr ⟨?_, ?_⟩, hd_dvd, hz_cop⟩
      · have hx2_r : (X₀ : ℝ) ≤ (x.2.natAbs : ℝ) := by exact_mod_cast hx2_ge
        have hx2_sq_ge : (X₀ : ℝ) ^ 2 ≤ (x.2 : ℝ) ^ 2 := by
          have habs_sq : (x.2.natAbs : ℝ) ^ 2 = (x.2 : ℝ) ^ 2 := by
            rw [← sq_abs]; simp
          rw [← habs_sq]
          exact pow_le_pow_left₀ (by positivity) hx2_r 2
        have hx2_sq_pos : (0 : ℝ) < (x.2 : ℝ) ^ 2 := lt_of_lt_of_le hX₀_sq_pos hx2_sq_ge
        have hx2_ne : (x.2 : ℝ) ≠ 0 := fun h0 => by simp [h0] at hx2_sq_pos
        have hid : (z.1 : ℝ) - α * (z.2 : ℝ) = -((sQuad z x : ℝ) / ((x.2 : ℝ) ^ 2)) := by
          dsimp [α]; unfold sQuad; field_simp [hx2_ne]; push_cast; ring
        have hS_r : |(sQuad z x : ℝ)| ≤ 4 * (E₀ : ℝ) * (A₀ : ℝ) := by
          have h1 : ((sQuad z x).natAbs : ℝ) = |(sQuad z x : ℝ)| := by simp
          rw [← h1]; exact_mod_cast hS_le
        rw [hid, abs_neg, abs_div, abs_of_pos hx2_sq_pos]
        calc |(sQuad z x : ℝ)| / ((x.2 : ℝ) ^ 2)
            ≤ (4 * (E₀ : ℝ) * (A₀ : ℝ)) / ((x.2 : ℝ) ^ 2) :=
              div_le_div_of_nonneg_right hS_r hx2_sq_pos.le
          _ ≤ (4 * (E₀ : ℝ) * (A₀ : ℝ)) / ((X₀ : ℝ) ^ 2) :=
              div_le_div_of_nonneg_left (by positivity) hX₀_sq_pos hx2_sq_ge
      · have hz2_le : z.2.natAbs ≤ 2 * Z₀ :=
          (le_max_right _ _).trans (mem_intBox2_iff.mp hz_box)
        have h1 : |(z.2 : ℝ)| = (z.2.natAbs : ℝ) := by simp
        rw [h1]; dsimp [W₂]; exact_mod_cast hz2_le
    have hlat := card_prim_sublattice_shear_le (L := L) (α := α) hW₁_pos hW₂_pos hd_pos
      (by simp [L, sQuad])
      (fun {u w} hu hw => by
        show (d : ℤ) ∣ sQuad (u.1 + w.1, u.2 + w.2) x
        have : sQuad (u.1 + w.1, u.2 + w.2) x = sQuad u x + sQuad w x := by
          unfold sQuad; dsimp; ring
        rw [this]; exact dvd_add hu hw)
      (fun {u w} hu hw => by
        show (d : ℤ) ∣ sQuad (u.1 - w.1, u.2 - w.2) x
        have : sQuad (u.1 - w.1, u.2 - w.2) x = sQuad u x - sQuad w x := by
          unfold sQuad; dsimp; ring
        rw [this]; exact dvd_sub hu hw)
      (fun {u w} hu hw => sQuad_sublattice_det_dvd hx_cop hu hw)
    have hd_ge_r : (D₀ : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_lo
    have hD₀_pos_r : (0 : ℝ) < (D₀ : ℝ) := by exact_mod_cast hD₀
    calc ((Z_fib x d).card : ℝ)
        ≤ (((intShearRect2 α W₁ W₂).filter fun z => z ∈ L ∧ Int.gcd z.1 z.2 = 1).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub_shear
      _ ≤ (12 * W₁ * W₂) / (d : ℝ) + 2 := by convert hlat
      _ ≤ (12 * W₁ * W₂) / (D₀ : ℝ) + 2 :=
          add_le_add_left
            (div_le_div_of_nonneg_left
              (mul_nonneg (mul_nonneg (by norm_num) hW₁_pos.le) hW₂_pos.le)
              hD₀_pos_r hd_ge_r) 2
      _ = (96 * (E₀ : ℝ) * (A₀ : ℝ) * (Z₀ : ℝ)) / ((D₀ : ℝ) * (X₀ : ℝ) ^ 2) + 2 := by
          dsimp [W₁, W₂]; ring
  have hX_card : (X_set.card : ℝ) ≤ 36 * (X₀ : ℝ) ^ 2 := by
    have h1 : X_set.card ≤ (intBox2 (2 * X₀)).card := Finset.card_filter_le _ _
    have h2 : (intBox2 (2 * X₀)).card ≤ 9 * (2 * X₀) ^ 2 :=
      card_intBox2_le_nine_sq (by omega)
    have h3 : X_set.card ≤ 36 * X₀ ^ 2 := by nlinarith
    exact_mod_cast h3
  have hD_card : (D_set.card : ℝ) = (D₀ : ℝ) := by
    dsimp [D_set]; rw [Nat.card_Ico, show 2 * D₀ - D₀ = D₀ by omega]
  have hSx2_r : (S_x2.card : ℝ) ≤
      ∑ x ∈ X_set, ∑ d ∈ D_set, ((Z_fib x d).card : ℝ) := by
    have hnat : S_x2.card ≤ ∑ x ∈ X_set, ∑ d ∈ D_set, (Z_fib x d).card := by
      calc S_x2.card
          ≤ (X_set.biUnion fun x => D_set.biUnion fun d =>
              (Z_fib x d).image fun z => (x, z, d)).card := Finset.card_le_card hS_x2_sub
        _ ≤ ∑ x ∈ X_set, (D_set.biUnion fun d =>
              (Z_fib x d).image fun z => (x, z, d)).card := Finset.card_biUnion_le
        _ ≤ ∑ x ∈ X_set, ∑ d ∈ D_set, ((Z_fib x d).image fun z => (x, z, d)).card :=
            Finset.sum_le_sum fun x _ => Finset.card_biUnion_le
        _ ≤ ∑ x ∈ X_set, ∑ d ∈ D_set, (Z_fib x d).card :=
            Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun d _ => Finset.card_image_le
    exact_mod_cast hnat
  have hD₀_ne : (D₀ : ℝ) ≠ 0 := by
    have : (0 : ℝ) < (D₀ : ℝ) := by exact_mod_cast hD₀
    exact this.ne'
  have hX₀_ne : (X₀ : ℝ) ≠ 0 := hX₀_pos_r.ne'
  calc ((s5Triples X₀ Z₀ E₀ A₀).card : ℝ)
      ≤ 4 * (S_x2.card : ℝ) := by exact_mod_cast hS_le_4
    _ ≤ 4 * (∑ x ∈ X_set, ∑ d ∈ D_set, ((Z_fib x d).card : ℝ)) :=
        mul_le_mul_of_nonneg_left hSx2_r (by norm_num)
    _ ≤ 4 * (∑ _x ∈ X_set, ∑ _d ∈ D_set,
          ((96 * (E₀ : ℝ) * (A₀ : ℝ) * (Z₀ : ℝ)) / ((D₀ : ℝ) * (X₀ : ℝ) ^ 2) + 2)) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun d hd => hZ_fib_bound x hx d hd)
          (by norm_num)
    _ = 4 * ((X_set.card : ℝ) * ((D₀ : ℝ) *
          ((96 * (E₀ : ℝ) * (A₀ : ℝ) * (Z₀ : ℝ)) / ((D₀ : ℝ) * (X₀ : ℝ) ^ 2) + 2))) := by
        simp only [Finset.sum_const, nsmul_eq_mul, hD_card]
    _ ≤ 4 * ((36 * (X₀ : ℝ) ^ 2) * ((D₀ : ℝ) *
          ((96 * (E₀ : ℝ) * (A₀ : ℝ) * (Z₀ : ℝ)) / ((D₀ : ℝ) * (X₀ : ℝ) ^ 2) + 2))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hX_card (by positivity)) (by norm_num)
    _ = 13824 * (E₀ : ℝ) * (A₀ : ℝ) * (Z₀ : ℝ) +
          288 * (X₀ : ℝ) ^ 2 * (D₀ : ℝ) := by
        field_simp [hD₀_ne, hX₀_ne]; ring
    _ = 13824 * (E₀ : ℝ) * (A₀ : ℝ) * (Z₀ : ℝ) +
          288 * (X₀ : ℝ) ^ 2 * (min E₀ A₀ : ℝ) := by
        dsimp [D₀]; rw [Nat.cast_min]

/-- **Pointwise Hyperbola-Band Divisor Lattice Bound in `x` (`|sQuad z x| ≤ 4 E₀ A₀`)**:
Covering `{ x ∈ intBox2 (2 X₀) : |sQuad z x| ≤ 4 E₀ A₀ }` by at most
`9 + 2 log(max(32 X₀² Z₀ / (E₀ A₀), 1))` dyadic sheared parallelograms of area
`8 E₀ A₀ / √|z₁ z₂|` improves `W₁ W₂` from `X₀²` to `E₀ A₀ / √|z₁ z₂|`. -/
lemma card_prim_sQuad_dvd_hyperbola_pointwise_le {z : ℤ × ℤ} {X₀ Z₀ E₀ A₀ d : ℕ}
    (hz_cop : Int.gcd z.1 z.2 = 1) (hz1 : z.1 ≠ 0) (hz2 : z.2 ≠ 0)
    (hz_le : z.1.natAbs ≤ z.2.natAbs) (hz2_hi : z.2.natAbs < 2 * Z₀)
    (hX₀ : 1 ≤ X₀) (hZ₀ : 1 ≤ Z₀) (hE₀ : 1 ≤ E₀) (hA₀ : 1 ≤ A₀) (hd : 1 ≤ d) :
    (((intBox2 (2 * X₀)).filter fun x =>
        Int.gcd x.1 x.2 = 1 ∧ (d : ℤ) ∣ sQuad z x ∧
          (sQuad z x).natAbs ≤ 4 * E₀ * A₀).card : ℝ) ≤
      (9 + 2 * Real.log (max ((32 * (X₀ : ℝ) ^ 2 * (Z₀ : ℝ)) /
        ((E₀ : ℝ) * (A₀ : ℝ))) 1)) *
      (((192 * (E₀ : ℝ) * (A₀ : ℝ)) / Real.sqrt (((z.1 * z.2).natAbs : ℝ))) *
        ((((eBad (2 * (z.1 * z.2).natAbs) d).divisors.card : ℝ) *
          Real.sqrt (Nat.gcd (eBad (2 * (z.1 * z.2).natAbs) d) (z.1 * z.2).natAbs : ℝ)) /
          (eBad (2 * (z.1 * z.2).natAbs) d : ℝ)) *
        (((∑ u ∈ (eGood (2 * (z.1 * z.2).natAbs) d).divisors, chiZ (z.1 * z.2) u : ℤ) : ℝ) /
          (eGood (2 * (z.1 * z.2).natAbs) d : ℝ)) +
      4 * (d.divisors.card : ℝ)) := by
  have hz1_pos : (0 : ℝ) < (z.1.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hz1
  have hz2_pos : (0 : ℝ) < (z.2.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hz2
  have hE₀_pos : (0 : ℝ) < (E₀ : ℝ) := by exact_mod_cast hE₀
  have hA₀_pos : (0 : ℝ) < (A₀ : ℝ) := by exact_mod_cast hA₀
  have hX₀_pos : (0 : ℝ) < (X₀ : ℝ) := by exact_mod_cast hX₀
  have hZ₀_pos : (0 : ℝ) < (Z₀ : ℝ) := by exact_mod_cast hZ₀
  let Δ : ℝ := (4 * (E₀ : ℝ) * (A₀ : ℝ)) / (z.2.natAbs : ℝ)
  have hΔ_pos : 0 < Δ := by dsimp [Δ]; positivity
  have hsΔ_pos : 0 < Real.sqrt Δ := Real.sqrt_pos.mpr hΔ_pos
  let β : ℝ := Real.sqrt ((z.1.natAbs : ℝ) / (z.2.natAbs : ℝ))
  have hβ_pos : 0 < β := Real.sqrt_pos.mpr (div_pos hz1_pos hz2_pos)
  have hβ_le1 : β ≤ 1 := by
    dsimp [β]
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt ((div_le_one hz2_pos).mpr (by exact_mod_cast hz_le))
  have hz2_mul_β : (z.2.natAbs : ℝ) * β = Real.sqrt (((z.1 * z.2).natAbs : ℝ)) := by
    calc (z.2.natAbs : ℝ) * β
        = Real.sqrt ((z.2.natAbs : ℝ) ^ 2) *
            Real.sqrt ((z.1.natAbs : ℝ) / (z.2.natAbs : ℝ)) := by
          rw [Real.sqrt_sq hz2_pos.le]
      _ = Real.sqrt ((z.2.natAbs : ℝ) ^ 2 * ((z.1.natAbs : ℝ) / (z.2.natAbs : ℝ))) := by
          rw [← Real.sqrt_mul (sq_nonneg _)]
      _ = Real.sqrt (((z.1 * z.2).natAbs : ℝ)) := by
          congr 1; rw [Int.natAbs_mul, Nat.cast_mul]; field_simp [hz2_pos.ne']
  have harea_eq : (2 * Δ) / β =
      (8 * (E₀ : ℝ) * (A₀ : ℝ)) / Real.sqrt (((z.1 * z.2).natAbs : ℝ)) := by
    calc (2 * Δ) / β
        = (8 * (E₀ : ℝ) * (A₀ : ℝ)) / ((z.2.natAbs : ℝ) * β) := by
          dsimp [Δ]; field_simp [hz2_pos.ne', hβ_pos.ne']; ring
      _ = (8 * (E₀ : ℝ) * (A₀ : ℝ)) / Real.sqrt (((z.1 * z.2).natAbs : ℝ)) := by
          rw [hz2_mul_β]
  let M_rat : ℝ := max ((32 * (X₀ : ℝ) ^ 2 * (Z₀ : ℝ)) / ((E₀ : ℝ) * (A₀ : ℝ))) 1
  let J_max : ℕ := Nat.floor (Real.log M_rat) + 3
  have hJ_cover : 2 * (X₀ : ℝ) ≤ (2 : ℝ) ^ J_max * Real.sqrt Δ := by
    have hlog4_gt1 : (1 : ℝ) < Real.log 4 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      linarith [exp_one_lt_three]
    have hlogM_lt : Real.log M_rat < (J_max : ℝ) := by
      have h1 : Real.log M_rat < (Nat.floor (Real.log M_rat) : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have h2 : (J_max : ℝ) = (Nat.floor (Real.log M_rat) : ℝ) + 3 := Nat.cast_add _ _
      linarith
    have h4pow : M_rat ≤ (4 : ℝ) ^ J_max := by
      have hM_pos : 0 < M_rat := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      rw [← Real.log_le_log_iff hM_pos (by positivity), Real.log_pow]
      have hJ_pos : (0 : ℝ) < (J_max : ℝ) := by dsimp [J_max]; positivity
      nlinarith
    have hrat_le : (4 * (X₀ : ℝ) ^ 2) / Δ ≤ M_rat := by
      refine le_trans ?_ (le_max_left _ _)
      have hz2_lt : (z.2.natAbs : ℝ) ≤ 2 * (Z₀ : ℝ) := by exact_mod_cast hz2_hi.le
      have h1 : (4 * (X₀ : ℝ) ^ 2) / Δ =
          ((X₀ : ℝ) ^ 2 * (z.2.natAbs : ℝ)) / ((E₀ : ℝ) * (A₀ : ℝ)) := by
        dsimp [Δ]; field_simp [hz2_pos.ne', hE₀_pos.ne', hA₀_pos.ne']
      rw [h1]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      nlinarith [sq_nonneg (X₀ : ℝ)]
    have hsq : (2 * (X₀ : ℝ)) ^ 2 ≤ ((2 : ℝ) ^ J_max * Real.sqrt Δ) ^ 2 := by
      have hrhs_sq : ((2 : ℝ) ^ J_max * Real.sqrt Δ) ^ 2 = (4 : ℝ) ^ J_max * Δ := by
        rw [mul_pow, Real.sq_sqrt hΔ_pos.le]
        have h4_eq : ((2 : ℝ) ^ J_max) ^ 2 = (4 : ℝ) ^ J_max := by
          rw [← pow_mul, mul_comm, pow_mul]; norm_num
        rw [h4_eq]
      rw [hrhs_sq]
      have h1 : 4 * (X₀ : ℝ) ^ 2 ≤ (4 : ℝ) ^ J_max * Δ :=
        (div_le_iff₀ hΔ_pos).mp (hrat_le.trans h4pow)
      linarith [show (2 * (X₀ : ℝ)) ^ 2 = 4 * (X₀ : ℝ) ^ 2 by ring]
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hsq
  let R₀ : Finset (ℤ × ℤ) := intShearRect2 0 (2 * Real.sqrt Δ) (Real.sqrt Δ / β)
  let R_pos (j : ℕ) : Finset (ℤ × ℤ) :=
    intShearRect2 β (Real.sqrt Δ / (2 : ℝ) ^ j) (((2 : ℝ) ^ (j + 1) * Real.sqrt Δ) / β)
  let R_neg (j : ℕ) : Finset (ℤ × ℤ) :=
    intShearRect2 (-β) (Real.sqrt Δ / (2 : ℝ) ^ j) (((2 : ℝ) ^ (j + 1) * Real.sqrt Δ) / β)
  let S_hyp := (intBox2 (2 * X₀)).filter fun x =>
    Int.gcd x.1 x.2 = 1 ∧ (d : ℤ) ∣ sQuad z x ∧ (sQuad z x).natAbs ≤ 4 * E₀ * A₀
  let P (x : ℤ × ℤ) : Prop := Int.gcd x.1 x.2 = 1 ∧ (d : ℤ) ∣ sQuad z x
  have hcover : S_hyp ⊆
      (R₀.filter P) ∪
        ((Finset.range J_max).biUnion fun j => (R_pos j).filter P ∪ (R_neg j).filter P) := by
    intro x hx
    obtain ⟨hx_box, hx_cop, hd_dvd, hS_le⟩ := Finset.mem_filter.mp hx
    have hP : P x := ⟨hx_cop, hd_dvd⟩
    have hx2_le : |(x.2 : ℝ)| ≤ 2 * (X₀ : ℝ) := by
      have h1 : x.2.natAbs ≤ 2 * X₀ := (le_max_right _ _).trans (mem_intBox2_iff.mp hx_box)
      have h2 : |(x.2 : ℝ)| = (x.2.natAbs : ℝ) := by simp
      rw [h2]; exact_mod_cast h1
    have hS_real : |(z.2 : ℝ) * (x.1 : ℝ) ^ 2 - (z.1 : ℝ) * (x.2 : ℝ) ^ 2| ≤
        4 * (E₀ : ℝ) * (A₀ : ℝ) := by
      have h1 : ((sQuad z x).natAbs : ℝ) = |(sQuad z x : ℝ)| := by simp
      have h2 : (sQuad z x : ℝ) = (z.2 : ℝ) * (x.1 : ℝ) ^ 2 - (z.1 : ℝ) * (x.2 : ℝ) ^ 2 := by
        unfold sQuad; push_cast; rfl
      rw [← h2, ← h1]; exact_mod_cast hS_le
    have hz2_abs : |(z.2 : ℝ)| = (z.2.natAbs : ℝ) := by simp
    have hz1_abs : |(z.1 : ℝ)| = (z.1.natAbs : ℝ) := by simp
    have hdiv_z2 : |(x.1 : ℝ) ^ 2 - ((z.1 : ℝ) / (z.2 : ℝ)) * (x.2 : ℝ) ^ 2| ≤ Δ := by
      have h1 : (x.1 : ℝ) ^ 2 - ((z.1 : ℝ) / (z.2 : ℝ)) * (x.2 : ℝ) ^ 2 =
          ((z.2 : ℝ) * (x.1 : ℝ) ^ 2 - (z.1 : ℝ) * (x.2 : ℝ) ^ 2) / (z.2 : ℝ) := by
        have hz2_r : (z.2 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hz2
        field_simp [hz2_r]
      rw [h1, abs_div, hz2_abs]
      exact div_le_div_of_nonneg_right hS_real hz2_pos.le
    have hβ_sq : β ^ 2 = |(z.1 : ℝ)| / |(z.2 : ℝ)| := by
      dsimp [β]; rw [Real.sq_sqrt (div_nonneg hz1_pos.le hz2_pos.le), hz1_abs, hz2_abs]
    rcases lt_or_ge ((z.1 : ℝ) / (z.2 : ℝ)) 0 with hneg | hnn
    · apply Finset.mem_union_left
      dsimp only [R₀]; rw [Finset.mem_filter, mem_intShearRect2_iff]
      refine ⟨⟨?_, ?_⟩, hP⟩
      · have hratio : (z.1 : ℝ) / (z.2 : ℝ) = -(β ^ 2) := by
          have habs : |(z.1 : ℝ) / (z.2 : ℝ)| = β ^ 2 := by rw [abs_div, hβ_sq]
          rw [abs_of_neg hneg] at habs; linarith
        rw [hratio] at hdiv_z2
        have hsum_sq : (x.1 : ℝ) ^ 2 + (β * (x.2 : ℝ)) ^ 2 ≤ Δ := by
          have hnn_lhs : 0 ≤ (x.1 : ℝ) ^ 2 - -(β ^ 2) * (x.2 : ℝ) ^ 2 := by
            have : (x.1 : ℝ) ^ 2 - -(β ^ 2) * (x.2 : ℝ) ^ 2 =
                (x.1 : ℝ) ^ 2 + (β * (x.2 : ℝ)) ^ 2 := by ring
            rw [this]; positivity
          rw [abs_of_nonneg hnn_lhs] at hdiv_z2
          linarith [show (x.1 : ℝ) ^ 2 - -(β ^ 2) * (x.2 : ℝ) ^ 2 =
              (x.1 : ℝ) ^ 2 + (β * (x.2 : ℝ)) ^ 2 by ring]
        have hx1_sq : |(x.1 : ℝ)| ^ 2 ≤ (2 * Real.sqrt Δ) ^ 2 := by
          rw [sq_abs, mul_pow, Real.sq_sqrt hΔ_pos.le]
          nlinarith [sq_nonneg (β * (x.2 : ℝ))]
        simpa using le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hx1_sq
      · have hratio : (z.1 : ℝ) / (z.2 : ℝ) = -(β ^ 2) := by
          have habs : |(z.1 : ℝ) / (z.2 : ℝ)| = β ^ 2 := by rw [abs_div, hβ_sq]
          rw [abs_of_neg hneg] at habs; linarith
        rw [hratio] at hdiv_z2
        have hsum_sq : (x.1 : ℝ) ^ 2 + (β * (x.2 : ℝ)) ^ 2 ≤ Δ := by
          have : (x.1 : ℝ) ^ 2 - -(β ^ 2) * (x.2 : ℝ) ^ 2 =
              (x.1 : ℝ) ^ 2 + (β * (x.2 : ℝ)) ^ 2 := by ring
          rw [this, abs_of_nonneg (by positivity)] at hdiv_z2
          exact hdiv_z2
        have hx2_sq : (β * |(x.2 : ℝ)|) ^ 2 ≤ (Real.sqrt Δ) ^ 2 := by
          rw [mul_pow, sq_abs, Real.sq_sqrt hΔ_pos.le]
          nlinarith [sq_nonneg (x.1 : ℝ)]
        have hbx2 : β * |(x.2 : ℝ)| ≤ Real.sqrt Δ :=
          le_of_pow_le_pow_left₀ (by norm_num) hsΔ_pos.le hx2_sq
        rwa [le_div_iff₀ hβ_pos, mul_comm]
    · have hratio : (z.1 : ℝ) / (z.2 : ℝ) = β ^ 2 := by
        have habs : |(z.1 : ℝ) / (z.2 : ℝ)| = β ^ 2 := by rw [abs_div, hβ_sq]
        rwa [abs_of_nonneg hnn] at habs
      rw [hratio] at hdiv_z2
      rcases le_or_gt (β * |(x.2 : ℝ)|) (Real.sqrt Δ) with hsm | hlg
      · apply Finset.mem_union_left
        dsimp only [R₀]; rw [Finset.mem_filter, mem_intShearRect2_iff]
        refine ⟨⟨?_, ?_⟩, hP⟩
        · have hbx2_sq : β ^ 2 * (x.2 : ℝ) ^ 2 ≤ Δ := by
            have h1 : (β * |(x.2 : ℝ)|) ^ 2 ≤ (Real.sqrt Δ) ^ 2 :=
              pow_le_pow_left₀ (by positivity) hsm 2
            rw [mul_pow, sq_abs, Real.sq_sqrt hΔ_pos.le] at h1
            exact h1
          have hx1_sq : |(x.1 : ℝ)| ^ 2 ≤ (2 * Real.sqrt Δ) ^ 2 := by
            rw [sq_abs, mul_pow, Real.sq_sqrt hΔ_pos.le]
            have := (abs_le.mp hdiv_z2).2
            linarith
          simpa using le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hx1_sq
        · rwa [le_div_iff₀ hβ_pos, mul_comm]
      · apply Finset.mem_union_right
        have hex_j : ∃ j ∈ Finset.range J_max,
            (2 : ℝ) ^ j * Real.sqrt Δ < β * |(x.2 : ℝ)| ∧
            β * |(x.2 : ℝ)| ≤ (2 : ℝ) ^ (j + 1) * Real.sqrt Δ := by
          let F := (Finset.range (J_max + 1)).filter
            fun k => β * |(x.2 : ℝ)| ≤ (2 : ℝ) ^ k * Real.sqrt Δ
          have hJ_in_F : J_max ∈ F := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self _), ?_⟩
            calc β * |(x.2 : ℝ)| ≤ 1 * (2 * (X₀ : ℝ)) :=
                  mul_le_mul hβ_le1 hx2_le (abs_nonneg _) zero_le_one
              _ = 2 * (X₀ : ℝ) := one_mul _
              _ ≤ (2 : ℝ) ^ J_max * Real.sqrt Δ := hJ_cover
          have hF_ne : F.Nonempty := ⟨J_max, hJ_in_F⟩
          let k₀ := F.min' hF_ne
          have hk₀_mem : k₀ ∈ F := Finset.min'_mem F hF_ne
          have hk₀_ne0 : k₀ ≠ 0 := by
            intro h0
            have := (Finset.mem_filter.mp (h0 ▸ hk₀_mem)).2
            simp only [pow_zero, one_mul] at this
            linarith
          have hk₀_le : k₀ ≤ J_max := Finset.min'_le F J_max hJ_in_F
          refine ⟨k₀ - 1, Finset.mem_range.mpr (by omega), ?_, ?_⟩
          · by_contra hnot
            have hj_in_F : k₀ - 1 ∈ F := Finset.mem_filter.mpr
              ⟨Finset.mem_range.mpr (by omega), not_lt.mp hnot⟩
            have : k₀ ≤ k₀ - 1 := Finset.min'_le F (k₀ - 1) hj_in_F
            omega
          · rw [show k₀ - 1 + 1 = k₀ by omega]
            exact (Finset.mem_filter.mp hk₀_mem).2
        obtain ⟨j, hj_range, hlo_j, hhi_j⟩ := hex_j
        refine Finset.mem_biUnion.mpr ⟨j, hj_range, ?_⟩
        have hx2_j : |(x.2 : ℝ)| ≤ ((2 : ℝ) ^ (j + 1) * Real.sqrt Δ) / β := by
          rwa [le_div_iff₀ hβ_pos, mul_comm]
        set u₁ : ℝ := (x.1 : ℝ) - β * (x.2 : ℝ)
        set u₂ : ℝ := (x.1 : ℝ) + β * (x.2 : ℝ)
        have hprod_u : |u₁| * |u₂| ≤ Δ := by
          rw [← abs_mul]
          have : u₁ * u₂ = (x.1 : ℝ) ^ 2 - β ^ 2 * (x.2 : ℝ) ^ 2 := by dsimp [u₁, u₂]; ring
          rwa [this]
        have hsum_u : 2 * ((2 : ℝ) ^ j * Real.sqrt Δ) < |u₁| + |u₂| := by
          have hdiff : 2 * (β * |(x.2 : ℝ)|) = |u₂ - u₁| := by
            have : u₂ - u₁ = (2 * β) * (x.2 : ℝ) := by dsimp [u₁, u₂]; ring
            have h2β_pos : 0 < 2 * β := by linarith
            rw [this, abs_mul, abs_of_pos h2β_pos]; ring
          have htri : |u₂ - u₁| ≤ |u₂| + |u₁| := abs_sub _ _
          linarith
        have hor : (2 : ℝ) ^ j * Real.sqrt Δ < |u₂| ∨ (2 : ℝ) ^ j * Real.sqrt Δ < |u₁| := by
          by_contra hboth
          rw [not_or, not_lt, not_lt] at hboth
          linarith [hboth.1, hboth.2]
        have hdiv_sqrt : Δ / ((2 : ℝ) ^ j * Real.sqrt Δ) = Real.sqrt Δ / (2 : ℝ) ^ j := by
          have h2j_ne : ((2 : ℝ) ^ j) ≠ 0 := pow_ne_zero j (by norm_num)
          rw [eq_div_iff h2j_ne, div_mul_eq_mul_div, div_eq_iff (mul_ne_zero h2j_ne hsΔ_pos.ne')]
          conv_lhs => rw [← Real.sq_sqrt hΔ_pos.le]
          ring
        rcases hor with hu₂_gt | hu₁_gt
        · apply Finset.mem_union_left
          dsimp only [R_pos]; rw [Finset.mem_filter, mem_intShearRect2_iff]
          refine ⟨⟨?_, hx2_j⟩, hP⟩
          change |u₁| ≤ Real.sqrt Δ / (2 : ℝ) ^ j
          have hpos_j : 0 < (2 : ℝ) ^ j * Real.sqrt Δ := by positivity
          calc |u₁| ≤ Δ / |u₂| := (le_div_iff₀ (lt_trans hpos_j hu₂_gt)).mpr hprod_u
            _ ≤ Δ / ((2 : ℝ) ^ j * Real.sqrt Δ) :=
                div_le_div_of_nonneg_left hΔ_pos.le hpos_j hu₂_gt.le
            _ = Real.sqrt Δ / (2 : ℝ) ^ j := hdiv_sqrt
        · apply Finset.mem_union_right
          dsimp only [R_neg]; rw [Finset.mem_filter, mem_intShearRect2_iff]
          refine ⟨⟨?_, hx2_j⟩, hP⟩
          have hu₂_eq : (x.1 : ℝ) - (-β) * (x.2 : ℝ) = u₂ := by dsimp [u₂]; ring
          rw [hu₂_eq]
          have hpos_j : 0 < (2 : ℝ) ^ j * Real.sqrt Δ := by positivity
          calc |u₂| ≤ Δ / |u₁| :=
                (le_div_iff₀ (lt_trans hpos_j hu₁_gt)).mpr (by rw [mul_comm]; exact hprod_u)
            _ ≤ Δ / ((2 : ℝ) ^ j * Real.sqrt Δ) :=
                div_le_div_of_nonneg_left hΔ_pos.le hpos_j hu₁_gt.le
            _ = Real.sqrt Δ / (2 : ℝ) ^ j := hdiv_sqrt
  have hpt_all : ∀ {α_r W₁_r W₂_r : ℝ}, 0 < W₁_r → 0 < W₂_r →
      (((intShearRect2 α_r W₁_r W₂_r).filter P).card : ℝ) ≤
        (24 * W₁_r * W₂_r) *
          ((((eBad (2 * (z.1 * z.2).natAbs) d).divisors.card : ℝ) *
            Real.sqrt (Nat.gcd (eBad (2 * (z.1 * z.2).natAbs) d) (z.1 * z.2).natAbs : ℝ)) /
            (eBad (2 * (z.1 * z.2).natAbs) d : ℝ)) *
          (((∑ u ∈ (eGood (2 * (z.1 * z.2).natAbs) d).divisors, chiZ (z.1 * z.2) u : ℤ) : ℝ) /
            (eGood (2 * (z.1 * z.2).natAbs) d : ℝ)) +
        4 * (d.divisors.card : ℝ) :=
    fun hW1 hW2 => card_prim_sQuad_dvd_shear_pointwise_le hz_cop hz1 hz2 hW1 hW2 hd
  have hchi_nn : (0 : ℝ) ≤
      ((∑ u ∈ (eGood (2 * (z.1 * z.2).natAbs) d).divisors, chiZ (z.1 * z.2) u : ℤ) : ℝ) := by
    exact_mod_cast sum_chiZ_divisors_nonneg (z.1 * z.2)
      (eGood_pos (2 * (z.1 * z.2).natAbs) d)
  generalize eBad (2 * (z.1 * z.2).natAbs) d = b_val at hpt_all ⊢
  generalize eGood (2 * (z.1 * z.2).natAbs) d = g_val at hpt_all hchi_nn ⊢
  generalize Nat.gcd b_val (z.1 * z.2).natAbs = gz_val at hpt_all ⊢
  set B_unit : ℝ :=
    (((192 * (E₀ : ℝ) * (A₀ : ℝ)) / Real.sqrt (((z.1 * z.2).natAbs : ℝ))) *
      (((b_val.divisors.card : ℝ) * Real.sqrt (gz_val : ℝ)) / (b_val : ℝ)) *
      (((∑ u ∈ g_val.divisors, chiZ (z.1 * z.2) u : ℤ) : ℝ) / (g_val : ℝ)) +
    4 * (d.divisors.card : ℝ))
  have hB_nn : 0 ≤ B_unit := by
    dsimp [B_unit]
    refine add_nonneg (mul_nonneg (mul_nonneg ?_ ?_) (div_nonneg hchi_nn (Nat.cast_nonneg _)))
      (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
    · exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hE₀_pos.le) hA₀_pos.le)
        (Real.sqrt_nonneg _)
    · exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)) (Nat.cast_nonneg _)
  have hrect_bound : ∀ {α_r W₁_r W₂_r : ℝ}, 0 < W₁_r → 0 < W₂_r →
      W₁_r * W₂_r = (2 * Δ) / β →
      (((intShearRect2 α_r W₁_r W₂_r).filter P).card : ℝ) ≤ B_unit := by
    intro α_r W₁_r W₂_r hW1 hW2 hprod_w
    have hpt := hpt_all (α_r := α_r) hW1 hW2
    have h24 : 24 * W₁_r * W₂_r =
        (192 * (E₀ : ℝ) * (A₀ : ℝ)) / Real.sqrt (((z.1 * z.2).natAbs : ℝ)) := by
      calc 24 * W₁_r * W₂_r = 24 * (W₁_r * W₂_r) := by ring
        _ = 24 * ((2 * Δ) / β) := by rw [hprod_w]
        _ = 24 * ((8 * (E₀ : ℝ) * (A₀ : ℝ)) / Real.sqrt (((z.1 * z.2).natAbs : ℝ))) := by
            rw [harea_eq]
        _ = (192 * (E₀ : ℝ) * (A₀ : ℝ)) / Real.sqrt (((z.1 * z.2).natAbs : ℝ)) := by ring
    dsimp [B_unit]
    rwa [h24] at hpt
  have hR₀_le : ((R₀.filter P).card : ℝ) ≤ B_unit := by
    refine hrect_bound (mul_pos (by norm_num) hsΔ_pos) (div_pos hsΔ_pos hβ_pos) ?_
    conv_rhs => rw [← Real.sq_sqrt hΔ_pos.le]
    field_simp [hβ_pos.ne']
  have hR_pos_le : ∀ j ∈ Finset.range J_max, (((R_pos j).filter P).card : ℝ) ≤ B_unit := by
    intro j _
    refine hrect_bound (div_pos hsΔ_pos (pow_pos (by norm_num) j))
      (div_pos (mul_pos (pow_pos (by norm_num) (j + 1)) hsΔ_pos) hβ_pos) ?_
    have h2j_ne : ((2 : ℝ) ^ j) ≠ 0 := pow_ne_zero j (by norm_num)
    conv_rhs => rw [← Real.sq_sqrt hΔ_pos.le]
    rw [pow_succ]; field_simp [h2j_ne, hβ_pos.ne']
  have hR_neg_le : ∀ j ∈ Finset.range J_max, (((R_neg j).filter P).card : ℝ) ≤ B_unit := by
    intro j _
    refine hrect_bound (div_pos hsΔ_pos (pow_pos (by norm_num) j))
      (div_pos (mul_pos (pow_pos (by norm_num) (j + 1)) hsΔ_pos) hβ_pos) ?_
    have h2j_ne : ((2 : ℝ) ^ j) ≠ 0 := pow_ne_zero j (by norm_num)
    conv_rhs => rw [← Real.sq_sqrt hΔ_pos.le]
    rw [pow_succ]; field_simp [h2j_ne, hβ_pos.ne']
  have htot_rects : (S_hyp.card : ℝ) ≤ (1 + 2 * (J_max : ℝ)) * B_unit := by
    have hnat : S_hyp.card ≤ (R₀.filter P).card +
        ∑ j ∈ Finset.range J_max, (((R_pos j).filter P).card + ((R_neg j).filter P).card) := by
      calc S_hyp.card
          ≤ ((R₀.filter P) ∪
              ((Finset.range J_max).biUnion fun j =>
                (R_pos j).filter P ∪ (R_neg j).filter P)).card :=
            Finset.card_le_card hcover
        _ ≤ (R₀.filter P).card +
              ((Finset.range J_max).biUnion fun j =>
                (R_pos j).filter P ∪ (R_neg j).filter P).card :=
            Finset.card_union_le _ _
        _ ≤ (R₀.filter P).card +
              ∑ j ∈ Finset.range J_max, ((R_pos j).filter P ∪ (R_neg j).filter P).card :=
            Nat.add_le_add_left Finset.card_biUnion_le _
        _ ≤ (R₀.filter P).card +
              ∑ j ∈ Finset.range J_max,
                (((R_pos j).filter P).card + ((R_neg j).filter P).card) :=
            Nat.add_le_add_left (Finset.sum_le_sum fun j _ => Finset.card_union_le _ _) _
    have hcast : (S_hyp.card : ℝ) ≤ ((R₀.filter P).card : ℝ) +
        ∑ j ∈ Finset.range J_max,
          ((((R_pos j).filter P).card : ℝ) + (((R_neg j).filter P).card : ℝ)) := by
      exact_mod_cast hnat
    calc (S_hyp.card : ℝ)
        ≤ B_unit + ∑ _j ∈ Finset.range J_max, (B_unit + B_unit) :=
          hcast.trans (add_le_add hR₀_le
            (Finset.sum_le_sum fun j hj => add_le_add (hR_pos_le j hj) (hR_neg_le j hj)))
      _ = (1 + 2 * (J_max : ℝ)) * B_unit := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          ring
  have hJ_le : 1 + 2 * (J_max : ℝ) ≤ 9 + 2 * Real.log M_rat := by
    have hfl : (Nat.floor (Real.log M_rat) : ℝ) ≤ Real.log M_rat :=
      Nat.floor_le (Real.log_nonneg (le_max_right _ _))
    have hcast : (J_max : ℝ) = (Nat.floor (Real.log M_rat) : ℝ) + 3 := Nat.cast_add _ _
    rw [hcast]; linarith
  exact htot_rects.trans (mul_le_mul_of_nonneg_right hJ_le hB_nn)

lemma sum_inv_sqrt_Icc_le (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / Real.sqrt (n : ℝ)) ≤ 2 * Real.sqrt (N : ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hsplit : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : (N + 1) ∉ Finset.Icc 1 N := by simp
    rw [hsplit, Finset.sum_insert hnot]
    have hN1_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos N
    have hs1 : 0 < Real.sqrt ((N + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hN1_pos
    have hstep : (1 : ℝ) / Real.sqrt ((N + 1 : ℕ) : ℝ) ≤
        2 * Real.sqrt ((N + 1 : ℕ) : ℝ) - 2 * Real.sqrt (N : ℝ) := by
      rw [div_le_iff₀ hs1]
      have hmul : (2 * Real.sqrt ((N + 1 : ℕ) : ℝ) - 2 * Real.sqrt (N : ℝ)) *
          Real.sqrt ((N + 1 : ℕ) : ℝ) =
          2 * ((N + 1 : ℕ) : ℝ) - 2 * Real.sqrt ((N : ℝ) * ((N + 1 : ℕ) : ℝ)) := by
        calc (2 * Real.sqrt ((N + 1 : ℕ) : ℝ) - 2 * Real.sqrt (N : ℝ)) *
              Real.sqrt ((N + 1 : ℕ) : ℝ)
            = 2 * (Real.sqrt ((N + 1 : ℕ) : ℝ)) ^ 2 -
                2 * (Real.sqrt (N : ℝ) * Real.sqrt ((N + 1 : ℕ) : ℝ)) := by ring
          _ = 2 * ((N + 1 : ℕ) : ℝ) - 2 * Real.sqrt ((N : ℝ) * ((N + 1 : ℕ) : ℝ)) := by
              rw [Real.sq_sqrt hN1_pos.le, ← Real.sqrt_mul (Nat.cast_nonneg N)]
      rw [hmul]
      have hsq_le : (2 * Real.sqrt ((N : ℝ) * ((N + 1 : ℕ) : ℝ))) ^ 2 ≤
          (2 * (N : ℝ) + 1) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg N) hN1_pos.le)]
        push_cast; linarith
      have hroot := le_of_pow_le_pow_left₀ (by norm_num)
        (by have := Nat.cast_nonneg (α := ℝ) N; linarith) hsq_le
      push_cast at hroot ⊢; linarith
    linarith

lemma card_divisors_mul_le (a c : ℕ) :
    (a * c).divisors.card ≤ a.divisors.card * c.divisors.card := by
  by_cases ha0 : a = 0
  · simp [ha0]
  by_cases hc0 : c = 0
  · simp [hc0]
  rw [← Finset.card_product]
  refine Finset.card_le_card_of_injOn (fun d => (Nat.gcd d a, d / Nat.gcd d a)) ?_ ?_
  · intro d hd
    have hd_mem := Nat.mem_divisors.mp (Finset.mem_coe.mp hd)
    have hd_pos : 0 < d := Nat.pos_of_mem_divisors (Finset.mem_coe.mp hd)
    set g := Nat.gcd d a
    have hg_dvd_d : g ∣ d := Nat.gcd_dvd_left d a
    have hg_dvd_a : g ∣ a := Nat.gcd_dvd_right d a
    have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos hg_dvd_d hd_pos
    have hcop_quot : Nat.Coprime (d / g) (a / g) := by
      have hg_eq : Nat.gcd (g * (d / g)) (g * (a / g)) = g * Nat.gcd (d / g) (a / g) :=
        Nat.gcd_mul_left g (d / g) (a / g)
      rw [Nat.mul_div_cancel' hg_dvd_d, Nat.mul_div_cancel' hg_dvd_a] at hg_eq
      have : g * 1 = g * Nat.gcd (d / g) (a / g) := by rw [mul_one]; exact hg_eq
      exact Nat.eq_of_mul_eq_mul_left hg_pos this.symm
    have hd'_dvd_c : (d / g) ∣ c := by
      obtain ⟨q, hq⟩ := hd_mem.1
      have hmul_eq : g * ((a / g) * c) = g * ((d / g) * q) := by
        calc g * ((a / g) * c) = (g * (a / g)) * c := by ring
          _ = a * c := by rw [Nat.mul_div_cancel' hg_dvd_a]
          _ = d * q := hq
          _ = (g * (d / g)) * q := by rw [Nat.mul_div_cancel' hg_dvd_d]
          _ = g * ((d / g) * q) := by ring
      have hdiv_ac : (d / g) ∣ (a / g) * c :=
        ⟨q, Nat.eq_of_mul_eq_mul_left hg_pos hmul_eq⟩
      exact hcop_quot.dvd_of_dvd_mul_left hdiv_ac
    exact Finset.mem_coe.mpr (Finset.mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨hg_dvd_a, ha0⟩, Nat.mem_divisors.mpr ⟨hd'_dvd_c, hc0⟩⟩)
  · intro d₁ hd₁ d₂ hd₂ heq
    dsimp only at heq
    obtain ⟨hg_eq, hq_eq⟩ := Prod.mk.inj heq
    have h1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left d₁ a)
    have h2 := Nat.mul_div_cancel' (Nat.gcd_dvd_left d₂ a)
    calc d₁ = Nat.gcd d₁ a * (d₁ / Nat.gcd d₁ a) := h1.symm
      _ = Nat.gcd d₂ a * (d₂ / Nat.gcd d₂ a) := by rw [hq_eq, hg_eq]
      _ = d₂ := h2

lemma gcd_mul_of_coprime_dvd {a b g : ℕ}
    (hcop : Nat.Coprime a b) (hg : g ∣ a * b) :
    Nat.gcd g a * Nat.gcd g b = g := by
  by_cases hg0 : g = 0
  · subst hg0; obtain ⟨q, hq⟩ := hg; simp at hq ⊢; exact hq
  have hg_pos : 0 < g := Nat.pos_of_ne_zero hg0
  set g₁ := Nat.gcd g a
  set g₂ := Nat.gcd g b
  have hg₁_g : g₁ ∣ g := Nat.gcd_dvd_left g a
  have hg₁_a : g₁ ∣ a := Nat.gcd_dvd_right g a
  have hg₂_g : g₂ ∣ g := Nat.gcd_dvd_left g b
  have hg₂_b : g₂ ∣ b := Nat.gcd_dvd_right g b
  have hcop12 : Nat.Coprime g₁ g₂ :=
    (hcop.coprime_dvd_left hg₁_a).coprime_dvd_right hg₂_b
  apply Nat.dvd_antisymm
  · exact hcop12.mul_dvd_of_dvd_of_dvd hg₁_g hg₂_g
  · have hg₁_pos : 0 < g₁ := Nat.pos_of_dvd_of_pos hg₁_g hg_pos
    have hcop_q : Nat.Coprime (g / g₁) (a / g₁) := by
      have heq := Nat.gcd_mul_left g₁ (g / g₁) (a / g₁)
      rw [Nat.mul_div_cancel' hg₁_g, Nat.mul_div_cancel' hg₁_a] at heq
      exact Nat.eq_of_mul_eq_mul_left hg₁_pos (by rw [← heq, mul_one])
    obtain ⟨q, hq⟩ := hg
    have hmul : g₁ * ((a / g₁) * b) = g₁ * ((g / g₁) * q) := by
      calc g₁ * ((a / g₁) * b) = (g₁ * (a / g₁)) * b := by ring
        _ = a * b := by rw [Nat.mul_div_cancel' hg₁_a]
        _ = g * q := hq
        _ = (g₁ * (g / g₁)) * q := by rw [Nat.mul_div_cancel' hg₁_g]
        _ = g₁ * ((g / g₁) * q) := by ring
    have hdvd_b : (g / g₁) ∣ b :=
      hcop_q.dvd_of_dvd_mul_left ⟨q, Nat.eq_of_mul_eq_mul_left hg₁_pos hmul⟩
    have hdvd_g : (g / g₁) ∣ g := ⟨g₁, by rw [mul_comm, Nat.mul_div_cancel' hg₁_g]⟩
    have hdvd_g₂ : (g / g₁) ∣ g₂ := Nat.dvd_gcd hdvd_g hdvd_b
    calc g = g₁ * (g / g₁) := (Nat.mul_div_cancel' hg₁_g).symm
      _ ∣ g₁ * g₂ := Nat.mul_dvd_mul_left g₁ hdvd_g₂

/-- **1D Coprime-Sieved Jacobi Progression Bound**:
For odd squarefree `k ≥ 2`, any integer multiplier `c : ℤ`, any modulus `M ≥ 1`,
and any interval `Finset.Icc A₁ B₁` (`1 ≤ A₁`),
`|∑_{n ∈ Icc A₁ B₁, Coprime n M} jacobiSym (c * n) k| ≤ τ(M) · √k · (1 + log k)`. -/
theorem abs_sum_jacobiSym_coprime_Icc_le {k : ℕ} (hk : 2 ≤ k) (hodd : Odd k) (hsqf : Squarefree k)
    (c : ℤ) {M : ℕ} (hM : 1 ≤ M) {A₁ : ℕ} (hA₁ : 1 ≤ A₁) (B₁ : ℕ) :
    |(∑ n ∈ (Finset.Icc A₁ B₁).filter (fun n => Nat.Coprime n M),
        (jacobiSym (c * (n : ℤ)) k : ℝ))| ≤
      (M.divisors.card : ℝ) * Real.sqrt (k : ℝ) * (1 + Real.log (k : ℝ)) := by
  have hk_ne0 : k ≠ 0 := by omega
  have hB_unit_nn : 0 ≤ Real.sqrt (k : ℝ) * (1 + Real.log (k : ℝ)) :=
    mul_nonneg (Real.sqrt_nonneg _)
      (add_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k))))
  have hmoeb : ∀ n : ℕ, 1 ≤ n →
      (if Nat.Coprime n M then (1 : ℝ) else 0) =
        ∑ s ∈ M.divisors, if s ∣ n then (ArithmeticFunction.moebius s : ℝ) else 0 := by
    intro n _
    have hfilter :
        (∑ s ∈ M.divisors, if s ∣ n then ArithmeticFunction.moebius s else 0) =
          ∑ s ∈ (Nat.gcd n M).divisors, ArithmeticFunction.moebius s := by
      rw [← Finset.sum_filter]
      congr 1; ext s
      simp only [Finset.mem_filter, Nat.mem_divisors]
      exact ⟨fun ⟨⟨hsM, _⟩, hsn⟩ => ⟨Nat.dvd_gcd hsn hsM, Nat.gcd_ne_zero_right (by omega)⟩,
        fun ⟨hsg, _⟩ => ⟨⟨dvd_trans hsg (Nat.gcd_dvd_right n M), by omega⟩,
          dvd_trans hsg (Nat.gcd_dvd_left n M)⟩⟩
    have hmz :=
      congrArg (fun f : ArithmeticFunction ℤ => f (Nat.gcd n M))
        ArithmeticFunction.moebius_mul_coe_zeta
    rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at hmz
    have hcast := congrArg (Int.cast (R := ℝ)) (hfilter.trans hmz)
    symm
    simpa [Nat.Coprime] using hcast
  have hrewrite :
      (∑ n ∈ (Finset.Icc A₁ B₁).filter (fun n => Nat.Coprime n M),
        (jacobiSym (c * (n : ℤ)) k : ℝ)) =
      ∑ s ∈ M.divisors,
        (ArithmeticFunction.moebius s : ℝ) *
          (∑ n ∈ (Finset.Icc A₁ B₁).filter (fun n => s ∣ n),
            (jacobiSym (c * (n : ℤ)) k : ℝ)) := by
    rw [Finset.sum_filter]
    have h1 :
        (∑ n ∈ Finset.Icc A₁ B₁,
          if Nat.Coprime n M then (jacobiSym (c * (n : ℤ)) k : ℝ) else 0) =
        ∑ n ∈ Finset.Icc A₁ B₁,
          ∑ s ∈ M.divisors,
            if s ∣ n then
              (ArithmeticFunction.moebius s : ℝ) * (jacobiSym (c * (n : ℤ)) k : ℝ)
            else 0 := by
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn1 : 1 ≤ n := hA₁.trans (Finset.mem_Icc.mp hn).1
      calc (if Nat.Coprime n M then (jacobiSym (c * (n : ℤ)) k : ℝ) else 0)
          = (if Nat.Coprime n M then (1 : ℝ) else 0) * (jacobiSym (c * (n : ℤ)) k : ℝ) := by
              split_ifs <;> ring
        _ = (∑ s ∈ M.divisors, if s ∣ n then (ArithmeticFunction.moebius s : ℝ) else 0) *
              (jacobiSym (c * (n : ℤ)) k : ℝ) := by rw [hmoeb n hn1]
        _ = ∑ s ∈ M.divisors,
              if s ∣ n then
                (ArithmeticFunction.moebius s : ℝ) * (jacobiSym (c * (n : ℤ)) k : ℝ)
              else 0 := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun s _ => ?_
              split_ifs <;> ring
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    split_ifs <;> ring
  rw [hrewrite]
  have hs_bound : ∀ s ∈ M.divisors,
      |(ArithmeticFunction.moebius s : ℝ) *
        (∑ n ∈ (Finset.Icc A₁ B₁).filter (fun n => s ∣ n),
          (jacobiSym (c * (n : ℤ)) k : ℝ))| ≤
        Real.sqrt (k : ℝ) * (1 + Real.log (k : ℝ)) := by
    intro s hs
    have hs_pos : 1 ≤ s := Nat.pos_of_mem_divisors hs
    have hμ_le : |(ArithmeticFunction.moebius s : ℝ)| ≤ 1 := by
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := s)
    let q₁ : ℕ := (A₁ + s - 1) / s
    let q₂ : ℕ := B₁ / s
    have hbij_s :
        ((Finset.Icc q₁ q₂).image fun m => s * m) =
          (Finset.Icc A₁ B₁).filter (fun n => s ∣ n) := by
      ext n
      simp only [Finset.mem_image, Finset.mem_Icc, Finset.mem_filter]
      constructor
      · rintro ⟨m, ⟨hm1, hm2⟩, rfl⟩
        refine ⟨⟨?_, ?_⟩, ⟨m, rfl⟩⟩
        · have hlt_div : A₁ + s - 1 < q₁ * s + s := Nat.lt_div_mul_add hs_pos
          have hqm : q₁ * s ≤ m * s := Nat.mul_le_mul_right s hm1
          have : A₁ ≤ q₁ * s := by omega
          linarith [show m * s = s * m by ring]
        · have : q₂ * s ≤ B₁ := Nat.div_mul_le_self B₁ s
          have hqm : m * s ≤ q₂ * s := Nat.mul_le_mul_right s hm2
          linarith [show m * s = s * m by ring]
      · rintro ⟨⟨hn1, hn2⟩, ⟨m, rfl⟩⟩
        refine ⟨m, ⟨?_, ?_⟩, rfl⟩
        · dsimp [q₁]
          rw [Nat.div_le_iff_le_mul_add_pred hs_pos]
          omega
        · dsimp [q₂]
          exact (Nat.le_div_iff_mul_le hs_pos).mpr (by linarith)
    have hinj_s : Set.InjOn (fun m => s * m) (Finset.Icc q₁ q₂ : Set ℕ) :=
      fun _ _ _ _ heq => Nat.eq_of_mul_eq_mul_left hs_pos heq
    have hinner :
        |(∑ n ∈ (Finset.Icc A₁ B₁).filter (fun n => s ∣ n),
          (jacobiSym (c * (n : ℤ)) k : ℝ))| ≤
          Real.sqrt (k : ℝ) * (1 + Real.log (k : ℝ)) := by
      rw [← hbij_s, Finset.sum_image hinj_s]
      by_cases hq_le : q₁ ≤ q₂
      · let L_len : ℕ := q₂ - q₁ + 1
        have hbij_j :
            ((Finset.range L_len).image fun j => q₁ + j) = Finset.Icc q₁ q₂ := by
          ext m
          simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Icc, L_len]
          exact ⟨fun ⟨j, hj, heq⟩ => ⟨by omega, by omega⟩,
            fun ⟨h1, h2⟩ => ⟨m - q₁, by omega, by omega⟩⟩
        have hinj_j : Set.InjOn (fun j => q₁ + j) (Finset.range L_len : Set ℕ) := by
          intro j₁ _ j₂ _ heq; dsimp only at heq; omega
        rw [← hbij_j, Finset.sum_image hinj_j]
        set S_p : ℤ := c * (s : ℤ)
        set A_p : ℤ := S_p * (q₁ : ℤ)
        have hlin : ∀ j : ℕ, c * ((s * (q₁ + j) : ℕ) : ℤ) = A_p + S_p * (j : ℤ) := by
          intro j; dsimp [A_p, S_p]; ring
        simp_rw [hlin]
        by_cases hcop_k : Nat.Coprime S_p.natAbs k
        · exact abs_sum_jacobiSym_prog_odd_sqfree_le hk hodd hsqf A_p S_p hcop_k L_len
        · have hzero_all : ∀ j ∈ Finset.range L_len,
              (jacobiSym (A_p + S_p * (j : ℤ)) k : ℝ) = 0 := by
            intro j _
            suffices jacobiSym (A_p + S_p * (j : ℤ)) k = 0 by exact_mod_cast this
            rw [jacobiSym.eq_zero_iff]
            refine ⟨hk_ne0, ?_⟩
            intro hgcd1
            apply hcop_k
            have hdvd_lhs : Nat.gcd S_p.natAbs k ∣
                Int.gcd (A_p + S_p * (j : ℤ)) (k : ℤ) := by
              have h1 : A_p + S_p * (j : ℤ) = S_p * ((q₁ : ℤ) + (j : ℤ)) := by
                dsimp [A_p]; ring
              rw [h1]
              change Nat.gcd S_p.natAbs k ∣
                Nat.gcd (S_p * ((q₁ : ℤ) + (j : ℤ))).natAbs k
              have hd_mul : S_p.natAbs ∣ (S_p * ((q₁ : ℤ) + (j : ℤ))).natAbs :=
                ⟨((q₁ : ℤ) + (j : ℤ)).natAbs, Int.natAbs_mul _ _⟩
              exact Nat.dvd_gcd
                (dvd_trans (Nat.gcd_dvd_left _ _) hd_mul)
                (Nat.gcd_dvd_right _ _)
            rw [hgcd1] at hdvd_lhs
            exact Nat.dvd_one.mp hdvd_lhs
          rw [Finset.sum_eq_zero hzero_all, abs_zero]
          exact hB_unit_nn
      · rw [Finset.Icc_eq_empty hq_le, Finset.sum_empty, abs_zero]
        exact hB_unit_nn
    rw [abs_mul]
    calc |(ArithmeticFunction.moebius s : ℝ)| *
          |(∑ n ∈ (Finset.Icc A₁ B₁).filter (fun n => s ∣ n),
            (jacobiSym (c * (n : ℤ)) k : ℝ))|
        ≤ 1 * (Real.sqrt (k : ℝ) * (1 + Real.log (k : ℝ))) :=
          mul_le_mul hμ_le hinner (abs_nonneg _) zero_le_one
      _ = Real.sqrt (k : ℝ) * (1 + Real.log (k : ℝ)) := one_mul _
  calc |(∑ s ∈ M.divisors,
          (ArithmeticFunction.moebius s : ℝ) *
            (∑ n ∈ (Finset.Icc A₁ B₁).filter (fun n => s ∣ n),
              (jacobiSym (c * (n : ℤ)) k : ℝ)))|
      ≤ ∑ s ∈ M.divisors,
          |(ArithmeticFunction.moebius s : ℝ) *
            (∑ n ∈ (Finset.Icc A₁ B₁).filter (fun n => s ∣ n),
              (jacobiSym (c * (n : ℤ)) k : ℝ))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _s ∈ M.divisors, (Real.sqrt (k : ℝ) * (1 + Real.log (k : ℝ))) :=
        Finset.sum_le_sum hs_bound
    _ = (M.divisors.card : ℝ) * Real.sqrt (k : ℝ) * (1 + Real.log (k : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring

/-- **1D Abel Summation with Decreasing Weight `1 / √n` on `Icc N₁ N₂`**:
If `|∑_{n ∈ Icc N₁ A} f n| ≤ B_max` for all `N₁ ≤ A ≤ N₂` (`1 ≤ N₁`), then
`|∑_{n ∈ Icc N₁ N₂} f n / √n| ≤ B_max / √N₁`. -/
lemma abs_sum_div_sqrt_Icc_le (f : ℕ → ℝ) {N₁ : ℕ} (hN₁ : 1 ≤ N₁) (N₂ : ℕ)
    {B_max : ℝ} (hB_nn : 0 ≤ B_max)
    (hP : ∀ A : ℕ, N₁ ≤ A → A ≤ N₂ → |(∑ n ∈ Finset.Icc N₁ A, f n)| ≤ B_max) :
    |(∑ n ∈ Finset.Icc N₁ N₂, f n / Real.sqrt (n : ℝ))| ≤
      B_max / Real.sqrt (N₁ : ℝ) := by
  have hsN₁_pos : 0 < Real.sqrt (N₁ : ℝ) :=
    Real.sqrt_pos.mpr (by exact_mod_cast hN₁)
  let P : ℕ → ℝ := fun M => ∑ n ∈ Finset.Icc N₁ M, f n
  by_cases hle : N₁ ≤ N₂
  · obtain ⟨d, rfl⟩ : ∃ d : ℕ, N₂ = N₁ + d := ⟨N₂ - N₁, by omega⟩
    clear hle
    have habel : ∀ t : ℕ,
        (∑ n ∈ Finset.Icc N₁ (N₁ + t), f n / Real.sqrt (n : ℝ)) =
          P (N₁ + t) / Real.sqrt ((N₁ + t : ℕ) : ℝ) +
            ∑ j ∈ Finset.range t,
              P (N₁ + j) *
                ((1 : ℝ) / Real.sqrt ((N₁ + j : ℕ) : ℝ) -
                  (1 : ℝ) / Real.sqrt ((N₁ + j + 1 : ℕ) : ℝ)) := by
      intro t
      induction t with
      | zero => simp [P]
      | succ t ih =>
          have hsp : Finset.Icc N₁ (N₁ + (t + 1)) =
              insert (N₁ + t + 1) (Finset.Icc N₁ (N₁ + t)) := by
            ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hnot : (N₁ + t + 1) ∉ Finset.Icc N₁ (N₁ + t) := by simp
          have hP_step : P (N₁ + (t + 1)) = P (N₁ + t) + f (N₁ + t + 1) := by
            dsimp [P]; rw [hsp, Finset.sum_insert hnot]; ring
          rw [hsp, Finset.sum_insert hnot, ih, Finset.sum_range_succ, hP_step]
          have hcast_eq : ((N₁ + (t + 1) : ℕ) : ℝ) = ((N₁ + t + 1 : ℕ) : ℝ) := by
            push_cast; ring
          rw [hcast_eq]; ring
    have htelesc : ∀ t : ℕ,
        (∑ j ∈ Finset.range t,
          ((1 : ℝ) / Real.sqrt ((N₁ + j : ℕ) : ℝ) -
            (1 : ℝ) / Real.sqrt ((N₁ + j + 1 : ℕ) : ℝ))) =
          (1 : ℝ) / Real.sqrt (N₁ : ℝ) - (1 : ℝ) / Real.sqrt ((N₁ + t : ℕ) : ℝ) := by
      intro t
      induction t with
      | zero => simp
      | succ t ih =>
          rw [Finset.sum_range_succ, ih]
          have : ((N₁ + (t + 1) : ℕ) : ℝ) = ((N₁ + t + 1 : ℕ) : ℝ) := by push_cast; ring
          rw [this]; ring
    rw [habel d]
    have hsN₂_pos : 0 < Real.sqrt ((N₁ + d : ℕ) : ℝ) :=
      Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < N₁ + d))
    have hdiff_nn : ∀ j : ℕ,
        0 ≤ (1 : ℝ) / Real.sqrt ((N₁ + j : ℕ) : ℝ) -
              (1 : ℝ) / Real.sqrt ((N₁ + j + 1 : ℕ) : ℝ) := by
      intro j
      have h1 : 0 < Real.sqrt ((N₁ + j : ℕ) : ℝ) :=
        Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < N₁ + j))
      have h2 : Real.sqrt ((N₁ + j : ℕ) : ℝ) ≤ Real.sqrt ((N₁ + j + 1 : ℕ) : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast (by omega : N₁ + j ≤ N₁ + j + 1))
      have := one_div_le_one_div_of_le h1 h2
      linarith
    calc |P (N₁ + d) / Real.sqrt ((N₁ + d : ℕ) : ℝ) +
            ∑ j ∈ Finset.range d,
              P (N₁ + j) *
                ((1 : ℝ) / Real.sqrt ((N₁ + j : ℕ) : ℝ) -
                  (1 : ℝ) / Real.sqrt ((N₁ + j + 1 : ℕ) : ℝ))|
        ≤ |P (N₁ + d) / Real.sqrt ((N₁ + d : ℕ) : ℝ)| +
            |∑ j ∈ Finset.range d,
              P (N₁ + j) *
                ((1 : ℝ) / Real.sqrt ((N₁ + j : ℕ) : ℝ) -
                  (1 : ℝ) / Real.sqrt ((N₁ + j + 1 : ℕ) : ℝ))| := abs_add_le _ _
      _ ≤ B_max / Real.sqrt ((N₁ + d : ℕ) : ℝ) +
            ∑ j ∈ Finset.range d,
              B_max *
                ((1 : ℝ) / Real.sqrt ((N₁ + j : ℕ) : ℝ) -
                  (1 : ℝ) / Real.sqrt ((N₁ + j + 1 : ℕ) : ℝ)) := by
          refine add_le_add ?_ ?_
          · rw [abs_div, abs_of_pos hsN₂_pos]
            exact div_le_div_of_nonneg_right (hP (N₁ + d) (by omega) le_rfl) hsN₂_pos.le
          · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
            have hj_lt : j < d := Finset.mem_range.mp hj
            rw [abs_mul, abs_of_nonneg (hdiff_nn j)]
            exact mul_le_mul_of_nonneg_right
              (hP (N₁ + j) (by omega) (by omega)) (hdiff_nn j)
      _ = B_max / Real.sqrt ((N₁ + d : ℕ) : ℝ) +
            B_max * ((1 : ℝ) / Real.sqrt (N₁ : ℝ) -
              (1 : ℝ) / Real.sqrt ((N₁ + d : ℕ) : ℝ)) := by
          rw [← Finset.mul_sum, htelesc d]
      _ = B_max / Real.sqrt (N₁ : ℝ) := by ring
  · rw [Finset.Icc_eq_empty hle, Finset.sum_empty, abs_zero]
    exact div_nonneg hB_nn hsN₁_pos.le

def divisorsPow16Const : ℝ :=
  (exists_divisors_pow_le_real 16 (by omega)).choose

lemma divisorsPow16Const_ge_one : 1 ≤ divisorsPow16Const :=
  (exists_divisors_pow_le_real 16 (by omega)).choose_spec.1

private lemma divisors_card_pow16_le {n : ℕ} (hn : 1 ≤ n) :
    ((n.divisors.card : ℝ) ^ 16) ≤ divisorsPow16Const * (n : ℝ) :=
  (exists_divisors_pow_le_real 16 (by omega)).choose_spec.2 n hn

private lemma divisors_card_pow4_le_q4 {n : ℕ} (hn : 1 ≤ n) :
    ((n.divisors.card : ℝ) ^ 4) ≤
      divisorsPow16Const * Real.sqrt (Real.sqrt (n : ℝ)) := by
  have hC1 : 1 ≤ divisorsPow16Const := divisorsPow16Const_ge_one
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  set q := Real.sqrt (Real.sqrt (n : ℝ))
  have hq4 : q ^ 4 = (n : ℝ) := by
    have h2 : q ^ 4 = (q ^ 2) ^ 2 := by ring
    rw [h2, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt hn_nn]
  have hC4 : divisorsPow16Const ≤ divisorsPow16Const ^ 4 := by
    simpa using pow_le_pow_right₀ hC1 (by omega : 1 ≤ 4)
  have hpow : (((n.divisors.card : ℝ) ^ 4) ^ 4) ≤ (divisorsPow16Const * q) ^ 4 := by
    calc (((n.divisors.card : ℝ) ^ 4) ^ 4)
        = (n.divisors.card : ℝ) ^ 16 := by ring
      _ ≤ divisorsPow16Const * (n : ℝ) := divisors_card_pow16_le hn
      _ = divisorsPow16Const * q ^ 4 := by rw [hq4]
      _ ≤ (divisorsPow16Const ^ 4) * q ^ 4 :=
          mul_le_mul_of_nonneg_right hC4 (pow_nonneg (Real.sqrt_nonneg _) 4)
      _ = (divisorsPow16Const * q) ^ 4 := by rw [← mul_pow]
  exact le_of_pow_le_pow_left₀ (by omega : 4 ≠ 0)
    (mul_nonneg (by linarith) (Real.sqrt_nonneg _)) hpow

private lemma sum_divisors_pow4_div_mul_sqrt_le (M : ℕ) :
    (∑ n ∈ Finset.Icc 1 M, ((n.divisors.card : ℝ) ^ 4) / ((n : ℝ) * Real.sqrt (n : ℝ))) ≤
      14 * divisorsPow16Const := by
  have hC1 : 1 ≤ divisorsPow16Const := divisorsPow16Const_ge_one
  rcases eq_zero_or_pos M with rfl | hM_pos
  · simp; linarith
  let q4 (x : ℝ) : ℝ := Real.sqrt (Real.sqrt x)
  have hq4_2_ge : (7 / 6 : ℝ) ≤ q4 2 := by
    have hpow : ((7 / 6 : ℝ) ^ 4) ≤ (q4 2) ^ 4 := by
      have hq4_2 : (q4 2) ^ 4 = (2 : ℝ) := by
        dsimp [q4]
        have : (Real.sqrt (Real.sqrt 2)) ^ 4 = ((Real.sqrt (Real.sqrt 2)) ^ 2) ^ 2 := by ring
        rw [this, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt (by norm_num)]
      rw [hq4_2]; norm_num
    exact le_of_pow_le_pow_left₀ (by omega : 4 ≠ 0) (Real.sqrt_nonneg _) hpow
  let K : ℕ := Nat.floor (2 * Real.log (M : ℝ)) + 2
  let Sh (k : ℕ) := (Finset.Icc 1 M).filter fun n => 2 ^ k ≤ n ∧ n < 2 ^ (k + 1)
  have hcov : Finset.Icc 1 M ⊆ (Finset.range K).biUnion Sh := by
    intro n hn
    obtain ⟨hn1, hnM⟩ := Finset.mem_Icc.mp hn
    obtain ⟨k, hk, hlo, hhi⟩ := exists_dyadic_nat_shell hn1 hnM
    exact Finset.mem_biUnion.mpr ⟨k, hk, Finset.mem_filter.mpr ⟨hn, hlo, hhi⟩⟩
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range K)) Sh := by
    intro k₁ _ k₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro n h1 h2
    obtain ⟨_, hlo1, hhi1⟩ := Finset.mem_filter.mp h1
    obtain ⟨_, hlo2, hhi2⟩ := Finset.mem_filter.mp h2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : 2 ^ (k₁ + 1) ≤ 2 ^ k₂ := Nat.pow_le_pow_right (by norm_num) hlt
      omega
    · have : 2 ^ (k₂ + 1) ≤ 2 ^ k₁ := Nat.pow_le_pow_right (by norm_num) hgt
      omega
  have hpt : ∀ n ∈ Finset.Icc 1 M,
      ((n.divisors.card : ℝ) ^ 4) / ((n : ℝ) * Real.sqrt (n : ℝ)) ≤
        divisorsPow16Const / ((n : ℝ) * q4 (n : ℝ)) := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hq_pos : 0 < q4 (n : ℝ) := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hn_pos)
    have hsq_q : (q4 (n : ℝ)) ^ 2 = Real.sqrt (n : ℝ) := Real.sq_sqrt (Real.sqrt_nonneg _)
    calc ((n.divisors.card : ℝ) ^ 4) / ((n : ℝ) * Real.sqrt (n : ℝ))
        ≤ (divisorsPow16Const * q4 (n : ℝ)) / ((n : ℝ) * Real.sqrt (n : ℝ)) :=
          div_le_div_of_nonneg_right (divisors_card_pow4_le_q4 hn1) (by positivity)
      _ = (divisorsPow16Const * q4 (n : ℝ)) / ((n : ℝ) * (q4 (n : ℝ)) ^ 2) := by rw [hsq_q]
      _ = divisorsPow16Const / ((n : ℝ) * q4 (n : ℝ)) := by
          field_simp [hn_pos.ne', hq_pos.ne']
  have hsh_bound : ∀ k ∈ Finset.range K,
      (∑ n ∈ Sh k, divisorsPow16Const / ((n : ℝ) * q4 (n : ℝ))) ≤
        2 * divisorsPow16Const * ((6 / 7 : ℝ) ^ k) := by
    intro k _
    have h2k_pos : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow k 2 (by norm_num)
    have hq4_pow : ((7 / 6 : ℝ) ^ k) ≤ q4 ((2 ^ k : ℕ) : ℝ) := by
      have h1 : (((7 / 6 : ℝ) ^ k) ^ 4) ≤ (q4 ((2 ^ k : ℕ) : ℝ)) ^ 4 := by
        have hq4_k : (q4 ((2 ^ k : ℕ) : ℝ)) ^ 4 = (2 : ℝ) ^ k := by
          dsimp [q4]
          have : (Real.sqrt (Real.sqrt ((2 ^ k : ℕ) : ℝ))) ^ 4 =
              ((Real.sqrt (Real.sqrt ((2 ^ k : ℕ) : ℝ))) ^ 2) ^ 2 := by ring
          rw [this, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt h2k_pos.le]
          push_cast; rfl
        rw [hq4_k, ← pow_mul, mul_comm k 4, pow_mul]
        exact pow_le_pow_left₀ (by norm_num) (by norm_num : ((7 / 6 : ℝ) ^ 4) ≤ 2) k
      exact le_of_pow_le_pow_left₀ (by omega : 4 ≠ 0) (Real.sqrt_nonneg _) h1
    have hcard_sh : ((Sh k).card : ℝ) ≤ 2 * (2 : ℝ) ^ k := by
      have hsub_sh : Sh k ⊆ Finset.Ico (2 ^ k) (2 ^ (k + 1)) := fun n hn => by
        obtain ⟨_, hlo, hhi⟩ := Finset.mem_filter.mp hn
        exact Finset.mem_Ico.mpr ⟨hlo, hhi⟩
      have hc : (Sh k).card ≤ 2 ^ (k + 1) - 2 ^ k :=
        (Finset.card_le_card hsub_sh).trans (by rw [Nat.card_Ico])
      have hc2 : (Sh k).card ≤ 2 * 2 ^ k := by rw [pow_succ'] at hc; omega
      exact_mod_cast hc2
    have hterm_sh : ∀ n ∈ Sh k,
        divisorsPow16Const / ((n : ℝ) * q4 (n : ℝ)) ≤
          divisorsPow16Const / ((2 : ℝ) ^ k * ((7 / 6 : ℝ) ^ k)) := by
      intro n hn
      obtain ⟨_, hlo, _⟩ := Finset.mem_filter.mp hn
      have hlo_r : ((2 ^ k : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hlo
      have hq_mono : q4 ((2 ^ k : ℕ) : ℝ) ≤ q4 (n : ℝ) :=
        Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hlo_r)
      refine div_le_div_of_nonneg_left (by linarith) (by positivity) ?_
      have hcast2 : (2 : ℝ) ^ k = ((2 ^ k : ℕ) : ℝ) := by push_cast; rfl
      rw [hcast2]
      exact mul_le_mul hlo_r (hq4_pow.trans hq_mono) (by positivity) (Nat.cast_nonneg n)
    calc (∑ n ∈ Sh k, divisorsPow16Const / ((n : ℝ) * q4 (n : ℝ)))
        ≤ ∑ _n ∈ Sh k, (divisorsPow16Const / ((2 : ℝ) ^ k * ((7 / 6 : ℝ) ^ k))) :=
          Finset.sum_le_sum hterm_sh
      _ = ((Sh k).card : ℝ) * (divisorsPow16Const / ((2 : ℝ) ^ k * ((7 / 6 : ℝ) ^ k))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * (2 : ℝ) ^ k) * (divisorsPow16Const / ((2 : ℝ) ^ k * ((7 / 6 : ℝ) ^ k))) :=
          mul_le_mul_of_nonneg_right hcard_sh (by positivity)
      _ = 2 * divisorsPow16Const * ((6 / 7 : ℝ) ^ k) := by
          have h2_ne : ((2 : ℝ) ^ k) ≠ 0 := pow_ne_zero k (by norm_num)
          have h76_ne : ((7 / 6 : ℝ) ^ k) ≠ 0 := pow_ne_zero k (by norm_num)
          field_simp [h2_ne, h76_ne]
          rw [← mul_pow]; norm_num
  have hgeom_67 : (∑ k ∈ Finset.range K, ((6 / 7 : ℝ) ^ k)) ≤ 7 := by
    have hid : ∀ m : ℕ, (1 / 7 : ℝ) * (∑ k ∈ Finset.range m, ((6 / 7 : ℝ) ^ k)) =
        1 - (6 / 7 : ℝ) ^ m := by
      intro m; induction m with
      | zero => simp
      | succ m ihm => rw [Finset.sum_range_succ, mul_add, ihm, pow_succ]; ring
    have h1 := hid K
    have hnn : (0 : ℝ) ≤ (6 / 7 : ℝ) ^ K := by positivity
    linarith
  calc (∑ n ∈ Finset.Icc 1 M, ((n.divisors.card : ℝ) ^ 4) / ((n : ℝ) * Real.sqrt (n : ℝ)))
      ≤ ∑ n ∈ Finset.Icc 1 M, divisorsPow16Const / ((n : ℝ) * q4 (n : ℝ)) :=
        Finset.sum_le_sum hpt
    _ ≤ ∑ n ∈ (Finset.range K).biUnion Sh, divisorsPow16Const / ((n : ℝ) * q4 (n : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ =>
          div_nonneg (by linarith) (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))
    _ = ∑ k ∈ Finset.range K, ∑ n ∈ Sh k, divisorsPow16Const / ((n : ℝ) * q4 (n : ℝ)) :=
        Finset.sum_biUnion hdisj
    _ ≤ ∑ k ∈ Finset.range K, (2 * divisorsPow16Const * ((6 / 7 : ℝ) ^ k)) :=
        Finset.sum_le_sum hsh_bound
    _ = (2 * divisorsPow16Const) * (∑ k ∈ Finset.range K, ((6 / 7 : ℝ) ^ k)) := by
        rw [← Finset.mul_sum]
    _ ≤ (2 * divisorsPow16Const) * 7 :=
        mul_le_mul_of_nonneg_left hgeom_67 (by linarith)
    _ = 14 * divisorsPow16Const := by ring

lemma sum_biUnion_nonneg_le {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : α → Finset β) (f : β → ℝ) (hf : ∀ x, 0 ≤ f x) :
    (∑ x ∈ s.biUnion t, f x) ≤ ∑ a ∈ s, ∑ x ∈ t a, f x := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.cons_eq_insert, Finset.biUnion_insert, Finset.sum_insert ha]
    have hunion : t a ∪ s.biUnion t = t a ∪ (s.biUnion t \ t a) := by
      ext x; simp only [Finset.mem_union, Finset.mem_sdiff]; tauto
    have hdisj : Disjoint (t a) (s.biUnion t \ t a) := Finset.disjoint_sdiff
    calc (∑ x ∈ t a ∪ s.biUnion t, f x)
        = (∑ x ∈ t a, f x) + (∑ x ∈ s.biUnion t \ t a, f x) := by
          rw [hunion, Finset.sum_union hdisj]
      _ ≤ (∑ x ∈ t a, f x) + (∑ x ∈ s.biUnion t, f x) :=
          add_le_add_right
            (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun x _ _ => hf x) _
      _ ≤ (∑ x ∈ t a, f x) + (∑ b ∈ s, ∑ x ∈ t b, f x) := add_le_add_right ih _

private lemma sum_z_gcd_dvd_inv_sqrt_le {Z₀ g_z : ℕ} (hgz : 1 ≤ g_z) :
    (∑ z ∈ (intBox2 (2 * Z₀)).filter (fun z =>
        Int.gcd z.1 z.2 = 1 ∧ z.1 ≠ 0 ∧ z.2 ≠ 0 ∧ g_z ∣ (z.1 * z.2).natAbs),
      (1 : ℝ) / Real.sqrt (((z.1 * z.2).natAbs : ℝ))) ≤
    32 * (Z₀ : ℝ) * (g_z.divisors.card : ℝ) / (g_z : ℝ) := by
  let Z_sub := (intBox2 (2 * Z₀)).filter fun z =>
    Int.gcd z.1 z.2 = 1 ∧ z.1 ≠ 0 ∧ z.2 ≠ 0 ∧ g_z ∣ (z.1 * z.2).natAbs
  let Pos_sub := (Finset.Icc 1 (2 * Z₀) ×ˢ Finset.Icc 1 (2 * Z₀)).filter fun p =>
    Nat.Coprime p.1 p.2 ∧ g_z ∣ p.1 * p.2
  have h4_to_1 :
      (∑ z ∈ Z_sub, (1 : ℝ) / Real.sqrt (((z.1 * z.2).natAbs : ℝ))) ≤
        4 * ∑ p ∈ Pos_sub, (1 : ℝ) / Real.sqrt (((p.1 * p.2 : ℕ) : ℝ)) := by
    let signs (p : ℕ × ℕ) : Finset (ℤ × ℤ) :=
      {((p.1 : ℤ), (p.2 : ℤ)), ((p.1 : ℤ), -(p.2 : ℤ)),
       (-(p.1 : ℤ), (p.2 : ℤ)), (-(p.1 : ℤ), -(p.2 : ℤ))}
    have hsub_z : Z_sub ⊆ Pos_sub.biUnion signs := by
      intro ⟨z₁, z₂⟩ hz
      obtain ⟨hbox, hcop, hz1, hz2, hdvd⟩ := Finset.mem_filter.mp hz
      have hmax := mem_intBox2_iff.mp hbox
      have ha_pos : 1 ≤ z₁.natAbs := Int.natAbs_pos.mpr hz1
      have hb_pos : 1 ≤ z₂.natAbs := Int.natAbs_pos.mpr hz2
      have ha_hi : z₁.natAbs ≤ 2 * Z₀ := (le_max_left _ _).trans hmax
      have hb_hi : z₂.natAbs ≤ 2 * Z₀ := (le_max_right _ _).trans hmax
      have hp_mem : (z₁.natAbs, z₂.natAbs) ∈ Pos_sub :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_Icc.mpr ⟨ha_pos, ha_hi⟩, Finset.mem_Icc.mpr ⟨hb_pos, hb_hi⟩⟩,
          hcop, by rwa [← Int.natAbs_mul]⟩
      refine Finset.mem_biUnion.mpr ⟨(z₁.natAbs, z₂.natAbs), hp_mem, ?_⟩
      dsimp [signs]
      rcases Int.natAbs_eq z₁ with h1 | h1 <;> rcases Int.natAbs_eq z₂ with h2 | h2
      · rw [← h1, ← h2]; simp
      · rw [← h1, h2]; simp
      · rw [h1, ← h2]; simp
      · rw [h1, h2]; simp
    calc (∑ z ∈ Z_sub, (1 : ℝ) / Real.sqrt (((z.1 * z.2).natAbs : ℝ)))
        ≤ ∑ z ∈ Pos_sub.biUnion signs, (1 : ℝ) / Real.sqrt (((z.1 * z.2).natAbs : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_z fun _ _ _ =>
            div_nonneg zero_le_one (Real.sqrt_nonneg _)
      _ ≤ ∑ p ∈ Pos_sub, ∑ z ∈ signs p, (1 : ℝ) / Real.sqrt (((z.1 * z.2).natAbs : ℝ)) :=
          sum_biUnion_nonneg_le _ _ _ fun _ => div_nonneg zero_le_one (Real.sqrt_nonneg _)
      _ ≤ ∑ p ∈ Pos_sub, 4 * ((1 : ℝ) / Real.sqrt (((p.1 * p.2 : ℕ) : ℝ))) := by
          refine Finset.sum_le_sum fun ⟨a, b⟩ _ => ?_
          have heq_w : ∀ z ∈ signs (a, b),
              (1 : ℝ) / Real.sqrt (((z.1 * z.2).natAbs : ℝ)) =
                (1 : ℝ) / Real.sqrt (((a * b : ℕ) : ℝ)) := by
            intro z hz
            dsimp [signs] at hz
            rcases Finset.mem_insert.mp hz with rfl | hz
            · simp [Int.natAbs_mul]
            rcases Finset.mem_insert.mp hz with rfl | hz
            · simp [Int.natAbs_mul]
            rcases Finset.mem_insert.mp hz with rfl | hz
            · simp [Int.natAbs_mul]
            rw [Finset.mem_singleton.mp hz]
            simp [Int.natAbs_mul]
          rw [Finset.sum_congr rfl heq_w, Finset.sum_const, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ (div_nonneg zero_le_one (Real.sqrt_nonneg _))
          have hcard4 : (signs (a, b)).card ≤ 4 :=
            (Finset.card_insert_le _ _).trans
              (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans
                (Nat.add_le_add_right Finset.card_le_two 1)) 1)
          exact_mod_cast hcard4
      _ = 4 * ∑ p ∈ Pos_sub, (1 : ℝ) / Real.sqrt (((p.1 * p.2 : ℕ) : ℝ)) := by
          rw [← Finset.mul_sum]
  let Fib_g (g₁ : ℕ) : Finset (ℕ × ℕ) :=
    (Finset.Icc 1 ((2 * Z₀) / g₁) ×ˢ Finset.Icc 1 ((2 * Z₀) / (g_z / g₁))).image
      fun w => (g₁ * w.1, (g_z / g₁) * w.2)
  have hcov_pos : Pos_sub ⊆ g_z.divisors.biUnion Fib_g := by
    intro ⟨a, b⟩ hp
    obtain ⟨hprod, hcop, hdvd⟩ := Finset.mem_filter.mp hp
    obtain ⟨ha_icc, hb_icc⟩ := Finset.mem_product.mp hprod
    obtain ⟨ha1, ha2⟩ := Finset.mem_Icc.mp ha_icc
    obtain ⟨hb1, hb2⟩ := Finset.mem_Icc.mp hb_icc
    have hg_prod : Nat.gcd g_z a * Nat.gcd g_z b = g_z := gcd_mul_of_coprime_dvd hcop hdvd
    set g₁ := Nat.gcd g_z a
    set g₂ := Nat.gcd g_z b
    have hg₁_dvd_gz : g₁ ∣ g_z := Nat.gcd_dvd_left g_z a
    have hg₁_pos : 1 ≤ g₁ := Nat.pos_of_dvd_of_pos hg₁_dvd_gz hgz
    have hg₂_eq : g_z / g₁ = g₂ :=
      Nat.eq_of_mul_eq_mul_left hg₁_pos (by rw [Nat.mul_div_cancel' hg₁_dvd_gz, hg_prod])
    have hg₂_pos : 1 ≤ g₂ := Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_left g_z b) hgz
    have hg₁_a : g₁ ∣ a := Nat.gcd_dvd_right g_z a
    have hg₂_b : g₂ ∣ b := Nat.gcd_dvd_right g_z b
    set w₁ := a / g₁
    set w₂ := b / g₂
    have hw₁_1 : 1 ≤ w₁ := Nat.div_pos (Nat.le_of_dvd ha1 hg₁_a) hg₁_pos
    have hw₂_1 : 1 ≤ w₂ := Nat.div_pos (Nat.le_of_dvd hb1 hg₂_b) hg₂_pos
    have hw₁_hi : w₁ ≤ (2 * Z₀) / g₁ := Nat.div_le_div_right ha2
    have hw₂_hi : w₂ ≤ (2 * Z₀) / (g_z / g₁) := by rw [hg₂_eq]; exact Nat.div_le_div_right hb2
    refine Finset.mem_biUnion.mpr ⟨g₁, Nat.mem_divisors.mpr ⟨hg₁_dvd_gz, by omega⟩, ?_⟩
    refine Finset.mem_image.mpr ⟨(w₁, w₂), Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨hw₁_1, hw₁_hi⟩, Finset.mem_Icc.mpr ⟨hw₂_1, hw₂_hi⟩⟩, ?_⟩
    rw [hg₂_eq]
    exact Prod.ext (Nat.mul_div_cancel' hg₁_a) (Nat.mul_div_cancel' hg₂_b)
  have hfib_g_bound : ∀ g₁ ∈ g_z.divisors,
      (∑ p ∈ Fib_g g₁, (1 : ℝ) / Real.sqrt (((p.1 * p.2 : ℕ) : ℝ))) ≤
        8 * (Z₀ : ℝ) / (g_z : ℝ) := by
    intro g₁ hg₁
    obtain ⟨hg₁_dvd, _⟩ := Nat.mem_divisors.mp hg₁
    have hg₁_pos : 1 ≤ g₁ := Nat.pos_of_dvd_of_pos hg₁_dvd hgz
    set g₂ := g_z / g₁
    have hg_prod : g₁ * g₂ = g_z := Nat.mul_div_cancel' hg₁_dvd
    have hg₂_pos : 1 ≤ g₂ := Nat.pos_of_ne_zero fun h0 => by
      rw [h0, mul_zero] at hg_prod; omega
    let W_box := Finset.Icc 1 ((2 * Z₀) / g₁) ×ˢ Finset.Icc 1 ((2 * Z₀) / g₂)
    have hinj_w : Set.InjOn (fun w : ℕ × ℕ => (g₁ * w.1, g₂ * w.2)) (W_box : Set (ℕ × ℕ)) := by
      intro ⟨u₁, u₂⟩ _ ⟨v₁, v₂⟩ _ heq
      dsimp only at heq
      obtain ⟨h1, h2⟩ := Prod.mk.inj heq
      exact Prod.ext (Nat.eq_of_mul_eq_mul_left hg₁_pos h1)
        (Nat.eq_of_mul_eq_mul_left hg₂_pos h2)
    have hsum_img :
        (∑ p ∈ Fib_g g₁, (1 : ℝ) / Real.sqrt (((p.1 * p.2 : ℕ) : ℝ))) =
          ((1 : ℝ) / Real.sqrt (g_z : ℝ)) *
            ((∑ w₁ ∈ Finset.Icc 1 ((2 * Z₀) / g₁), (1 : ℝ) / Real.sqrt (w₁ : ℝ)) *
              (∑ w₂ ∈ Finset.Icc 1 ((2 * Z₀) / g₂), (1 : ℝ) / Real.sqrt (w₂ : ℝ))) := by
      change (∑ p ∈ W_box.image (fun w => (g₁ * w.1, g₂ * w.2)),
          (1 : ℝ) / Real.sqrt (((p.1 * p.2 : ℕ) : ℝ))) = _
      rw [Finset.sum_image hinj_w]
      have hterm_eq : ∀ w ∈ W_box,
          (1 : ℝ) / Real.sqrt ((((g₁ * w.1) * (g₂ * w.2) : ℕ) : ℝ)) =
            ((1 : ℝ) / Real.sqrt (g_z : ℝ)) *
              (((1 : ℝ) / Real.sqrt (w.1 : ℝ)) * ((1 : ℝ) / Real.sqrt (w.2 : ℝ))) := by
        intro ⟨w₁, w₂⟩ _
        have hmul_nat : (g₁ * w₁) * (g₂ * w₂) = g_z * (w₁ * w₂) := by
          calc (g₁ * w₁) * (g₂ * w₂) = (g₁ * g₂) * (w₁ * w₂) := by ring
            _ = g_z * (w₁ * w₂) := by rw [hg_prod]
        rw [hmul_nat, Nat.cast_mul, Nat.cast_mul,
          Real.sqrt_mul (Nat.cast_nonneg g_z), Real.sqrt_mul (Nat.cast_nonneg w₁)]
        ring
      rw [Finset.sum_congr rfl hterm_eq, ← Finset.mul_sum]
      congr 1
      dsimp [W_box]
      rw [Finset.sum_product, Finset.sum_mul]
      refine Finset.sum_congr rfl fun w₁ _ => ?_
      rw [Finset.mul_sum]
    rw [hsum_img]
    have hs1 := sum_inv_sqrt_Icc_le ((2 * Z₀) / g₁)
    have hs2 := sum_inv_sqrt_Icc_le ((2 * Z₀) / g₂)
    have hd1 : (((2 * Z₀) / g₁ : ℕ) : ℝ) ≤ (2 * (Z₀ : ℝ)) / (g₁ : ℝ) := by
      have hg₁_r : (0 : ℝ) < (g₁ : ℝ) := by exact_mod_cast hg₁_pos
      rw [le_div_iff₀ hg₁_r]
      have : ((2 * Z₀) / g₁) * g₁ ≤ 2 * Z₀ := Nat.div_mul_le_self (2 * Z₀) g₁
      exact_mod_cast this
    have hd2 : (((2 * Z₀) / g₂ : ℕ) : ℝ) ≤ (2 * (Z₀ : ℝ)) / (g₂ : ℝ) := by
      have hg₂_r : (0 : ℝ) < (g₂ : ℝ) := by exact_mod_cast hg₂_pos
      rw [le_div_iff₀ hg₂_r]
      have : ((2 * Z₀) / g₂) * g₂ ≤ 2 * Z₀ := Nat.div_mul_le_self (2 * Z₀) g₂
      exact_mod_cast this
    have hprod_s :
        (∑ w₁ ∈ Finset.Icc 1 ((2 * Z₀) / g₁), (1 : ℝ) / Real.sqrt (w₁ : ℝ)) *
          (∑ w₂ ∈ Finset.Icc 1 ((2 * Z₀) / g₂), (1 : ℝ) / Real.sqrt (w₂ : ℝ)) ≤
        8 * (Z₀ : ℝ) / Real.sqrt (g_z : ℝ) := by
      -- Wait: `(2 √(2 Z₀ / g₁)) * (2 √(2 Z₀ / g₂)) = 8 Z₀ / √(g₁ g₂) = 8 Z₀ / √g_z`!
      have h1 : (∑ w₁ ∈ Finset.Icc 1 ((2 * Z₀) / g₁), (1 : ℝ) / Real.sqrt (w₁ : ℝ)) ≤
          2 * Real.sqrt ((2 * (Z₀ : ℝ)) / (g₁ : ℝ)) :=
        hs1.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hd1) (by norm_num))
      have h2 : (∑ w₂ ∈ Finset.Icc 1 ((2 * Z₀) / g₂), (1 : ℝ) / Real.sqrt (w₂ : ℝ)) ≤
          2 * Real.sqrt ((2 * (Z₀ : ℝ)) / (g₂ : ℝ)) :=
        hs2.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hd2) (by norm_num))
      calc (∑ w₁ ∈ Finset.Icc 1 ((2 * Z₀) / g₁), (1 : ℝ) / Real.sqrt (w₁ : ℝ)) *
            (∑ w₂ ∈ Finset.Icc 1 ((2 * Z₀) / g₂), (1 : ℝ) / Real.sqrt (w₂ : ℝ))
          ≤ (2 * Real.sqrt ((2 * (Z₀ : ℝ)) / (g₁ : ℝ))) *
              (2 * Real.sqrt ((2 * (Z₀ : ℝ)) / (g₂ : ℝ))) :=
            mul_le_mul h1 h2
              (Finset.sum_nonneg fun _ _ => div_nonneg zero_le_one (Real.sqrt_nonneg _))
              (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
        _ = 4 * (Real.sqrt ((2 * (Z₀ : ℝ)) / (g₁ : ℝ)) *
              Real.sqrt ((2 * (Z₀ : ℝ)) / (g₂ : ℝ))) := by ring
        _ = 4 * Real.sqrt (((2 * (Z₀ : ℝ)) / (g₁ : ℝ)) * ((2 * (Z₀ : ℝ)) / (g₂ : ℝ))) := by
            have hg₁_nn : (0 : ℝ) ≤ (2 * (Z₀ : ℝ)) / (g₁ : ℝ) :=
              div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg Z₀)) (Nat.cast_nonneg g₁)
            rw [← Real.sqrt_mul hg₁_nn]
        _ = 8 * (Z₀ : ℝ) / Real.sqrt (g_z : ℝ) := by
            have hprod_div : ((2 * (Z₀ : ℝ)) / (g₁ : ℝ)) * ((2 * (Z₀ : ℝ)) / (g₂ : ℝ)) =
                ((2 * (Z₀ : ℝ)) ^ 2) / (g_z : ℝ) := by
              rw [← hg_prod, Nat.cast_mul]; ring
            rw [hprod_div, Real.sqrt_div (sq_nonneg _),
              Real.sqrt_sq (mul_nonneg (by norm_num) (Nat.cast_nonneg Z₀))]
            ring
    have hgz_pos_r : (0 : ℝ) < (g_z : ℝ) := by exact_mod_cast hgz
    have hsgz_ne : Real.sqrt (g_z : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hgz_pos_r).ne'
    calc ((1 : ℝ) / Real.sqrt (g_z : ℝ)) *
          ((∑ w₁ ∈ Finset.Icc 1 ((2 * Z₀) / g₁), (1 : ℝ) / Real.sqrt (w₁ : ℝ)) *
            (∑ w₂ ∈ Finset.Icc 1 ((2 * Z₀) / g₂), (1 : ℝ) / Real.sqrt (w₂ : ℝ)))
        ≤ ((1 : ℝ) / Real.sqrt (g_z : ℝ)) * (8 * (Z₀ : ℝ) / Real.sqrt (g_z : ℝ)) :=
          mul_le_mul_of_nonneg_left hprod_s (div_nonneg zero_le_one (Real.sqrt_nonneg _))
      _ = 8 * (Z₀ : ℝ) / ((Real.sqrt (g_z : ℝ)) ^ 2) := by ring
      _ = 8 * (Z₀ : ℝ) / (g_z : ℝ) := by rw [Real.sq_sqrt hgz_pos_r.le]
  calc (∑ z ∈ Z_sub, (1 : ℝ) / Real.sqrt (((z.1 * z.2).natAbs : ℝ)))
      ≤ 4 * ∑ p ∈ Pos_sub, (1 : ℝ) / Real.sqrt (((p.1 * p.2 : ℕ) : ℝ)) := h4_to_1
    _ ≤ 4 * ∑ p ∈ g_z.divisors.biUnion Fib_g, (1 : ℝ) / Real.sqrt (((p.1 * p.2 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg hcov_pos fun _ _ _ =>
            div_nonneg zero_le_one (Real.sqrt_nonneg _)) (by norm_num)
    _ ≤ 4 * ∑ g₁ ∈ g_z.divisors, ∑ p ∈ Fib_g g₁,
          (1 : ℝ) / Real.sqrt (((p.1 * p.2 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left
          (sum_biUnion_nonneg_le _ _ _ fun _ => div_nonneg zero_le_one (Real.sqrt_nonneg _))
          (by norm_num)
    _ ≤ 4 * ∑ _g₁ ∈ g_z.divisors, (8 * (Z₀ : ℝ) / (g_z : ℝ)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hfib_g_bound) (by norm_num)
    _ = 32 * (Z₀ : ℝ) * (g_z.divisors.card : ℝ) / (g_z : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring

private lemma sum_smooth_mul_weight_le {P : Finset ℕ}
    (w : ℕ → ℝ) (hw_nn : ∀ n, 0 ≤ w n) (hw1 : w 1 = 1)
    (hw_mul : ∀ {a b : ℕ}, Nat.Coprime a b → w (a * b) = w a * w b)
    (c : ℕ → ℝ)
    (hc_sum : ∀ p ∈ P, ∀ R : ℕ, (∑ k ∈ Finset.range (R + 1), w (p ^ k)) ≤ c p) :
    ∀ (_hP : ∀ p ∈ P, p.Prime) (R : ℕ),
      (∑ n ∈ (Finset.Icc 1 R).filter (fun n => n.primeFactors ⊆ P), w n) ≤
        ∏ p ∈ P, c p := by
  induction P using Finset.cons_induction with
  | empty =>
    intro _ R
    rw [Finset.prod_empty]
    let S := (Finset.Icc 1 R).filter (fun n => n.primeFactors ⊆ (∅ : Finset ℕ))
    have hsub1 : S ⊆ ({1} : Finset ℕ) := by
      intro n hn
      obtain ⟨hn_icc, hpf⟩ := Finset.mem_filter.mp hn
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn_icc).1
      have hpf_eq : n.primeFactors = ∅ := Finset.subset_empty.mp hpf
      have hprod := nat_prod_primeFactors_pow_local (by omega : n ≠ 0)
      rw [hpf_eq, Finset.prod_empty] at hprod
      exact Finset.mem_singleton.mpr hprod.symm
    calc (∑ n ∈ S, w n) ≤ ∑ n ∈ ({1} : Finset ℕ), w n :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub1 fun m _ _ => hw_nn m
      _ = 1 := by simp [hw1]
  | cons p₀ s hp₀ ih =>
    intro hP R
    have hp₀_pr : p₀.Prime := hP p₀ (Finset.mem_cons_self p₀ s)
    have hs_pr : ∀ p ∈ s, p.Prime := fun p hp => hP p (Finset.mem_cons_of_mem hp)
    let S_all := (Finset.Icc 1 R).filter (fun n => n.primeFactors ⊆ Finset.cons p₀ s hp₀)
    let S_s := (Finset.Icc 1 R).filter (fun m => m.primeFactors ⊆ s)
    let Grid := Finset.range (R + 1) ×ˢ S_s
    have hsub_img : S_all ⊆ Grid.image (fun km => p₀ ^ km.1 * km.2) := by
      intro n hn
      obtain ⟨hn_icc, hpf⟩ := Finset.mem_filter.mp hn
      obtain ⟨hn1, hnR⟩ := Finset.mem_Icc.mp hn_icc
      set k := n.factorization p₀
      have hpk_dvd : p₀ ^ k ∣ n := Nat.ordProj_dvd n p₀
      have hpk_pos : 1 ≤ p₀ ^ k := Nat.one_le_pow k p₀ hp₀_pr.pos
      have hk_le_R : k ≤ R := by
        have h1 : k < 2 ^ k := by
          induction k with
          | zero => norm_num
          | succ u ihu => rw [pow_succ]; omega
        have h2 : 2 ^ k ≤ p₀ ^ k := Nat.pow_le_pow_left hp₀_pr.two_le k
        have h3 : p₀ ^ k ≤ n := Nat.le_of_dvd hn1 hpk_dvd
        omega
      set m := n / p₀ ^ k
      have hm_eq : p₀ ^ k * m = n := Nat.mul_div_cancel' hpk_dvd
      have hm_pos : 1 ≤ m := Nat.div_pos (Nat.le_of_dvd hn1 hpk_dvd) hpk_pos
      have hm_le_R : m ≤ R := (Nat.div_le_self n (p₀ ^ k)).trans hnR
      have hp₀_ndvd_m : ¬ p₀ ∣ m := Nat.not_dvd_ordCompl hp₀_pr (by omega : n ≠ 0)
      have hm_pf : m.primeFactors ⊆ s := by
        intro q hq
        have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hq
        have hq_dvd_m : q ∣ m := Nat.dvd_of_mem_primeFactors hq
        have hq_in : q ∈ Finset.cons p₀ s hp₀ :=
          hpf (Nat.mem_primeFactors.mpr ⟨hq_pr, dvd_trans hq_dvd_m ⟨p₀ ^ k, by linarith⟩, by omega⟩)
        rcases Finset.mem_cons.mp hq_in with rfl | hqs
        · exact False.elim (hp₀_ndvd_m hq_dvd_m)
        · exact hqs
      exact Finset.mem_image.mpr ⟨(k, m), Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (by omega),
         Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm_pos, hm_le_R⟩, hm_pf⟩⟩, hm_eq⟩
    have hcop_km : ∀ m ∈ S_s, ∀ k : ℕ, Nat.Coprime (p₀ ^ k) m := by
      intro m hm k
      obtain ⟨hm_icc, hm_pf⟩ := Finset.mem_filter.mp hm
      have hm0 : m ≠ 0 := by have := (Finset.mem_Icc.mp hm_icc).1; omega
      refine (hp₀_pr.coprime_iff_not_dvd.mpr fun hdv => ?_).pow_left k
      exact hp₀ (hm_pf (Nat.mem_primeFactors.mpr ⟨hp₀_pr, hdv, hm0⟩))
    have hinj_km : Set.InjOn (fun km : ℕ × ℕ => p₀ ^ km.1 * km.2) (Grid : Set (ℕ × ℕ)) := by
      intro ⟨k₁, m₁⟩ h1 ⟨k₂, m₂⟩ h2 heq
      dsimp only at heq
      have hm₁_mem : m₁ ∈ S_s := (Finset.mem_product.mp (Finset.mem_coe.mp h1)).2
      have hm₂_mem : m₂ ∈ S_s := (Finset.mem_product.mp (Finset.mem_coe.mp h2)).2
      have hk_eq : k₁ = k₂ := by
        rcases lt_or_ge k₁ k₂ with hlt | hge
        · obtain ⟨d, hd_pos, rfl⟩ : ∃ d, 0 < d ∧ k₂ = k₁ + d := ⟨k₂ - k₁, by omega, by omega⟩
          have hmul : p₀ ^ k₁ * m₁ = p₀ ^ k₁ * (p₀ ^ d * m₂) := by
            rw [heq, pow_add]; ring
          have hm₁_eq : m₁ = p₀ ^ d * m₂ :=
            Nat.eq_of_mul_eq_mul_left (Nat.one_le_pow k₁ p₀ hp₀_pr.pos) hmul
          obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
          have hp_dvd : p₀ ∣ m₁ := ⟨p₀ ^ d' * m₂, by rw [hm₁_eq, pow_succ']; ring⟩
          have hcop1 := hcop_km m₁ hm₁_mem 1
          rw [pow_one] at hcop1
          exact False.elim ((hp₀_pr.coprime_iff_not_dvd.mp hcop1) hp_dvd)
        · rcases eq_or_lt_of_le hge with rfl | hgt
          · rfl
          · obtain ⟨d, hd_pos, rfl⟩ : ∃ d, 0 < d ∧ k₁ = k₂ + d := ⟨k₁ - k₂, by omega, by omega⟩
            have hmul : p₀ ^ k₂ * (p₀ ^ d * m₁) = p₀ ^ k₂ * m₂ := by
              calc p₀ ^ k₂ * (p₀ ^ d * m₁) = p₀ ^ (k₂ + d) * m₁ := by rw [pow_add]; ring
                _ = p₀ ^ k₂ * m₂ := heq
            have hm₂_eq : p₀ ^ d * m₁ = m₂ :=
              Nat.eq_of_mul_eq_mul_left (Nat.one_le_pow k₂ p₀ hp₀_pr.pos) hmul
            obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
            have hp_dvd : p₀ ∣ m₂ := ⟨p₀ ^ d' * m₁, by rw [← hm₂_eq, pow_succ']; ring⟩
            have hcop2 := hcop_km m₂ hm₂_mem 1
            rw [pow_one] at hcop2
            exact False.elim ((hp₀_pr.coprime_iff_not_dvd.mp hcop2) hp_dvd)
      subst hk_eq
      exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left (Nat.one_le_pow k₁ p₀ hp₀_pr.pos) heq)
    have hih_s := ih (fun p hp => hc_sum p (Finset.mem_cons_of_mem hp)) hs_pr R
    have hc₀ := hc_sum p₀ (Finset.mem_cons_self p₀ s) R
    rw [Finset.prod_cons]
    calc (∑ n ∈ S_all, w n)
        ≤ ∑ n ∈ Grid.image (fun km => p₀ ^ km.1 * km.2), w n :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_img fun m _ _ => hw_nn m
      _ = ∑ km ∈ Grid, w (p₀ ^ km.1 * km.2) := Finset.sum_image hinj_km
      _ = (∑ k ∈ Finset.range (R + 1), w (p₀ ^ k)) * (∑ m ∈ S_s, w m) := by
          dsimp [Grid]
          rw [Finset.sum_product, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m hm => hw_mul (hcop_km m hm k)
      _ ≤ c p₀ * (∏ p ∈ s, c p) :=
          mul_le_mul hc₀ hih_s (Finset.sum_nonneg fun m _ => hw_nn m)
            ((Finset.sum_nonneg fun k _ => hw_nn _).trans hc₀)

private lemma sum_arith_geom_base_le {r : ℝ} (hr : 1 < r) (R : ℕ) :
    (∑ k ∈ Finset.range (R + 1), ((k + 1 : ℕ) : ℝ) / r ^ k) ≤ (r / (r - 1)) ^ 2 := by
  have hr_pos : 0 < r := lt_trans zero_lt_one hr
  have hr1_pos : 0 < r - 1 := sub_pos.mpr hr
  let g (k : ℕ) : ℝ := ((r / (r - 1)) * (k : ℝ) + (r / (r - 1)) ^ 2) / r ^ k
  have htele : ∀ n : ℕ,
      (∑ k ∈ Finset.range n, ((k + 1 : ℕ) : ℝ) / r ^ k) = g 0 - g n := by
    intro n; induction n with
    | zero => simp [g]
    | succ n ihn =>
      rw [Finset.sum_range_succ, ihn]
      dsimp [g]
      rw [pow_succ]
      have hrn_ne : r ^ n ≠ 0 := pow_ne_zero n hr_pos.ne'
      field_simp [hrn_ne, hr1_pos.ne', hr_pos.ne']
      push_cast; ring
  rw [htele (R + 1)]
  have hgR : 0 ≤ g (R + 1) := by dsimp [g]; positivity
  have hg0 : g 0 = (r / (r - 1)) ^ 2 := by dsimp [g]; simp
  linarith

private lemma sum_smooth_divisors_div_insert2_le {g_z : ℕ} (hgz : 1 ≤ g_z) (R : ℕ) :
    (∑ b' ∈ (Finset.Icc 1 R).filter (fun n => n.primeFactors ⊆ insert 2 g_z.primeFactors),
      (b'.divisors.card : ℝ) / (b' : ℝ)) ≤
      4 * ((g_z.divisors.card : ℝ) ^ 2) := by
  let P := insert 2 g_z.primeFactors
  have hP : ∀ p ∈ P, p.Prime := fun p hp => by
    rcases Finset.mem_insert.mp hp with rfl | hpg
    · exact Nat.prime_two
    · exact Nat.prime_of_mem_primeFactors hpg
  have hmul := sum_smooth_mul_weight_le (P := P)
    (fun n => (n.divisors.card : ℝ) / (n : ℝ))
    (fun n => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (by simp)
    (fun {a b} hcop => by
      rw [card_divisors_mul_coprime_local hcop, Nat.cast_mul, Nat.cast_mul]
      ring)
    (fun _ => (4 : ℝ))
    (fun p hp R' => by
      have hp_pr : p.Prime := hP p hp
      have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_pr.two_le
      have hterm : ∀ k ∈ Finset.range (R' + 1),
          (((p ^ k).divisors.card : ℝ) / ((p ^ k : ℕ) : ℝ)) ≤ ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k := by
        intro k _
        rw [Nat.divisors_prime_pow hp_pr, Finset.card_map, Finset.card_range, Nat.cast_pow]
        exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
          (pow_le_pow_left₀ (by norm_num) hp_ge2 k)
      calc (∑ k ∈ Finset.range (R' + 1), ((p ^ k).divisors.card : ℝ) / ((p ^ k : ℕ) : ℝ))
          ≤ ∑ k ∈ Finset.range (R' + 1), ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k :=
            Finset.sum_le_sum hterm
        _ ≤ ((2 : ℝ) / ((2 : ℝ) - 1)) ^ 2 := sum_arith_geom_base_le (by norm_num) R'
        _ = 4 := by norm_num)
    hP R
  have h4_insert : (∏ _p ∈ P, (4 : ℝ)) ≤ 4 * (∏ _p ∈ g_z.primeFactors, (4 : ℝ)) := by
    dsimp [P]
    by_cases h2 : 2 ∈ g_z.primeFactors
    · rw [Finset.insert_eq_of_mem h2]
      have hnn : (0 : ℝ) ≤ ∏ _p ∈ g_z.primeFactors, (4 : ℝ) := by simp
      linarith
    · rw [Finset.prod_insert h2]
  have h4_le_div : (∏ _p ∈ g_z.primeFactors, (4 : ℝ)) ≤ ((g_z.divisors.card : ℝ) ^ 2) := by
    have hgz0 : g_z ≠ 0 := by omega
    have hcard_prod : g_z.divisors.card = ∏ p ∈ g_z.primeFactors, (g_z.factorization p + 1) := by
      have hdiv_prod : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) →
          (∏ p ∈ S, p ^ (g_z.factorization p)).divisors.card =
            ∏ p ∈ S, (g_z.factorization p + 1) := by
        intro S hS
        induction S using Finset.cons_induction with
        | empty => simp
        | cons q s hq ih =>
          have hq_pr : q.Prime := hS q (Finset.mem_cons_self q s)
          have hs_pr : ∀ p ∈ s, p.Prime := fun p hp => hS p (Finset.mem_cons_of_mem hp)
          have hcop : Nat.Coprime (q ^ (g_z.factorization q)) (∏ p ∈ s, p ^ (g_z.factorization p)) :=
            Nat.Coprime.prod_right fun p hp =>
              Nat.Coprime.pow _ _ (hq_pr.coprime_iff_not_dvd.mpr fun hdv =>
                hq (((Nat.prime_dvd_prime_iff_eq hq_pr (hs_pr p hp)).mp hdv) ▸ hp))
          rw [Finset.prod_cons, Finset.prod_cons, card_divisors_mul_coprime_local hcop,
            ih hs_pr, Nat.divisors_prime_pow hq_pr, Finset.card_map, Finset.card_range]
      have h := hdiv_prod g_z.primeFactors fun p hp => Nat.prime_of_mem_primeFactors hp
      rwa [nat_prod_primeFactors_pow_local hgz0] at h
    have hnat : (∏ _p ∈ g_z.primeFactors, 4) ≤ (g_z.divisors.card) ^ 2 := by
      rw [hcard_prod, ← Finset.prod_pow]
      refine Finset.prod_le_prod fun p hp => ?_
      have hfp : 1 ≤ g_z.factorization p :=
        Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hp) hgz0
          (Nat.dvd_of_mem_primeFactors hp)
      have h2le : 2 ≤ g_z.factorization p + 1 := by omega
      exact Nat.pow_le_pow_left h2le 2
    exact_mod_cast hnat
  exact hmul.trans (h4_insert.trans (mul_le_mul_of_nonneg_left h4_le_div (by norm_num)))

def smoothPrime65536Const : ℝ :=
  (9 : ℝ) ^ 65536

private lemma smoothPrime65536Const_ge_one : 1 ≤ smoothPrime65536Const :=
  one_le_pow₀ (by norm_num)

private lemma sum_smooth_divisors_q4_insert2_le {L : ℝ} {g_z : ℕ}
    (hL_ge32 : 32 ≤ L) (hgz : 1 ≤ g_z) (hgz_le : (g_z : ℝ) ≤ L ^ 16) (R : ℕ) :
    (∑ b' ∈ (Finset.Icc 1 R).filter (fun n => n.primeFactors ⊆ insert 2 g_z.primeFactors),
      (b'.divisors.card : ℝ) / ((Real.sqrt (Real.sqrt (b' : ℝ))) ^ 3)) ≤
      smoothPrime65536Const * L := by
  have hL_pos : 0 < L := by linarith
  let q4 (x : ℝ) : ℝ := Real.sqrt (Real.sqrt x)
  let P := insert 2 g_z.primeFactors
  have hP : ∀ p ∈ P, p.Prime := fun p hp => by
    rcases Finset.mem_insert.mp hp with rfl | hpg
    · exact Nat.prime_two
    · exact Nat.prime_of_mem_primeFactors hpg
  let c_p (p : ℕ) : ℝ := if p < 65536 then 9 else Real.exp (1 / 7)
  have hmul := sum_smooth_mul_weight_le (P := P)
    (fun n => (n.divisors.card : ℝ) / ((q4 (n : ℝ)) ^ 3))
    (fun n => div_nonneg (Nat.cast_nonneg _) (pow_nonneg (Real.sqrt_nonneg _) 3))
    (by dsimp [q4]; simp)
    (fun {a b} hcop => by
      rw [card_divisors_mul_coprime_local hcop]
      push_cast
      have hqm : q4 ((a : ℝ) * (b : ℝ)) = q4 (a : ℝ) * q4 (b : ℝ) := by
        dsimp [q4]
        rw [Real.sqrt_mul (Nat.cast_nonneg a), Real.sqrt_mul (Real.sqrt_nonneg _)]
      rw [hqm, mul_pow]
      ring)
    c_p
    (fun p hp R' => by
      have hp_pr : p.Prime := hP p hp
      have hqp_pow : ∀ k : ℕ, (q4 ((p ^ k : ℕ) : ℝ)) ^ 3 = ((q4 (p : ℝ)) ^ 3) ^ k := by
        intro k
        induction k with
        | zero => dsimp [q4]; simp
        | succ k ihk =>
          have hcast : ((p ^ (k + 1) : ℕ) : ℝ) = ((p ^ k : ℕ) : ℝ) * (p : ℝ) := by
            rw [pow_succ, Nat.cast_mul]
          have hqm : q4 (((p ^ k : ℕ) : ℝ) * (p : ℝ)) = q4 ((p ^ k : ℕ) : ℝ) * q4 (p : ℝ) := by
            dsimp [q4]
            rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_mul (Real.sqrt_nonneg _)]
          rw [hcast, hqm, mul_pow, ihk]
          ring
      dsimp [c_p]
      split_ifs with hlt
      · have hq_ge : (3 / 2 : ℝ) ≤ (q4 (p : ℝ)) ^ 3 := by
          have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_pr.two_le
          have h76 : (7 / 6 : ℝ) ≤ q4 (p : ℝ) := by
            have hpow : ((7 / 6 : ℝ) ^ 4) ≤ (q4 (p : ℝ)) ^ 4 := by
              have h4 : (q4 (p : ℝ)) ^ 4 = (p : ℝ) := by
                dsimp [q4]
                have : (Real.sqrt (Real.sqrt (p : ℝ))) ^ 4 =
                    ((Real.sqrt (Real.sqrt (p : ℝ))) ^ 2) ^ 2 := by ring
                rw [this, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt (Nat.cast_nonneg p)]
              rw [h4]; linarith [show ((7 / 6 : ℝ) ^ 4) ≤ 2 by norm_num]
            exact le_of_pow_le_pow_left₀ (by omega : 4 ≠ 0) (Real.sqrt_nonneg _) hpow
          calc (3 / 2 : ℝ) ≤ (7 / 6 : ℝ) ^ 3 := by norm_num
            _ ≤ (q4 (p : ℝ)) ^ 3 := pow_le_pow_left₀ (by norm_num) h76 3
        have hterm : ∀ k ∈ Finset.range (R' + 1),
            ((p ^ k).divisors.card : ℝ) / ((q4 ((p ^ k : ℕ) : ℝ)) ^ 3) ≤
              ((k + 1 : ℕ) : ℝ) / (3 / 2 : ℝ) ^ k := by
          intro k _
          rw [Nat.divisors_prime_pow hp_pr, Finset.card_map, Finset.card_range, hqp_pow k]
          exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
            (pow_le_pow_left₀ (by norm_num) hq_ge k)
        calc (∑ k ∈ Finset.range (R' + 1),
              ((p ^ k).divisors.card : ℝ) / ((q4 ((p ^ k : ℕ) : ℝ)) ^ 3))
            ≤ ∑ k ∈ Finset.range (R' + 1), ((k + 1 : ℕ) : ℝ) / (3 / 2 : ℝ) ^ k :=
              Finset.sum_le_sum hterm
          _ ≤ ((3 / 2 : ℝ) / ((3 / 2 : ℝ) - 1)) ^ 2 := sum_arith_geom_base_le (by norm_num) R'
          _ = 9 := by norm_num
      · have hp_ge : (65536 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (not_lt.mp hlt)
        have hq_ge : (16 : ℝ) ≤ (q4 (p : ℝ)) ^ 3 := by
          have h16 : (16 : ℝ) ≤ q4 (p : ℝ) := by
            have hpow : ((16 : ℝ) ^ 4) ≤ (q4 (p : ℝ)) ^ 4 := by
              have h4 : (q4 (p : ℝ)) ^ 4 = (p : ℝ) := by
                dsimp [q4]
                have : (Real.sqrt (Real.sqrt (p : ℝ))) ^ 4 =
                    ((Real.sqrt (Real.sqrt (p : ℝ))) ^ 2) ^ 2 := by ring
                rw [this, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt (Nat.cast_nonneg p)]
              rw [h4]; linarith [show ((16 : ℝ) ^ 4) = 65536 by norm_num]
            exact le_of_pow_le_pow_left₀ (by omega : 4 ≠ 0) (Real.sqrt_nonneg _) hpow
          calc (16 : ℝ) ≤ (16 : ℝ) ^ 3 := by norm_num
            _ ≤ (q4 (p : ℝ)) ^ 3 := pow_le_pow_left₀ (by norm_num) h16 3
        have hterm : ∀ k ∈ Finset.range (R' + 1),
            ((p ^ k).divisors.card : ℝ) / ((q4 ((p ^ k : ℕ) : ℝ)) ^ 3) ≤
              ((k + 1 : ℕ) : ℝ) / (16 : ℝ) ^ k := by
          intro k _
          rw [Nat.divisors_prime_pow hp_pr, Finset.card_map, Finset.card_range, hqp_pow k]
          exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
            (pow_le_pow_left₀ (by norm_num) hq_ge k)
        calc (∑ k ∈ Finset.range (R' + 1),
              ((p ^ k).divisors.card : ℝ) / ((q4 ((p ^ k : ℕ) : ℝ)) ^ 3))
            ≤ ∑ k ∈ Finset.range (R' + 1), ((k + 1 : ℕ) : ℝ) / (16 : ℝ) ^ k :=
              Finset.sum_le_sum hterm
          _ ≤ ((16 : ℝ) / ((16 : ℝ) - 1)) ^ 2 := sum_arith_geom_base_le (by norm_num) R'
          _ ≤ 1 + 1 / 7 := by norm_num
          _ ≤ Real.exp (1 / 7) := by linarith [Real.add_one_le_exp (1 / 7 : ℝ)])
    hP R
  let P_sm := P.filter (fun p => p < 65536)
  let P_lg := P.filter (fun p => ¬ p < 65536)
  have hunion : P = P_sm ∪ P_lg := by
    ext p; simp only [P_sm, P_lg, Finset.mem_union, Finset.mem_filter]
    by_cases h : p < 65536 <;> tauto
  have hdisj : Disjoint P_sm P_lg := by
    rw [Finset.disjoint_left]; intro p h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hprod_sm : (∏ p ∈ P_sm, c_p p) ≤ smoothPrime65536Const := by
    have heq : (∏ p ∈ P_sm, c_p p) = (9 : ℝ) ^ P_sm.card := by
      calc (∏ p ∈ P_sm, c_p p) = ∏ _p ∈ P_sm, (9 : ℝ) :=
            Finset.prod_congr rfl fun p hp => by
              dsimp [c_p]; simp only [(Finset.mem_filter.mp hp).2, ↓reduceIte]
        _ = (9 : ℝ) ^ P_sm.card := Finset.prod_const _
    rw [heq]
    have hsub_sm : P_sm ⊆ Finset.range 65536 := fun p hp =>
      Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
    have hc_le : P_sm.card ≤ 65536 := by
      simpa only [Finset.card_range] using Finset.card_le_card hsub_sm
    have h9 : (1 : ℝ) ≤ 9 := by norm_num
    exact pow_le_pow_right₀ h9 hc_le
  have hprod_lg : (∏ p ∈ P_lg, c_p p) ≤ L := by
    have heq : (∏ p ∈ P_lg, c_p p) = (Real.exp (1 / 7)) ^ P_lg.card := by
      calc (∏ p ∈ P_lg, c_p p) = ∏ _p ∈ P_lg, Real.exp (1 / 7) :=
            Finset.prod_congr rfl fun p hp => by
              dsimp [c_p]; simp only [(Finset.mem_filter.mp hp).2, ↓reduceIte]
        _ = (Real.exp (1 / 7)) ^ P_lg.card := Finset.prod_const _
    rw [heq, ← Real.exp_nat_mul]
    have hsub_gz : P_lg ⊆ g_z.primeFactors := fun p hp => by
      obtain ⟨hpP, hnlt⟩ := Finset.mem_filter.mp hp
      rcases Finset.mem_insert.mp hpP with rfl | hpg
      · norm_num at hnlt
      · exact hpg
    have hpow_le_gz : 65536 ^ P_lg.card ≤ g_z := by
      calc 65536 ^ P_lg.card = ∏ _p ∈ P_lg, 65536 := (Finset.prod_const 65536).symm
        _ ≤ ∏ p ∈ P_lg, p :=
            Finset.prod_le_prod fun p hp => not_lt.mp (Finset.mem_filter.mp hp).2
        _ ≤ ∏ p ∈ P_lg, p ^ (g_z.factorization p) :=
            Finset.prod_le_prod fun p hp => by
              have hpg := hsub_gz hp
              have hfp : 1 ≤ g_z.factorization p :=
                Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hpg)
                  (by omega) (Nat.dvd_of_mem_primeFactors hpg)
              exact le_self_pow₀ (Nat.prime_of_mem_primeFactors hpg).one_lt.le (by omega)
        _ ≤ ∏ p ∈ g_z.primeFactors, p ^ (g_z.factorization p) :=
            Finset.prod_le_prod_of_subset_of_one_le hsub_gz fun p hp _ =>
              Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors hp).pos
        _ = g_z := nat_prod_primeFactors_pow_local (by omega)
    have hpow_r : ((65536 : ℝ) ^ P_lg.card) ≤ L ^ 16 :=
      (show ((65536 : ℝ) ^ P_lg.card) ≤ (g_z : ℝ) by exact_mod_cast hpow_le_gz).trans hgz_le
    have hlog65536 : (3 : ℝ) < Real.log 65536 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      have h3 : Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h3]
      calc (Real.exp 1) ^ 3 < (3 : ℝ) ^ 3 :=
            pow_lt_pow_left₀ exp_one_lt_three (Real.exp_pos 1).le (by omega)
        _ < 65536 := by norm_num
    have hcard_ll : (P_lg.card : ℝ) ≤ 7 * Real.log L := by
      have hlog0 := Real.log_le_log (by positivity) hpow_r
      rw [Real.log_pow, Real.log_pow, Nat.cast_ofNat] at hlog0
      have h3c : 3 * (P_lg.card : ℝ) ≤ (P_lg.card : ℝ) * Real.log 65536 := by
        linarith [mul_le_mul_of_nonneg_left hlog65536.le (Nat.cast_nonneg P_lg.card)]
      have hlogL_nn : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
      linarith
    calc Real.exp ((P_lg.card : ℝ) * (1 / 7))
        ≤ Real.exp (Real.log L) := Real.exp_le_exp.mpr (by linarith)
      _ = L := Real.exp_log hL_pos
  have hprod_split : (∏ p ∈ P, c_p p) = (∏ p ∈ P_sm, c_p p) * (∏ p ∈ P_lg, c_p p) := by
    rw [hunion, Finset.prod_union hdisj]
  calc (∑ b' ∈ (Finset.Icc 1 R).filter (fun n => n.primeFactors ⊆ P),
        (b'.divisors.card : ℝ) / ((q4 (b' : ℝ)) ^ 3))
      ≤ ∏ p ∈ P, c_p p := hmul
    _ = (∏ p ∈ P_sm, c_p p) * (∏ p ∈ P_lg, c_p p) := hprod_split
    _ ≤ smoothPrime65536Const * L :=
        mul_le_mul hprod_sm hprod_lg
          (by rw [show (∏ p ∈ P_lg, c_p p) = (Real.exp (1 / 7)) ^ P_lg.card from by
                calc (∏ p ∈ P_lg, c_p p) = ∏ _p ∈ P_lg, Real.exp (1 / 7) :=
                      Finset.prod_congr rfl fun p hp => by
                        dsimp [c_p]; simp only [(Finset.mem_filter.mp hp).2, ↓reduceIte]
                  _ = (Real.exp (1 / 7)) ^ P_lg.card := Finset.prod_const _]
              positivity)
          (le_trans zero_le_one smoothPrime65536Const_ge_one)

def wBad (N b : ℕ) : ℝ :=
  ((b.divisors.card : ℝ) * Real.sqrt (Nat.gcd b N : ℝ)) / (b : ℝ)

def wGood (zz : ℤ) (g : ℕ) : ℝ :=
  ((∑ u ∈ g.divisors, chiZ zz u : ℤ) : ℝ) / (g : ℝ)

lemma wBad_nonneg (N b : ℕ) : 0 ≤ wBad N b :=
  div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)) (Nat.cast_nonneg _)

lemma wGood_nonneg (zz : ℤ) {g : ℕ} (hg : 1 ≤ g) : 0 ≤ wGood zz g := by
  unfold wGood
  refine div_nonneg ?_ (Nat.cast_nonneg _)
  exact_mod_cast sum_chiZ_divisors_nonneg zz hg

private lemma wBad_le_factor {N b : ℕ} (hN : 1 ≤ N) (hb : 1 ≤ b) :
    wBad N b ≤
      (((Nat.gcd b N).divisors.card : ℝ) / Real.sqrt (Nat.gcd b N : ℝ)) *
        (((b / Nat.gcd b N).divisors.card : ℝ) / ((b / Nat.gcd b N : ℕ) : ℝ)) := by
  set g_z := Nat.gcd b N
  set b' := b / g_z
  have hgz_pos : 1 ≤ g_z := Nat.gcd_pos_of_pos_right b hN
  have hgz_r : (0 : ℝ) < (g_z : ℝ) := by exact_mod_cast hgz_pos
  have hsgz : 0 < Real.sqrt (g_z : ℝ) := Real.sqrt_pos.mpr hgz_r
  have hb_eq : g_z * b' = b := Nat.mul_div_cancel' (Nat.gcd_dvd_left b N)
  have hb'_pos : 1 ≤ b' := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, mul_zero] at hb_eq; omega
  have hb'_r : (0 : ℝ) < (b' : ℝ) := by exact_mod_cast hb'_pos
  have hdiv_le : (b.divisors.card : ℝ) ≤ (g_z.divisors.card : ℝ) * (b'.divisors.card : ℝ) := by
    rw [← hb_eq]
    exact_mod_cast card_divisors_mul_le g_z b'
  unfold wBad
  change ((b.divisors.card : ℝ) * Real.sqrt (g_z : ℝ)) / (b : ℝ) ≤
    ((g_z.divisors.card : ℝ) / Real.sqrt (g_z : ℝ)) * ((b'.divisors.card : ℝ) / (b' : ℝ))
  have hb_cast : (b : ℝ) = (Real.sqrt (g_z : ℝ)) ^ 2 * (b' : ℝ) := by
    rw [Real.sq_sqrt hgz_r.le, ← hb_eq, Nat.cast_mul]
  calc ((b.divisors.card : ℝ) * Real.sqrt (g_z : ℝ)) / (b : ℝ)
      ≤ (((g_z.divisors.card : ℝ) * (b'.divisors.card : ℝ)) * Real.sqrt (g_z : ℝ)) / (b : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hdiv_le hsgz.le) (Nat.cast_nonneg b)
    _ = ((g_z.divisors.card : ℝ) / Real.sqrt (g_z : ℝ)) * ((b'.divisors.card : ℝ) / (b' : ℝ)) := by
        rw [hb_cast]
        field_simp [hsgz.ne', hb'_r.ne']

private lemma primeFactors_div_gcd_subset_insert2 {N b : ℕ} (hN : 1 ≤ N)
    (hpf : b.primeFactors ⊆ (2 * N).primeFactors) :
    (b / Nat.gcd b N).primeFactors ⊆ insert 2 (Nat.gcd b N).primeFactors := by
  set g_z := Nat.gcd b N
  set b' := b / g_z
  have hgz_ne0 : g_z ≠ 0 := (Nat.gcd_pos_of_pos_right b hN).ne'
  have hb_eq : g_z * b' = b := Nat.mul_div_cancel' (Nat.gcd_dvd_left b N)
  intro p hp
  have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp_b' : p ∣ b' := Nat.dvd_of_mem_primeFactors hp
  have hb'_ne0 : b' ≠ 0 := (Nat.mem_primeFactors.mp hp).2.2
  have hp_b : p ∣ b := dvd_trans hp_b' ⟨g_z, by rw [mul_comm, hb_eq]⟩
  have hb_ne0 : b ≠ 0 := by rw [← hb_eq]; exact mul_ne_zero hgz_ne0 hb'_ne0
  have hp_2N : p ∣ 2 * N :=
    Nat.dvd_of_mem_primeFactors (hpf (Nat.mem_primeFactors.mpr ⟨hp_pr, hp_b, hb_ne0⟩))
  rcases hp_pr.dvd_mul.mp hp_2N with hp2 | hpN
  · have heq2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp_pr Nat.prime_two).mp hp2
    exact Finset.mem_insert.mpr (Or.inl heq2)
  · exact Finset.mem_insert.mpr
      (Or.inr (Nat.mem_primeFactors.mpr ⟨hp_pr, Nat.dvd_gcd hp_b hpN, hgz_ne0⟩))

private lemma sum_inv_mul_q4_Icc_le (M : ℕ) :
    (∑ n ∈ Finset.Icc 1 M, (1 : ℝ) / ((n : ℝ) * Real.sqrt (Real.sqrt (n : ℝ)))) ≤ 14 := by
  let q4 (x : ℝ) : ℝ := Real.sqrt (Real.sqrt x)
  let K : ℕ := Nat.log 2 M + 1
  let Sh (k : ℕ) : Finset ℕ :=
    (Finset.Icc 1 M).filter (fun n => 2 ^ k ≤ n ∧ n < 2 ^ (k + 1))
  have hcov : Finset.Icc 1 M ⊆ (Finset.range K).biUnion Sh := by
    intro n hn
    obtain ⟨hn1, hnM⟩ := Finset.mem_Icc.mp hn
    let k := Nat.log 2 n
    refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr ?_,
      Finset.mem_filter.mpr ⟨hn, Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (by norm_num) n⟩⟩
    exact Nat.lt_succ_of_le (Nat.log_mono_right hnM)
  have hdisj : ((Finset.range K : Set ℕ)).PairwiseDisjoint Sh := by
    intro k₁ _ k₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro n h1 h2
    obtain ⟨_, hlo1, hhi1⟩ := Finset.mem_filter.mp h1
    obtain ⟨_, hlo2, hhi2⟩ := Finset.mem_filter.mp h2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : 2 ^ (k₁ + 1) ≤ 2 ^ k₂ := Nat.pow_le_pow_right (by norm_num) hlt
      omega
    · have : 2 ^ (k₂ + 1) ≤ 2 ^ k₁ := Nat.pow_le_pow_right (by norm_num) hgt
      omega
  have hsh_bound : ∀ k ∈ Finset.range K,
      (∑ n ∈ Sh k, (1 : ℝ) / ((n : ℝ) * q4 (n : ℝ))) ≤ 2 * ((6 / 7 : ℝ) ^ k) := by
    intro k _
    have h2k_pos : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow k 2 (by norm_num)
    have hq4_pow : ((7 / 6 : ℝ) ^ k) ≤ q4 ((2 ^ k : ℕ) : ℝ) := by
      have h1 : (((7 / 6 : ℝ) ^ k) ^ 4) ≤ (q4 ((2 ^ k : ℕ) : ℝ)) ^ 4 := by
        have hq4_k : (q4 ((2 ^ k : ℕ) : ℝ)) ^ 4 = (2 : ℝ) ^ k := by
          dsimp [q4]
          have : (Real.sqrt (Real.sqrt ((2 ^ k : ℕ) : ℝ))) ^ 4 =
              ((Real.sqrt (Real.sqrt ((2 ^ k : ℕ) : ℝ))) ^ 2) ^ 2 := by ring
          rw [this, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt h2k_pos.le]
          push_cast; rfl
        rw [hq4_k, ← pow_mul, mul_comm k 4, pow_mul]
        exact pow_le_pow_left₀ (by norm_num) (by norm_num : ((7 / 6 : ℝ) ^ 4) ≤ 2) k
      exact le_of_pow_le_pow_left₀ (by omega : 4 ≠ 0) (Real.sqrt_nonneg _) h1
    have hcard_sh : ((Sh k).card : ℝ) ≤ 2 * (2 : ℝ) ^ k := by
      have hsub_sh : Sh k ⊆ Finset.Ico (2 ^ k) (2 ^ (k + 1)) := fun n hn => by
        obtain ⟨_, hlo, hhi⟩ := Finset.mem_filter.mp hn
        exact Finset.mem_Ico.mpr ⟨hlo, hhi⟩
      have hc : (Sh k).card ≤ 2 ^ (k + 1) - 2 ^ k :=
        (Finset.card_le_card hsub_sh).trans (by rw [Nat.card_Ico])
      have hc2 : (Sh k).card ≤ 2 * 2 ^ k := by rw [pow_succ'] at hc; omega
      exact_mod_cast hc2
    have hterm_sh : ∀ n ∈ Sh k,
        (1 : ℝ) / ((n : ℝ) * q4 (n : ℝ)) ≤ (1 : ℝ) / ((2 : ℝ) ^ k * ((7 / 6 : ℝ) ^ k)) := by
      intro n hn
      obtain ⟨_, hlo, _⟩ := Finset.mem_filter.mp hn
      have hlo_r : ((2 ^ k : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hlo
      have hq_mono : q4 ((2 ^ k : ℕ) : ℝ) ≤ q4 (n : ℝ) :=
        Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hlo_r)
      refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
      have hcast2 : (2 : ℝ) ^ k = ((2 ^ k : ℕ) : ℝ) := by push_cast; rfl
      rw [hcast2]
      exact mul_le_mul hlo_r (hq4_pow.trans hq_mono) (by positivity) (Nat.cast_nonneg n)
    calc (∑ n ∈ Sh k, (1 : ℝ) / ((n : ℝ) * q4 (n : ℝ)))
        ≤ ∑ _n ∈ Sh k, ((1 : ℝ) / ((2 : ℝ) ^ k * ((7 / 6 : ℝ) ^ k))) :=
          Finset.sum_le_sum hterm_sh
      _ = ((Sh k).card : ℝ) * ((1 : ℝ) / ((2 : ℝ) ^ k * ((7 / 6 : ℝ) ^ k))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * (2 : ℝ) ^ k) * ((1 : ℝ) / ((2 : ℝ) ^ k * ((7 / 6 : ℝ) ^ k))) :=
          mul_le_mul_of_nonneg_right hcard_sh (by positivity)
      _ = 2 * ((6 / 7 : ℝ) ^ k) := by
          have h2_ne : ((2 : ℝ) ^ k) ≠ 0 := pow_ne_zero k (by norm_num)
          have h76_ne : ((7 / 6 : ℝ) ^ k) ≠ 0 := pow_ne_zero k (by norm_num)
          field_simp [h2_ne, h76_ne]
          rw [← mul_pow]; norm_num
  have hgeom_67 : (∑ k ∈ Finset.range K, ((6 / 7 : ℝ) ^ k)) ≤ 7 := by
    have hid : ∀ m : ℕ, (1 / 7 : ℝ) * (∑ k ∈ Finset.range m, ((6 / 7 : ℝ) ^ k)) =
        1 - (6 / 7 : ℝ) ^ m := by
      intro m; induction m with
      | zero => simp
      | succ m ihm => rw [Finset.sum_range_succ, mul_add, ihm, pow_succ]; ring
    have h1 := hid K
    have hnn : (0 : ℝ) ≤ (6 / 7 : ℝ) ^ K := by positivity
    linarith
  calc (∑ n ∈ Finset.Icc 1 M, (1 : ℝ) / ((n : ℝ) * q4 (n : ℝ)))
      ≤ ∑ n ∈ (Finset.range K).biUnion Sh, (1 : ℝ) / ((n : ℝ) * q4 (n : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ =>
          div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))
    _ = ∑ k ∈ Finset.range K, ∑ n ∈ Sh k, (1 : ℝ) / ((n : ℝ) * q4 (n : ℝ)) :=
        Finset.sum_biUnion hdisj
    _ ≤ ∑ k ∈ Finset.range K, (2 * ((6 / 7 : ℝ) ^ k)) := Finset.sum_le_sum hsh_bound
    _ = 2 * (∑ k ∈ Finset.range K, ((6 / 7 : ℝ) ^ k)) := by rw [← Finset.mul_sum]
    _ ≤ 2 * 7 := mul_le_mul_of_nonneg_left hgeom_67 (by norm_num)
    _ = 14 := by norm_num

def divisorsPow32Const : ℝ :=
  (exists_divisors_pow_le_real 32 (by omega)).choose

private lemma divisorsPow32Const_ge_one : 1 ≤ divisorsPow32Const :=
  (exists_divisors_pow_le_real 32 (by omega)).choose_spec.1

private lemma divisors_card_pow4_le_q8 {n : ℕ} (hn : 1 ≤ n) :
    ((n.divisors.card : ℝ) ^ 4) ≤
      divisorsPow32Const * Real.sqrt (Real.sqrt (Real.sqrt (n : ℝ))) := by
  have h32 := (exists_divisors_pow_le_real 32 (by omega)).choose_spec.2 n hn
  have hC1 : 1 ≤ divisorsPow32Const := divisorsPow32Const_ge_one
  let q8 : ℝ := Real.sqrt (Real.sqrt (Real.sqrt (n : ℝ)))
  have hq8_nn : 0 ≤ q8 := Real.sqrt_nonneg _
  have hq8_pow : q8 ^ 8 = (n : ℝ) := by
    dsimp [q8]
    have : (Real.sqrt (Real.sqrt (Real.sqrt (n : ℝ)))) ^ 8 =
        (((Real.sqrt (Real.sqrt (Real.sqrt (n : ℝ)))) ^ 2) ^ 2) ^ 2 := by ring
    rw [this, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt (Real.sqrt_nonneg _),
      Real.sq_sqrt (Nat.cast_nonneg n)]
  have hpow8 : (((n.divisors.card : ℝ) ^ 4)) ^ 8 ≤ (divisorsPow32Const * q8) ^ 8 := by
    calc (((n.divisors.card : ℝ) ^ 4)) ^ 8 = (n.divisors.card : ℝ) ^ 32 := by ring
      _ ≤ divisorsPow32Const * (n : ℝ) := h32
      _ ≤ divisorsPow32Const ^ 8 * q8 ^ 8 := by
          rw [hq8_pow]
          exact mul_le_mul_of_nonneg_right
            (le_self_pow₀ hC1 (by omega)) (Nat.cast_nonneg n)
      _ = (divisorsPow32Const * q8) ^ 8 := by ring
  exact le_of_pow_le_pow_left₀ (by omega : 8 ≠ 0) (by linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ divisorsPow32Const) hq8_nn]) hpow8

lemma sum_filter_real {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p]
    (f : α → ℝ) :
    (∑ x ∈ s.filter p, f x) = ∑ x ∈ s, if p x then f x else 0 :=
  Finset.sum_filter p f

lemma sum_union_nonneg_le {α : Type*} [DecidableEq α] (s t : Finset α)
    (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) :
    (∑ x ∈ s ∪ t, f x) ≤ (∑ x ∈ s, f x) + (∑ x ∈ t, f x) := by
  have hun : s ∪ t = s ∪ (t \ s) := by
    ext x; simp only [Finset.mem_union, Finset.mem_sdiff]; tauto
  rw [hun, Finset.sum_union Finset.disjoint_sdiff]
  exact add_le_add le_rfl
    (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun x _ _ => hf x)

lemma sum_z_b_wBad_full_le (Z₀ R : ℕ) :
    let Z_box := (intBox2 (2 * Z₀)).filter fun z =>
      Int.gcd z.1 z.2 = 1 ∧ z.1 ≠ 0 ∧ z.2 ≠ 0
    (∑ z ∈ Z_box,
      ((1 : ℝ) / Real.sqrt (((z.1 * z.2).natAbs : ℝ))) *
        (∑ b ∈ (Finset.Icc 1 R).filter
            (fun b => b.primeFactors ⊆ (2 * (z.1 * z.2).natAbs).primeFactors),
          wBad (z.1 * z.2).natAbs b)) ≤
      1792 * divisorsPow16Const * (Z₀ : ℝ) := by
  intro Z_box
  let G_set := Finset.Icc 1 (4 * Z₀ ^ 2)
  let Z_fib (g_z : ℕ) := Z_box.filter (fun z => g_z ∣ (z.1 * z.2).natAbs)
  let B_fib (g_z : ℕ) := (Finset.Icc 1 R).filter
    (fun b' => b'.primeFactors ⊆ insert 2 g_z.primeFactors)
  have hpoint_z : ∀ z ∈ Z_box,
      (∑ b ∈ (Finset.Icc 1 R).filter
          (fun b => b.primeFactors ⊆ (2 * (z.1 * z.2).natAbs).primeFactors),
        wBad (z.1 * z.2).natAbs b) ≤
      ∑ g_z ∈ G_set,
        (if g_z ∣ (z.1 * z.2).natAbs then
          (((g_z.divisors.card : ℝ) / Real.sqrt (g_z : ℝ)) *
            (∑ b' ∈ B_fib g_z, (b'.divisors.card : ℝ) / (b' : ℝ)))
        else 0) := by
    intro z hz
    obtain ⟨hz_box, _, hz1, hz2⟩ := Finset.mem_filter.mp hz
    set N_z := (z.1 * z.2).natAbs
    have hNz_pos : 1 ≤ N_z := Int.natAbs_pos.mpr (mul_ne_zero hz1 hz2)
    have hNz_hi : N_z ≤ 4 * Z₀ ^ 2 := by
      have hmax := mem_intBox2_iff.mp hz_box
      have h1 : z.1.natAbs ≤ 2 * Z₀ := (le_max_left _ _).trans hmax
      have h2 : z.2.natAbs ≤ 2 * Z₀ := (le_max_right _ _).trans hmax
      calc N_z = z.1.natAbs * z.2.natAbs := Int.natAbs_mul z.1 z.2
        _ ≤ (2 * Z₀) * (2 * Z₀) := Nat.mul_le_mul h1 h2
        _ = 4 * Z₀ ^ 2 := by ring
    let B_z := (Finset.Icc 1 R).filter (fun b => b.primeFactors ⊆ (2 * N_z).primeFactors)
    let G_z := G_set.filter (fun g_z => g_z ∣ N_z)
    let Pair_z := G_z.biUnion (fun g_z => (B_fib g_z).image (fun b' => (g_z, b')))
    have hinj_mul : ∀ b ∈ B_z, (Nat.gcd b N_z, b / Nat.gcd b N_z) ∈ Pair_z := by
      intro b hb
      obtain ⟨hb_icc, hb_pf⟩ := Finset.mem_filter.mp hb
      obtain ⟨hb1, hbR⟩ := Finset.mem_Icc.mp hb_icc
      set g_z := Nat.gcd b N_z
      have hgz_pos : 1 ≤ g_z := Nat.gcd_pos_of_pos_right b hNz_pos
      have hgz_dvd : g_z ∣ N_z := Nat.gcd_dvd_right b N_z
      have hgz_hi : g_z ≤ 4 * Z₀ ^ 2 := (Nat.le_of_dvd hNz_pos hgz_dvd).trans hNz_hi
      set b' := b / g_z
      have hb'_pos : 1 ≤ b' := Nat.div_pos (Nat.le_of_dvd hb1 (Nat.gcd_dvd_left b N_z)) hgz_pos
      have hb'_hi : b' ≤ R := (Nat.div_le_self b g_z).trans hbR
      have hb'_pf : b'.primeFactors ⊆ insert 2 g_z.primeFactors :=
        primeFactors_div_gcd_subset_insert2 hNz_pos hb_pf
      exact Finset.mem_biUnion.mpr ⟨g_z,
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hgz_pos, hgz_hi⟩, hgz_dvd⟩,
        Finset.mem_image.mpr ⟨b', Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨hb'_pos, hb'_hi⟩, hb'_pf⟩, rfl⟩⟩
    have hinj_map : Set.InjOn (fun b : ℕ => (Nat.gcd b N_z, b / Nat.gcd b N_z)) (B_z : Set ℕ) := by
      intro b₁ _ b₂ _ heq
      dsimp only at heq
      obtain ⟨h1, h2⟩ := Prod.mk.inj heq
      calc b₁ = Nat.gcd b₁ N_z * (b₁ / Nat.gcd b₁ N_z) :=
            (Nat.mul_div_cancel' (Nat.gcd_dvd_left b₁ N_z)).symm
        _ = Nat.gcd b₂ N_z * (b₂ / Nat.gcd b₂ N_z) := congrArg₂ (· * ·) h1 h2
        _ = b₂ := Nat.mul_div_cancel' (Nat.gcd_dvd_left b₂ N_z)
    let f_gb (p : ℕ × ℕ) : ℝ :=
      ((p.1.divisors.card : ℝ) / Real.sqrt (p.1 : ℝ)) *
        ((p.2.divisors.card : ℝ) / (p.2 : ℝ))
    have hf_nn : ∀ p : ℕ × ℕ, 0 ≤ f_gb p := fun _ =>
      mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))
        (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    calc (∑ b ∈ B_z, wBad N_z b)
        ≤ ∑ b ∈ B_z, f_gb (Nat.gcd b N_z, b / Nat.gcd b N_z) :=
          Finset.sum_le_sum fun b hb =>
            wBad_le_factor hNz_pos (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).1
      _ = ∑ p ∈ B_z.image (fun b => (Nat.gcd b N_z, b / Nat.gcd b N_z)), f_gb p :=
          (Finset.sum_image hinj_map).symm
      _ ≤ ∑ p ∈ Pair_z, f_gb p :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun p hp => by
              rcases Finset.mem_image.mp hp with ⟨b, hb, rfl⟩
              exact hinj_mul b hb)
            (fun p _ _ => hf_nn p)
      _ ≤ ∑ g_z ∈ G_z, ∑ p ∈ (B_fib g_z).image (fun b' => (g_z, b')), f_gb p :=
          sum_biUnion_nonneg_le _ _ _ hf_nn
      _ = ∑ g_z ∈ G_z,
            (((g_z.divisors.card : ℝ) / Real.sqrt (g_z : ℝ)) *
              (∑ b' ∈ B_fib g_z, (b'.divisors.card : ℝ) / (b' : ℝ))) := by
          refine Finset.sum_congr rfl fun g_z _ => ?_
          rw [Finset.sum_image (fun x _ y _ h => (Prod.mk.inj h).2)]
          dsimp [f_gb]; rw [← Finset.mul_sum]
      _ = ∑ g_z ∈ G_set,
            (if g_z ∣ N_z then
              (((g_z.divisors.card : ℝ) / Real.sqrt (g_z : ℝ)) *
                (∑ b' ∈ B_fib g_z, (b'.divisors.card : ℝ) / (b' : ℝ)))
            else 0) :=
          sum_filter_real G_set (fun g_z => g_z ∣ N_z) _
  calc (∑ z ∈ Z_box,
        ((1 : ℝ) / Real.sqrt (((z.1 * z.2).natAbs : ℝ))) *
          (∑ b ∈ (Finset.Icc 1 R).filter
              (fun b => b.primeFactors ⊆ (2 * (z.1 * z.2).natAbs).primeFactors),
            wBad (z.1 * z.2).natAbs b))
      ≤ ∑ z ∈ Z_box,
          ((1 : ℝ) / Real.sqrt (((z.1 * z.2).natAbs : ℝ))) *
            (∑ g_z ∈ G_set,
              (if g_z ∣ (z.1 * z.2).natAbs then
                (((g_z.divisors.card : ℝ) / Real.sqrt (g_z : ℝ)) *
                  (∑ b' ∈ B_fib g_z, (b'.divisors.card : ℝ) / (b' : ℝ)))
              else 0)) :=
        Finset.sum_le_sum fun z hz =>
          mul_le_mul_of_nonneg_left (hpoint_z z hz) (div_nonneg zero_le_one (Real.sqrt_nonneg _))
    _ = ∑ g_z ∈ G_set,
          (((g_z.divisors.card : ℝ) / Real.sqrt (g_z : ℝ)) *
            (∑ b' ∈ B_fib g_z, (b'.divisors.card : ℝ) / (b' : ℝ)) *
            (∑ z ∈ Z_fib g_z, (1 : ℝ) / Real.sqrt (((z.1 * z.2).natAbs : ℝ)))) := by
        trans (∑ z ∈ Z_box, ∑ g_z ∈ G_set,
          if g_z ∣ (z.1 * z.2).natAbs then
            ((1 : ℝ) / Real.sqrt (((z.1 * z.2).natAbs : ℝ))) *
              (((g_z.divisors.card : ℝ) / Real.sqrt (g_z : ℝ)) *
                (∑ b' ∈ B_fib g_z, (b'.divisors.card : ℝ) / (b' : ℝ)))
          else 0)
        · refine Finset.sum_congr rfl fun z _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun g_z _ => ?_
          split_ifs <;> ring
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun g_z _ => ?_
          have hzf : (∑ z ∈ Z_fib g_z, (1 : ℝ) / Real.sqrt (((z.1 * z.2).natAbs : ℝ))) =
              ∑ z ∈ Z_box, if g_z ∣ (z.1 * z.2).natAbs then
                (1 : ℝ) / Real.sqrt (((z.1 * z.2).natAbs : ℝ)) else 0 :=
            sum_filter_real Z_box (fun z => g_z ∣ (z.1 * z.2).natAbs) _
          rw [hzf, Finset.mul_sum Z_box]
          refine Finset.sum_congr rfl fun x _ => ?_
          split_ifs <;> ring
    _ ≤ ∑ g_z ∈ G_set,
          (128 * (Z₀ : ℝ) * (((g_z.divisors.card : ℝ) ^ 4) / ((g_z : ℝ) * Real.sqrt (g_z : ℝ)))) := by
        refine Finset.sum_le_sum fun g_z hgz => ?_
        have hgz1 : 1 ≤ g_z := (Finset.mem_Icc.mp hgz).1
        have hb'_sum := sum_smooth_divisors_div_insert2_le hgz1 R
        have hz_sum : (∑ z ∈ Z_fib g_z, (1 : ℝ) / Real.sqrt (((z.1 * z.2).natAbs : ℝ))) ≤
            32 * (Z₀ : ℝ) * (g_z.divisors.card : ℝ) / (g_z : ℝ) := by
          have h := sum_z_gcd_dvd_inv_sqrt_le (Z₀ := Z₀) hgz1
          have hsub : Z_fib g_z ⊆ (intBox2 (2 * Z₀)).filter (fun z =>
              Int.gcd z.1 z.2 = 1 ∧ z.1 ≠ 0 ∧ z.2 ≠ 0 ∧ g_z ∣ (z.1 * z.2).natAbs) := by
            intro z hz
            obtain ⟨hzb, hdvd⟩ := Finset.mem_filter.mp hz
            obtain ⟨hbox, hcop, h1, h2⟩ := Finset.mem_filter.mp hzb
            exact Finset.mem_filter.mpr ⟨hbox, hcop, h1, h2, hdvd⟩
          exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
            div_nonneg zero_le_one (Real.sqrt_nonneg _)).trans h
        calc (((g_z.divisors.card : ℝ) / Real.sqrt (g_z : ℝ)) *
              (∑ b' ∈ B_fib g_z, (b'.divisors.card : ℝ) / (b' : ℝ)) *
              (∑ z ∈ Z_fib g_z, (1 : ℝ) / Real.sqrt (((z.1 * z.2).natAbs : ℝ))))
            ≤ (((g_z.divisors.card : ℝ) / Real.sqrt (g_z : ℝ)) *
                (4 * ((g_z.divisors.card : ℝ) ^ 2)) *
                (32 * (Z₀ : ℝ) * (g_z.divisors.card : ℝ) / (g_z : ℝ))) := by
              refine mul_le_mul
                (mul_le_mul_of_nonneg_left hb'_sum
                  (div_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)))
                hz_sum
                (Finset.sum_nonneg fun _ _ => div_nonneg zero_le_one (Real.sqrt_nonneg _))
                (mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))
                  (mul_nonneg (by norm_num) (sq_nonneg _)))
          _ = 128 * (Z₀ : ℝ) * (((g_z.divisors.card : ℝ) ^ 4) / ((g_z : ℝ) * Real.sqrt (g_z : ℝ))) := by
              ring
    _ = (128 * (Z₀ : ℝ)) *
          (∑ g_z ∈ G_set, ((g_z.divisors.card : ℝ) ^ 4) / ((g_z : ℝ) * Real.sqrt (g_z : ℝ))) := by
        rw [← Finset.mul_sum]
    _ ≤ (128 * (Z₀ : ℝ)) * (14 * divisorsPow16Const) :=
        mul_le_mul_of_nonneg_left (sum_divisors_pow4_div_mul_sqrt_le (4 * Z₀ ^ 2))
          (mul_nonneg (by norm_num) (Nat.cast_nonneg Z₀))
    _ = 1792 * divisorsPow16Const * (Z₀ : ℝ) := by ring

def wBadTailConst : ℝ :=
  1792 * divisorsPow32Const + 448 * divisorsPow16Const * smoothPrime65536Const

lemma wBadTailConst_pos : 0 < wBadTailConst := by
  unfold wBadTailConst
  linarith [divisorsPow32Const_ge_one,
    mul_nonneg (le_trans zero_le_one divisorsPow16Const_ge_one)
      (le_trans zero_le_one smoothPrime65536Const_ge_one)]

lemma sum_z_b_wBad_tail_le {L : ℝ} (hL : 32 ≤ L) (Z₀ R : ℕ) :
    let Z_box := (intBox2 (2 * Z₀)).filter fun z =>
      Int.gcd z.1 z.2 = 1 ∧ z.1 ≠ 0 ∧ z.2 ≠ 0
    (∑ z ∈ Z_box,
      ((1 : ℝ) / Real.sqrt (((z.1 * z.2).natAbs : ℝ))) *
        (∑ b ∈ (Finset.Icc 1 R).filter
            (fun b => b.primeFactors ⊆ (2 * (z.1 * z.2).natAbs).primeFactors ∧
              Nat.floor (L ^ 45) < b),
          wBad (z.1 * z.2).natAbs b)) ≤
      wBadTailConst * (Z₀ : ℝ) / L ^ 2 := by
  intro Z_box
  have hL_pos : 0 < L := by linarith
  have hL2_pos : 0 < L ^ 2 := pow_pos hL_pos 2
  let G_hi := (Finset.Icc 1 (4 * Z₀ ^ 2)).filter (fun g_z : ℕ => L ^ 16 < (g_z : ℝ))
  let G_lo := (Finset.Icc 1 (4 * Z₀ ^ 2)).filter (fun g_z : ℕ => (g_z : ℝ) ≤ L ^ 16)
  let Z_fib (g_z : ℕ) := Z_box.filter (fun z => g_z ∣ (z.1 * z.2).natAbs)
  let B_all (g_z : ℕ) := (Finset.Icc 1 R).filter
    (fun b' : ℕ => b'.primeFactors ⊆ insert 2 g_z.primeFactors)
  let B_tail (g_z : ℕ) := (Finset.Icc 1 R).filter
    (fun b' : ℕ => b'.primeFactors ⊆ insert 2 g_z.primeFactors ∧ L ^ 28 ≤ (b' : ℝ))
  have hpoint_z : ∀ z ∈ Z_box,
      (∑ b ∈ (Finset.Icc 1 R).filter
          (fun b => b.primeFactors ⊆ (2 * (z.1 * z.2).natAbs).primeFactors ∧
            Nat.floor (L ^ 45) < b),
        wBad (z.1 * z.2).natAbs b) ≤
      (∑ g_z ∈ G_hi,
        if g_z ∣ (z.1 * z.2).natAbs then
          (((g_z.divisors.card : ℝ) / Real.sqrt (g_z : ℝ)) *
            (∑ b' ∈ B_all g_z, (b'.divisors.card : ℝ) / (b' : ℝ)))
        else 0) +
      (∑ g_z ∈ G_lo,
        if g_z ∣ (z.1 * z.2).natAbs then
          (((g_z.divisors.card : ℝ) / Real.sqrt (g_z : ℝ)) *
            (∑ b' ∈ B_tail g_z, (b'.divisors.card : ℝ) / (b' : ℝ)))
        else 0) := by
    intro z hz
    obtain ⟨hz_box, _, hz1, hz2⟩ := Finset.mem_filter.mp hz
    set N_z := (z.1 * z.2).natAbs
    have hNz_pos : 1 ≤ N_z := Int.natAbs_pos.mpr (mul_ne_zero hz1 hz2)
    have hNz_hi : N_z ≤ 4 * Z₀ ^ 2 := by
      have hmax := mem_intBox2_iff.mp hz_box
      have h1 : z.1.natAbs ≤ 2 * Z₀ := (le_max_left _ _).trans hmax
      have h2 : z.2.natAbs ≤ 2 * Z₀ := (le_max_right _ _).trans hmax
      calc N_z = z.1.natAbs * z.2.natAbs := Int.natAbs_mul z.1 z.2
        _ ≤ (2 * Z₀) * (2 * Z₀) := Nat.mul_le_mul h1 h2
        _ = 4 * Z₀ ^ 2 := by ring
    let B_z := (Finset.Icc 1 R).filter
      (fun b => b.primeFactors ⊆ (2 * N_z).primeFactors ∧ Nat.floor (L ^ 45) < b)
    let Pair_hi := (G_hi.filter (fun g_z => g_z ∣ N_z)).biUnion
      (fun g_z => (B_all g_z).image (fun b' => (g_z, b')))
    let Pair_lo := (G_lo.filter (fun g_z => g_z ∣ N_z)).biUnion
      (fun g_z => (B_tail g_z).image (fun b' => (g_z, b')))
    have hmem_union : ∀ b ∈ B_z,
        (Nat.gcd b N_z, b / Nat.gcd b N_z) ∈ Pair_hi ∪ Pair_lo := by
      intro b hb
      obtain ⟨hb_icc, hb_pf, hb_gt⟩ := Finset.mem_filter.mp hb
      obtain ⟨hb1, hbR⟩ := Finset.mem_Icc.mp hb_icc
      set g_z := Nat.gcd b N_z
      have hgz_pos : 1 ≤ g_z := Nat.gcd_pos_of_pos_right b hNz_pos
      have hgz_dvd : g_z ∣ N_z := Nat.gcd_dvd_right b N_z
      have hgz_hi : g_z ≤ 4 * Z₀ ^ 2 := (Nat.le_of_dvd hNz_pos hgz_dvd).trans hNz_hi
      set b' := b / g_z
      have hb_eq : g_z * b' = b := Nat.mul_div_cancel' (Nat.gcd_dvd_left b N_z)
      have hb'_pos : 1 ≤ b' := Nat.div_pos (Nat.le_of_dvd hb1 (Nat.gcd_dvd_left b N_z)) hgz_pos
      have hb'_hi : b' ≤ R := (Nat.div_le_self b g_z).trans hbR
      have hb'_pf : b'.primeFactors ⊆ insert 2 g_z.primeFactors :=
        primeFactors_div_gcd_subset_insert2 hNz_pos hb_pf
      have hb_gt_r : L ^ 45 < (b : ℝ) := by
        have h1 : L ^ 45 < (Nat.floor (L ^ 45) : ℝ) + 1 := Nat.lt_floor_add_one _
        have h2 : (Nat.floor (L ^ 45) : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hb_gt
        exact lt_of_lt_of_le h1 h2
      rcases lt_or_ge (L ^ 16) (g_z : ℝ) with hgt16 | hle16
      · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨g_z,
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨hgz_pos, hgz_hi⟩, hgt16⟩, hgz_dvd⟩,
          Finset.mem_image.mpr ⟨b', Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨hb'_pos, hb'_hi⟩, hb'_pf⟩, rfl⟩⟩)
      · have hb'_ge : L ^ 28 ≤ (b' : ℝ) := by
          by_contra hlt28
          have hlt29 : (b' : ℝ) ≤ L ^ 29 := by
            have h28_29 : L ^ 28 ≤ L ^ 29 := pow_le_pow_right₀ (by linarith) (by omega)
            linarith [not_le.mp hlt28]
          have hprod_le : (b : ℝ) ≤ L ^ 45 := by
            calc (b : ℝ) = (g_z : ℝ) * (b' : ℝ) := by rw [← hb_eq, Nat.cast_mul]
              _ ≤ L ^ 16 * L ^ 29 :=
                  mul_le_mul hle16 hlt29 (Nat.cast_nonneg _) (by positivity)
              _ = L ^ 45 := by ring
          linarith
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨g_z,
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨hgz_pos, hgz_hi⟩, hle16⟩, hgz_dvd⟩,
          Finset.mem_image.mpr ⟨b', Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨hb'_pos, hb'_hi⟩, hb'_pf, hb'_ge⟩, rfl⟩⟩)
    have hinj_map : Set.InjOn (fun b : ℕ => (Nat.gcd b N_z, b / Nat.gcd b N_z)) (B_z : Set ℕ) := by
      intro b₁ _ b₂ _ heq
      dsimp only at heq
      obtain ⟨h1, h2⟩ := Prod.mk.inj heq
      calc b₁ = Nat.gcd b₁ N_z * (b₁ / Nat.gcd b₁ N_z) :=
            (Nat.mul_div_cancel' (Nat.gcd_dvd_left b₁ N_z)).symm
        _ = Nat.gcd b₂ N_z * (b₂ / Nat.gcd b₂ N_z) := congrArg₂ (· * ·) h1 h2
        _ = b₂ := Nat.mul_div_cancel' (Nat.gcd_dvd_left b₂ N_z)
    let f_gb (p : ℕ × ℕ) : ℝ :=
      ((p.1.divisors.card : ℝ) / Real.sqrt (p.1 : ℝ)) *
        ((p.2.divisors.card : ℝ) / (p.2 : ℝ))
    have hf_nn : ∀ p : ℕ × ℕ, 0 ≤ f_gb p := fun _ =>
      mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))
        (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    have hsum_union_le :
        (∑ p ∈ Pair_hi ∪ Pair_lo, f_gb p) ≤
          (∑ p ∈ Pair_hi, f_gb p) + (∑ p ∈ Pair_lo, f_gb p) :=
      sum_union_nonneg_le Pair_hi Pair_lo f_gb hf_nn
    have hpart_hi :
        (∑ p ∈ Pair_hi, f_gb p) ≤
          ∑ g_z ∈ G_hi,
            if g_z ∣ N_z then
              (((g_z.divisors.card : ℝ) / Real.sqrt (g_z : ℝ)) *
                (∑ b' ∈ B_all g_z, (b'.divisors.card : ℝ) / (b' : ℝ)))
            else 0 := by
      calc (∑ p ∈ Pair_hi, f_gb p)
          ≤ ∑ g_z ∈ G_hi.filter (fun g_z => g_z ∣ N_z),
              ∑ p ∈ (B_all g_z).image (fun b' => (g_z, b')), f_gb p :=
            sum_biUnion_nonneg_le _ _ _ hf_nn
        _ = ∑ g_z ∈ G_hi.filter (fun g_z => g_z ∣ N_z),
              (((g_z.divisors.card : ℝ) / Real.sqrt (g_z : ℝ)) *
                (∑ b' ∈ B_all g_z, (b'.divisors.card : ℝ) / (b' : ℝ))) := by
            refine Finset.sum_congr rfl fun g_z _ => ?_
            rw [Finset.sum_image (fun x _ y _ h => (Prod.mk.inj h).2)]
            dsimp [f_gb]; rw [← Finset.mul_sum]
        _ = ∑ g_z ∈ G_hi,
              if g_z ∣ N_z then
                (((g_z.divisors.card : ℝ) / Real.sqrt (g_z : ℝ)) *
                  (∑ b' ∈ B_all g_z, (b'.divisors.card : ℝ) / (b' : ℝ)))
              else 0 :=
            sum_filter_real G_hi (fun g_z => g_z ∣ N_z) _
    have hpart_lo :
        (∑ p ∈ Pair_lo, f_gb p) ≤
          ∑ g_z ∈ G_lo,
            if g_z ∣ N_z then
              (((g_z.divisors.card : ℝ) / Real.sqrt (g_z : ℝ)) *
                (∑ b' ∈ B_tail g_z, (b'.divisors.card : ℝ) / (b' : ℝ)))
            else 0 := by
      calc (∑ p ∈ Pair_lo, f_gb p)
          ≤ ∑ g_z ∈ G_lo.filter (fun g_z => g_z ∣ N_z),
              ∑ p ∈ (B_tail g_z).image (fun b' => (g_z, b')), f_gb p :=
            sum_biUnion_nonneg_le _ _ _ hf_nn
        _ = ∑ g_z ∈ G_lo.filter (fun g_z => g_z ∣ N_z),
              (((g_z.divisors.card : ℝ) / Real.sqrt (g_z : ℝ)) *
                (∑ b' ∈ B_tail g_z, (b'.divisors.card : ℝ) / (b' : ℝ))) := by
            refine Finset.sum_congr rfl fun g_z _ => ?_
            rw [Finset.sum_image (fun x _ y _ h => (Prod.mk.inj h).2)]
            dsimp [f_gb]; rw [← Finset.mul_sum]
        _ = ∑ g_z ∈ G_lo,
              if g_z ∣ N_z then
                (((g_z.divisors.card : ℝ) / Real.sqrt (g_z : ℝ)) *
                  (∑ b' ∈ B_tail g_z, (b'.divisors.card : ℝ) / (b' : ℝ)))
              else 0 :=
            sum_filter_real G_lo (fun g_z => g_z ∣ N_z) _
    calc (∑ b ∈ B_z, wBad N_z b)
        ≤ ∑ b ∈ B_z, f_gb (Nat.gcd b N_z, b / Nat.gcd b N_z) :=
          Finset.sum_le_sum fun b hb =>
            wBad_le_factor hNz_pos (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).1
      _ = ∑ p ∈ B_z.image (fun b => (Nat.gcd b N_z, b / Nat.gcd b N_z)), f_gb p :=
          (Finset.sum_image hinj_map).symm
      _ ≤ ∑ p ∈ Pair_hi ∪ Pair_lo, f_gb p :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun p hp => by rcases Finset.mem_image.mp hp with ⟨b, hb, rfl⟩; exact hmem_union b hb)
            (fun p _ _ => hf_nn p)
      _ ≤ (∑ p ∈ Pair_hi, f_gb p) + (∑ p ∈ Pair_lo, f_gb p) := hsum_union_le
      _ ≤ _ := add_le_add hpart_hi hpart_lo
  have hswap_gen : ∀ (G : Finset ℕ) (W : ℕ → ℝ),
      (∑ z ∈ Z_box,
        ((1 : ℝ) / Real.sqrt (((z.1 * z.2).natAbs : ℝ))) *
          (∑ g_z ∈ G, if g_z ∣ (z.1 * z.2).natAbs then W g_z else 0)) =
      ∑ g_z ∈ G, W g_z * (∑ z ∈ Z_fib g_z, (1 : ℝ) / Real.sqrt (((z.1 * z.2).natAbs : ℝ))) := by
    intro G W
    trans (∑ z ∈ Z_box, ∑ g_z ∈ G,
      if g_z ∣ (z.1 * z.2).natAbs then
        W g_z * ((1 : ℝ) / Real.sqrt (((z.1 * z.2).natAbs : ℝ)))
      else 0)
    · refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun g_z _ => ?_
      split_ifs <;> ring
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun g_z _ => ?_
      have hzf : (∑ z ∈ Z_fib g_z, (1 : ℝ) / Real.sqrt (((z.1 * z.2).natAbs : ℝ))) =
          ∑ z ∈ Z_box, if g_z ∣ (z.1 * z.2).natAbs then
            (1 : ℝ) / Real.sqrt (((z.1 * z.2).natAbs : ℝ)) else 0 :=
        sum_filter_real Z_box (fun z => g_z ∣ (z.1 * z.2).natAbs) _
      rw [hzf, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      split_ifs <;> ring
  have hz_fib_le : ∀ g_z : ℕ, 1 ≤ g_z →
      (∑ z ∈ Z_fib g_z, (1 : ℝ) / Real.sqrt (((z.1 * z.2).natAbs : ℝ))) ≤
        32 * (Z₀ : ℝ) * (g_z.divisors.card : ℝ) / (g_z : ℝ) := by
    intro g_z hgz1
    have h := sum_z_gcd_dvd_inv_sqrt_le (Z₀ := Z₀) hgz1
    have hsub : Z_fib g_z ⊆ (intBox2 (2 * Z₀)).filter (fun z =>
        Int.gcd z.1 z.2 = 1 ∧ z.1 ≠ 0 ∧ z.2 ≠ 0 ∧ g_z ∣ (z.1 * z.2).natAbs) := by
      intro z hz
      obtain ⟨hzb, hdvd⟩ := Finset.mem_filter.mp hz
      obtain ⟨hbox, hcop, h1, h2⟩ := Finset.mem_filter.mp hzb
      exact Finset.mem_filter.mpr ⟨hbox, hcop, h1, h2, hdvd⟩
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
      div_nonneg zero_le_one (Real.sqrt_nonneg _)).trans h
  have hsum_hi :
      (∑ g_z ∈ G_hi,
        (((g_z.divisors.card : ℝ) / Real.sqrt (g_z : ℝ)) *
          (∑ b' ∈ B_all g_z, (b'.divisors.card : ℝ) / (b' : ℝ))) *
          (∑ z ∈ Z_fib g_z, (1 : ℝ) / Real.sqrt (((z.1 * z.2).natAbs : ℝ)))) ≤
      1792 * divisorsPow32Const * (Z₀ : ℝ) / L ^ 2 := by
    have hterm_hi : ∀ g_z ∈ G_hi,
        (((g_z.divisors.card : ℝ) / Real.sqrt (g_z : ℝ)) *
          (∑ b' ∈ B_all g_z, (b'.divisors.card : ℝ) / (b' : ℝ))) *
          (∑ z ∈ Z_fib g_z, (1 : ℝ) / Real.sqrt (((z.1 * z.2).natAbs : ℝ))) ≤
        (128 * divisorsPow32Const * (Z₀ : ℝ) / L ^ 2) *
          ((1 : ℝ) / ((g_z : ℝ) * Real.sqrt (Real.sqrt (g_z : ℝ)))) := by
      intro g_z hgz
      obtain ⟨hgz_icc, hgz_gt⟩ := Finset.mem_filter.mp hgz
      have hgz1 : 1 ≤ g_z := (Finset.mem_Icc.mp hgz_icc).1
      have hgz_r : (0 : ℝ) < (g_z : ℝ) := by exact_mod_cast hgz1
      have hb' := sum_smooth_divisors_div_insert2_le hgz1 R
      have hz := hz_fib_le g_z hgz1
      let q4 := Real.sqrt (Real.sqrt (g_z : ℝ))
      let q8 := Real.sqrt q4
      have hq4_pos : 0 < q4 := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hgz_r)
      have hq8_pos : 0 < q8 := Real.sqrt_pos.mpr hq4_pos
      have hsqrt_eq : Real.sqrt (g_z : ℝ) = q4 * q8 * q8 := by
        have h1 : q8 * q8 = q4 := Real.mul_self_sqrt hq4_pos.le
        have h2 : q4 * q4 = Real.sqrt (g_z : ℝ) := Real.mul_self_sqrt (Real.sqrt_nonneg _)
        rw [mul_assoc, h1, h2]
      have hL2_le_q8 : L ^ 2 ≤ q8 := by
        have hpow : (L ^ 2) ^ 8 ≤ q8 ^ 8 := by
          have hq8_8 : q8 ^ 8 = (g_z : ℝ) := by
            have h1 : q8 ^ 2 = q4 := Real.sq_sqrt hq4_pos.le
            have h2 : q4 ^ 2 = Real.sqrt (g_z : ℝ) := Real.sq_sqrt (Real.sqrt_nonneg _)
            have h3 : (Real.sqrt (g_z : ℝ)) ^ 2 = (g_z : ℝ) := Real.sq_sqrt hgz_r.le
            calc q8 ^ 8 = ((q8 ^ 2) ^ 2) ^ 2 := by ring
              _ = (g_z : ℝ) := by rw [h1, h2, h3]
          rw [hq8_8]
          linarith [show (L ^ 2) ^ 8 = L ^ 16 by ring]
        exact le_of_pow_le_pow_left₀ (by omega : 8 ≠ 0) hq8_pos.le hpow
      have hdiv8 := divisors_card_pow4_le_q8 hgz1
      have hstep1 :
          (((g_z.divisors.card : ℝ) / Real.sqrt (g_z : ℝ)) *
            (∑ b' ∈ B_all g_z, (b'.divisors.card : ℝ) / (b' : ℝ))) *
            (∑ z ∈ Z_fib g_z, (1 : ℝ) / Real.sqrt (((z.1 * z.2).natAbs : ℝ))) ≤
          128 * (Z₀ : ℝ) * (((g_z.divisors.card : ℝ) ^ 4) / ((g_z : ℝ) * Real.sqrt (g_z : ℝ))) := by
        calc (((g_z.divisors.card : ℝ) / Real.sqrt (g_z : ℝ)) *
              (∑ b' ∈ B_all g_z, (b'.divisors.card : ℝ) / (b' : ℝ))) *
              (∑ z ∈ Z_fib g_z, (1 : ℝ) / Real.sqrt (((z.1 * z.2).natAbs : ℝ)))
            ≤ (((g_z.divisors.card : ℝ) / Real.sqrt (g_z : ℝ)) *
                (4 * ((g_z.divisors.card : ℝ) ^ 2))) *
                (32 * (Z₀ : ℝ) * (g_z.divisors.card : ℝ) / (g_z : ℝ)) :=
              mul_le_mul
                (mul_le_mul_of_nonneg_left hb' (div_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)))
                hz
                (Finset.sum_nonneg fun _ _ => div_nonneg zero_le_one (Real.sqrt_nonneg _))
                (mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))
                  (mul_nonneg (by norm_num) (sq_nonneg _)))
          _ = 128 * (Z₀ : ℝ) * (((g_z.divisors.card : ℝ) ^ 4) / ((g_z : ℝ) * Real.sqrt (g_z : ℝ))) := by
              ring
      refine hstep1.trans ?_
      have hfrac :
          ((g_z.divisors.card : ℝ) ^ 4) / ((g_z : ℝ) * Real.sqrt (g_z : ℝ)) ≤
            (divisorsPow32Const / L ^ 2) * ((1 : ℝ) / ((g_z : ℝ) * q4)) := by
        calc ((g_z.divisors.card : ℝ) ^ 4) / ((g_z : ℝ) * Real.sqrt (g_z : ℝ))
            ≤ (divisorsPow32Const * q8) / ((g_z : ℝ) * (q4 * q8 * q8)) := by
              rw [hsqrt_eq]
              exact div_le_div_of_nonneg_right hdiv8 (by positivity)
          _ = divisorsPow32Const / ((g_z : ℝ) * q4 * q8) := by
              field_simp [hgz_r.ne', hq4_pos.ne', hq8_pos.ne']
          _ ≤ divisorsPow32Const / ((g_z : ℝ) * q4 * L ^ 2) :=
              div_le_div_of_nonneg_left
                (le_trans zero_le_one divisorsPow32Const_ge_one)
                (mul_pos (mul_pos hgz_r hq4_pos) hL2_pos)
                (mul_le_mul_of_nonneg_left hL2_le_q8 (mul_pos hgz_r hq4_pos).le)
          _ = (divisorsPow32Const / L ^ 2) * ((1 : ℝ) / ((g_z : ℝ) * q4)) := by ring
      calc 128 * (Z₀ : ℝ) * (((g_z.divisors.card : ℝ) ^ 4) / ((g_z : ℝ) * Real.sqrt (g_z : ℝ)))
          ≤ 128 * (Z₀ : ℝ) * ((divisorsPow32Const / L ^ 2) * ((1 : ℝ) / ((g_z : ℝ) * q4))) :=
            mul_le_mul_of_nonneg_left hfrac (mul_nonneg (by norm_num) (Nat.cast_nonneg Z₀))
        _ = (128 * divisorsPow32Const * (Z₀ : ℝ) / L ^ 2) * ((1 : ℝ) / ((g_z : ℝ) * q4)) := by
            ring
    calc (∑ g_z ∈ G_hi,
          (((g_z.divisors.card : ℝ) / Real.sqrt (g_z : ℝ)) *
            (∑ b' ∈ B_all g_z, (b'.divisors.card : ℝ) / (b' : ℝ))) *
            (∑ z ∈ Z_fib g_z, (1 : ℝ) / Real.sqrt (((z.1 * z.2).natAbs : ℝ))))
        ≤ ∑ g_z ∈ G_hi,
            (128 * divisorsPow32Const * (Z₀ : ℝ) / L ^ 2) *
              ((1 : ℝ) / ((g_z : ℝ) * Real.sqrt (Real.sqrt (g_z : ℝ)))) :=
          Finset.sum_le_sum hterm_hi
      _ ≤ ∑ g_z ∈ Finset.Icc (1 : ℕ) (4 * Z₀ ^ 2),
            (128 * divisorsPow32Const * (Z₀ : ℝ) / L ^ 2) *
              ((1 : ℝ) / ((g_z : ℝ) * Real.sqrt (Real.sqrt (g_z : ℝ)))) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
            mul_nonneg
              (div_nonneg (mul_nonneg (mul_nonneg (by norm_num)
                (le_trans zero_le_one divisorsPow32Const_ge_one)) (Nat.cast_nonneg Z₀)) hL2_pos.le)
              (div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)))
      _ = (128 * divisorsPow32Const * (Z₀ : ℝ) / L ^ 2) *
            (∑ g_z ∈ Finset.Icc (1 : ℕ) (4 * Z₀ ^ 2),
              (1 : ℝ) / ((g_z : ℝ) * Real.sqrt (Real.sqrt (g_z : ℝ)))) := by
          rw [← Finset.mul_sum]
      _ ≤ (128 * divisorsPow32Const * (Z₀ : ℝ) / L ^ 2) * 14 :=
          mul_le_mul_of_nonneg_left (sum_inv_mul_q4_Icc_le (4 * Z₀ ^ 2))
            (div_nonneg (mul_nonneg (mul_nonneg (by norm_num)
              (le_trans zero_le_one divisorsPow32Const_ge_one)) (Nat.cast_nonneg Z₀)) hL2_pos.le)
      _ = 1792 * divisorsPow32Const * (Z₀ : ℝ) / L ^ 2 := by ring
  have hsum_lo :
      (∑ g_z ∈ G_lo,
        (((g_z.divisors.card : ℝ) / Real.sqrt (g_z : ℝ)) *
          (∑ b' ∈ B_tail g_z, (b'.divisors.card : ℝ) / (b' : ℝ))) *
          (∑ z ∈ Z_fib g_z, (1 : ℝ) / Real.sqrt (((z.1 * z.2).natAbs : ℝ)))) ≤
      448 * divisorsPow16Const * smoothPrime65536Const * (Z₀ : ℝ) / L ^ 2 := by
    have hterm_lo : ∀ g_z ∈ G_lo,
        (((g_z.divisors.card : ℝ) / Real.sqrt (g_z : ℝ)) *
          (∑ b' ∈ B_tail g_z, (b'.divisors.card : ℝ) / (b' : ℝ))) *
          (∑ z ∈ Z_fib g_z, (1 : ℝ) / Real.sqrt (((z.1 * z.2).natAbs : ℝ))) ≤
        (32 * smoothPrime65536Const * (Z₀ : ℝ) / L ^ 2) *
          (((g_z.divisors.card : ℝ) ^ 4) / ((g_z : ℝ) * Real.sqrt (g_z : ℝ))) := by
      intro g_z hgz
      obtain ⟨hgz_icc, hgz_le⟩ := Finset.mem_filter.mp hgz
      have hgz1 : 1 ≤ g_z := (Finset.mem_Icc.mp hgz_icc).1
      have hz := hz_fib_le g_z hgz1
      have hb'_tail :
          (∑ b' ∈ B_tail g_z, (b'.divisors.card : ℝ) / (b' : ℝ)) ≤
            smoothPrime65536Const / L ^ 2 := by
        have hpt_b : ∀ b' ∈ B_tail g_z,
            (b'.divisors.card : ℝ) / (b' : ℝ) ≤
              ((1 : ℝ) / L ^ 7) * ((b'.divisors.card : ℝ) / ((Real.sqrt (Real.sqrt (b' : ℝ))) ^ 3)) := by
          intro b' hb'
          obtain ⟨hb'_icc, _, hb'_ge⟩ := Finset.mem_filter.mp hb'
          have hb'1 : 1 ≤ b' := (Finset.mem_Icc.mp hb'_icc).1
          have hb'_r : (0 : ℝ) < (b' : ℝ) := by exact_mod_cast hb'1
          let q4b := Real.sqrt (Real.sqrt (b' : ℝ))
          have hq4b_pos : 0 < q4b := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hb'_r)
          have hq4b_4 : q4b ^ 4 = (b' : ℝ) := by
            have h1 : q4b ^ 2 = Real.sqrt (b' : ℝ) := Real.sq_sqrt (Real.sqrt_nonneg _)
            calc q4b ^ 4 = (q4b ^ 2) ^ 2 := by ring
              _ = (b' : ℝ) := by rw [h1, Real.sq_sqrt hb'_r.le]
          have hL7_le : L ^ 7 ≤ q4b := by
            have hpow : (L ^ 7) ^ 4 ≤ q4b ^ 4 := by
              rw [hq4b_4]; linarith [show (L ^ 7) ^ 4 = L ^ 28 by ring]
            exact le_of_pow_le_pow_left₀ (by omega : 4 ≠ 0) hq4b_pos.le hpow
          have hb'_split : (b' : ℝ) = q4b * q4b ^ 3 := by rw [← hq4b_4]; ring
          calc (b'.divisors.card : ℝ) / (b' : ℝ)
              = (b'.divisors.card : ℝ) / (q4b * q4b ^ 3) := by rw [hb'_split]
            _ ≤ (b'.divisors.card : ℝ) / (L ^ 7 * q4b ^ 3) :=
                div_le_div_of_nonneg_left (Nat.cast_nonneg _)
                  (mul_pos (pow_pos hL_pos 7) (pow_pos hq4b_pos 3))
                  (mul_le_mul_of_nonneg_right hL7_le (pow_nonneg hq4b_pos.le 3))
            _ = ((1 : ℝ) / L ^ 7) * ((b'.divisors.card : ℝ) / q4b ^ 3) := by ring
        have hsub_all : B_tail g_z ⊆ B_all g_z := fun b' hb' => by
          obtain ⟨h1, h2, _⟩ := Finset.mem_filter.mp hb'
          exact Finset.mem_filter.mpr ⟨h1, h2⟩
        calc (∑ b' ∈ B_tail g_z, (b'.divisors.card : ℝ) / (b' : ℝ))
            ≤ ∑ b' ∈ B_tail g_z,
                ((1 : ℝ) / L ^ 7) * ((b'.divisors.card : ℝ) / ((Real.sqrt (Real.sqrt (b' : ℝ))) ^ 3)) :=
              Finset.sum_le_sum hpt_b
          _ ≤ ∑ b' ∈ B_all g_z,
                ((1 : ℝ) / L ^ 7) * ((b'.divisors.card : ℝ) / ((Real.sqrt (Real.sqrt (b' : ℝ))) ^ 3)) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub_all fun _ _ _ =>
                mul_nonneg (div_nonneg zero_le_one (pow_nonneg hL_pos.le 7))
                  (div_nonneg (Nat.cast_nonneg _) (pow_nonneg (Real.sqrt_nonneg _) 3))
          _ = ((1 : ℝ) / L ^ 7) *
                (∑ b' ∈ B_all g_z, (b'.divisors.card : ℝ) / ((Real.sqrt (Real.sqrt (b' : ℝ))) ^ 3)) := by
              rw [← Finset.mul_sum]
          _ ≤ ((1 : ℝ) / L ^ 7) * (smoothPrime65536Const * L) :=
              mul_le_mul_of_nonneg_left
                (sum_smooth_divisors_q4_insert2_le hL hgz1 hgz_le R)
                (div_nonneg zero_le_one (pow_nonneg hL_pos.le 7))
          _ = smoothPrime65536Const / L ^ 6 := by
              field_simp [hL_pos.ne']
          _ ≤ smoothPrime65536Const / L ^ 2 :=
              div_le_div_of_nonneg_left
                (le_trans zero_le_one smoothPrime65536Const_ge_one)
                hL2_pos (pow_le_pow_right₀ (by linarith) (by omega))
      have hd_ge1 : (1 : ℝ) ≤ (g_z.divisors.card : ℝ) := by
        have : 1 ≤ g_z.divisors.card :=
          Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd g_z, by omega⟩⟩
        exact_mod_cast this
      have hsq_le_4 : ((g_z.divisors.card : ℝ) ^ 2) ≤ ((g_z.divisors.card : ℝ) ^ 4) :=
        pow_le_pow_right₀ hd_ge1 (by omega)
      calc (((g_z.divisors.card : ℝ) / Real.sqrt (g_z : ℝ)) *
            (∑ b' ∈ B_tail g_z, (b'.divisors.card : ℝ) / (b' : ℝ))) *
            (∑ z ∈ Z_fib g_z, (1 : ℝ) / Real.sqrt (((z.1 * z.2).natAbs : ℝ)))
          ≤ (((g_z.divisors.card : ℝ) / Real.sqrt (g_z : ℝ)) *
              (smoothPrime65536Const / L ^ 2)) *
              (32 * (Z₀ : ℝ) * (g_z.divisors.card : ℝ) / (g_z : ℝ)) :=
            mul_le_mul
              (mul_le_mul_of_nonneg_left hb'_tail
                (div_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)))
              hz
              (Finset.sum_nonneg fun _ _ => div_nonneg zero_le_one (Real.sqrt_nonneg _))
              (mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))
                (div_nonneg (le_trans zero_le_one smoothPrime65536Const_ge_one) hL2_pos.le))
        _ = (32 * smoothPrime65536Const * (Z₀ : ℝ) / L ^ 2) *
              (((g_z.divisors.card : ℝ) ^ 2) / ((g_z : ℝ) * Real.sqrt (g_z : ℝ))) := by
            ring
        _ ≤ (32 * smoothPrime65536Const * (Z₀ : ℝ) / L ^ 2) *
              (((g_z.divisors.card : ℝ) ^ 4) / ((g_z : ℝ) * Real.sqrt (g_z : ℝ))) :=
            mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_right hsq_le_4
                (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)))
              (div_nonneg (mul_nonneg (mul_nonneg (by norm_num)
                (le_trans zero_le_one smoothPrime65536Const_ge_one)) (Nat.cast_nonneg Z₀)) hL2_pos.le)
    calc (∑ g_z ∈ G_lo,
          (((g_z.divisors.card : ℝ) / Real.sqrt (g_z : ℝ)) *
            (∑ b' ∈ B_tail g_z, (b'.divisors.card : ℝ) / (b' : ℝ))) *
            (∑ z ∈ Z_fib g_z, (1 : ℝ) / Real.sqrt (((z.1 * z.2).natAbs : ℝ))))
        ≤ ∑ g_z ∈ G_lo,
            (32 * smoothPrime65536Const * (Z₀ : ℝ) / L ^ 2) *
              (((g_z.divisors.card : ℝ) ^ 4) / ((g_z : ℝ) * Real.sqrt (g_z : ℝ))) :=
          Finset.sum_le_sum hterm_lo
      _ ≤ ∑ g_z ∈ Finset.Icc (1 : ℕ) (4 * Z₀ ^ 2),
            (32 * smoothPrime65536Const * (Z₀ : ℝ) / L ^ 2) *
              (((g_z.divisors.card : ℝ) ^ 4) / ((g_z : ℝ) * Real.sqrt (g_z : ℝ))) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
            mul_nonneg
              (div_nonneg (mul_nonneg (mul_nonneg (by norm_num)
                (le_trans zero_le_one smoothPrime65536Const_ge_one)) (Nat.cast_nonneg Z₀)) hL2_pos.le)
              (div_nonneg (pow_nonneg (Nat.cast_nonneg _) 4)
                (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)))
      _ = (32 * smoothPrime65536Const * (Z₀ : ℝ) / L ^ 2) *
            (∑ g_z ∈ Finset.Icc (1 : ℕ) (4 * Z₀ ^ 2),
              ((g_z.divisors.card : ℝ) ^ 4) / ((g_z : ℝ) * Real.sqrt (g_z : ℝ))) := by
          rw [← Finset.mul_sum]
      _ ≤ (32 * smoothPrime65536Const * (Z₀ : ℝ) / L ^ 2) * (14 * divisorsPow16Const) :=
          mul_le_mul_of_nonneg_left (sum_divisors_pow4_div_mul_sqrt_le (4 * Z₀ ^ 2))
            (div_nonneg (mul_nonneg (mul_nonneg (by norm_num)
              (le_trans zero_le_one smoothPrime65536Const_ge_one)) (Nat.cast_nonneg Z₀)) hL2_pos.le)
      _ = 448 * divisorsPow16Const * smoothPrime65536Const * (Z₀ : ℝ) / L ^ 2 := by ring
  calc (∑ z ∈ Z_box,
        ((1 : ℝ) / Real.sqrt (((z.1 * z.2).natAbs : ℝ))) *
          (∑ b ∈ (Finset.Icc 1 R).filter
              (fun b => b.primeFactors ⊆ (2 * (z.1 * z.2).natAbs).primeFactors ∧
                Nat.floor (L ^ 45) < b),
            wBad (z.1 * z.2).natAbs b))
      ≤ ∑ z ∈ Z_box,
          ((1 : ℝ) / Real.sqrt (((z.1 * z.2).natAbs : ℝ))) *
            ((∑ g_z ∈ G_hi,
              if g_z ∣ (z.1 * z.2).natAbs then
                (((g_z.divisors.card : ℝ) / Real.sqrt (g_z : ℝ)) *
                  (∑ b' ∈ B_all g_z, (b'.divisors.card : ℝ) / (b' : ℝ)))
              else 0) +
            (∑ g_z ∈ G_lo,
              if g_z ∣ (z.1 * z.2).natAbs then
                (((g_z.divisors.card : ℝ) / Real.sqrt (g_z : ℝ)) *
                  (∑ b' ∈ B_tail g_z, (b'.divisors.card : ℝ) / (b' : ℝ)))
              else 0)) :=
        Finset.sum_le_sum fun z hz =>
          mul_le_mul_of_nonneg_left (hpoint_z z hz) (div_nonneg zero_le_one (Real.sqrt_nonneg _))
    _ = (∑ z ∈ Z_box,
          ((1 : ℝ) / Real.sqrt (((z.1 * z.2).natAbs : ℝ))) *
            (∑ g_z ∈ G_hi,
              if g_z ∣ (z.1 * z.2).natAbs then
                (((g_z.divisors.card : ℝ) / Real.sqrt (g_z : ℝ)) *
                  (∑ b' ∈ B_all g_z, (b'.divisors.card : ℝ) / (b' : ℝ)))
              else 0)) +
        (∑ z ∈ Z_box,
          ((1 : ℝ) / Real.sqrt (((z.1 * z.2).natAbs : ℝ))) *
            (∑ g_z ∈ G_lo,
              if g_z ∣ (z.1 * z.2).natAbs then
                (((g_z.divisors.card : ℝ) / Real.sqrt (g_z : ℝ)) *
                  (∑ b' ∈ B_tail g_z, (b'.divisors.card : ℝ) / (b' : ℝ)))
              else 0)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun z _ => mul_add _ _ _
    _ = (∑ g_z ∈ G_hi,
          (((g_z.divisors.card : ℝ) / Real.sqrt (g_z : ℝ)) *
            (∑ b' ∈ B_all g_z, (b'.divisors.card : ℝ) / (b' : ℝ))) *
            (∑ z ∈ Z_fib g_z, (1 : ℝ) / Real.sqrt (((z.1 * z.2).natAbs : ℝ)))) +
        (∑ g_z ∈ G_lo,
          (((g_z.divisors.card : ℝ) / Real.sqrt (g_z : ℝ)) *
            (∑ b' ∈ B_tail g_z, (b'.divisors.card : ℝ) / (b' : ℝ))) *
            (∑ z ∈ Z_fib g_z, (1 : ℝ) / Real.sqrt (((z.1 * z.2).natAbs : ℝ)))) := by
        rw [hswap_gen G_hi, hswap_gen G_lo]
    _ ≤ (1792 * divisorsPow32Const * (Z₀ : ℝ) / L ^ 2) +
          (448 * divisorsPow16Const * smoothPrime65536Const * (Z₀ : ℝ) / L ^ 2) :=
        add_le_add hsum_hi hsum_lo
    _ = wBadTailConst * (Z₀ : ℝ) / L ^ 2 := by unfold wBadTailConst; ring

end TruthMines.Results.FanoThreefold43Manin

end
