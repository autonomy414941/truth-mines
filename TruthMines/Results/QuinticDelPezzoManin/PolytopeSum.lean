module

public import TruthMines.Results.QuinticDelPezzoManin.SieveCompletion

/-!
# 3D Dirichlet Convolution and Shaved Polytope Harmonic Asymptotic

Evaluates the 3D harmonic sum of `normSieveWeight d w₁ w₂ M₀` over the shaved five-vertex outer
polytope `outerNatPolytope B (shaveT3 B)` up to `O_d((log B)² log log B)`, matching Peyre's
effective-cone constant `alphaPeyre = 1 / 24` and ordered `p`-adic Tamagawa Euler product
`eulerProductAdic d` (`sum_outerNatPolytope_normSieveWeight_approx`).
-/

open Finset Real Filter
open scoped Classical Topology

@[expose] public section

noncomputable section

namespace QuinticDelPezzoManin

/-! ### Section 1: Joint Multiplicative 3D Perturbation `normConvH` -/

/-- Local prime-exponent weight matching `normSieveWeight` on `(w₁.factorization p, w₂.factorization p, M₀.factorization p)`
for all positive `(w₁, w₂, M₀)` (both pairwise coprime and non-coprime). -/
private def locWeightP (d : ℤ) (p a b c : ℕ) : ℝ :=
  if a = 0 ∧ b = 0 ∧ c = 0 then 1
  else if (1 ≤ a ∧ b = 0 ∧ c = 0) ∨ (a = 0 ∧ 1 ≤ b ∧ c = 0) then
    ((1 - (p : ℝ)⁻¹) * (1 - ((p : ℝ) ^ 2)⁻¹)) / deltaBase d p
  else if a = 0 ∧ b = 0 ∧ 1 ≤ c then
    ((1 - (p : ℝ)⁻¹) *
      ((nuMod d (p ^ c) : ℝ) - (nuMod d (p ^ (c + 1)) : ℝ) / (p : ℝ) ^ 2)) / deltaBase d p
  else 0

private lemma one_le_factorization_iff {n p : ℕ} (hp : p.Prime) (hn : n ≠ 0) :
    1 ≤ n.factorization p ↔ p ∣ n := by
  have hz : n.factorization p = 0 ↔ ¬ (p ∣ n) :=
    (Nat.factorization_eq_zero_iff n p).trans
      ⟨fun h hd => h.elim (fun hnp => hnp hp) (fun h2 => h2.elim (fun hnd => hnd hd) hn),
       fun hnd => Or.inr (Or.inl hnd)⟩
  constructor
  · intro h1; by_contra hnd; have := hz.mpr hnd; omega
  · intro hd; by_contra hlt; have h0 : n.factorization p = 0 := by omega
    exact (hz.mp h0) hd

private lemma factorization_eq_zero_of_not_dvd {n p : ℕ} (hnd : ¬ (p ∣ n)) :
    n.factorization p = 0 :=
  Nat.factorization_eq_zero_of_not_dvd hnd

private lemma normSieveWeight_eq_prod_locWeightP (d : ℤ) {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime) {w1 w2 M0 : ℕ} (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2) (hM0 : 1 ≤ M0)
    (hsub : (w1 * w2 * M0).primeFactors ⊆ S) :
    normSieveWeight d w1 w2 M0 =
      ∏ p ∈ S, locWeightP d p (w1.factorization p) (w2.factorization p) (M0.factorization p) := by
  have hw1_ne : w1 ≠ 0 := by omega
  have hw2_ne : w2 ≠ 0 := by omega
  have hM0_ne : M0 ≠ 0 := by omega
  have hprod_ne : w1 * w2 * M0 ≠ 0 := mul_ne_zero (mul_ne_zero hw1_ne hw2_ne) hM0_ne
  unfold normSieveWeight
  by_cases hcop : Nat.Coprime w1 w2 ∧ Nat.Coprime M0 (w1 * w2)
  · rw [if_pos ⟨hw1, hw2, hM0, hcop.1, hcop.2⟩]
    symm
    rw [← Finset.prod_subset hsub]
    · refine Finset.prod_congr rfl fun p hp => ?_
      rw [Nat.mem_primeFactors] at hp
      rcases hp with ⟨hp_pr, hp_dvd, _⟩
      by_cases hM : p ∣ M0
      · have hnot_w12 : ¬ (p ∣ w1 * w2) := fun hw12 =>
          hp_pr.not_dvd_one (hcop.2 ▸ Nat.dvd_gcd hM hw12)
        have hnw1 : ¬ (p ∣ w1) := fun h1 => hnot_w12 (dvd_mul_of_dvd_left h1 w2)
        have hnw2 : ¬ (p ∣ w2) := fun h2 => hnot_w12 (dvd_mul_of_dvd_right h2 w1)
        have ha0 : w1.factorization p = 0 := factorization_eq_zero_of_not_dvd hnw1
        have hb0 : w2.factorization p = 0 := factorization_eq_zero_of_not_dvd hnw2
        have hc1 : 1 ≤ M0.factorization p := (one_le_factorization_iff hp_pr hM0_ne).mpr hM
        rw [if_pos hM, ha0, hb0]
        unfold locWeightP
        have hnot0 : ¬ (0 = 0 ∧ 0 = 0 ∧ M0.factorization p = 0) := by omega
        have hnot1 : ¬ ((1 ≤ 0 ∧ 0 = 0 ∧ M0.factorization p = 0) ∨
            (0 = 0 ∧ 1 ≤ 0 ∧ M0.factorization p = 0)) := by omega
        rw [if_neg hnot0, if_neg hnot1, if_pos ⟨rfl, rfl, hc1⟩]
      · rw [if_neg hM]
        have hc0 : M0.factorization p = 0 := factorization_eq_zero_of_not_dvd hM
        have hw12 : p ∣ w1 * w2 := (hp_pr.dvd_mul.mp hp_dvd).resolve_right hM
        rcases hp_pr.dvd_mul.mp hw12 with hw1_d | hw2_d
        · have hnw2 : ¬ (p ∣ w2) := fun h2 =>
            hp_pr.not_dvd_one (hcop.1 ▸ Nat.dvd_gcd hw1_d h2)
          have ha1 : 1 ≤ w1.factorization p := (one_le_factorization_iff hp_pr hw1_ne).mpr hw1_d
          have hb0 : w2.factorization p = 0 := factorization_eq_zero_of_not_dvd hnw2
          rw [hb0, hc0]
          unfold locWeightP
          have hnot0 : ¬ (w1.factorization p = 0 ∧ 0 = 0 ∧ 0 = 0) := by omega
          rw [if_neg hnot0, if_pos (Or.inl ⟨ha1, rfl, rfl⟩)]
        · have hnw1 : ¬ (p ∣ w1) := fun h1 =>
            hp_pr.not_dvd_one (hcop.1 ▸ Nat.dvd_gcd h1 hw2_d)
          have ha0 : w1.factorization p = 0 := factorization_eq_zero_of_not_dvd hnw1
          have hb1 : 1 ≤ w2.factorization p := (one_le_factorization_iff hp_pr hw2_ne).mpr hw2_d
          rw [ha0, hc0]
          unfold locWeightP
          have hnot0 : ¬ (0 = 0 ∧ w2.factorization p = 0 ∧ 0 = 0) := by omega
          rw [if_neg hnot0, if_pos (Or.inr ⟨rfl, hb1, rfl⟩)]
    · intro p hpS hp_not
      have hp_pr : p.Prime := hS p hpS
      have hnd : ¬ (p ∣ w1 * w2 * M0) := fun hd =>
        hp_not (Nat.mem_primeFactors.mpr ⟨hp_pr, hd, hprod_ne⟩)
      have hnw1 : ¬ (p ∣ w1) := fun h1 => hnd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h1 w2) M0)
      have hnw2 : ¬ (p ∣ w2) := fun h2 => hnd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h2 w1) M0)
      have hnM0 : ¬ (p ∣ M0) := fun h3 => hnd (dvd_mul_of_dvd_right h3 (w1 * w2))
      rw [factorization_eq_zero_of_not_dvd hnw1, factorization_eq_zero_of_not_dvd hnw2,
        factorization_eq_zero_of_not_dvd hnM0]
      unfold locWeightP; simp
  · have hnot_all : ¬ (1 ≤ w1 ∧ 1 ≤ w2 ∧ 1 ≤ M0 ∧ Nat.Coprime w1 w2 ∧ Nat.Coprime M0 (w1 * w2)) :=
      fun h => hcop ⟨h.2.2.2.1, h.2.2.2.2⟩
    rw [if_neg hnot_all]
    symm
    have hex_bad : ∃ p ∈ S,
        (1 ≤ w1.factorization p ∧ 1 ≤ w2.factorization p) ∨
        (1 ≤ w1.factorization p ∧ 1 ≤ M0.factorization p) ∨
        (1 ≤ w2.factorization p ∧ 1 ≤ M0.factorization p) := by
      by_cases hc1 : Nat.Coprime w1 w2
      · have hc2 : ¬ Nat.Coprime M0 (w1 * w2) := fun h2 => hcop ⟨hc1, h2⟩
        obtain ⟨p, hp_pr, hp_gcd⟩ := Nat.exists_prime_and_dvd (mt Nat.coprime_iff_gcd_eq_one.mpr hc2)
        have hp_M0 : p ∣ M0 := dvd_trans hp_gcd (Nat.gcd_dvd_left _ _)
        have hp_w12 : p ∣ w1 * w2 := dvd_trans hp_gcd (Nat.gcd_dvd_right _ _)
        have hp_mem : p ∈ S := hsub (Nat.mem_primeFactors.mpr
          ⟨hp_pr, dvd_mul_of_dvd_right hp_M0 (w1 * w2), hprod_ne⟩)
        rcases hp_pr.dvd_mul.mp hp_w12 with hp_w1 | hp_w2
        · exact ⟨p, hp_mem, Or.inr (Or.inl
            ⟨(one_le_factorization_iff hp_pr hw1_ne).mpr hp_w1,
             (one_le_factorization_iff hp_pr hM0_ne).mpr hp_M0⟩)⟩
        · exact ⟨p, hp_mem, Or.inr (Or.inr
            ⟨(one_le_factorization_iff hp_pr hw2_ne).mpr hp_w2,
             (one_le_factorization_iff hp_pr hM0_ne).mpr hp_M0⟩)⟩
      · obtain ⟨p, hp_pr, hp_gcd⟩ := Nat.exists_prime_and_dvd (mt Nat.coprime_iff_gcd_eq_one.mpr hc1)
        have hp_w1 : p ∣ w1 := dvd_trans hp_gcd (Nat.gcd_dvd_left _ _)
        have hp_w2 : p ∣ w2 := dvd_trans hp_gcd (Nat.gcd_dvd_right _ _)
        have hp_mem : p ∈ S := hsub (Nat.mem_primeFactors.mpr
          ⟨hp_pr, dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hp_w1 w2) M0, hprod_ne⟩)
        exact ⟨p, hp_mem, Or.inl
          ⟨(one_le_factorization_iff hp_pr hw1_ne).mpr hp_w1,
           (one_le_factorization_iff hp_pr hw2_ne).mpr hp_w2⟩⟩
    obtain ⟨p, hpS, hbad⟩ := hex_bad
    refine Finset.prod_eq_zero hpS ?_
    unfold locWeightP
    rcases hbad with ⟨h1, h2⟩ | ⟨h1, h3⟩ | ⟨h2, h3⟩
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]

/-- First two-variable finite difference `(1 - S_a)(1 - S_b) locWeightP`. -/
private def locDiffAB (d : ℤ) (p a b c : ℕ) : ℝ :=
  locWeightP d p a b c -
    (if 1 ≤ a then locWeightP d p (a - 1) b c else 0) -
    (if 1 ≤ b then locWeightP d p a (b - 1) c else 0) +
    (if 1 ≤ a ∧ 1 ≤ b then locWeightP d p (a - 1) (b - 1) c else 0)

/-- Full 3D local perturbation coefficient `(1 - S_a)(1 - S_b)(1 - (1 + χ_d(p)) S_c + χ_d(p) S_c²) locWeightP`. -/
private def locConvHP (d : ℤ) (p a b c : ℕ) : ℝ :=
  locDiffAB d p a b c -
    (if 1 ≤ c then (1 + chiReal d p) * locDiffAB d p a b (c - 1) else 0) +
    (if 2 ≤ c then chiReal d p * locDiffAB d p a b (c - 2) else 0)

private lemma locConvHP_zero (d : ℤ) (p : ℕ) : locConvHP d p 0 0 0 = 1 := by
  unfold locConvHP locDiffAB locWeightP
  simp

private lemma locWeightP_eq_prev_a (d : ℤ) (p : ℕ) {a : ℕ} (ha : 2 ≤ a) (b c : ℕ) :
    locWeightP d p a b c = locWeightP d p (a - 1) b c := by
  unfold locWeightP
  split_ifs <;> first | rfl | omega

private lemma locWeightP_eq_prev_b (d : ℤ) (p a : ℕ) {b : ℕ} (hb : 2 ≤ b) (c : ℕ) :
    locWeightP d p a b c = locWeightP d p a (b - 1) c := by
  unfold locWeightP
  split_ifs <;> first | rfl | omega

private lemma locDiffAB_eq_zero_of_two_le (d : ℤ) (p a b c : ℕ) (h : 2 ≤ a ∨ 2 ≤ b) :
    locDiffAB d p a b c = 0 := by
  unfold locDiffAB
  rcases h with ha | hb
  · have ha1 : 1 ≤ a := by omega
    rw [locWeightP_eq_prev_a d p ha b c]
    by_cases hb1 : 1 ≤ b
    · have hand : 1 ≤ a ∧ 1 ≤ b := ⟨ha1, hb1⟩
      simp only [ha1, hb1, and_self, ↓reduceIte]
      rw [locWeightP_eq_prev_a d p ha (b - 1) c]; ring
    · simp only [ha1, hb1, and_false, ↓reduceIte]; ring
  · have hb1 : 1 ≤ b := by omega
    rw [locWeightP_eq_prev_b d p a hb c]
    by_cases ha1 : 1 ≤ a
    · simp only [ha1, hb1, and_self, ↓reduceIte]
      rw [locWeightP_eq_prev_b d p (a - 1) hb c]; ring
    · simp only [ha1, hb1, false_and, ↓reduceIte]; ring

private lemma locConvHP_eq_zero_of_two_le (d : ℤ) (p a b c : ℕ) (h : 2 ≤ a ∨ 2 ≤ b) :
    locConvHP d p a b c = 0 := by
  unfold locConvHP
  rw [locDiffAB_eq_zero_of_two_le d p a b c h,
    locDiffAB_eq_zero_of_two_le d p a b (c - 1) h,
    locDiffAB_eq_zero_of_two_le d p a b (c - 2) h]
  split_ifs <;> ring

private lemma sum_locDiffAB (d : ℤ) (p a b c : ℕ) :
    ∑ a' ∈ Finset.range (a + 1), ∑ b' ∈ Finset.range (b + 1), locDiffAB d p a' b' c =
      locWeightP d p a b c := by
  have hinner : ∀ a' : ℕ,
      ∑ b' ∈ Finset.range (b + 1), locDiffAB d p a' b' c =
        locWeightP d p a' b c - (if 1 ≤ a' then locWeightP d p (a' - 1) b c else 0) := by
    intro a'
    induction b with
    | zero =>
      simp only [zero_add, Finset.range_one, Finset.sum_singleton]
      unfold locDiffAB
      by_cases ha' : 1 ≤ a'
      · rw [if_pos ha', if_neg (by omega : ¬ 1 ≤ 0), if_neg (by omega : ¬ (1 ≤ a' ∧ 1 ≤ 0))]; ring
      · rw [if_neg ha', if_neg (by omega : ¬ 1 ≤ 0), if_neg (by omega : ¬ (1 ≤ a' ∧ 1 ≤ 0))]; ring
    | succ b ih =>
      rw [Finset.sum_range_succ, ih]
      unfold locDiffAB
      have hb1 : 1 ≤ b + 1 := by omega
      have hsub : b + 1 - 1 = b := by omega
      by_cases ha' : 1 ≤ a'
      · simp only [ha', hb1, and_self, ↓reduceIte, hsub]; ring
      · simp only [ha', hb1, false_and, ↓reduceIte, hsub]; ring
  simp_rw [hinner]
  induction a with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, if_neg (by omega : ¬ 1 ≤ 0),
      sub_zero]
  | succ a ih =>
    rw [Finset.sum_range_succ, ih, if_pos (by omega : 1 ≤ a + 1),
      show a + 1 - 1 = a by omega]
    ring

private lemma sum_tridiag_chi (χ : ℝ) (f : ℕ → ℝ) (c : ℕ) :
    ∑ c' ∈ Finset.range (c + 1),
      (f c' - (if 1 ≤ c' then (1 + χ) * f (c' - 1) else 0) +
        (if 2 ≤ c' then χ * f (c' - 2) else 0)) *
        (∑ j ∈ Finset.range (c - c' + 1), χ ^ j) = f c := by
  induction c with
  | zero =>
    simp
  | succ c ih =>
    have hsplit : ∀ c' ∈ Finset.range (c + 1),
        ∑ j ∈ Finset.range (c + 1 - c' + 1), χ ^ j =
          (∑ j ∈ Finset.range (c - c' + 1), χ ^ j) + χ ^ (c + 1 - c') := by
      intro c' hc'
      have hle : c' ≤ c := Nat.lt_succ_iff.mp (Finset.mem_range.mp hc')
      rw [show c + 1 - c' = (c - c') + 1 by omega, Finset.sum_range_succ]
    rw [Finset.sum_range_succ]
    have hlast : (f (c + 1) - (if 1 ≤ c + 1 then (1 + χ) * f (c + 1 - 1) else 0) +
        (if 2 ≤ c + 1 then χ * f (c + 1 - 2) else 0)) *
        (∑ j ∈ Finset.range (c + 1 - (c + 1) + 1), χ ^ j) =
        f (c + 1) - (1 + χ) * f c + (if 1 ≤ c then χ * f (c - 1) else 0) := by
      simp only [Nat.sub_self, zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, mul_one,
        if_pos (by omega : 1 ≤ c + 1), Nat.add_sub_cancel]
      by_cases hc1 : 1 ≤ c
      · rw [if_pos (by omega : 2 ≤ c + 1), if_pos hc1, show c + 1 - 2 = c - 1 by omega]
      · rw [if_neg (by omega : ¬ 2 ≤ c + 1), if_neg hc1]
    rw [hlast]
    have hprev : ∑ c' ∈ Finset.range (c + 1),
        (f c' - (if 1 ≤ c' then (1 + χ) * f (c' - 1) else 0) +
          (if 2 ≤ c' then χ * f (c' - 2) else 0)) *
          (∑ j ∈ Finset.range (c + 1 - c' + 1), χ ^ j) =
        f c + ∑ c' ∈ Finset.range (c + 1),
          (f c' - (if 1 ≤ c' then (1 + χ) * f (c' - 1) else 0) +
            (if 2 ≤ c' then χ * f (c' - 2) else 0)) * χ ^ (c + 1 - c') := by
      calc ∑ c' ∈ Finset.range (c + 1),
              (f c' - (if 1 ≤ c' then (1 + χ) * f (c' - 1) else 0) +
                (if 2 ≤ c' then χ * f (c' - 2) else 0)) *
                (∑ j ∈ Finset.range (c + 1 - c' + 1), χ ^ j)
          = ∑ c' ∈ Finset.range (c + 1),
              ((f c' - (if 1 ≤ c' then (1 + χ) * f (c' - 1) else 0) +
                  (if 2 ≤ c' then χ * f (c' - 2) else 0)) *
                  (∑ j ∈ Finset.range (c - c' + 1), χ ^ j) +
                (f c' - (if 1 ≤ c' then (1 + χ) * f (c' - 1) else 0) +
                  (if 2 ≤ c' then χ * f (c' - 2) else 0)) * χ ^ (c + 1 - c')) := by
            refine Finset.sum_congr rfl fun c' hc' => ?_
            rw [hsplit c' hc', mul_add]
        _ = f c + ∑ c' ∈ Finset.range (c + 1),
              (f c' - (if 1 ≤ c' then (1 + χ) * f (c' - 1) else 0) +
                (if 2 ≤ c' then χ * f (c' - 2) else 0)) * χ ^ (c + 1 - c') := by
            rw [Finset.sum_add_distrib, ih]
    rw [hprev]
    -- Show the telescoping power sum equals χ * f c - (if 1 ≤ c then χ * f (c - 1) else 0)
    have hpow_tel : ∀ m : ℕ,
        ∑ c' ∈ Finset.range (m + 1),
          (f c' - (if 1 ≤ c' then (1 + χ) * f (c' - 1) else 0) +
            (if 2 ≤ c' then χ * f (c' - 2) else 0)) * χ ^ (m + 1 - c') =
        χ * f m - (if 1 ≤ m then χ * f (m - 1) else 0) := by
      intro m
      induction m with
      | zero => simp; ring
      | succ m ihm =>
        rw [Finset.sum_range_succ]
        have hscale : ∑ c' ∈ Finset.range (m + 1),
            (f c' - (if 1 ≤ c' then (1 + χ) * f (c' - 1) else 0) +
              (if 2 ≤ c' then χ * f (c' - 2) else 0)) * χ ^ (m + 1 + 1 - c') =
            χ * ∑ c' ∈ Finset.range (m + 1),
              (f c' - (if 1 ≤ c' then (1 + χ) * f (c' - 1) else 0) +
                (if 2 ≤ c' then χ * f (c' - 2) else 0)) * χ ^ (m + 1 - c') := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun c' hc' => ?_
          have hle : c' ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hc')
          rw [show m + 1 + 1 - c' = (m + 1 - c') + 1 by omega, pow_succ]
          ring
        rw [hscale, ihm]
        simp only [show m + 1 + 1 - (m + 1) = 1 by omega, pow_one,
          if_pos (by omega : 1 ≤ m + 1), Nat.add_sub_cancel]
        by_cases hm1 : 1 ≤ m
        · rw [if_pos hm1, if_pos (by omega : 2 ≤ m + 1), show m + 1 - 2 = m - 1 by omega]; ring
        · rw [if_neg hm1, if_neg (by omega : ¬ 2 ≤ m + 1)]; ring
    rw [hpow_tel c]
    ring

private lemma sum_locConvHP_mul_oneConvChi {d : ℤ} (hd : d ≠ 0) {p : ℕ} (hp : p.Prime)
    (a b c : ℕ) :
    ∑ a' ∈ Finset.range (a + 1), ∑ b' ∈ Finset.range (b + 1),
      ∑ c' ∈ Finset.range (c + 1),
        locConvHP d p a' b' c' * oneConvChi d (p ^ (c - c')) =
      locWeightP d p a b c := by
  have hswap :
      ∑ a' ∈ Finset.range (a + 1), ∑ b' ∈ Finset.range (b + 1),
        ∑ c' ∈ Finset.range (c + 1),
          locConvHP d p a' b' c' * oneConvChi d (p ^ (c - c')) =
      ∑ c' ∈ Finset.range (c + 1),
        (∑ a' ∈ Finset.range (a + 1), ∑ b' ∈ Finset.range (b + 1), locConvHP d p a' b' c') *
          oneConvChi d (p ^ (c - c')) := by
    conv_lhs =>
      arg 2; ext a'
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c' _ => ?_
    simp_rw [← Finset.sum_mul]
  rw [hswap]
  have hsum_ab : ∀ c' : ℕ,
      ∑ a' ∈ Finset.range (a + 1), ∑ b' ∈ Finset.range (b + 1), locConvHP d p a' b' c' =
        locWeightP d p a b c' -
          (if 1 ≤ c' then (1 + chiReal d p) * locWeightP d p a b (c' - 1) else 0) +
          (if 2 ≤ c' then chiReal d p * locWeightP d p a b (c' - 2) else 0) := by
    intro c'
    unfold locConvHP
    simp only [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    rw [sum_locDiffAB d p a b c']
    have h1 : (∑ x ∈ Finset.range (a + 1), ∑ y ∈ Finset.range (b + 1),
        if 1 ≤ c' then (1 + chiReal d p) * locDiffAB d p x y (c' - 1) else 0) =
        if 1 ≤ c' then (1 + chiReal d p) * locWeightP d p a b (c' - 1) else 0 := by
      by_cases hc1 : 1 ≤ c'
      · simp only [if_pos hc1, ← Finset.mul_sum]; rw [sum_locDiffAB]
      · simp [if_neg hc1]
    have h2 : (∑ x ∈ Finset.range (a + 1), ∑ y ∈ Finset.range (b + 1),
        if 2 ≤ c' then chiReal d p * locDiffAB d p x y (c' - 2) else 0) =
        if 2 ≤ c' then chiReal d p * locWeightP d p a b (c' - 2) else 0 := by
      by_cases hc2 : 2 ≤ c'
      · simp only [if_pos hc2, ← Finset.mul_sum]; rw [sum_locDiffAB]
      · simp [if_neg hc2]
    rw [h1, h2]
  have hcongr : ∑ c' ∈ Finset.range (c + 1),
      (∑ a' ∈ Finset.range (a + 1), ∑ b' ∈ Finset.range (b + 1), locConvHP d p a' b' c') *
        oneConvChi d (p ^ (c - c')) =
      ∑ c' ∈ Finset.range (c + 1),
        (locWeightP d p a b c' -
          (if 1 ≤ c' then (1 + chiReal d p) * locWeightP d p a b (c' - 1) else 0) +
          (if 2 ≤ c' then chiReal d p * locWeightP d p a b (c' - 2) else 0)) *
        (∑ j ∈ Finset.range (c - c' + 1), (chiReal d p) ^ j) := by
    refine Finset.sum_congr rfl fun c' _ => ?_
    rw [hsum_ab c', oneConvChi_prime_pow hd hp (c - c')]
  rw [hcongr]
  exact sum_tridiag_chi (chiReal d p) (fun m => locWeightP d p a b m) c

/-- Global 3D multiplicative perturbation `h_d(u₁, u₂, u₃)` satisfying
`normSieveWeight d = h_d * (1 × 1 × (1 * χ_d))`. -/
private def normConvH (d : ℤ) (u1 u2 u3 : ℕ) : ℝ :=
  if 1 ≤ u1 ∧ 1 ≤ u2 ∧ 1 ≤ u3 then
    ∏ p ∈ (u1 * u2 * u3).primeFactors,
      locConvHP d p (u1.factorization p) (u2.factorization p) (u3.factorization p)
  else 0

private lemma normConvH_eq_prod_locConvHP (d : ℤ) {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    {u1 u2 u3 : ℕ} (hu1 : 1 ≤ u1) (hu2 : 1 ≤ u2) (hu3 : 1 ≤ u3)
    (hsub : (u1 * u2 * u3).primeFactors ⊆ S) :
    normConvH d u1 u2 u3 =
      ∏ p ∈ S, locConvHP d p (u1.factorization p) (u2.factorization p) (u3.factorization p) := by
  have hprod_ne : u1 * u2 * u3 ≠ 0 := by positivity
  unfold normConvH
  rw [if_pos ⟨hu1, hu2, hu3⟩]
  refine Finset.prod_subset hsub fun p hpS hp_not => ?_
  have hp_pr : p.Prime := hS p hpS
  have hnd : ¬ (p ∣ u1 * u2 * u3) := fun hd =>
    hp_not (Nat.mem_primeFactors.mpr ⟨hp_pr, hd, hprod_ne⟩)
  have h1 : ¬ (p ∣ u1) := fun h => hnd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h u2) u3)
  have h2 : ¬ (p ∣ u2) := fun h => hnd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h u1) u3)
  have h3 : ¬ (p ∣ u3) := fun h => hnd (dvd_mul_of_dvd_right h (u1 * u2))
  rw [factorization_eq_zero_of_not_dvd h1, factorization_eq_zero_of_not_dvd h2,
    factorization_eq_zero_of_not_dvd h3, locConvHP_zero]

private lemma sum_divisors_mul_of_coprime {m1 m2 : ℕ} (hcop : Nat.Coprime m1 m2) (f : ℕ → ℝ) :
    ∑ b ∈ (m1 * m2).divisors, f b =
      ∑ b1 ∈ m1.divisors, ∑ b2 ∈ m2.divisors, f (b1 * b2) := by
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun p _ => p.1 * p.2) ?_ ?_ ?_ ?_
  · rintro ⟨b1, b2⟩ hb
    rw [Finset.mem_product, Nat.mem_divisors, Nat.mem_divisors] at hb
    exact Nat.mem_divisors.mpr ⟨mul_dvd_mul hb.1.1 hb.2.1, mul_ne_zero hb.1.2 hb.2.2⟩
  · rintro ⟨b1, b2⟩ hb ⟨c1, c2⟩ hc heq
    rw [Finset.mem_product, Nat.mem_divisors, Nat.mem_divisors] at hb hc
    dsimp only at heq
    have hb1_c1 : b1 ∣ c1 :=
      (hcop.of_dvd_left hb.1.1 |>.of_dvd_right hc.2.1).dvd_of_dvd_mul_right ⟨b2, heq.symm⟩
    have hc1_b1 : c1 ∣ b1 :=
      (hcop.of_dvd_left hc.1.1 |>.of_dvd_right hb.2.1).dvd_of_dvd_mul_right ⟨c2, heq⟩
    have h1 : b1 = c1 := Nat.dvd_antisymm hb1_c1 hc1_b1
    subst h1
    have hb1_pos : 0 < b1 := Nat.pos_of_ne_zero (fun h0 => hb.1.2 (zero_dvd_iff.mp (h0 ▸ hb.1.1)))
    exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left hb1_pos heq)
  · intro b hb
    rw [Nat.mem_divisors] at hb
    set b1 : ℕ := Nat.gcd b m1
    set b2 : ℕ := Nat.gcd b m2
    have hb_eq : b1 * b2 = b := by
      have hcop_b : Nat.Coprime b1 b2 :=
        hcop.of_dvd_left (Nat.gcd_dvd_right b m1) |>.of_dvd_right (Nat.gcd_dvd_right b m2)
      apply Nat.dvd_antisymm
      · exact hcop_b.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left b m1) (Nat.gcd_dvd_left b m2)
      · have hgcd_mul := hcop.gcd_mul b
        rw [Nat.gcd_eq_left hb.1] at hgcd_mul
        exact hgcd_mul ▸ dvd_refl _
    have hm1_ne : m1 ≠ 0 := (mul_ne_zero_iff.mp hb.2).1
    have hm2_ne : m2 ≠ 0 := (mul_ne_zero_iff.mp hb.2).2
    refine ⟨(b1, b2), Finset.mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right b m1, hm1_ne⟩,
       Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right b m2, hm2_ne⟩⟩, hb_eq⟩
  · rintro ⟨_, _⟩ _; rfl

private lemma eq_one_of_primeFactors_subset_empty {n : ℕ} (hn : 1 ≤ n)
    (hsub : n.primeFactors ⊆ ∅) : n = 1 := by
  by_contra hne
  have hgt : 1 < n := by omega
  have hp : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hmem : n.minFac ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, Nat.minFac_dvd n, by omega⟩
  exact Finset.notMem_empty _ (hsub hmem)

private lemma ordCompl_props {q : ℕ} (hq : q.Prime) {n : ℕ} (hn : 1 ≤ n) :
    let e := n.factorization q
    let n' := n / q ^ e
    n = q ^ e * n' ∧ 1 ≤ n' ∧ ¬ (q ∣ n') ∧ Nat.Coprime (q ^ e) n' ∧
      (∀ p, p ≠ q → n.factorization p = n'.factorization p) ∧
      (∀ {S' : Finset ℕ}, n.primeFactors ⊆ insert q S' → n'.primeFactors ⊆ S') := by
  intro e n'
  have hn_ne : n ≠ 0 := by omega
  have hdvd : q ^ e ∣ n := Nat.ordProj_dvd n q
  have hmul : n = q ^ e * n' := (Nat.mul_div_cancel' hdvd).symm
  have hn'_ne : n' ≠ 0 := fun h0 => by rw [h0, mul_zero] at hmul; omega
  have hn'_pos : 1 ≤ n' := Nat.pos_of_ne_zero hn'_ne
  have hnot_dvd : ¬ (q ∣ n') := Nat.not_dvd_ordCompl hq hn_ne
  have hcop : Nat.Coprime (q ^ e) n' := (hq.coprime_iff_not_dvd.mpr hnot_dvd).pow_left e
  have hfac : ∀ p, p ≠ q → n.factorization p = n'.factorization p := by
    intro p hpq
    conv_lhs => rw [hmul]
    rw [Nat.factorization_mul (pow_ne_zero e hq.ne_zero) hn'_ne, Finsupp.add_apply]
    have hqe0 : (q ^ e).factorization p = 0 := by
      by_cases hpp : p.Prime
      · refine factorization_eq_zero_of_not_dvd fun hd => hpq ?_
        exact ((hq.dvd_iff_eq hpp.ne_one).mp (hpp.dvd_of_dvd_pow hd)).symm
      · exact (Nat.factorization_eq_zero_iff (q ^ e) p).mpr (Or.inl hpp)
    rw [hqe0, zero_add]
  refine ⟨hmul, hn'_pos, hnot_dvd, hcop, hfac, ?_⟩
  intro S' hsub p hp_mem
  rw [Nat.mem_primeFactors] at hp_mem
  have hp_in : p ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp_mem.1, dvd_trans hp_mem.2.1 ⟨q ^ e, by rw [hmul, mul_comm]⟩, hn_ne⟩
  have hp_ne_q : p ≠ q := fun heq => hnot_dvd (heq ▸ hp_mem.2.1)
  exact (Finset.mem_insert.mp (hsub hp_in)).resolve_left hp_ne_q

/-- **Exact 3D Dirichlet Convolution Identity** for all positive `(w₁, w₂, M₀)` (both coprime and non-coprime):
`normSieveWeight d w₁ w₂ M₀ = ∑_{u₁ ∣ w₁} ∑_{u₂ ∣ w₂} ∑_{u₃ ∣ M₀} normConvH d u₁ u₂ u₃ · (1 * χ_d)(M₀ / u₃)`. -/
private lemma normSieveWeight_eq_sum_divisors_normConvH {d : ℤ} (hd : d ≠ 0)
    {w1 w2 M0 : ℕ} (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2) (hM0 : 1 ≤ M0) :
    normSieveWeight d w1 w2 M0 =
      ∑ u1 ∈ w1.divisors, ∑ u2 ∈ w2.divisors, ∑ u3 ∈ M0.divisors,
        normConvH d u1 u2 u3 * oneConvChi d (M0 / u3) := by
  have hmain : ∀ (S : Finset ℕ), (∀ p ∈ S, p.Prime) →
      ∀ {w1 w2 M0 : ℕ}, 1 ≤ w1 → 1 ≤ w2 → 1 ≤ M0 → (w1 * w2 * M0).primeFactors ⊆ S →
        ∑ u1 ∈ w1.divisors, ∑ u2 ∈ w2.divisors, ∑ u3 ∈ M0.divisors,
          normConvH d u1 u2 u3 * oneConvChi d (M0 / u3) =
        ∏ p ∈ S, locWeightP d p (w1.factorization p) (w2.factorization p) (M0.factorization p) := by
    intro S
    induction S using Finset.cons_induction with
    | empty =>
      intro _ w1 w2 M0 hw1 hw2 hM0 hsub
      have hprod1 : w1 * w2 * M0 = 1 :=
        eq_one_of_primeFactors_subset_empty (Nat.mul_pos (Nat.mul_pos hw1 hw2) hM0) hsub
      have hw12_1 : w1 * w2 = 1 := Nat.eq_one_of_mul_eq_one_right hprod1
      have hM0_1 : M0 = 1 := Nat.eq_one_of_mul_eq_one_left hprod1
      have hw1_1 : w1 = 1 := Nat.eq_one_of_mul_eq_one_right hw12_1
      have hw2_1 : w2 = 1 := Nat.eq_one_of_mul_eq_one_left hw12_1
      subst hw1_1; subst hw2_1; subst hM0_1
      simp [normConvH, oneConvChi, chiReal_one]
    | cons q S' hq ih =>
      intro hS w1 w2 M0 hw1 hw2 hM0 hsub
      have hq_pr : q.Prime := hS q (Finset.mem_cons_self q S')
      have hS' : ∀ p ∈ S', p.Prime := fun p hp => hS p (Finset.mem_cons_of_mem hp)
      have hsub_ins : (w1 * w2 * M0).primeFactors ⊆ insert q S' := by
        simpa [Finset.cons_eq_insert] using hsub
      have hw1_sub : w1.primeFactors ⊆ insert q S' := fun p hp => by
        rw [Nat.mem_primeFactors] at hp
        exact hsub_ins (Nat.mem_primeFactors.mpr
          ⟨hp.1, dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hp.2.1 w2) M0, by positivity⟩)
      have hw2_sub : w2.primeFactors ⊆ insert q S' := fun p hp => by
        rw [Nat.mem_primeFactors] at hp
        exact hsub_ins (Nat.mem_primeFactors.mpr
          ⟨hp.1, dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hp.2.1 w1) M0, by positivity⟩)
      have hM0_sub : M0.primeFactors ⊆ insert q S' := fun p hp => by
        rw [Nat.mem_primeFactors] at hp
        exact hsub_ins (Nat.mem_primeFactors.mpr
          ⟨hp.1, dvd_mul_of_dvd_right hp.2.1 (w1 * w2), by positivity⟩)
      obtain ⟨hw1_eq, hw1'_pos, hw1'_nd, hw1_cop, hw1_fac, hw1'_pf⟩ := ordCompl_props hq_pr hw1
      obtain ⟨hw2_eq, hw2'_pos, hw2'_nd, hw2_cop, hw2_fac, hw2'_pf⟩ := ordCompl_props hq_pr hw2
      obtain ⟨hM0_eq, hM0'_pos, hM0'_nd, hM0_cop, hM0_fac, hM0'_pf⟩ := ordCompl_props hq_pr hM0
      set a := w1.factorization q
      set w1' := w1 / q ^ a
      set b := w2.factorization q
      set w2' := w2 / q ^ b
      set c := M0.factorization q
      set M0' := M0 / q ^ c
      have hprod'_sub : (w1' * w2' * M0').primeFactors ⊆ S' := by
        intro p hp
        rw [Nat.mem_primeFactors] at hp
        rcases hp.1.dvd_mul.mp hp.2.1 with h12 | h3
        · rcases hp.1.dvd_mul.mp h12 with h1 | h2
          · exact hw1'_pf hw1_sub (Nat.mem_primeFactors.mpr ⟨hp.1, h1, by omega⟩)
          · exact hw2'_pf hw2_sub (Nat.mem_primeFactors.mpr ⟨hp.1, h2, by omega⟩)
        · exact hM0'_pf hM0_sub (Nat.mem_primeFactors.mpr ⟨hp.1, h3, by omega⟩)
      conv_lhs => rw [hw1_eq, hw2_eq, hM0_eq]
      rw [sum_divisors_mul_of_coprime hw1_cop]
      simp_rw [sum_divisors_mul_of_coprime hw2_cop, sum_divisors_mul_of_coprime hM0_cop,
        Nat.divisors_prime_pow hq_pr, Finset.sum_map, Function.Embedding.coeFn_mk]
      -- Factor each summand as (locConvHP d q a' b' c' * oneConvChi d (q ^ (c - c'))) * (normConvH d u1' u2' u3' * oneConvChi d (M0' / u3'))
      have hterm : ∀ a' ∈ Finset.range (a + 1), ∀ u1' ∈ w1'.divisors,
          ∀ b' ∈ Finset.range (b + 1), ∀ u2' ∈ w2'.divisors,
          ∀ c' ∈ Finset.range (c + 1), ∀ u3' ∈ M0'.divisors,
          normConvH d (q ^ a' * u1') (q ^ b' * u2') (q ^ c' * u3') *
            oneConvChi d ((q ^ c * M0') / (q ^ c' * u3')) =
          (locConvHP d q a' b' c' * oneConvChi d (q ^ (c - c'))) *
            (normConvH d u1' u2' u3' * oneConvChi d (M0' / u3')) := by
        intro a' ha' u1' hu1' b' hb' u2' hu2' c' hc' u3' hu3'
        have hu1'_d : u1' ∣ w1' := (Nat.mem_divisors.mp hu1').1
        have hu2'_d : u2' ∣ w2' := (Nat.mem_divisors.mp hu2').1
        have hu3'_d : u3' ∣ M0' := (Nat.mem_divisors.mp hu3').1
        have hu1'_pos : 1 ≤ u1' := Nat.pos_of_dvd_of_pos hu1'_d hw1'_pos
        have hu2'_pos : 1 ≤ u2' := Nat.pos_of_dvd_of_pos hu2'_d hw2'_pos
        have hu3'_pos : 1 ≤ u3' := Nat.pos_of_dvd_of_pos hu3'_d hM0'_pos
        have hqa_pos : 1 ≤ q ^ a' := Nat.one_le_pow a' q hq_pr.pos
        have hqb_pos : 1 ≤ q ^ b' := Nat.one_le_pow b' q hq_pr.pos
        have hqc_pos : 1 ≤ q ^ c' := Nat.one_le_pow c' q hq_pr.pos
        have hu'_sub : (u1' * u2' * u3').primeFactors ⊆ S' := fun p hp => by
          rw [Nat.mem_primeFactors] at hp
          exact hprod'_sub (Nat.mem_primeFactors.mpr
            ⟨hp.1, dvd_trans hp.2.1 (mul_dvd_mul (mul_dvd_mul hu1'_d hu2'_d) hu3'_d), by positivity⟩)
        have hu_sub : ((q ^ a' * u1') * (q ^ b' * u2') * (q ^ c' * u3')).primeFactors ⊆
            cons q S' hq := by
          intro p hp
          rw [Finset.cons_eq_insert, Finset.mem_insert]
          rw [Nat.mem_primeFactors] at hp
          by_cases hpq : p = q
          · exact Or.inl hpq
          · right
            rcases hp.1.dvd_mul.mp hp.2.1 with h12 | h3
            · rcases hp.1.dvd_mul.mp h12 with h1 | h2
              · rcases hp.1.dvd_mul.mp h1 with hqa | hu1_p
                · exact absurd ((hq_pr.dvd_iff_eq hp.1.ne_one).mp (hp.1.dvd_of_dvd_pow hqa)).symm hpq
                · exact hu'_sub (Nat.mem_primeFactors.mpr
                    ⟨hp.1, dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hu1_p u2') u3', by positivity⟩)
              · rcases hp.1.dvd_mul.mp h2 with hqb | hu2_p
                · exact absurd ((hq_pr.dvd_iff_eq hp.1.ne_one).mp (hp.1.dvd_of_dvd_pow hqb)).symm hpq
                · exact hu'_sub (Nat.mem_primeFactors.mpr
                    ⟨hp.1, dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hu2_p u1') u3', by positivity⟩)
            · rcases hp.1.dvd_mul.mp h3 with hqc | hu3_p
              · exact absurd ((hq_pr.dvd_iff_eq hp.1.ne_one).mp (hp.1.dvd_of_dvd_pow hqc)).symm hpq
              · exact hu'_sub (Nat.mem_primeFactors.mpr
                  ⟨hp.1, dvd_mul_of_dvd_right hu3_p (u1' * u2'), by positivity⟩)
        have hH_split :
            normConvH d (q ^ a' * u1') (q ^ b' * u2') (q ^ c' * u3') =
              locConvHP d q a' b' c' * normConvH d u1' u2' u3' := by
          rw [normConvH_eq_prod_locConvHP d hS
              (Nat.mul_pos hqa_pos hu1'_pos) (Nat.mul_pos hqb_pos hu2'_pos)
              (Nat.mul_pos hqc_pos hu3'_pos) hu_sub,
            normConvH_eq_prod_locConvHP d hS' hu1'_pos hu2'_pos hu3'_pos hu'_sub,
            Finset.prod_cons]
          have hfq : ∀ (k u' : ℕ), 1 ≤ u' → ¬ (q ∣ u') → (q ^ k * u').factorization q = k := by
            intro k u' hu' hnd
            rw [Nat.factorization_mul (pow_ne_zero k hq_pr.ne_zero) (by omega), Finsupp.add_apply,
              Nat.factorization_pow, Finsupp.smul_apply, hq_pr.factorization_self, smul_eq_mul,
              mul_one, factorization_eq_zero_of_not_dvd hnd, add_zero]
          have hfp : ∀ p ∈ S', ∀ (k u' : ℕ), 1 ≤ u' → (q ^ k * u').factorization p = u'.factorization p := by
            intro p hpS' k u' hu'
            have hpq : p ≠ q := fun heq => hq (heq ▸ hpS')
            have hpp : p.Prime := hS' p hpS'
            rw [Nat.factorization_mul (pow_ne_zero k hq_pr.ne_zero) (by omega), Finsupp.add_apply,
              factorization_eq_zero_of_not_dvd (fun hd =>
                hpq ((hq_pr.dvd_iff_eq hpp.ne_one).mp (hpp.dvd_of_dvd_pow hd)).symm), zero_add]
          rw [hfq a' u1' hu1'_pos (fun hd => hw1'_nd (dvd_trans hd hu1'_d)),
            hfq b' u2' hu2'_pos (fun hd => hw2'_nd (dvd_trans hd hu2'_d)),
            hfq c' u3' hu3'_pos (fun hd => hM0'_nd (dvd_trans hd hu3'_d))]
          congr 1
          refine Finset.prod_congr rfl fun p hpS' => ?_
          rw [hfp p hpS' a' u1' hu1'_pos, hfp p hpS' b' u2' hu2'_pos, hfp p hpS' c' u3' hu3'_pos]
        have hc'_le : c' ≤ c := Nat.lt_succ_iff.mp (Finset.mem_range.mp hc')
        have hdiv_eq : (q ^ c * M0') / (q ^ c' * u3') = q ^ (c - c') * (M0' / u3') := by
          have hqc_split : q ^ c = q ^ c' * q ^ (c - c') := by
            rw [← pow_add, Nat.add_sub_of_le hc'_le]
          have hM0'_split : M0' = u3' * (M0' / u3') := (Nat.mul_div_cancel' hu3'_d).symm
          have hprod_eq : q ^ c * M0' = (q ^ c' * u3') * (q ^ (c - c') * (M0' / u3')) := by
            conv_lhs => rw [hqc_split, hM0'_split]
            ring
          rw [hprod_eq, Nat.mul_div_cancel_left _ (by positivity)]
        have hcop_q_div : Nat.Coprime (q ^ (c - c')) (M0' / u3') :=
          (hq_pr.coprime_iff_not_dvd.mpr fun hd =>
            hM0'_nd (dvd_trans hd (Nat.div_dvd_of_dvd hu3'_d))).pow_left (c - c')
        rw [hH_split, hdiv_eq, oneConvChi_mul_of_coprime hd hcop_q_div]
        ring
      -- Collapse the 6-fold sum
      have hfactor :
          (∑ a' ∈ Finset.range (a + 1), ∑ u1' ∈ w1'.divisors,
            ∑ b' ∈ Finset.range (b + 1), ∑ u2' ∈ w2'.divisors,
              ∑ c' ∈ Finset.range (c + 1), ∑ u3' ∈ M0'.divisors,
                normConvH d (q ^ a' * u1') (q ^ b' * u2') (q ^ c' * u3') *
                  oneConvChi d ((q ^ c * M0') / (q ^ c' * u3'))) =
          (∑ a' ∈ Finset.range (a + 1), ∑ b' ∈ Finset.range (b + 1),
            ∑ c' ∈ Finset.range (c + 1),
              locConvHP d q a' b' c' * oneConvChi d (q ^ (c - c'))) *
          (∑ u1' ∈ w1'.divisors, ∑ u2' ∈ w2'.divisors, ∑ u3' ∈ M0'.divisors,
            normConvH d u1' u2' u3' * oneConvChi d (M0' / u3')) := by
        have h1 : ∀ a' ∈ Finset.range (a + 1),
            (∑ u1' ∈ w1'.divisors, ∑ b' ∈ Finset.range (b + 1), ∑ u2' ∈ w2'.divisors,
              ∑ c' ∈ Finset.range (c + 1), ∑ u3' ∈ M0'.divisors,
                normConvH d (q ^ a' * u1') (q ^ b' * u2') (q ^ c' * u3') *
                  oneConvChi d ((q ^ c * M0') / (q ^ c' * u3'))) =
            (∑ b' ∈ Finset.range (b + 1), ∑ c' ∈ Finset.range (c + 1),
              locConvHP d q a' b' c' * oneConvChi d (q ^ (c - c'))) *
            (∑ u1' ∈ w1'.divisors, ∑ u2' ∈ w2'.divisors, ∑ u3' ∈ M0'.divisors,
              normConvH d u1' u2' u3' * oneConvChi d (M0' / u3')) := by
          intro a' ha'
          have h2 : ∀ u1' ∈ w1'.divisors,
              (∑ b' ∈ Finset.range (b + 1), ∑ u2' ∈ w2'.divisors,
                ∑ c' ∈ Finset.range (c + 1), ∑ u3' ∈ M0'.divisors,
                  normConvH d (q ^ a' * u1') (q ^ b' * u2') (q ^ c' * u3') *
                    oneConvChi d ((q ^ c * M0') / (q ^ c' * u3'))) =
              (∑ b' ∈ Finset.range (b + 1), ∑ c' ∈ Finset.range (c + 1),
                locConvHP d q a' b' c' * oneConvChi d (q ^ (c - c'))) *
              (∑ u2' ∈ w2'.divisors, ∑ u3' ∈ M0'.divisors,
                normConvH d u1' u2' u3' * oneConvChi d (M0' / u3')) := by
            intro u1' hu1'
            have h3 : ∀ b' ∈ Finset.range (b + 1),
                (∑ u2' ∈ w2'.divisors, ∑ c' ∈ Finset.range (c + 1), ∑ u3' ∈ M0'.divisors,
                  normConvH d (q ^ a' * u1') (q ^ b' * u2') (q ^ c' * u3') *
                    oneConvChi d ((q ^ c * M0') / (q ^ c' * u3'))) =
                (∑ c' ∈ Finset.range (c + 1),
                  locConvHP d q a' b' c' * oneConvChi d (q ^ (c - c'))) *
                (∑ u2' ∈ w2'.divisors, ∑ u3' ∈ M0'.divisors,
                  normConvH d u1' u2' u3' * oneConvChi d (M0' / u3')) := by
              intro b' hb'
              have h4 : ∀ u2' ∈ w2'.divisors,
                  (∑ c' ∈ Finset.range (c + 1), ∑ u3' ∈ M0'.divisors,
                    normConvH d (q ^ a' * u1') (q ^ b' * u2') (q ^ c' * u3') *
                      oneConvChi d ((q ^ c * M0') / (q ^ c' * u3'))) =
                  (∑ c' ∈ Finset.range (c + 1),
                    locConvHP d q a' b' c' * oneConvChi d (q ^ (c - c'))) *
                  (∑ u3' ∈ M0'.divisors, normConvH d u1' u2' u3' * oneConvChi d (M0' / u3')) := by
                intro u2' hu2'
                rw [Finset.sum_mul_sum]
                refine Finset.sum_congr rfl fun c' hc' => ?_
                exact Finset.sum_congr rfl fun u3' hu3' =>
                  hterm a' ha' u1' hu1' b' hb' u2' hu2' c' hc' u3' hu3'
              rw [Finset.sum_congr rfl h4, ← Finset.mul_sum]
            rw [Finset.sum_congr rfl h3, ← Finset.sum_mul]
          rw [Finset.sum_congr rfl h2, ← Finset.mul_sum]
        rw [Finset.sum_congr rfl h1, ← Finset.sum_mul]
      rw [hfactor, sum_locConvHP_mul_oneConvChi hd hq_pr a b c,
        ih hS' hw1'_pos hw2'_pos hM0'_pos hprod'_sub, Finset.prod_cons]
      congr 1
      refine Finset.prod_congr rfl fun p hpS' => ?_
      have hpq : p ≠ q := fun heq => hq (heq ▸ hpS')
      rw [hw1_fac p hpq, hw2_fac p hpq, hM0_fac p hpq]
  rw [normSieveWeight_eq_prod_locWeightP d
      (fun p hp => (Nat.mem_primeFactors.mp hp).1) hw1 hw2 hM0 (Subset.refl _),
    hmain (w1 * w2 * M0).primeFactors (fun p hp => (Nat.mem_primeFactors.mp hp).1)
      hw1 hw2 hM0 (Subset.refl _)]

/-! ### Section 2: Local `s = 3/4` Summability, Exact `s = 1` Euler Factor, and Box Approximation -/

private lemma abs_locWeightP_le {d : ℤ} (hd : d ≠ 0) {p : ℕ} (hp : p.Prime) (a b c : ℕ) :
    |locWeightP d p a b c| ≤ (16 * d.natAbs : ℝ) := by
  have hd_pos : (1 : ℝ) ≤ (d.natAbs : ℝ) := by exact_mod_cast (Int.natAbs_pos.mpr hd)
  obtain ⟨hlo, _, _⟩ := deltaBase_bounds d hp
  have hdel_pos : 0 < deltaBase d p := lt_of_lt_of_le (by norm_num) hlo
  have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have h1mp : |1 - (p : ℝ)⁻¹| ≤ 1 := by
    have h1 : (0 : ℝ) ≤ (p : ℝ)⁻¹ := inv_nonneg.mpr hp_pos.le
    have h2 : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    rw [abs_of_nonneg (by linarith)]; linarith
  have h1mp2 : |1 - ((p : ℝ) ^ 2)⁻¹| ≤ 1 := by
    have h1 : (0 : ℝ) ≤ ((p : ℝ) ^ 2)⁻¹ := by positivity
    have h2 : ((p : ℝ) ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
    rw [abs_of_nonneg (by linarith)]; linarith
  unfold locWeightP
  split_ifs with h0 h1 h2
  · rw [abs_one]; linarith
  · rw [abs_div, abs_mul, abs_of_pos hdel_pos]
    have hnum : |1 - (p : ℝ)⁻¹| * |1 - ((p : ℝ) ^ 2)⁻¹| ≤ 1 :=
      calc |1 - (p : ℝ)⁻¹| * |1 - ((p : ℝ) ^ 2)⁻¹| ≤ 1 * 1 :=
            mul_le_mul h1mp h1mp2 (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    calc |1 - (p : ℝ)⁻¹| * |1 - ((p : ℝ) ^ 2)⁻¹| / deltaBase d p
        ≤ 1 / (3 / 8 : ℝ) := div_le_div₀ zero_le_one hnum (by norm_num) hlo
      _ ≤ (16 * d.natAbs : ℝ) := by linarith
  · rw [abs_div, abs_mul, abs_of_pos hdel_pos]
    have hnu1 : (nuMod d (p ^ c) : ℝ) ≤ (4 * d.natAbs : ℝ) := by
      exact_mod_cast nuMod_prime_pow_le hd hp c
    have hnu2 : (nuMod d (p ^ (c + 1)) : ℝ) / (p : ℝ) ^ 2 ≤ (4 * d.natAbs : ℝ) := by
      have htop : (nuMod d (p ^ (c + 1)) : ℝ) ≤ (4 * d.natAbs : ℝ) := by
        exact_mod_cast nuMod_prime_pow_le hd hp (c + 1)
      calc (nuMod d (p ^ (c + 1)) : ℝ) / (p : ℝ) ^ 2
          ≤ (4 * d.natAbs : ℝ) / 1 :=
            div_le_div₀ (by positivity) htop zero_lt_one (by nlinarith)
        _ = (4 * d.natAbs : ℝ) := div_one _
    have hdiff : |(nuMod d (p ^ c) : ℝ) - (nuMod d (p ^ (c + 1)) : ℝ) / (p : ℝ) ^ 2| ≤
        (4 * d.natAbs : ℝ) := by
      rw [abs_le]
      have hnn1 : (0 : ℝ) ≤ (nuMod d (p ^ c) : ℝ) := Nat.cast_nonneg _
      have hnn2 : (0 : ℝ) ≤ (nuMod d (p ^ (c + 1)) : ℝ) / (p : ℝ) ^ 2 := by positivity
      constructor <;> linarith
    have hnum : |1 - (p : ℝ)⁻¹| *
        |(nuMod d (p ^ c) : ℝ) - (nuMod d (p ^ (c + 1)) : ℝ) / (p : ℝ) ^ 2| ≤
        (4 * d.natAbs : ℝ) := by
      calc |1 - (p : ℝ)⁻¹| *
            |(nuMod d (p ^ c) : ℝ) - (nuMod d (p ^ (c + 1)) : ℝ) / (p : ℝ) ^ 2|
          ≤ 1 * (4 * d.natAbs : ℝ) :=
            mul_le_mul h1mp hdiff (abs_nonneg _) zero_le_one
        _ = (4 * d.natAbs : ℝ) := one_mul _
    calc |1 - (p : ℝ)⁻¹| *
          |(nuMod d (p ^ c) : ℝ) - (nuMod d (p ^ (c + 1)) : ℝ) / (p : ℝ) ^ 2| / deltaBase d p
        ≤ (4 * d.natAbs : ℝ) / (3 / 8 : ℝ) :=
          div_le_div₀ (by positivity) hnum (by norm_num) hlo
      _ ≤ (16 * d.natAbs : ℝ) := by linarith
  · rw [abs_zero]; positivity

private lemma abs_locDiffAB_le {d : ℤ} (hd : d ≠ 0) {p : ℕ} (hp : p.Prime) (a b c : ℕ) :
    |locDiffAB d p a b c| ≤ (64 * d.natAbs : ℝ) := by
  unfold locDiffAB
  have h0 := abs_locWeightP_le hd hp a b c
  have h1 : |if 1 ≤ a then locWeightP d p (a - 1) b c else 0| ≤ (16 * d.natAbs : ℝ) := by
    split_ifs
    · exact abs_locWeightP_le hd hp (a - 1) b c
    · rw [abs_zero]; positivity
  have h2 : |if 1 ≤ b then locWeightP d p a (b - 1) c else 0| ≤ (16 * d.natAbs : ℝ) := by
    split_ifs
    · exact abs_locWeightP_le hd hp a (b - 1) c
    · rw [abs_zero]; positivity
  have h3 : |if 1 ≤ a ∧ 1 ≤ b then locWeightP d p (a - 1) (b - 1) c else 0| ≤
      (16 * d.natAbs : ℝ) := by
    split_ifs
    · exact abs_locWeightP_le hd hp (a - 1) (b - 1) c
    · rw [abs_zero]; positivity
  have htri1 := abs_add_le
    (locWeightP d p a b c - (if 1 ≤ a then locWeightP d p (a - 1) b c else 0) -
      (if 1 ≤ b then locWeightP d p a (b - 1) c else 0))
    (if 1 ≤ a ∧ 1 ≤ b then locWeightP d p (a - 1) (b - 1) c else 0)
  have htri2 := abs_sub
    (locWeightP d p a b c - (if 1 ≤ a then locWeightP d p (a - 1) b c else 0))
    (if 1 ≤ b then locWeightP d p a (b - 1) c else 0)
  have htri3 := abs_sub (locWeightP d p a b c)
    (if 1 ≤ a then locWeightP d p (a - 1) b c else 0)
  linarith

private lemma abs_locConvHP_le {d : ℤ} (hd : d ≠ 0) {p : ℕ} (hp : p.Prime) (a b c : ℕ) :
    |locConvHP d p a b c| ≤ (256 * d.natAbs : ℝ) := by
  unfold locConvHP
  have hchi : |chiReal d p| ≤ 1 := abs_chiReal_le_one d p
  have h1chi : |1 + chiReal d p| ≤ 2 := by
    have := abs_add_le (1 : ℝ) (chiReal d p)
    rw [abs_one] at this; linarith
  have h0 := abs_locDiffAB_le hd hp a b c
  have h1 : |if 1 ≤ c then (1 + chiReal d p) * locDiffAB d p a b (c - 1) else 0| ≤
      (128 * d.natAbs : ℝ) := by
    split_ifs
    · rw [abs_mul]
      calc |1 + chiReal d p| * |locDiffAB d p a b (c - 1)|
          ≤ 2 * (64 * d.natAbs : ℝ) :=
            mul_le_mul h1chi (abs_locDiffAB_le hd hp a b (c - 1)) (abs_nonneg _) (by norm_num)
        _ = (128 * d.natAbs : ℝ) := by ring
    · rw [abs_zero]; positivity
  have h2 : |if 2 ≤ c then chiReal d p * locDiffAB d p a b (c - 2) else 0| ≤
      (64 * d.natAbs : ℝ) := by
    split_ifs
    · rw [abs_mul]
      calc |chiReal d p| * |locDiffAB d p a b (c - 2)|
          ≤ 1 * (64 * d.natAbs : ℝ) :=
            mul_le_mul hchi (abs_locDiffAB_le hd hp a b (c - 2)) (abs_nonneg _) zero_le_one
        _ = (64 * d.natAbs : ℝ) := one_mul _
    · rw [abs_zero]; positivity
  have htri1 := abs_add_le
    (locDiffAB d p a b c - (if 1 ≤ c then (1 + chiReal d p) * locDiffAB d p a b (c - 1) else 0))
    (if 2 ≤ c then chiReal d p * locDiffAB d p a b (c - 2) else 0)
  have htri2 := abs_sub (locDiffAB d p a b c)
    (if 1 ≤ c then (1 + chiReal d p) * locDiffAB d p a b (c - 1) else 0)
  linarith

private lemma locWeightP_unram_c {d : ℤ} (hd : d ≠ 0) {p : ℕ} (hp : p.Prime)
    (hcop : Nat.Coprime p (4 * d.natAbs)) (a b : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    locWeightP d p a b k =
      if a = 0 ∧ b = 0 then
        ((1 - (p : ℝ)⁻¹) * (1 + chiReal d p) * (1 - ((p : ℝ) ^ 2)⁻¹)) / deltaBase d p
      else 0 := by
  unfold locWeightP
  rw [if_neg (by omega : ¬ (a = 0 ∧ b = 0 ∧ k = 0)),
    if_neg (by omega : ¬ ((1 ≤ a ∧ b = 0 ∧ k = 0) ∨ (a = 0 ∧ 1 ≤ b ∧ k = 0)))]
  by_cases hab : a = 0 ∧ b = 0
  · rw [if_pos ⟨hab.1, hab.2, hk⟩, if_pos hab,
      nuMod_prime_pow_eq_one_add_chiReal hd hp hcop hk,
      nuMod_prime_pow_eq_one_add_chiReal hd hp hcop (by omega : 1 ≤ k + 1)]
    congr 1; ring
  · rw [if_neg (fun h => hab ⟨h.1, h.2.1⟩), if_neg hab]

private lemma locConvHP_eq_zero_of_three_le_coprime {d : ℤ} (hd : d ≠ 0) {p : ℕ} (hp : p.Prime)
    (hcop : Nat.Coprime p (4 * d.natAbs)) (a b : ℕ) {c : ℕ} (hc : 3 ≤ c) :
    locConvHP d p a b c = 0 := by
  have hw_eq : ∀ (x y k : ℕ), 1 ≤ k → locWeightP d p x y k = locWeightP d p x y 1 := by
    intro x y k hk
    rw [locWeightP_unram_c hd hp hcop x y hk, locWeightP_unram_c hd hp hcop x y le_rfl]
  have hd_eq : ∀ k : ℕ, 1 ≤ k → locDiffAB d p a b k = locDiffAB d p a b 1 := by
    intro k hk
    unfold locDiffAB
    by_cases ha1 : 1 ≤ a <;> by_cases hb1 : 1 ≤ b <;>
      simp [ha1, hb1, hw_eq _ _ k hk]
  unfold locConvHP
  rw [if_pos (by omega : 1 ≤ c), if_pos (by omega : 2 ≤ c),
    hd_eq c (by omega), hd_eq (c - 1) (by omega), hd_eq (c - 2) (by omega)]
  ring

private lemma abs_locWeightP_ratio_sub_one_le (d : ℤ) {p : ℕ} (hp : p.Prime) :
    |((1 - (p : ℝ)⁻¹) * (1 - ((p : ℝ) ^ 2)⁻¹)) / deltaBase d p - 1| ≤ 8 / (p : ℝ) := by
  obtain ⟨hlo, _, _⟩ := deltaBase_bounds d hp
  have hdel_pos : 0 < deltaBase d p := lt_of_lt_of_le (by norm_num) hlo
  have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hnu_le : (nuMod d p : ℝ) ≤ 2 := by exact_mod_cast nuMod_prime_le_two d hp
  have hnu_nn : (0 : ℝ) ≤ (nuMod d p : ℝ) := Nat.cast_nonneg _
  have hnum_eq :
      (1 - (p : ℝ)⁻¹) * (1 - ((p : ℝ) ^ 2)⁻¹) - deltaBase d p =
        (1 - (p : ℝ)⁻¹) * (-(p : ℝ)⁻¹ + (nuMod d p : ℝ) / (p : ℝ) ^ 2) := by
    unfold deltaBase
    field_simp [hp_pos.ne']
    ring
  rw [div_sub_one hdel_pos.ne', hnum_eq, abs_div, abs_mul, abs_of_pos hdel_pos]
  have h1mp : |1 - (p : ℝ)⁻¹| ≤ 1 := by
    have h1 : (0 : ℝ) ≤ (p : ℝ)⁻¹ := inv_nonneg.mpr hp_pos.le
    have h2 : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    rw [abs_of_nonneg (by linarith)]; linarith
  have hrem : |-(p : ℝ)⁻¹ + (nuMod d p : ℝ) / (p : ℝ) ^ 2| ≤ 2 / (p : ℝ) := by
    have hdiv_le : (nuMod d p : ℝ) / (p : ℝ) ^ 2 ≤ 1 / (p : ℝ) := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hp_pos) hp_pos]
      nlinarith
    have hdiv_nn : (0 : ℝ) ≤ (nuMod d p : ℝ) / (p : ℝ) ^ 2 := by positivity
    have hinv_eq : (p : ℝ)⁻¹ = 1 / (p : ℝ) := (one_div (p : ℝ)).symm
    have htwo_eq : 2 / (p : ℝ) = 2 * (1 / (p : ℝ)) := by ring
    rw [hinv_eq, htwo_eq, abs_le]
    have hinv_nn : (0 : ℝ) ≤ 1 / (p : ℝ) := by positivity
    constructor <;> linarith
  have hprod : |1 - (p : ℝ)⁻¹| * |-(p : ℝ)⁻¹ + (nuMod d p : ℝ) / (p : ℝ) ^ 2| ≤ 2 / (p : ℝ) :=
    calc |1 - (p : ℝ)⁻¹| * |-(p : ℝ)⁻¹ + (nuMod d p : ℝ) / (p : ℝ) ^ 2|
        ≤ 1 * (2 / (p : ℝ)) := mul_le_mul h1mp hrem (abs_nonneg _) zero_le_one
      _ = 2 / (p : ℝ) := one_mul _
  calc |1 - (p : ℝ)⁻¹| * |-(p : ℝ)⁻¹ + (nuMod d p : ℝ) / (p : ℝ) ^ 2| / deltaBase d p
      ≤ (2 / (p : ℝ)) / (3 / 8 : ℝ) := div_le_div₀ (by positivity) hprod (by norm_num) hlo
    _ ≤ 8 / (p : ℝ) := by
      rw [show (2 / (p : ℝ)) / (3 / 8 : ℝ) = (16 / 3 : ℝ) / (p : ℝ) by ring]
      exact div_le_div_of_nonneg_right (by norm_num) hp_pos.le

private lemma abs_locConvHP_unram_wt1_le {d : ℤ} (hd : d ≠ 0) {p : ℕ} (hp : p.Prime)
    (hcop : Nat.Coprime p (4 * d.natAbs)) {a b c : ℕ} (hwt : a + b + c = 1) :
    |locConvHP d p a b c| ≤ 16 / (p : ℝ) := by
  have hrat := abs_locWeightP_ratio_sub_one_le d hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  rcases (show (a = 1 ∧ b = 0 ∧ c = 0) ∨ (a = 0 ∧ b = 1 ∧ c = 0) ∨ (a = 0 ∧ b = 0 ∧ c = 1)
      by omega) with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · have heq : locConvHP d p 1 0 0 =
        ((1 - (p : ℝ)⁻¹) * (1 - ((p : ℝ) ^ 2)⁻¹)) / deltaBase d p - 1 := by
      unfold locConvHP locDiffAB locWeightP; simp
    rw [heq]
    exact le_trans hrat (div_le_div_of_nonneg_right (by norm_num) hp_pos.le)
  · have heq : locConvHP d p 0 1 0 =
        ((1 - (p : ℝ)⁻¹) * (1 - ((p : ℝ) ^ 2)⁻¹)) / deltaBase d p - 1 := by
      unfold locConvHP locDiffAB locWeightP; simp
    rw [heq]
    exact le_trans hrat (div_le_div_of_nonneg_right (by norm_num) hp_pos.le)
  · have heq : locConvHP d p 0 0 1 =
        (1 + chiReal d p) *
          (((1 - (p : ℝ)⁻¹) * (1 - ((p : ℝ) ^ 2)⁻¹)) / deltaBase d p - 1) := by
      unfold locConvHP locDiffAB
      simp only [show ¬ (1 ≤ 0) by omega, ↓reduceIte, sub_zero, add_zero, le_rfl,
        show ¬ (2 ≤ 1) by omega, Nat.sub_self]
      rw [locWeightP_unram_c hd hp hcop 0 0 le_rfl, if_pos ⟨rfl, rfl⟩]
      unfold locWeightP; simp; ring
    rw [heq, abs_mul]
    have h1chi : |1 + chiReal d p| ≤ 2 := by
      have := abs_add_le (1 : ℝ) (chiReal d p)
      have hc := abs_chiReal_le_one d p
      rw [abs_one] at this; linarith
    calc |1 + chiReal d p| *
          |((1 - (p : ℝ)⁻¹) * (1 - ((p : ℝ) ^ 2)⁻¹)) / deltaBase d p - 1|
        ≤ 2 * (8 / (p : ℝ)) := mul_le_mul h1chi hrat (abs_nonneg _) (by norm_num)
      _ = 16 / (p : ℝ) := by ring

private lemma abs_locConvHP_unram_le {d : ℤ} (hd : d ≠ 0) {p : ℕ} (hp : p.Prime)
    (hcop : Nat.Coprime p (4 * d.natAbs)) (a b c : ℕ) :
    |locConvHP d p a b c| ≤ 128 := by
  obtain ⟨hlo, _, _⟩ := deltaBase_bounds d hp
  have hdel_pos : 0 < deltaBase d p := lt_of_lt_of_le (by norm_num) hlo
  have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have h1mp : |1 - (p : ℝ)⁻¹| ≤ 1 := by
    have h1 : (0 : ℝ) ≤ (p : ℝ)⁻¹ := inv_nonneg.mpr hp_pos.le
    have h2 : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    rw [abs_of_nonneg (by linarith)]; linarith
  have h1mp2 : |1 - ((p : ℝ) ^ 2)⁻¹| ≤ 1 := by
    have h1 : (0 : ℝ) ≤ ((p : ℝ) ^ 2)⁻¹ := by positivity
    have h2 : ((p : ℝ) ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
    rw [abs_of_nonneg (by linarith)]; linarith
  have hchi : |chiReal d p| ≤ 1 := abs_chiReal_le_one d p
  have h1chi : |1 + chiReal d p| ≤ 2 := by
    have := abs_add_le (1 : ℝ) (chiReal d p); rw [abs_one] at this; linarith
  have hw : ∀ x y k : ℕ, |locWeightP d p x y k| ≤ 8 := by
    intro x y k
    by_cases hk : 1 ≤ k
    · rw [locWeightP_unram_c hd hp hcop x y hk]
      split_ifs
      · rw [abs_div, abs_mul, abs_mul, abs_of_pos hdel_pos]
        have htop : |1 - (p : ℝ)⁻¹| * |1 + chiReal d p| * |1 - ((p : ℝ) ^ 2)⁻¹| ≤ 2 := by
          have : |1 - (p : ℝ)⁻¹| * |1 + chiReal d p| ≤ 2 := by
            calc |1 - (p : ℝ)⁻¹| * |1 + chiReal d p| ≤ 1 * 2 :=
                  mul_le_mul h1mp h1chi (abs_nonneg _) zero_le_one
              _ = 2 := one_mul 2
          calc |1 - (p : ℝ)⁻¹| * |1 + chiReal d p| * |1 - ((p : ℝ) ^ 2)⁻¹|
              ≤ 2 * 1 := mul_le_mul this h1mp2 (abs_nonneg _) (by norm_num)
            _ = 2 := mul_one 2
        calc |1 - (p : ℝ)⁻¹| * |1 + chiReal d p| * |1 - ((p : ℝ) ^ 2)⁻¹| / deltaBase d p
            ≤ 2 / (3 / 8 : ℝ) := div_le_div₀ (by norm_num) htop (by norm_num) hlo
          _ ≤ 8 := by norm_num
      · rw [abs_zero]; norm_num
    · have hk0 : k = 0 := by omega
      subst hk0
      unfold locWeightP
      split_ifs with h0 h1 h2
      · rw [abs_one]; norm_num
      · rw [abs_div, abs_mul, abs_of_pos hdel_pos]
        have htop : |1 - (p : ℝ)⁻¹| * |1 - ((p : ℝ) ^ 2)⁻¹| ≤ 1 := by
          calc |1 - (p : ℝ)⁻¹| * |1 - ((p : ℝ) ^ 2)⁻¹| ≤ 1 * 1 :=
                mul_le_mul h1mp h1mp2 (abs_nonneg _) zero_le_one
            _ = 1 := one_mul 1
        calc |1 - (p : ℝ)⁻¹| * |1 - ((p : ℝ) ^ 2)⁻¹| / deltaBase d p
            ≤ 1 / (3 / 8 : ℝ) := div_le_div₀ zero_le_one htop (by norm_num) hlo
          _ ≤ 8 := by norm_num
      · omega
      · rw [abs_zero]; norm_num
  have hd_ab : ∀ k : ℕ, |locDiffAB d p a b k| ≤ 32 := by
    intro k
    unfold locDiffAB
    have h0 := hw a b k
    have h1 : |if 1 ≤ a then locWeightP d p (a - 1) b k else 0| ≤ 8 := by
      split_ifs <;> [exact hw _ _ _; (rw [abs_zero]; norm_num)]
    have h2 : |if 1 ≤ b then locWeightP d p a (b - 1) k else 0| ≤ 8 := by
      split_ifs <;> [exact hw _ _ _; (rw [abs_zero]; norm_num)]
    have h3 : |if 1 ≤ a ∧ 1 ≤ b then locWeightP d p (a - 1) (b - 1) k else 0| ≤ 8 := by
      split_ifs <;> [exact hw _ _ _; (rw [abs_zero]; norm_num)]
    have t1 := abs_add_le
      (locWeightP d p a b k - (if 1 ≤ a then locWeightP d p (a - 1) b k else 0) -
        (if 1 ≤ b then locWeightP d p a (b - 1) k else 0))
      (if 1 ≤ a ∧ 1 ≤ b then locWeightP d p (a - 1) (b - 1) k else 0)
    have t2 := abs_sub
      (locWeightP d p a b k - (if 1 ≤ a then locWeightP d p (a - 1) b k else 0))
      (if 1 ≤ b then locWeightP d p a (b - 1) k else 0)
    have t3 := abs_sub (locWeightP d p a b k)
      (if 1 ≤ a then locWeightP d p (a - 1) b k else 0)
    linarith
  unfold locConvHP
  have m0 := hd_ab c
  have m1 : |if 1 ≤ c then (1 + chiReal d p) * locDiffAB d p a b (c - 1) else 0| ≤ 64 := by
    split_ifs
    · rw [abs_mul]
      calc |1 + chiReal d p| * |locDiffAB d p a b (c - 1)| ≤ 2 * 32 :=
            mul_le_mul h1chi (hd_ab (c - 1)) (abs_nonneg _) (by norm_num)
        _ = 64 := by norm_num
    · rw [abs_zero]; norm_num
  have m2 : |if 2 ≤ c then chiReal d p * locDiffAB d p a b (c - 2) else 0| ≤ 32 := by
    split_ifs
    · rw [abs_mul]
      calc |chiReal d p| * |locDiffAB d p a b (c - 2)| ≤ 1 * 32 :=
            mul_le_mul hchi (hd_ab (c - 2)) (abs_nonneg _) zero_le_one
        _ = 32 := one_mul 32
    · rw [abs_zero]; norm_num
  have t1 := abs_add_le
    (locDiffAB d p a b c - (if 1 ≤ c then (1 + chiReal d p) * locDiffAB d p a b (c - 1) else 0))
    (if 2 ≤ c then chiReal d p * locDiffAB d p a b (c - 2) else 0)
  have t2 := abs_sub (locDiffAB d p a b c)
    (if 1 ≤ c then (1 + chiReal d p) * locDiffAB d p a b (c - 1) else 0)
  linarith

/-- Truncated local `s = 3/4` absolute Dirichlet factor. -/
private def locAbsPartial34 (d : ℤ) (p K : ℕ) : ℝ :=
  ∑ a ∈ Finset.range 2, ∑ b ∈ Finset.range 2, ∑ c ∈ Finset.range (K + 1),
    |locConvHP d p a b c| / (((p : ℝ) ^ (a + b + c)) ^ (3 / 4 : ℝ))

private lemma locAbsPartial34_bounds {d : ℤ} (hd : d ≠ 0) {p : ℕ} (hp : p.Prime) (K : ℕ) :
    let Bram : ℝ := 1 + (1024 * d.natAbs : ℝ) / (1 - (2 : ℝ) ^ (-(3 / 4 : ℝ)))
    1 ≤ locAbsPartial34 d p K ∧
      locAbsPartial34 d p K ≤
        if p ∣ 4 * d.natAbs then Bram else 1 + 1072 / (p : ℝ) ^ (3 / 2 : ℝ) := by
  intro Bram
  have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by linarith
  have h1_le : 1 ≤ locAbsPartial34 d p K := by
    unfold locAbsPartial34
    have h0a : (0 : ℕ) ∈ Finset.range 2 := by simp
    have h0c : (0 : ℕ) ∈ Finset.range (K + 1) := by simp
    have hc_le : (1 : ℝ) ≤ ∑ c ∈ Finset.range (K + 1),
        |locConvHP d p 0 0 c| / (((p : ℝ) ^ (0 + 0 + c)) ^ (3 / 4 : ℝ)) := by
      have h000 : (1 : ℝ) = |locConvHP d p 0 0 0| / (((p : ℝ) ^ (0 + 0 + 0)) ^ (3 / 4 : ℝ)) := by
        rw [locConvHP_zero]; simp
      rw [h000]
      exact Finset.single_le_sum
        (f := fun c => |locConvHP d p 0 0 c| / (((p : ℝ) ^ (0 + 0 + c)) ^ (3 / 4 : ℝ)))
        (fun _ _ => by positivity) h0c
    have hb_le : (∑ c ∈ Finset.range (K + 1),
        |locConvHP d p 0 0 c| / (((p : ℝ) ^ (0 + 0 + c)) ^ (3 / 4 : ℝ))) ≤
        ∑ b ∈ Finset.range 2, ∑ c ∈ Finset.range (K + 1),
          |locConvHP d p 0 b c| / (((p : ℝ) ^ (0 + b + c)) ^ (3 / 4 : ℝ)) :=
      Finset.single_le_sum
        (f := fun b => ∑ c ∈ Finset.range (K + 1),
          |locConvHP d p 0 b c| / (((p : ℝ) ^ (0 + b + c)) ^ (3 / 4 : ℝ)))
        (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) h0a
    have ha_le : (∑ b ∈ Finset.range 2, ∑ c ∈ Finset.range (K + 1),
        |locConvHP d p 0 b c| / (((p : ℝ) ^ (0 + b + c)) ^ (3 / 4 : ℝ))) ≤
        ∑ a ∈ Finset.range 2, ∑ b ∈ Finset.range 2, ∑ c ∈ Finset.range (K + 1),
          |locConvHP d p a b c| / (((p : ℝ) ^ (a + b + c)) ^ (3 / 4 : ℝ)) :=
      Finset.single_le_sum
        (f := fun a => ∑ b ∈ Finset.range 2, ∑ c ∈ Finset.range (K + 1),
          |locConvHP d p a b c| / (((p : ℝ) ^ (a + b + c)) ^ (3 / 4 : ℝ)))
        (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) h0a
    exact le_trans hc_le (le_trans hb_le ha_le)
  refine ⟨h1_le, ?_⟩
  by_cases hdvd : p ∣ 4 * d.natAbs
  · rw [if_pos hdvd]
    let r : ℝ := (2 : ℝ) ^ (-(3 / 4 : ℝ))
    have hr_nn : 0 ≤ r := by dsimp [r]; positivity
    have hr_lt1 : r < 1 := by
      dsimp [r]; exact Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)
    have h1mr_pos : 0 < 1 - r := by linarith
    have hgeom : ∑ c ∈ Finset.range (K + 1), r ^ c ≤ 1 / (1 - r) := by
      have hsum : (1 - r) * ∑ c ∈ Finset.range (K + 1), r ^ c = 1 - r ^ (K + 1) := by
        rw [mul_comm, geom_sum_mul_neg]
      rw [le_div_iff₀ h1mr_pos, mul_comm, hsum]
      have : 0 ≤ r ^ (K + 1) := pow_nonneg hr_nn _
      linarith
    have hterm_ram : ∀ a b c : ℕ,
        |locConvHP d p a b c| / (((p : ℝ) ^ (a + b + c)) ^ (3 / 4 : ℝ)) ≤
          (256 * d.natAbs : ℝ) * r ^ c := by
      intro a b c
      have hden_ge : (2 : ℝ) ^ ((3 / 4 : ℝ) * (c : ℝ)) ≤
          ((p : ℝ) ^ (a + b + c)) ^ (3 / 4 : ℝ) := by
        have h1 : (2 : ℝ) ^ c ≤ (p : ℝ) ^ (a + b + c) :=
          le_trans (pow_le_pow_left₀ zero_le_two hp_ge2 c)
            (pow_le_pow_right₀ hp_ge1 (by omega : c ≤ a + b + c))
        calc (2 : ℝ) ^ ((3 / 4 : ℝ) * (c : ℝ))
            = ((2 : ℝ) ^ c) ^ (3 / 4 : ℝ) := by
              rw [← Real.rpow_natCast (2 : ℝ) c, ← Real.rpow_mul zero_le_two, mul_comm]
          _ ≤ ((p : ℝ) ^ (a + b + c)) ^ (3 / 4 : ℝ) :=
              Real.rpow_le_rpow (by positivity) h1 (by norm_num)
      have hinv_eq : ((2 : ℝ) ^ ((3 / 4 : ℝ) * (c : ℝ)))⁻¹ = r ^ c := by
        dsimp [r]
        rw [← Real.rpow_natCast _ c, ← Real.rpow_mul zero_le_two, ← Real.rpow_neg zero_le_two]
        congr 1; ring
      calc |locConvHP d p a b c| / (((p : ℝ) ^ (a + b + c)) ^ (3 / 4 : ℝ))
          ≤ (256 * d.natAbs : ℝ) / ((2 : ℝ) ^ ((3 / 4 : ℝ) * (c : ℝ))) :=
            div_le_div₀ (by positivity) (abs_locConvHP_le hd hp a b c) (by positivity) hden_ge
        _ = (256 * d.natAbs : ℝ) * r ^ c := by rw [div_eq_mul_inv, hinv_eq]
    have hsum_c : ∀ a b : ℕ,
        ∑ c ∈ Finset.range (K + 1),
          |locConvHP d p a b c| / (((p : ℝ) ^ (a + b + c)) ^ (3 / 4 : ℝ)) ≤
        (256 * d.natAbs : ℝ) / (1 - r) := by
      intro a b
      calc ∑ c ∈ Finset.range (K + 1),
              |locConvHP d p a b c| / (((p : ℝ) ^ (a + b + c)) ^ (3 / 4 : ℝ))
          ≤ ∑ c ∈ Finset.range (K + 1), (256 * d.natAbs : ℝ) * r ^ c :=
            Finset.sum_le_sum fun c _ => hterm_ram a b c
        _ = (256 * d.natAbs : ℝ) * ∑ c ∈ Finset.range (K + 1), r ^ c :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ (256 * d.natAbs : ℝ) * (1 / (1 - r)) :=
            mul_le_mul_of_nonneg_left hgeom (by positivity)
        _ = (256 * d.natAbs : ℝ) / (1 - r) := by ring
    unfold locAbsPartial34
    have hr2 : Finset.range 2 = {0, 1} := by decide
    rw [hr2]
    simp only [Finset.sum_insert (by decide : (0 : ℕ) ∉ ({1} : Finset ℕ)), Finset.sum_singleton]
    have h00 := hsum_c 0 0
    have h01 := hsum_c 0 1
    have h10 := hsum_c 1 0
    have h11 := hsum_c 1 1
    dsimp [Bram, r] at *
    have : 4 * ((256 * d.natAbs : ℝ) / (1 - (2 : ℝ) ^ (-(3 / 4 : ℝ)))) =
        (1024 * d.natAbs : ℝ) / (1 - (2 : ℝ) ^ (-(3 / 4 : ℝ))) := by ring
    linarith
  · rw [if_neg hdvd]
    have hcop : Nat.Coprime p (4 * d.natAbs) := hp.coprime_iff_not_dvd.mpr hdvd
    -- Extend or truncate c to Finset.range 3 since terms for c ≥ 3 vanish
    have hle_3 : locAbsPartial34 d p K ≤ locAbsPartial34 d p 2 := by
      unfold locAbsPartial34
      refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
      by_cases hK2 : K ≤ 2
      · exact Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono (by omega)) (fun _ _ _ => by positivity)
      · have hsub : Finset.range 3 ⊆ Finset.range (K + 1) := Finset.range_mono (by omega)
        rw [← Finset.sum_subset hsub]
        intro c _ hc_not
        have hc3 : 3 ≤ c := by simp only [Finset.mem_range, not_lt] at hc_not; exact hc_not
        rw [locConvHP_eq_zero_of_three_le_coprime hd hp hcop a b hc3, abs_zero, zero_div]
    refine le_trans hle_3 ?_
    -- Bound each of the 12 terms in locAbsPartial34 d p 2
    have hwt1 : ∀ {a b c : ℕ}, a + b + c = 1 →
        |locConvHP d p a b c| / (((p : ℝ) ^ (a + b + c)) ^ (3 / 4 : ℝ)) ≤
          16 / (p : ℝ) ^ (3 / 2 : ℝ) := by
      intro a b c h1
      rw [h1, pow_one]
      have hden : (p : ℝ) ^ (3 / 2 : ℝ) ≤ (p : ℝ) * (p : ℝ) ^ (3 / 4 : ℝ) := by
        calc (p : ℝ) ^ (3 / 2 : ℝ) = (p : ℝ) ^ ((1 : ℝ) + 1 / 2) := by norm_num
          _ = (p : ℝ) * (p : ℝ) ^ (1 / 2 : ℝ) := by
              rw [Real.rpow_add hp_pos, Real.rpow_one]
          _ ≤ (p : ℝ) * (p : ℝ) ^ (3 / 4 : ℝ) :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_exponent_le hp_ge1 (by norm_num)) hp_pos.le
      calc |locConvHP d p a b c| / (p : ℝ) ^ (3 / 4 : ℝ)
          ≤ (16 / (p : ℝ)) / (p : ℝ) ^ (3 / 4 : ℝ) :=
            div_le_div_of_nonneg_right (abs_locConvHP_unram_wt1_le hd hp hcop h1) (by positivity)
        _ = 16 / ((p : ℝ) * (p : ℝ) ^ (3 / 4 : ℝ)) := by rw [div_div]
        _ ≤ 16 / (p : ℝ) ^ (3 / 2 : ℝ) :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity) hden
    have hwt2 : ∀ {a b c : ℕ}, 2 ≤ a + b + c →
        |locConvHP d p a b c| / (((p : ℝ) ^ (a + b + c)) ^ (3 / 4 : ℝ)) ≤
          128 / (p : ℝ) ^ (3 / 2 : ℝ) := by
      intro a b c h2
      have hden : (p : ℝ) ^ (3 / 2 : ℝ) ≤ ((p : ℝ) ^ (a + b + c)) ^ (3 / 4 : ℝ) := by
        calc (p : ℝ) ^ (3 / 2 : ℝ) = ((p : ℝ) ^ (2 : ℕ)) ^ (3 / 4 : ℝ) := by
              rw [← Real.rpow_natCast (p : ℝ) 2, ← Real.rpow_mul hp_pos.le]; norm_num
          _ ≤ ((p : ℝ) ^ (a + b + c)) ^ (3 / 4 : ℝ) :=
              Real.rpow_le_rpow (by positivity) (pow_le_pow_right₀ hp_ge1 h2) (by norm_num)
      exact div_le_div₀ (by norm_num) (abs_locConvHP_unram_le hd hp hcop a b c)
        (by positivity) hden
    unfold locAbsPartial34
    have hr2 : Finset.range 2 = {0, 1} := by decide
    have hr3 : Finset.range 3 = {0, 1, 2} := by decide
    rw [hr2, hr3]
    simp only [Finset.sum_insert (by decide : (0 : ℕ) ∉ ({1} : Finset ℕ)),
      Finset.sum_insert (by decide : (0 : ℕ) ∉ ({1, 2} : Finset ℕ)),
      Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)),
      Finset.sum_singleton]
    have h000 : |locConvHP d p 0 0 0| / (((p : ℝ) ^ (0 + 0 + 0)) ^ (3 / 4 : ℝ)) = 1 := by
      rw [locConvHP_zero]; simp
    rw [h000]
    have b001 := hwt1 (show 0 + 0 + 1 = 1 by rfl)
    have b010 := hwt1 (show 0 + 1 + 0 = 1 by rfl)
    have b100 := hwt1 (show 1 + 0 + 0 = 1 by rfl)
    have b002 := hwt2 (show 2 ≤ 0 + 0 + 2 by omega)
    have b011 := hwt2 (show 2 ≤ 0 + 1 + 1 by omega)
    have b012 := hwt2 (show 2 ≤ 0 + 1 + 2 by omega)
    have b101 := hwt2 (show 2 ≤ 1 + 0 + 1 by omega)
    have b102 := hwt2 (show 2 ≤ 1 + 0 + 2 by omega)
    have b110 := hwt2 (show 2 ≤ 1 + 1 + 0 by omega)
    have b111 := hwt2 (show 2 ≤ 1 + 1 + 1 by omega)
    have b112 := hwt2 (show 2 ≤ 1 + 1 + 2 by omega)
    have hsum1072 :
        3 * (16 / (p : ℝ) ^ (3 / 2 : ℝ)) + 8 * (128 / (p : ℝ) ^ (3 / 2 : ℝ)) =
          1072 / (p : ℝ) ^ (3 / 2 : ℝ) := by ring
    linarith

private lemma exists_prod_locAbsPartial34_bound {d : ℤ} (hd : d ≠ 0) :
    ∃ C_H : ℝ, 1 ≤ C_H ∧ ∀ {S : Finset ℕ}, (∀ p ∈ S, p.Prime) → ∀ K : ℕ,
      ∏ p ∈ S, locAbsPartial34 d p K ≤ C_H := by
  let Bram : ℝ := 1 + (1024 * d.natAbs : ℝ) / (1 - (2 : ℝ) ^ (-(3 / 4 : ℝ)))
  have h1mr : 0 < 1 - (2 : ℝ) ^ (-(3 / 4 : ℝ)) := by
    have : (2 : ℝ) ^ (-(3 / 4 : ℝ)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)
    linarith
  have hBram_ge1 : 1 ≤ Bram := by
    dsimp [Bram]
    have : 0 ≤ (1024 * d.natAbs : ℝ) / (1 - (2 : ℝ) ^ (-(3 / 4 : ℝ))) := by positivity
    linarith
  let U : ℕ → ℝ := fun n =>
    if n.Prime then
      if n ∣ 4 * d.natAbs then Bram else 1 + 1072 / (n : ℝ) ^ (3 / 2 : ℝ)
    else 1
  have hU_ge1 : ∀ n : ℕ, 1 ≤ U n := by
    intro n; dsimp [U]; split_ifs
    · exact hBram_ge1
    · have : 0 ≤ 1072 / (n : ℝ) ^ (3 / 2 : ℝ) := by positivity
      linarith
    · exact le_rfl
  have hlogU_nn : ∀ n : ℕ, 0 ≤ Real.log (U n) := fun n =>
    Real.log_nonneg (hU_ge1 n)
  have hlogU_sum : Summable (fun n : ℕ => Real.log (U n)) := by
    have hdom : Summable (fun n : ℕ => 1072 * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
      (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3 / 2)).mul_left 1072
    set N_bad : ℕ := 4 * d.natAbs + 1
    rw [← summable_nat_add_iff N_bad]
    rw [← summable_nat_add_iff N_bad] at hdom
    refine hdom.of_nonneg_of_le (fun k => hlogU_nn (k + N_bad)) fun k => ?_
    set n := k + N_bad
    dsimp [U]
    split_ifs with hp hdvd
    · exfalso
      have hpos : 0 < 4 * d.natAbs := by have := Int.natAbs_pos.mpr hd; omega
      have := Nat.le_of_dvd hpos hdvd
      dsimp [n, N_bad] at this; omega
    · have h1 := Real.log_le_sub_one_of_pos (lt_of_lt_of_le zero_lt_one (hU_ge1 n))
      dsimp [U] at h1
      rw [if_pos hp, if_neg hdvd] at h1
      calc Real.log (1 + 1072 / (n : ℝ) ^ (3 / 2 : ℝ))
          ≤ (1 + 1072 / (n : ℝ) ^ (3 / 2 : ℝ)) - 1 := h1
        _ = 1072 * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by ring
    · rw [Real.log_one]; positivity
  refine ⟨Real.exp (∑' n : ℕ, Real.log (U n)),
    Real.one_le_exp (tsum_nonneg hlogU_nn), ?_⟩
  intro S hS K
  have hle_U : ∀ p ∈ S, locAbsPartial34 d p K ≤ U p := by
    intro p hpS
    dsimp [U]; rw [if_pos (hS p hpS)]
    exact (locAbsPartial34_bounds hd (hS p hpS) K).2
  have hpos_loc : ∀ p ∈ S, 0 < locAbsPartial34 d p K := fun p hpS =>
    lt_of_lt_of_le zero_lt_one (locAbsPartial34_bounds hd (hS p hpS) K).1
  calc ∏ p ∈ S, locAbsPartial34 d p K
      = Real.exp (∑ p ∈ S, Real.log (locAbsPartial34 d p K)) := by
        rw [Real.exp_sum]
        exact (Finset.prod_congr rfl fun p hpS => Real.exp_log (hpos_loc p hpS)).symm
    _ ≤ Real.exp (∑ p ∈ S, Real.log (U p)) :=
        Real.exp_le_exp.mpr (Finset.sum_le_sum fun p hpS =>
          Real.log_le_log (hpos_loc p hpS) (hle_U p hpS))
    _ ≤ Real.exp (∑' n : ℕ, Real.log (U n)) :=
        Real.exp_le_exp.mpr (hlogU_sum.sum_le_tsum S (fun n _ => hlogU_nn n))

/-- Truncated local `s = 1` Dirichlet factor. -/
private def locPartial1 (d : ℤ) (p K : ℕ) : ℝ :=
  ∑ a ∈ Finset.range 2, ∑ b ∈ Finset.range 2, ∑ c ∈ Finset.range (K + 1),
    locConvHP d p a b c / (p : ℝ) ^ (a + b + c)

private lemma tendsto_locPartial1 {d : ℤ} (hd : d ≠ 0) {p : ℕ} (hp : p.Prime) :
    Tendsto (fun K : ℕ => locPartial1 d p K) atTop
      (𝓝 ((tauAdic d p * (1 - chiReal d p / (p : ℝ))) / deltaBase d p)) := by
  obtain ⟨hlo, _, _⟩ := deltaBase_bounds d hp
  have hdel_pos : 0 < deltaBase d p := lt_of_lt_of_le (by norm_num) hlo
  have hdel_ne : deltaBase d p ≠ 0 := hdel_pos.ne'
  have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hp_ne : (p : ℝ) ≠ 0 := hp_pos.ne'
  have hp1_ne : (p : ℝ) - 1 ≠ 0 := by linarith
  let D : ℕ → ℝ := fun c =>
    ∑ a ∈ Finset.range 2, ∑ b ∈ Finset.range 2, locDiffAB d p a b c / (p : ℝ) ^ (a + b)
  set χ : ℝ := chiReal d p
  -- Express locPartial1 via D
  have hloc_D : ∀ K : ℕ, locPartial1 d p K =
      ∑ c ∈ Finset.range (K + 1),
        (D c - (if 1 ≤ c then (1 + χ) * D (c - 1) else 0) +
          (if 2 ≤ c then χ * D (c - 2) else 0)) / (p : ℝ) ^ c := by
    intro K
    unfold locPartial1
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext b
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hsplit_pow : ∀ a b : ℕ,
        locConvHP d p a b c / (p : ℝ) ^ (a + b + c) =
          (locConvHP d p a b c / (p : ℝ) ^ (a + b)) / (p : ℝ) ^ c := by
      intro a b
      rw [pow_add (p : ℝ) (a + b) c, div_div]
    simp_rw [hsplit_pow, ← Finset.sum_div]
    congr 1
    unfold locConvHP
    have hr2 : Finset.range 2 = {0, 1} := by decide
    dsimp [D, χ]
    rw [hr2]
    simp only [Finset.sum_insert (by decide : (0 : ℕ) ∉ ({1} : Finset ℕ)), Finset.sum_singleton]
    split_ifs <;> ring
  -- Finite telescoping for K = m + 2
  have htel : ∀ m : ℕ, locPartial1 d p (m + 2) =
      (1 - (p : ℝ)⁻¹) * (1 - χ / (p : ℝ)) * (∑ c ∈ Finset.range (m + 1), D c / (p : ℝ) ^ c) +
        (1 - (1 + χ) / (p : ℝ)) * (D (m + 1) / (p : ℝ) ^ (m + 1)) +
        D (m + 2) / (p : ℝ) ^ (m + 2) := by
    intro m
    rw [hloc_D (m + 2)]
    induction m with
    | zero =>
      have hr3 : Finset.range 3 = {0, 1, 2} := by decide
      rw [show 0 + 2 + 1 = 3 by rfl, hr3]
      simp only [Finset.sum_insert (by decide : (0 : ℕ) ∉ ({1, 2} : Finset ℕ)),
        Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)),
        Finset.sum_singleton, zero_add, Finset.range_one, pow_zero, div_one]
      simp only [show ¬ (1 ≤ 0) by omega, show ¬ (2 ≤ 0) by omega, le_rfl,
        show ¬ (2 ≤ 1) by omega, show 1 ≤ 2 by omega, ↓reduceIte, Nat.sub_self,
        show 2 - 1 = 1 by rfl]
      field_simp [hp_ne]
      ring
    | succ m ihm =>
      rw [show m + 1 + 2 + 1 = (m + 2 + 1) + 1 by omega, Finset.sum_range_succ, ihm,
        Finset.sum_range_succ (fun c => D c / (p : ℝ) ^ c) (m + 1)]
      simp only [if_pos (by omega : 1 ≤ m + 2 + 1), if_pos (by omega : 2 ≤ m + 2 + 1),
        show m + 2 + 1 - 1 = m + 2 by omega, show m + 2 + 1 - 2 = m + 1 by omega,
        show m + 1 + 1 = m + 2 by omega, show m + 1 + 2 = m + 3 by omega]
      rw [show m + 2 + 1 = m + 3 by omega, pow_succ (p : ℝ) (m + 2), pow_succ (p : ℝ) (m + 1)]
      field_simp [hp_ne]
      ring
  -- Evaluate D 0 and D (c + 1) cleanly in terms of torsorEulerFactor_eq_tauAdic
  let δ000 : ℝ := (1 - (p : ℝ)⁻¹) * (1 + (p : ℝ)⁻¹ - ((p : ℝ) ^ 2)⁻¹)
  let δ100 : ℝ := (1 - (p : ℝ)⁻¹) * (1 - ((p : ℝ) ^ 2)⁻¹)
  let δ00 : ℕ → ℝ := fun c => (1 - (p : ℝ)⁻¹) * ((nuMod d (p ^ c) : ℝ) / ((p : ℝ) ^ (2 * c)))
  have hD0 : (1 - (p : ℝ)⁻¹) * D 0 =
      ((1 - (p : ℝ)⁻¹) ^ 3 * ((δ000 - δ00 1) + 2 * ((p : ℝ) - 1)⁻¹ * δ100)) /
        deltaBase d p := by
    have hdel_id : deltaBase d p = δ000 - δ00 1 := by
      unfold deltaBase
      dsimp [δ000, δ00]
      simp only [Nat.mul_one, pow_one]
      field_simp [hp_ne]
      ring
    rw [← hdel_id]
    have hr2 : Finset.range 2 = {0, 1} := by decide
    dsimp [D]
    rw [hr2]
    simp only [Finset.sum_insert (by decide : (0 : ℕ) ∉ ({1} : Finset ℕ)), Finset.sum_singleton]
    unfold locDiffAB locWeightP
    simp only [show ¬ (1 ≤ 0) by omega, le_rfl, Nat.sub_self, and_self, and_false, false_and,
      or_self, or_true, true_or, ↓reduceIte, zero_add, pow_zero, pow_one, div_one]
    dsimp [δ100]
    field_simp [hp_ne, hp1_ne, hdel_ne]
    ring
  have hDc : ∀ c : ℕ, (1 - (p : ℝ)⁻¹) * (D (c + 1) / (p : ℝ) ^ (c + 1)) =
      ((1 - (p : ℝ)⁻¹) ^ 3 * ((p : ℝ) ^ (c + 1) * (δ00 (c + 1) - δ00 (c + 2)))) /
        deltaBase d p := by
    intro c
    have hr2 : Finset.range 2 = {0, 1} := by decide
    dsimp [D]
    rw [hr2]
    simp only [Finset.sum_insert (by decide : (0 : ℕ) ∉ ({1} : Finset ℕ)), Finset.sum_singleton]
    unfold locDiffAB locWeightP
    simp only [show ¬ (1 ≤ 0) by omega, le_rfl, Nat.sub_self, and_self, and_false, false_and,
      show ¬ (c + 1 = 0) by omega, show 1 ≤ c + 1 by omega, or_self, ↓reduceIte,
      zero_add, pow_zero, pow_one, div_one, sub_zero, add_zero]
    dsimp [δ00]
    have hpow1 : (p : ℝ) ^ (2 * (c + 1)) = ((p : ℝ) ^ (c + 1)) ^ 2 := by
      rw [← pow_mul, mul_comm 2 (c + 1)]
    have hpow2 : (p : ℝ) ^ (2 * (c + 2)) = ((p : ℝ) ^ (c + 1)) ^ 2 * (p : ℝ) ^ 2 := by
      rw [show 2 * (c + 2) = 2 * (c + 1) + 2 by omega, pow_add, hpow1]
    rw [hpow1, hpow2]
    field_simp [hp_ne, hdel_ne]
    ring
  -- Bound |D k| ≤ 256 * d.natAbs so D k / p^k → 0
  have hD_bound : ∀ k : ℕ, |D k| ≤ (256 * d.natAbs : ℝ) := by
    intro k
    have hr2 : Finset.range 2 = {0, 1} := by decide
    dsimp [D]; rw [hr2]
    simp only [Finset.sum_insert (by decide : (0 : ℕ) ∉ ({1} : Finset ℕ)), Finset.sum_singleton]
    have hb : ∀ a b : ℕ, |locDiffAB d p a b k / (p : ℝ) ^ (a + b)| ≤ (64 * d.natAbs : ℝ) := by
      intro a b
      rw [abs_div, abs_of_pos (pow_pos hp_pos _)]
      calc |locDiffAB d p a b k| / (p : ℝ) ^ (a + b)
          ≤ (64 * d.natAbs : ℝ) / 1 :=
            div_le_div₀ (by positivity) (abs_locDiffAB_le hd hp a b k) zero_lt_one
              (one_le_pow₀ (by linarith))
        _ = (64 * d.natAbs : ℝ) := div_one _
    have b00 := hb 0 0; have b01 := hb 0 1; have b10 := hb 1 0; have b11 := hb 1 1
    have t1 := abs_add_le
      (locDiffAB d p 0 0 k / (p : ℝ) ^ (0 + 0) + locDiffAB d p 0 1 k / (p : ℝ) ^ (0 + 1))
      (locDiffAB d p 1 0 k / (p : ℝ) ^ (1 + 0) + locDiffAB d p 1 1 k / (p : ℝ) ^ (1 + 1))
    have t2 := abs_add_le
      (locDiffAB d p 0 0 k / (p : ℝ) ^ (0 + 0)) (locDiffAB d p 0 1 k / (p : ℝ) ^ (0 + 1))
    have t3 := abs_add_le
      (locDiffAB d p 1 0 k / (p : ℝ) ^ (1 + 0)) (locDiffAB d p 1 1 k / (p : ℝ) ^ (1 + 1))
    linarith
  have hD_lim0 : Tendsto (fun k : ℕ => D k / (p : ℝ) ^ k) atTop (𝓝 0) := by
    have hp_inv_lt1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
    have hgeom0 : Tendsto (fun k : ℕ => (256 * d.natAbs : ℝ) * ((p : ℝ)⁻¹) ^ k) atTop (𝓝 0) := by
      simpa [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hp_inv_lt1).const_mul
        (256 * d.natAbs : ℝ)
    refine squeeze_zero_norm' (Eventually.of_forall fun k => ?_) hgeom0
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hp_pos k), div_eq_mul_inv, inv_pow]
    exact mul_le_mul_of_nonneg_right (hD_bound k) (by positivity)
  obtain ⟨hsum_tor, htor_eq⟩ := torsorEulerFactor_eq_tauAdic hd hp
  have hmain_lim : Tendsto
      (fun m : ℕ => (1 - (p : ℝ)⁻¹) * (1 - χ / (p : ℝ)) *
        (∑ c ∈ Finset.range (m + 1), D c / (p : ℝ) ^ c))
      atTop (𝓝 ((tauAdic d p * (1 - χ / (p : ℝ))) / deltaBase d p)) := by
    have hrew : ∀ m : ℕ,
        (1 - (p : ℝ)⁻¹) * (1 - χ / (p : ℝ)) *
          (∑ c ∈ Finset.range (m + 1), D c / (p : ℝ) ^ c) =
        (((1 - (p : ℝ)⁻¹) ^ 3 *
          ((δ000 - δ00 1) + 2 * ((p : ℝ) - 1)⁻¹ * δ100 +
            ∑ c ∈ Finset.range m, (p : ℝ) ^ (c + 1) * (δ00 (c + 1) - δ00 (c + 2)))) *
          (1 - χ / (p : ℝ))) / deltaBase d p := by
      intro m
      rw [Finset.sum_range_succ' (fun c => D c / (p : ℝ) ^ c) m, pow_zero, div_one]
      have h1 : (1 - (p : ℝ)⁻¹) * (1 - χ / (p : ℝ)) *
          (∑ c ∈ Finset.range m, D (c + 1) / (p : ℝ) ^ (c + 1) + D 0) =
          (1 - χ / (p : ℝ)) * ((1 - (p : ℝ)⁻¹) * D 0 +
            ∑ c ∈ Finset.range m, (1 - (p : ℝ)⁻¹) * (D (c + 1) / (p : ℝ) ^ (c + 1))) := by
        have hms : (1 - (p : ℝ)⁻¹) * ∑ c ∈ Finset.range m, D (c + 1) / (p : ℝ) ^ (c + 1) =
            ∑ c ∈ Finset.range m, (1 - (p : ℝ)⁻¹) * (D (c + 1) / (p : ℝ) ^ (c + 1)) :=
          Finset.mul_sum _ _ _
        rw [← hms]; ring
      rw [h1, hD0, Finset.sum_congr rfl fun c _ => hDc c, ← Finset.sum_div, ← add_div,
        ← Finset.mul_sum]
      ring
    simp_rw [hrew]
    have hpartial := hsum_tor.hasSum.tendsto_sum_nat
    have hcomb := (((hpartial.const_add ((δ000 - δ00 1) + 2 * ((p : ℝ) - 1)⁻¹ * δ100)).const_mul
      ((1 - (p : ℝ)⁻¹) ^ 3)).mul_const (1 - χ / (p : ℝ))).div_const (deltaBase d p)
    have hlim_eq :
        (((1 - (p : ℝ)⁻¹) ^ 3 *
          (((δ000 - δ00 1) + 2 * ((p : ℝ) - 1)⁻¹ * δ100) +
            ∑' c : ℕ, (p : ℝ) ^ (c + 1) * (δ00 (c + 1) - δ00 (c + 2)))) *
          (1 - χ / (p : ℝ))) / deltaBase d p =
        (tauAdic d p * (1 - χ / (p : ℝ))) / deltaBase d p := by
      dsimp [δ000, δ100, δ00]
      rw [← htor_eq]
    rwa [hlim_eq] at hcomb
  have hshift_lim : Tendsto (fun m : ℕ => locPartial1 d p (m + 2)) atTop
      (𝓝 ((tauAdic d p * (1 - χ / (p : ℝ))) / deltaBase d p)) := by
    simp_rw [htel]
    have hrem1 : Tendsto (fun m : ℕ => (1 - (1 + χ) / (p : ℝ)) * (D (m + 1) / (p : ℝ) ^ (m + 1)))
        atTop (𝓝 0) := by
      simpa [mul_zero] using (hD_lim0.comp (tendsto_add_atTop_nat 1)).const_mul _
    have hrem2 : Tendsto (fun m : ℕ => D (m + 2) / (p : ℝ) ^ (m + 2)) atTop (𝓝 0) :=
      hD_lim0.comp (tendsto_add_atTop_nat 2)
    simpa [add_zero] using (hmain_lim.add hrem1).add hrem2
  exact (tendsto_add_atTop_iff_nat 2).mp hshift_lim

private lemma locPartial1_eq_of_coprime {d : ℤ} (hd : d ≠ 0) {p : ℕ} (hp : p.Prime)
    (hcop : Nat.Coprime p (4 * d.natAbs)) {K : ℕ} (hK : 2 ≤ K) :
    locPartial1 d p K = (tauAdic d p * (1 - chiReal d p / (p : ℝ))) / deltaBase d p := by
  have hconst : ∀ m : ℕ, locPartial1 d p (m + 2) = locPartial1 d p K := by
    intro m
    have h2 : ∀ n : ℕ, 2 ≤ n → locPartial1 d p n = locPartial1 d p 2 := by
      intro n hn
      unfold locPartial1
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      have hsub : Finset.range 3 ⊆ Finset.range (n + 1) := Finset.range_mono (by omega)
      rw [← Finset.sum_subset hsub]
      intro c _ hc_not
      have hc3 : 3 ≤ c := by simp only [Finset.mem_range, not_lt] at hc_not; exact hc_not
      rw [locConvHP_eq_zero_of_three_le_coprime hd hp hcop a b hc3, zero_div]
    rw [h2 (m + 2) (by omega), h2 K hK]
  have hlim1 : Tendsto (fun m : ℕ => locPartial1 d p (m + 2)) atTop (𝓝 (locPartial1 d p K)) := by
    simp_rw [hconst]; exact tendsto_const_nhds
  have hlim2 : Tendsto (fun m : ℕ => locPartial1 d p (m + 2)) atTop
      (𝓝 ((tauAdic d p * (1 - chiReal d p / (p : ℝ))) / deltaBase d p)) :=
    (tendsto_locPartial1 hd hp).comp (tendsto_add_atTop_nat 2)
  exact tendsto_nhds_unique hlim1 hlim2

/-- Smooth triple box `(R.divisors) × (R.divisors) × ((R^K).divisors)` for `R = ∏_{p ∈ S} p`. -/
private def smoothBox (S : Finset ℕ) (K : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  let R : ℕ := ∏ p ∈ S, p
  R.divisors ×ˢ (R.divisors ×ˢ (R ^ K).divisors)

private lemma not_dvd_prod_of_notMem_primes {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    {q : ℕ} (hq : q.Prime) (hq_not : q ∉ S) : ¬ (q ∣ ∏ p ∈ S, p) := by
  induction S using Finset.cons_induction with
  | empty => simp [hq.ne_one]
  | cons p S' hp ih =>
    rw [Finset.prod_cons, hq.dvd_mul]
    rintro (hqp | hqS')
    · have hpp : p.Prime := hS p (Finset.mem_cons_self p S')
      have heq : q = p := ((hpp.dvd_iff_eq hq.ne_one).mp hqp).symm
      exact hq_not (heq ▸ Finset.mem_cons_self p S')
    · exact ih (fun r hr => hS r (Finset.mem_cons_of_mem hr))
        (fun hm => hq_not (Finset.mem_cons_of_mem hm)) hqS'

private lemma primeFactors_subset_of_dvd_prod_pow {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    {K u : ℕ} (hdvd : u ∣ (∏ p ∈ S, p) ^ K) : u.primeFactors ⊆ S := by
  intro q hq
  rw [Nat.mem_primeFactors] at hq
  by_contra hq_not
  exact not_dvd_prod_of_notMem_primes hS hq.1 hq_not
    (hq.1.dvd_of_dvd_pow (dvd_trans hq.2.1 hdvd))

private lemma sum_smoothBox_eq_prod (d : ℤ) {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    (K : ℕ) (s : ℝ) (op : ℝ → ℝ) (hop1 : op 1 = 1)
    (hop_mul : ∀ x y : ℝ, op (x * y) = op x * op y) :
    ∑ u ∈ smoothBox S K,
      op (normConvH d u.1 u.2.1 u.2.2) / (((u.1 : ℝ) * (u.2.1 : ℝ) * (u.2.2 : ℝ)) ^ s) =
    ∏ p ∈ S, ∑ a ∈ Finset.range 2, ∑ b ∈ Finset.range 2, ∑ c ∈ Finset.range (K + 1),
      op (locConvHP d p a b c) / (((p : ℝ) ^ (a + b + c)) ^ s) := by
  induction S using Finset.cons_induction with
  | empty =>
    unfold smoothBox
    simp [normConvH, hop1]
  | cons q S' hq ih =>
    have hq_pr : q.Prime := hS q (Finset.mem_cons_self q S')
    have hS' : ∀ p ∈ S', p.Prime := fun p hp => hS p (Finset.mem_cons_of_mem hp)
    set R' : ℕ := ∏ p ∈ S', p
    have hR'_pos : 0 < R' := Finset.prod_pos fun p hp => (hS' p hp).pos
    have hq_nd_R' : ¬ (q ∣ R') := not_dvd_prod_of_notMem_primes hS' hq_pr hq
    have hcop_q : Nat.Coprime q R' := hq_pr.coprime_iff_not_dvd.mpr hq_nd_R'
    have hcop_qK : Nat.Coprime (q ^ K) (R' ^ K) := (hcop_q.pow_left K).pow_right K
    unfold smoothBox
    simp only [Finset.prod_cons]
    rw [mul_pow, Finset.sum_product]
    simp_rw [Finset.sum_product]
    -- Rewrite sums over (q * R').divisors and (q^K * R'^K).divisors
    have hq_div : q.divisors = (Finset.range 2).map ⟨fun a => q ^ a, Nat.pow_right_injective hq_pr.two_le⟩ := by
      simpa using Nat.divisors_prime_pow hq_pr 1
    have hlhs_eq :
        ∑ u1 ∈ (q * R').divisors, ∑ u2 ∈ (q * R').divisors, ∑ u3 ∈ (q ^ K * R' ^ K).divisors,
          op (normConvH d u1 u2 u3) / (((u1 : ℝ) * (u2 : ℝ) * (u3 : ℝ)) ^ s) =
        ∑ a ∈ Finset.range 2, ∑ u1' ∈ R'.divisors,
          ∑ b ∈ Finset.range 2, ∑ u2' ∈ R'.divisors,
            ∑ c ∈ Finset.range (K + 1), ∑ u3' ∈ (R' ^ K).divisors,
              op (normConvH d (q ^ a * u1') (q ^ b * u2') (q ^ c * u3')) /
                ((((q ^ a * u1' : ℕ) : ℝ) * ((q ^ b * u2' : ℕ) : ℝ) *
                  ((q ^ c * u3' : ℕ) : ℝ)) ^ s) := by
      simp_rw [sum_divisors_mul_of_coprime hcop_q]
      conv_lhs =>
        arg 2; ext d1; arg 2; ext u1'; arg 2; ext d2; arg 2; ext u2'
        rw [sum_divisors_mul_of_coprime hcop_qK]
      rw [hq_div, Finset.sum_map, Function.Embedding.coeFn_mk]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun u1' _ => ?_
      rw [Finset.sum_map, Function.Embedding.coeFn_mk]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun u2' _ => ?_
      rw [Nat.divisors_prime_pow hq_pr K, Finset.sum_map, Function.Embedding.coeFn_mk]
    rw [hlhs_eq]
    have hterm : ∀ a ∈ Finset.range 2, ∀ u1' ∈ R'.divisors,
        ∀ b ∈ Finset.range 2, ∀ u2' ∈ R'.divisors,
        ∀ c ∈ Finset.range (K + 1), ∀ u3' ∈ (R' ^ K).divisors,
        op (normConvH d (q ^ a * u1') (q ^ b * u2') (q ^ c * u3')) /
          ((((q ^ a * u1' : ℕ) : ℝ) * ((q ^ b * u2' : ℕ) : ℝ) * ((q ^ c * u3' : ℕ) : ℝ)) ^ s) =
        (op (locConvHP d q a b c) / (((q : ℝ) ^ (a + b + c)) ^ s)) *
          (op (normConvH d u1' u2' u3') / (((u1' : ℝ) * (u2' : ℝ) * (u3' : ℝ)) ^ s)) := by
      intro a _ u1' hu1' b _ u2' hu2' c _ u3' hu3'
      have hu1'_d : u1' ∣ R' := (Nat.mem_divisors.mp hu1').1
      have hu2'_d : u2' ∣ R' := (Nat.mem_divisors.mp hu2').1
      have hu3'_d : u3' ∣ R' ^ K := (Nat.mem_divisors.mp hu3').1
      have hu1'_pos : 1 ≤ u1' := Nat.pos_of_dvd_of_pos hu1'_d hR'_pos
      have hu2'_pos : 1 ≤ u2' := Nat.pos_of_dvd_of_pos hu2'_d hR'_pos
      have hu3'_pos : 1 ≤ u3' := Nat.pos_of_dvd_of_pos hu3'_d (pow_pos hR'_pos K)
      have hu1'_pf : u1'.primeFactors ⊆ S' :=
        primeFactors_subset_of_dvd_prod_pow hS' (K := 1) (by simpa [pow_one] using hu1'_d)
      have hu2'_pf : u2'.primeFactors ⊆ S' :=
        primeFactors_subset_of_dvd_prod_pow hS' (K := 1) (by simpa [pow_one] using hu2'_d)
      have hu3'_pf : u3'.primeFactors ⊆ S' :=
        primeFactors_subset_of_dvd_prod_pow hS' hu3'_d
      have hu'_sub : (u1' * u2' * u3').primeFactors ⊆ S' := fun p hp => by
        rw [Nat.mem_primeFactors] at hp
        rcases hp.1.dvd_mul.mp hp.2.1 with h12 | h3
        · rcases hp.1.dvd_mul.mp h12 with h1 | h2
          · exact hu1'_pf (Nat.mem_primeFactors.mpr ⟨hp.1, h1, by omega⟩)
          · exact hu2'_pf (Nat.mem_primeFactors.mpr ⟨hp.1, h2, by omega⟩)
        · exact hu3'_pf (Nat.mem_primeFactors.mpr ⟨hp.1, h3, by omega⟩)
      have hu_sub : ((q ^ a * u1') * (q ^ b * u2') * (q ^ c * u3')).primeFactors ⊆
          cons q S' hq := by
        intro p hp
        rw [Finset.cons_eq_insert, Finset.mem_insert]
        rw [Nat.mem_primeFactors] at hp
        by_cases hpq : p = q
        · exact Or.inl hpq
        · right
          rcases hp.1.dvd_mul.mp hp.2.1 with h12 | h3
          · rcases hp.1.dvd_mul.mp h12 with h1 | h2
            · rcases hp.1.dvd_mul.mp h1 with hqa | hu1_p
              · exact absurd ((hq_pr.dvd_iff_eq hp.1.ne_one).mp (hp.1.dvd_of_dvd_pow hqa)).symm hpq
              · exact hu1'_pf (Nat.mem_primeFactors.mpr ⟨hp.1, hu1_p, by omega⟩)
            · rcases hp.1.dvd_mul.mp h2 with hqb | hu2_p
              · exact absurd ((hq_pr.dvd_iff_eq hp.1.ne_one).mp (hp.1.dvd_of_dvd_pow hqb)).symm hpq
              · exact hu2'_pf (Nat.mem_primeFactors.mpr ⟨hp.1, hu2_p, by omega⟩)
          · rcases hp.1.dvd_mul.mp h3 with hqc | hu3_p
            · exact absurd ((hq_pr.dvd_iff_eq hp.1.ne_one).mp (hp.1.dvd_of_dvd_pow hqc)).symm hpq
            · exact hu3'_pf (Nat.mem_primeFactors.mpr ⟨hp.1, hu3_p, by omega⟩)
      have hH_split :
          normConvH d (q ^ a * u1') (q ^ b * u2') (q ^ c * u3') =
            locConvHP d q a b c * normConvH d u1' u2' u3' := by
        have hpos_qa : 1 ≤ q ^ a * u1' := Nat.mul_pos (Nat.one_le_pow a q hq_pr.pos) hu1'_pos
        have hpos_qb : 1 ≤ q ^ b * u2' := Nat.mul_pos (Nat.one_le_pow b q hq_pr.pos) hu2'_pos
        have hpos_qc : 1 ≤ q ^ c * u3' := Nat.mul_pos (Nat.one_le_pow c q hq_pr.pos) hu3'_pos
        rw [normConvH_eq_prod_locConvHP d hS hpos_qa hpos_qb hpos_qc hu_sub,
          normConvH_eq_prod_locConvHP d hS' hu1'_pos hu2'_pos hu3'_pos hu'_sub,
          Finset.prod_cons]
        have hfq : ∀ (k u' : ℕ), 1 ≤ u' → ¬ (q ∣ u') → (q ^ k * u').factorization q = k := by
          intro k u' hu' hnd
          rw [Nat.factorization_mul (pow_ne_zero k hq_pr.ne_zero) (by omega), Finsupp.add_apply,
            Nat.factorization_pow, Finsupp.smul_apply, hq_pr.factorization_self, smul_eq_mul,
            mul_one, factorization_eq_zero_of_not_dvd hnd, add_zero]
        have hfp : ∀ p ∈ S', ∀ (k u' : ℕ), 1 ≤ u' → (q ^ k * u').factorization p = u'.factorization p := by
          intro p hpS' k u' hu'
          have hpq : p ≠ q := fun heq => hq (heq ▸ hpS')
          have hpp : p.Prime := hS' p hpS'
          rw [Nat.factorization_mul (pow_ne_zero k hq_pr.ne_zero) (by omega), Finsupp.add_apply,
            factorization_eq_zero_of_not_dvd (fun hd =>
              hpq ((hq_pr.dvd_iff_eq hpp.ne_one).mp (hpp.dvd_of_dvd_pow hd)).symm), zero_add]
        rw [hfq a u1' hu1'_pos (fun hd => hq_nd_R' (dvd_trans hd hu1'_d)),
          hfq b u2' hu2'_pos (fun hd => hq_nd_R' (dvd_trans hd hu2'_d)),
          hfq c u3' hu3'_pos (fun hd => hq_nd_R' (hq_pr.dvd_of_dvd_pow (dvd_trans hd hu3'_d)))]
        congr 1
        refine Finset.prod_congr rfl fun p hpS' => ?_
        rw [hfp p hpS' a u1' hu1'_pos, hfp p hpS' b u2' hu2'_pos, hfp p hpS' c u3' hu3'_pos]
      have hden_split :
          (((q ^ a * u1' : ℕ) : ℝ) * ((q ^ b * u2' : ℕ) : ℝ) * ((q ^ c * u3' : ℕ) : ℝ)) ^ s =
            (((q : ℝ) ^ (a + b + c)) ^ s) * (((u1' : ℝ) * (u2' : ℝ) * (u3' : ℝ)) ^ s) := by
        have hmul : ((q ^ a * u1' : ℕ) : ℝ) * ((q ^ b * u2' : ℕ) : ℝ) * ((q ^ c * u3' : ℕ) : ℝ) =
            ((q : ℝ) ^ (a + b + c)) * ((u1' : ℝ) * (u2' : ℝ) * (u3' : ℝ)) := by
          push_cast; rw [pow_add, pow_add]; ring
        rw [hmul, Real.mul_rpow (by positivity) (by positivity)]
      rw [hH_split, hop_mul, hden_split, mul_div_mul_comm]
    -- Factor 6-fold sum
    have hfactor :
        (∑ a ∈ Finset.range 2, ∑ u1' ∈ R'.divisors,
          ∑ b ∈ Finset.range 2, ∑ u2' ∈ R'.divisors,
            ∑ c ∈ Finset.range (K + 1), ∑ u3' ∈ (R' ^ K).divisors,
              op (normConvH d (q ^ a * u1') (q ^ b * u2') (q ^ c * u3')) /
                ((((q ^ a * u1' : ℕ) : ℝ) * ((q ^ b * u2' : ℕ) : ℝ) *
                  ((q ^ c * u3' : ℕ) : ℝ)) ^ s)) =
        (∑ a ∈ Finset.range 2, ∑ b ∈ Finset.range 2, ∑ c ∈ Finset.range (K + 1),
          op (locConvHP d q a b c) / (((q : ℝ) ^ (a + b + c)) ^ s)) *
        (∑ u1' ∈ R'.divisors, ∑ u2' ∈ R'.divisors, ∑ u3' ∈ (R' ^ K).divisors,
          op (normConvH d u1' u2' u3') / (((u1' : ℝ) * (u2' : ℝ) * (u3' : ℝ)) ^ s)) := by
      have h1 : ∀ a ∈ Finset.range 2,
          (∑ u1' ∈ R'.divisors, ∑ b ∈ Finset.range 2, ∑ u2' ∈ R'.divisors,
            ∑ c ∈ Finset.range (K + 1), ∑ u3' ∈ (R' ^ K).divisors,
              op (normConvH d (q ^ a * u1') (q ^ b * u2') (q ^ c * u3')) /
                ((((q ^ a * u1' : ℕ) : ℝ) * ((q ^ b * u2' : ℕ) : ℝ) *
                  ((q ^ c * u3' : ℕ) : ℝ)) ^ s)) =
          (∑ b ∈ Finset.range 2, ∑ c ∈ Finset.range (K + 1),
            op (locConvHP d q a b c) / (((q : ℝ) ^ (a + b + c)) ^ s)) *
          (∑ u1' ∈ R'.divisors, ∑ u2' ∈ R'.divisors, ∑ u3' ∈ (R' ^ K).divisors,
            op (normConvH d u1' u2' u3') / (((u1' : ℝ) * (u2' : ℝ) * (u3' : ℝ)) ^ s)) := by
        intro a ha
        have h2 : ∀ u1' ∈ R'.divisors,
            (∑ b ∈ Finset.range 2, ∑ u2' ∈ R'.divisors,
              ∑ c ∈ Finset.range (K + 1), ∑ u3' ∈ (R' ^ K).divisors,
                op (normConvH d (q ^ a * u1') (q ^ b * u2') (q ^ c * u3')) /
                  ((((q ^ a * u1' : ℕ) : ℝ) * ((q ^ b * u2' : ℕ) : ℝ) *
                    ((q ^ c * u3' : ℕ) : ℝ)) ^ s)) =
            (∑ b ∈ Finset.range 2, ∑ c ∈ Finset.range (K + 1),
              op (locConvHP d q a b c) / (((q : ℝ) ^ (a + b + c)) ^ s)) *
            (∑ u2' ∈ R'.divisors, ∑ u3' ∈ (R' ^ K).divisors,
              op (normConvH d u1' u2' u3') / (((u1' : ℝ) * (u2' : ℝ) * (u3' : ℝ)) ^ s)) := by
          intro u1' hu1'
          have h3 : ∀ b ∈ Finset.range 2,
              (∑ u2' ∈ R'.divisors, ∑ c ∈ Finset.range (K + 1), ∑ u3' ∈ (R' ^ K).divisors,
                op (normConvH d (q ^ a * u1') (q ^ b * u2') (q ^ c * u3')) /
                  ((((q ^ a * u1' : ℕ) : ℝ) * ((q ^ b * u2' : ℕ) : ℝ) *
                    ((q ^ c * u3' : ℕ) : ℝ)) ^ s)) =
              (∑ c ∈ Finset.range (K + 1),
                op (locConvHP d q a b c) / (((q : ℝ) ^ (a + b + c)) ^ s)) *
              (∑ u2' ∈ R'.divisors, ∑ u3' ∈ (R' ^ K).divisors,
                op (normConvH d u1' u2' u3') / (((u1' : ℝ) * (u2' : ℝ) * (u3' : ℝ)) ^ s)) := by
            intro b hb
            have h4 : ∀ u2' ∈ R'.divisors,
                (∑ c ∈ Finset.range (K + 1), ∑ u3' ∈ (R' ^ K).divisors,
                  op (normConvH d (q ^ a * u1') (q ^ b * u2') (q ^ c * u3')) /
                    ((((q ^ a * u1' : ℕ) : ℝ) * ((q ^ b * u2' : ℕ) : ℝ) *
                      ((q ^ c * u3' : ℕ) : ℝ)) ^ s)) =
                (∑ c ∈ Finset.range (K + 1),
                  op (locConvHP d q a b c) / (((q : ℝ) ^ (a + b + c)) ^ s)) *
                (∑ u3' ∈ (R' ^ K).divisors,
                  op (normConvH d u1' u2' u3') / (((u1' : ℝ) * (u2' : ℝ) * (u3' : ℝ)) ^ s)) := by
              intro u2' hu2'
              rw [Finset.sum_mul_sum]
              refine Finset.sum_congr rfl fun c hc => ?_
              exact Finset.sum_congr rfl fun u3' hu3' =>
                hterm a ha u1' hu1' b hb u2' hu2' c hc u3' hu3'
            rw [Finset.sum_congr rfl h4, ← Finset.mul_sum]
          rw [Finset.sum_congr rfl h3, ← Finset.sum_mul]
        rw [Finset.sum_congr rfl h2, ← Finset.mul_sum]
      rw [Finset.sum_congr rfl h1, ← Finset.sum_mul]
    rw [hfactor, ← ih hS']
    unfold smoothBox
    congr 1
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun u1' _ => ?_
    exact (Finset.sum_product R'.divisors (R' ^ K).divisors
      (fun y => op (normConvH d u1' y.1 y.2) / (((u1' : ℝ) * (y.1 : ℝ) * (y.2 : ℝ)) ^ s))).symm

private lemma mem_smoothBox_of_mem_cube_and_ne_zero {d : ℤ} {N M : ℕ} (hNM : N ≤ M)
    {u : ℕ × ℕ × ℕ}
    (hu : u ∈ Finset.Icc 1 N ×ˢ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N))
    (hne : normConvH d u.1 u.2.1 u.2.2 ≠ 0) :
    u ∈ smoothBox ((Finset.range (M + 1)).filter Nat.Prime) M := by
  rcases u with ⟨u1, u2, u3⟩
  dsimp only at hne
  rw [Finset.mem_product, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc, Finset.mem_Icc] at hu
  rcases hu with ⟨⟨hu1_pos, hu1_le⟩, ⟨hu2_pos, hu2_le⟩, ⟨hu3_pos, hu3_le⟩⟩
  have hu1_ne : u1 ≠ 0 := Nat.ne_of_gt hu1_pos
  have hu2_ne : u2 ≠ 0 := Nat.ne_of_gt hu2_pos
  have hu3_ne : u3 ≠ 0 := Nat.ne_of_gt hu3_pos
  set S := (Finset.range (M + 1)).filter Nat.Prime
  set R : ℕ := ∏ p ∈ S, p
  have hS : ∀ p ∈ S, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2
  have hR_pos : 0 < R := Finset.prod_pos fun p hp => (hS p hp).pos
  have hR_ne : R ≠ 0 := hR_pos.ne'
  have hRM_ne : R ^ M ≠ 0 := pow_ne_zero M hR_ne
  have hfac_R_ge1 : ∀ {p : ℕ}, p.Prime → p ≤ M → 1 ≤ R.factorization p := by
    intro p hp hpM
    have hpS : p ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp⟩
    exact (one_le_factorization_iff hp hR_ne).mpr (Finset.dvd_prod_of_mem _ hpS)
  have hdvd_u1 : u1 ∣ R := by
    rw [← Nat.factorization_le_iff_dvd hu1_ne hR_ne]
    intro p
    by_cases hf0 : u1.factorization p = 0
    · simp [hf0]
    · have hp_mem : p ∈ u1.primeFactors := Nat.support_factorization u1 ▸ Finsupp.mem_support_iff.mpr hf0
      rcases Nat.mem_primeFactors.mp hp_mem with ⟨hp, hp_dvd, _⟩
      have hp_le : p ≤ M := le_trans (Nat.le_of_dvd hu1_pos hp_dvd) (le_trans hu1_le hNM)
      have hlt2 : u1.factorization p ≤ 1 := by
        by_contra hge2
        have h2le : 2 ≤ u1.factorization p := Nat.lt_of_not_le hge2
        apply hne
        unfold normConvH
        rw [if_pos ⟨hu1_pos, hu2_pos, hu3_pos⟩]
        refine Finset.prod_eq_zero (Nat.mem_primeFactors.mpr
          ⟨hp, dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hp_dvd u2) u3, by positivity⟩) ?_
        exact locConvHP_eq_zero_of_two_le d p _ _ _ (Or.inl h2le)
      exact le_trans hlt2 (hfac_R_ge1 hp hp_le)
  have hdvd_u2 : u2 ∣ R := by
    rw [← Nat.factorization_le_iff_dvd hu2_ne hR_ne]
    intro p
    by_cases hf0 : u2.factorization p = 0
    · simp [hf0]
    · have hp_mem : p ∈ u2.primeFactors := Nat.support_factorization u2 ▸ Finsupp.mem_support_iff.mpr hf0
      rcases Nat.mem_primeFactors.mp hp_mem with ⟨hp, hp_dvd, _⟩
      have hp_le : p ≤ M := le_trans (Nat.le_of_dvd hu2_pos hp_dvd) (le_trans hu2_le hNM)
      have hlt2 : u2.factorization p ≤ 1 := by
        by_contra hge2
        have h2le : 2 ≤ u2.factorization p := Nat.lt_of_not_le hge2
        apply hne
        unfold normConvH
        rw [if_pos ⟨hu1_pos, hu2_pos, hu3_pos⟩]
        refine Finset.prod_eq_zero (Nat.mem_primeFactors.mpr
          ⟨hp, dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hp_dvd u1) u3, by positivity⟩) ?_
        exact locConvHP_eq_zero_of_two_le d p _ _ _ (Or.inr h2le)
      exact le_trans hlt2 (hfac_R_ge1 hp hp_le)
  have hdvd_u3 : u3 ∣ R ^ M := by
    rw [← Nat.factorization_le_iff_dvd hu3_ne hRM_ne]
    intro p
    by_cases hf0 : u3.factorization p = 0
    · simp [hf0]
    · have hp_mem : p ∈ u3.primeFactors := Nat.support_factorization u3 ▸ Finsupp.mem_support_iff.mpr hf0
      rcases Nat.mem_primeFactors.mp hp_mem with ⟨hp, hp_dvd, _⟩
      have hp_le : p ≤ M := le_trans (Nat.le_of_dvd hu3_pos hp_dvd) (le_trans hu3_le hNM)
      set e3 := u3.factorization p
      have hfac_le_M : e3 ≤ M := by
        have hpow_le : p ^ e3 ≤ u3 := Nat.le_of_dvd hu3_pos (Nat.ordProj_dvd u3 p)
        have h2pow : 2 ^ e3 ≤ p ^ e3 := Nat.pow_le_pow_left hp.two_le e3
        have hlt : e3 < 2 ^ e3 := Nat.lt_two_pow_self
        exact le_trans (le_of_lt (lt_of_lt_of_le hlt (le_trans h2pow hpow_le)))
          (le_trans hu3_le hNM)
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
      exact le_trans hfac_le_M (Nat.le_mul_of_pos_right M (hfac_R_ge1 hp hp_le))
  unfold smoothBox
  exact Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hdvd_u1, hR_ne⟩,
    Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hdvd_u2, hR_ne⟩,
      Nat.mem_divisors.mpr ⟨hdvd_u3, hRM_ne⟩⟩⟩

/-- **Cube `s = 3/4` Bound and `s = 1` Euler-Product Tail Bound for `normConvH`**:
For every non-square `d`, there exists `C_H ≥ 1` such that for all `N ≥ 1`:
1. `∑ u ∈ [1, N]³, |normConvH d u| / (u₁ u₂ u₃)^(3/4) ≤ C_H`, and
2. `|(∑ u ∈ [1, N]³, normConvH d u / (u₁ u₂ u₃)) - eulerProductAdic d / (baseSieveConst d * LOneChi d)| ≤ C_H * N^(-1/4)`. -/
private lemma sum_cube_normConvH_bounds {d : ℤ} (hd_sq : ¬ IsSquare d) :
    ∃ C_H : ℝ, 1 ≤ C_H ∧ ∀ {N : ℕ}, 1 ≤ N →
      (∑ u ∈ Finset.Icc 1 N ×ˢ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N),
        |normConvH d u.1 u.2.1 u.2.2| /
          (((u.1 : ℝ) * (u.2.1 : ℝ) * (u.2.2 : ℝ)) ^ (3 / 4 : ℝ))) ≤ C_H ∧
      |(∑ u ∈ Finset.Icc 1 N ×ˢ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N),
          normConvH d u.1 u.2.1 u.2.2 / ((u.1 : ℝ) * (u.2.1 : ℝ) * (u.2.2 : ℝ))) -
        eulerProductAdic d / (baseSieveConst d * LOneChi d)| ≤
        C_H * (N : ℝ) ^ (-(1 / 4 : ℝ)) := by
  have hd : d ≠ 0 := fun h0 => hd_sq ⟨0, by rw [h0]; ring⟩
  obtain ⟨C_H, hCH_ge1, hCH_prod⟩ := exists_prod_locAbsPartial34_bound hd
  refine ⟨C_H, hCH_ge1, fun {N} hN => ?_⟩
  set Cube := Finset.Icc 1 N ×ˢ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N)
  set P : ℕ → Finset ℕ := fun M => (Finset.range (M + 1)).filter Nat.Prime
  have hP_pr : ∀ M : ℕ, ∀ p ∈ P M, p.Prime := fun M p hp => (Finset.mem_filter.mp hp).2
  -- 1. Bound s = 3/4 sum on Cube via smoothBox (P N) N
  have hcube_34 :
      (∑ u ∈ Cube,
        |normConvH d u.1 u.2.1 u.2.2| /
          (((u.1 : ℝ) * (u.2.1 : ℝ) * (u.2.2 : ℝ)) ^ (3 / 4 : ℝ))) ≤ C_H := by
    set Cube_nz := Cube.filter (fun u => normConvH d u.1 u.2.1 u.2.2 ≠ 0)
    have h1 : (∑ u ∈ Cube,
        |normConvH d u.1 u.2.1 u.2.2| /
          (((u.1 : ℝ) * (u.2.1 : ℝ) * (u.2.2 : ℝ)) ^ (3 / 4 : ℝ))) =
        ∑ u ∈ Cube_nz,
          |normConvH d u.1 u.2.1 u.2.2| /
            (((u.1 : ℝ) * (u.2.1 : ℝ) * (u.2.2 : ℝ)) ^ (3 / 4 : ℝ)) := by
      rw [← Finset.sum_subset (show Cube_nz ⊆ Cube from Finset.filter_subset _ Cube)]
      intro u hu hnot
      have h0 : normConvH d u.1 u.2.1 u.2.2 = 0 := by
        by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨hu, hne⟩)
      rw [h0, abs_zero, zero_div]
    have hsub : Cube_nz ⊆ smoothBox (P N) N := fun u hu => by
      rcases Finset.mem_filter.mp hu with ⟨huC, hne⟩
      exact mem_smoothBox_of_mem_cube_and_ne_zero le_rfl huC hne
    calc (∑ u ∈ Cube,
            |normConvH d u.1 u.2.1 u.2.2| /
              (((u.1 : ℝ) * (u.2.1 : ℝ) * (u.2.2 : ℝ)) ^ (3 / 4 : ℝ)))
        = ∑ u ∈ Cube_nz,
            |normConvH d u.1 u.2.1 u.2.2| /
              (((u.1 : ℝ) * (u.2.1 : ℝ) * (u.2.2 : ℝ)) ^ (3 / 4 : ℝ)) := h1
      _ ≤ ∑ u ∈ smoothBox (P N) N,
            |normConvH d u.1 u.2.1 u.2.2| /
              (((u.1 : ℝ) * (u.2.1 : ℝ) * (u.2.2 : ℝ)) ^ (3 / 4 : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = ∏ p ∈ P N, locAbsPartial34 d p N :=
          sum_smoothBox_eq_prod d (hP_pr N) N (3 / 4 : ℝ) abs abs_one abs_mul
      _ ≤ C_H := hCH_prod (hP_pr N) N
  refine ⟨hcube_34, ?_⟩
  -- 2. For every M ≥ N, bound |S_smooth M - S_cube| ≤ C_H * N^(-1/4), then pass M → ∞
  set S_cube : ℝ := ∑ u ∈ Cube, normConvH d u.1 u.2.1 u.2.2 / ((u.1 : ℝ) * (u.2.1 : ℝ) * (u.2.2 : ℝ))
  have hdiff_M : ∀ {M : ℕ}, N ≤ M →
      |(∏ p ∈ P M, locPartial1 d p M) - S_cube| ≤ C_H * (N : ℝ) ^ (-(1 / 4 : ℝ)) := by
    intro M hNM
    have hsm_eq : ∏ p ∈ P M, locPartial1 d p M =
        ∑ u ∈ smoothBox (P M) M,
          normConvH d u.1 u.2.1 u.2.2 / ((u.1 : ℝ) * (u.2.1 : ℝ) * (u.2.2 : ℝ)) := by
      have h1 := sum_smoothBox_eq_prod d (hP_pr M) M (1 : ℝ) id rfl (fun _ _ => rfl)
      simp only [id_eq, Real.rpow_one] at h1
      exact h1.symm
    rw [hsm_eq]
    set Cube_nz := Cube.filter (fun u => normConvH d u.1 u.2.1 u.2.2 ≠ 0)
    have hScube_nz : S_cube =
        ∑ u ∈ Cube_nz, normConvH d u.1 u.2.1 u.2.2 / ((u.1 : ℝ) * (u.2.1 : ℝ) * (u.2.2 : ℝ)) := by
      dsimp [S_cube]
      rw [← Finset.sum_subset (show Cube_nz ⊆ Cube from Finset.filter_subset _ Cube)]
      intro u hu hnot
      have h0 : normConvH d u.1 u.2.1 u.2.2 = 0 := by
        by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨hu, hne⟩)
      rw [h0, zero_div]
    have hsub : Cube_nz ⊆ smoothBox (P M) M := fun u hu => by
      rcases Finset.mem_filter.mp hu with ⟨huC, hne⟩
      exact mem_smoothBox_of_mem_cube_and_ne_zero hNM huC hne
    rw [hScube_nz, ← Finset.sum_sdiff hsub, add_sub_cancel_right]
    have hN_rpow_nn : 0 ≤ (N : ℝ) ^ (-(1 / 4 : ℝ)) :=
      Real.rpow_nonneg (Nat.cast_nonneg N) _
    have htail_pt : ∀ u ∈ smoothBox (P M) M \ Cube_nz,
        |normConvH d u.1 u.2.1 u.2.2 / ((u.1 : ℝ) * (u.2.1 : ℝ) * (u.2.2 : ℝ))| ≤
          (N : ℝ) ^ (-(1 / 4 : ℝ)) *
            (|normConvH d u.1 u.2.1 u.2.2| /
              (((u.1 : ℝ) * (u.2.1 : ℝ) * (u.2.2 : ℝ)) ^ (3 / 4 : ℝ))) := by
      intro u hu_diff
      rcases Finset.mem_sdiff.mp hu_diff with ⟨hu_sm, hu_not_nz⟩
      by_cases h0 : normConvH d u.1 u.2.1 u.2.2 = 0
      · rw [h0, abs_zero, zero_div, abs_zero, zero_div, mul_zero]
      · have hu_not_C : u ∉ Cube := fun huC => hu_not_nz (Finset.mem_filter.mpr ⟨huC, h0⟩)
        -- All coordinates in smoothBox are ≥ 1
        unfold smoothBox at hu_sm
        rw [Finset.mem_product, Finset.mem_product, Nat.mem_divisors, Nat.mem_divisors,
          Nat.mem_divisors] at hu_sm
        have hu1_pos : 1 ≤ u.1 := Nat.pos_of_ne_zero fun hz => hu_sm.1.2 (zero_dvd_iff.mp (hz ▸ hu_sm.1.1))
        have hu2_pos : 1 ≤ u.2.1 := Nat.pos_of_ne_zero fun hz => hu_sm.2.1.2 (zero_dvd_iff.mp (hz ▸ hu_sm.2.1.1))
        have hu3_pos : 1 ≤ u.2.2 := Nat.pos_of_ne_zero fun hz => hu_sm.2.2.2 (zero_dvd_iff.mp (hz ▸ hu_sm.2.2.1))
        have hgt_N : N < u.1 * u.2.1 * u.2.2 := by
          by_contra hle_prod
          apply hu_not_C
          have h1_le : u.1 ≤ u.1 * u.2.1 * u.2.2 :=
            le_trans (Nat.le_mul_of_pos_right u.1 hu2_pos)
              (Nat.le_mul_of_pos_right (u.1 * u.2.1) hu3_pos)
          have h2_le : u.2.1 ≤ u.1 * u.2.1 * u.2.2 :=
            le_trans (Nat.le_mul_of_pos_left u.2.1 hu1_pos)
              (Nat.le_mul_of_pos_right (u.1 * u.2.1) hu3_pos)
          have h3_le : u.2.2 ≤ u.1 * u.2.1 * u.2.2 :=
            Nat.le_mul_of_pos_left u.2.2 (Nat.mul_pos hu1_pos hu2_pos)
          exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hu1_pos, by omega⟩,
            Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hu2_pos, by omega⟩,
              Finset.mem_Icc.mpr ⟨hu3_pos, by omega⟩⟩⟩
        set X : ℝ := (u.1 : ℝ) * (u.2.1 : ℝ) * (u.2.2 : ℝ)
        have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
        have hN_le_X : (N : ℝ) ≤ X := by
          have : (N : ℝ) < ((u.1 * u.2.1 * u.2.2 : ℕ) : ℝ) := by exact_mod_cast hgt_N
          push_cast at this; exact this.le
        have hX_pos : 0 < X := lt_of_lt_of_le hN_pos hN_le_X
        rw [abs_div, abs_of_pos hX_pos]
        have hX_split : X = X ^ (1 / 4 : ℝ) * X ^ (3 / 4 : ℝ) := by
          rw [← Real.rpow_add hX_pos]; norm_num
        have hpow_le : (X ^ (1 / 4 : ℝ))⁻¹ ≤ (N : ℝ) ^ (-(1 / 4 : ℝ)) := by
          rw [Real.rpow_neg hN_pos.le]
          exact inv_anti₀ (Real.rpow_pos_of_pos hN_pos _)
            (Real.rpow_le_rpow hN_pos.le hN_le_X (by norm_num))
        calc |normConvH d u.1 u.2.1 u.2.2| / X
            = (X ^ (1 / 4 : ℝ))⁻¹ * (|normConvH d u.1 u.2.1 u.2.2| / X ^ (3 / 4 : ℝ)) := by
              conv_lhs => rw [hX_split]
              rw [div_mul_eq_div_div_swap, div_eq_inv_mul]
          _ ≤ (N : ℝ) ^ (-(1 / 4 : ℝ)) * (|normConvH d u.1 u.2.1 u.2.2| / X ^ (3 / 4 : ℝ)) :=
              mul_le_mul_of_nonneg_right hpow_le (div_nonneg (abs_nonneg _) (Real.rpow_nonneg hX_pos.le _))
    calc |∑ u ∈ smoothBox (P M) M \ Cube_nz,
            normConvH d u.1 u.2.1 u.2.2 / ((u.1 : ℝ) * (u.2.1 : ℝ) * (u.2.2 : ℝ))|
        ≤ ∑ u ∈ smoothBox (P M) M \ Cube_nz,
            |normConvH d u.1 u.2.1 u.2.2 / ((u.1 : ℝ) * (u.2.1 : ℝ) * (u.2.2 : ℝ))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ u ∈ smoothBox (P M) M \ Cube_nz,
            (N : ℝ) ^ (-(1 / 4 : ℝ)) *
              (|normConvH d u.1 u.2.1 u.2.2| /
                (((u.1 : ℝ) * (u.2.1 : ℝ) * (u.2.2 : ℝ)) ^ (3 / 4 : ℝ))) :=
          Finset.sum_le_sum htail_pt
      _ = (N : ℝ) ^ (-(1 / 4 : ℝ)) *
            ∑ u ∈ smoothBox (P M) M \ Cube_nz,
              |normConvH d u.1 u.2.1 u.2.2| /
                (((u.1 : ℝ) * (u.2.1 : ℝ) * (u.2.2 : ℝ)) ^ (3 / 4 : ℝ)) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (N : ℝ) ^ (-(1 / 4 : ℝ)) *
            ∑ u ∈ smoothBox (P M) M,
              |normConvH d u.1 u.2.1 u.2.2| /
                (((u.1 : ℝ) * (u.2.1 : ℝ) * (u.2.2 : ℝ)) ^ (3 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun _ _ _ => by positivity))
            hN_rpow_nn
      _ = (N : ℝ) ^ (-(1 / 4 : ℝ)) * ∏ p ∈ P M, locAbsPartial34 d p M := by
          rw [sum_smoothBox_eq_prod d (hP_pr M) M (3 / 4 : ℝ) abs abs_one abs_mul]; rfl
      _ ≤ (N : ℝ) ^ (-(1 / 4 : ℝ)) * C_H :=
          mul_le_mul_of_nonneg_left (hCH_prod (hP_pr M) M) hN_rpow_nn
      _ = C_H * (N : ℝ) ^ (-(1 / 4 : ℝ)) := mul_comm _ _
  -- 3. Show Tendsto (fun M => ∏ p ∈ P M, locPartial1 d p M) atTop (𝓝 (eulerProductAdic d / (baseSieveConst d * LOneChi d)))
  have hprod_lim : Tendsto (fun M : ℕ => ∏ p ∈ P M, locPartial1 d p M) atTop
      (𝓝 (eulerProductAdic d / (baseSieveConst d * LOneChi d))) := by
    let target : ℕ → ℝ := fun p =>
      (tauAdic d p * (1 - chiReal d p / (p : ℝ))) / deltaBase d p
    have htarget_pos : ∀ {p : ℕ}, p.Prime → 0 < target p := by
      intro p hp
      obtain ⟨hlo, _, _⟩ := deltaBase_bounds d hp
      have hdel_pos : 0 < deltaBase d p := lt_of_lt_of_le (by norm_num) hlo
      have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
      have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
      have habs : |chiReal d p / (p : ℝ)| ≤ 1 / 2 := by
        rw [abs_div, abs_of_pos hp_pos]
        exact le_trans (div_le_div_of_nonneg_right (abs_chiReal_le_one d p) hp_pos.le)
          (one_div_le_one_div_of_le (by norm_num) hp_ge2)
      have h1_pos : 0 < 1 - chiReal d p / (p : ℝ) := by
        have := le_abs_self (chiReal d p / (p : ℝ)); linarith
      dsimp [target]
      exact div_pos (mul_pos (tauAdic_pos hd hp) h1_pos) hdel_pos
    -- Split P M into ramified primes S_ram = (4 * d.natAbs).primeFactors and unramified primes
    set S_ram : Finset ℕ := (4 * d.natAbs).primeFactors
    have hSram_pr : ∀ p ∈ S_ram, p.Prime := fun p hp => (Nat.mem_primeFactors.mp hp).1
    have hratio_lim : Tendsto
        (fun M : ℕ => ∏ p ∈ S_ram, (locPartial1 d p M / target p)) atTop (𝓝 1) := by
      have h1 : (1 : ℝ) = ∏ _p ∈ S_ram, (1 : ℝ) := Finset.prod_const_one.symm
      rw [h1]
      refine tendsto_finset_prod S_ram fun p hp => ?_
      have hpr := hSram_pr p hp
      have hdiv := (tendsto_locPartial1 hd hpr).div_const (target p)
      have hself : ((tauAdic d p * (1 - chiReal d p / (p : ℝ))) / deltaBase d p) / target p = 1 :=
        div_self (htarget_pos hpr).ne'
      rwa [hself] at hdiv
    -- Product of target p over P M tends to eulerProductAdic d / (baseSieveConst d * LOneChi d)
    have htau_lim : Tendsto (fun M : ℕ => ∏ p ∈ P M, tauAdic d p) atTop
        (𝓝 (eulerProductAdic d)) := by
      obtain ⟨E, _, hE⟩ := tendsto_eulerProductAdic hd_sq
      have hEq : eulerProductAdic d = E := by unfold eulerProductAdic; exact hE.limUnder_eq
      rwa [hEq]
    have hchi_inv_lim : Tendsto (fun M : ℕ => ∏ p ∈ P M, (1 - chiReal d p / (p : ℝ))) atTop
        (𝓝 ((LOneChi d)⁻¹)) := by
      have hinv := (tendsto_inv_one_sub_chi_prod hd_sq).inv₀ (LOneChi_pos hd_sq).ne'
      refine hinv.congr fun M => ?_
      rw [← Finset.prod_inv_distrib]
      exact Finset.prod_congr rfl fun p _ => inv_inv _
    have hdel_lim : Tendsto (fun M : ℕ => ∏ p ∈ P M, deltaBase d p) atTop
        (𝓝 (baseSieveConst d)) := by
      have hsum := (summable_log_deltaBase d).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
      have hexp := (Real.continuous_exp.tendsto _).comp hsum
      refine hexp.congr fun M => ?_
      dsimp only [Function.comp_apply, P]
      rw [← Finset.sum_filter, Real.exp_sum]
      refine Finset.prod_congr rfl fun p hp => ?_
      obtain ⟨hlo, _, _⟩ := deltaBase_bounds d (Finset.mem_filter.mp hp).2
      exact Real.exp_log (lt_of_lt_of_le (by norm_num) hlo)
    have htarget_prod_lim : Tendsto (fun M : ℕ => ∏ p ∈ P M, target p) atTop
        (𝓝 (eulerProductAdic d / (baseSieveConst d * LOneChi d))) := by
      have hcomb := (htau_lim.mul hchi_inv_lim).div hdel_lim (baseSieveConst_pos d).ne'
      have hval : (eulerProductAdic d * (LOneChi d)⁻¹) / baseSieveConst d =
          eulerProductAdic d / (baseSieveConst d * LOneChi d) := by
        field_simp [(baseSieveConst_pos d).ne', (LOneChi_pos hd_sq).ne']
      rw [hval] at hcomb
      refine hcomb.congr fun M => ?_
      dsimp only [Pi.mul_apply, Pi.div_apply]
      rw [← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
    have hmul_lim := hratio_lim.mul htarget_prod_lim
    rw [one_mul] at hmul_lim
    refine hmul_lim.congr' ?_
    filter_upwards [eventually_ge_atTop (max 2 (4 * d.natAbs))] with M hM
    have hM2 : 2 ≤ M := le_trans (le_max_left _ _) hM
    have hM4d : 4 * d.natAbs ≤ M := le_trans (le_max_right _ _) hM
    have hSram_sub : S_ram ⊆ P M := by
      intro p hp
      rcases Nat.mem_primeFactors.mp hp with ⟨hpr, hdvd, h4_ne⟩
      have hp_le : p ≤ 4 * d.natAbs := Nat.le_of_dvd (Nat.pos_of_ne_zero h4_ne) hdvd
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpr⟩
    rw [← Finset.prod_sdiff hSram_sub]
    conv_rhs => rw [← Finset.prod_sdiff hSram_sub]
    have hram_eq : (∏ p ∈ S_ram, (locPartial1 d p M / target p)) * (∏ p ∈ S_ram, target p) =
        ∏ p ∈ S_ram, locPartial1 d p M := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun p hp => div_mul_cancel₀ _ (htarget_pos (hSram_pr p hp)).ne'
    have hunram_eq : ∏ p ∈ P M \ S_ram, target p = ∏ p ∈ P M \ S_ram, locPartial1 d p M := by
      refine Finset.prod_congr rfl fun p hp => ?_
      rcases Finset.mem_sdiff.mp hp with ⟨hpP, hp_not_ram⟩
      have hpr : p.Prime := hP_pr M p hpP
      have hnd : ¬ (p ∣ 4 * d.natAbs) := fun hdvd =>
        hp_not_ram (Nat.mem_primeFactors.mpr ⟨hpr, hdvd, by have := Int.natAbs_pos.mpr hd; omega⟩)
      exact (locPartial1_eq_of_coprime hd hpr (hpr.coprime_iff_not_dvd.mpr hnd) hM2).symm
    rw [hunram_eq]
    calc (∏ p ∈ S_ram, (locPartial1 d p M / target p)) *
          ((∏ p ∈ P M \ S_ram, locPartial1 d p M) * (∏ p ∈ S_ram, target p))
        = (∏ p ∈ P M \ S_ram, locPartial1 d p M) *
            ((∏ p ∈ S_ram, (locPartial1 d p M / target p)) * (∏ p ∈ S_ram, target p)) := by ring
      _ = (∏ p ∈ P M \ S_ram, locPartial1 d p M) * (∏ p ∈ S_ram, locPartial1 d p M) := by
          rw [hram_eq]
  -- Pass to the limit M → ∞
  have habs_lim : Tendsto (fun M : ℕ => |(∏ p ∈ P M, locPartial1 d p M) - S_cube|) atTop
      (𝓝 |eulerProductAdic d / (baseSieveConst d * LOneChi d) - S_cube|) :=
    (hprod_lim.sub_const S_cube).abs
  have hev : ∀ᶠ M : ℕ in atTop,
      |(∏ p ∈ P M, locPartial1 d p M) - S_cube| ≤ C_H * (N : ℝ) ^ (-(1 / 4 : ℝ)) := by
    filter_upwards [eventually_ge_atTop N] with M hM
    exact hdiff_M hM
  have hlim_le := le_of_tendsto habs_lim hev
  rwa [abs_sub_comm] at hlim_le

/-! ### Section 3: 1D Harmonic Sum of `oneConvChi` and Polytope Convolution Unshifting -/

private lemma sum_Icc_one_eq_sum_range (M : ℕ) (f : ℕ → ℝ) :
    ∑ m ∈ Finset.Icc 1 M, f m = ∑ k ∈ Finset.range M, f (k + 1) := by
  induction M with
  | zero => simp
  | succ M ih =>
    have hins : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hins, Finset.sum_insert (by simp), ih, Finset.sum_range_succ, add_comm]

private lemma inv_sub_log_step_bounds {v : ℕ} (hv : 1 ≤ v) :
    0 ≤ 1 / (v : ℝ) - (Real.log ((v + 1 : ℕ) : ℝ) - Real.log (v : ℝ)) ∧
      1 / (v : ℝ) - (Real.log ((v + 1 : ℕ) : ℝ) - Real.log (v : ℝ)) ≤ 1 / (v : ℝ) ^ 2 := by
  have hv_pos : (0 : ℝ) < (v : ℝ) := by exact_mod_cast hv
  have hv1_pos : (0 : ℝ) < (v : ℝ) + 1 := by linarith
  have hcast1 : ((v + 1 : ℕ) : ℝ) = (v : ℝ) + 1 := by push_cast; rfl
  rw [hcast1]
  have hup : Real.log ((v : ℝ) + 1) - Real.log (v : ℝ) ≤ 1 / (v : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos hv1_pos hv_pos)
    rw [Real.log_div hv1_pos.ne' hv_pos.ne'] at h1
    have h2 : ((v : ℝ) + 1) / (v : ℝ) - 1 = 1 / (v : ℝ) := by field_simp [hv_pos.ne']; ring
    linarith
  have hlo : 1 / ((v : ℝ) + 1) ≤ Real.log ((v : ℝ) + 1) - Real.log (v : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos hv_pos hv1_pos)
    rw [Real.log_div hv_pos.ne' hv1_pos.ne'] at h1
    have h2 : (v : ℝ) / ((v : ℝ) + 1) - 1 = -(1 / ((v : ℝ) + 1)) := by
      field_simp [hv1_pos.ne']; ring
    linarith
  refine ⟨by linarith, ?_⟩
  have hdiff : 1 / (v : ℝ) - 1 / ((v : ℝ) + 1) ≤ 1 / (v : ℝ) ^ 2 := by
    have h1 : 1 / (v : ℝ) - 1 / ((v : ℝ) + 1) = 1 / ((v : ℝ) * ((v : ℝ) + 1)) := by
      field_simp [hv_pos.ne', hv1_pos.ne']; ring
    rw [h1]
    exact one_div_le_one_div_of_le (sq_pos_of_pos hv_pos) (by nlinarith)
  linarith

private lemma sum_inv_sq_le_two (M : ℕ) :
    ∑ m ∈ Finset.Icc 1 M, 1 / (m : ℝ) ^ 2 ≤ 2 := by
  by_cases hM0 : M = 0
  · subst hM0; simp
  · have hM1 : 1 ≤ M := Nat.pos_of_ne_zero hM0
    have hsplit : Finset.Icc 1 M = insert 1 (Finset.Icc 2 M) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have htail := sum_inv_sq_Icc_tail_le (T := 1) (N := M) le_rfl
    norm_num at htail ⊢
    linarith

private lemma abs_sum_inv_sub_log_le {M : ℕ} (hM : 1 ≤ M) :
    |(∑ m ∈ Finset.Icc 1 M, 1 / (m : ℝ)) - Real.log (M : ℝ)| ≤ 3 := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have htel : ∑ m ∈ Finset.Icc 1 M, (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ)) =
      Real.log ((M + 1 : ℕ) : ℝ) := by
    rw [sum_Icc_one_eq_sum_range]
    have h1 := Finset.sum_range_sub (fun k : ℕ => Real.log ((k + 1 : ℕ) : ℝ)) M
    simpa [Real.log_one] using h1
  have hdiff1_nn : 0 ≤ (∑ m ∈ Finset.Icc 1 M, 1 / (m : ℝ)) - Real.log ((M + 1 : ℕ) : ℝ) := by
    rw [← htel, ← Finset.sum_sub_distrib]
    exact Finset.sum_nonneg fun m hm => (inv_sub_log_step_bounds (Finset.mem_Icc.mp hm).1).1
  have hdiff1_le : (∑ m ∈ Finset.Icc 1 M, 1 / (m : ℝ)) - Real.log ((M + 1 : ℕ) : ℝ) ≤ 2 := by
    rw [← htel, ← Finset.sum_sub_distrib]
    exact le_trans
      (Finset.sum_le_sum fun m hm => (inv_sub_log_step_bounds (Finset.mem_Icc.mp hm).1).2)
      (sum_inv_sq_le_two M)
  have hstep_M := inv_sub_log_step_bounds hM
  have hinv_le1 : 1 / (M : ℝ) ≤ 1 := by
    have : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    exact div_le_one_of_le₀ this hM_pos.le
  have hlog_step_nn : 0 ≤ Real.log ((M + 1 : ℕ) : ℝ) - Real.log (M : ℝ) :=
    sub_nonneg.mpr (Real.log_le_log hM_pos (by exact_mod_cast Nat.le_succ M))
  rw [abs_le]
  constructor <;> linarith

private lemma abs_sum_oneConvChi_div_Icc_one_le {d : ℤ} (hd_sq : ¬ IsSquare d) :
    ∃ C_har : ℝ, 1 ≤ C_har ∧ ∀ {M : ℕ}, 1 ≤ M →
      |(∑ m ∈ Finset.Icc 1 M, oneConvChi d m / (m : ℝ)) - LOneChi d * Real.log (M : ℝ)| ≤ C_har := by
  have hd : d ≠ 0 := fun h0 => hd_sq ⟨0, by rw [h0]; ring⟩
  let S : ℕ → ℝ := fun m => ∑ k ∈ Finset.Icc 1 m, oneConvChi d k
  let E : ℕ → ℝ := fun m => S m - LOneChi d * (m : ℝ)
  have hE0 : E 0 = 0 := by dsimp [E, S]; simp
  have hE_bound : ∀ m : ℕ, |E m| ≤ (48 * d.natAbs : ℝ) * (Real.sqrt (m : ℝ) + 1) :=
    fun m => abs_sum_oneConvChi_sub_le hd_sq m
  have hterm_E : ∀ k : ℕ, oneConvChi d (k + 1) = LOneChi d + (E (k + 1) - E k) := by
    intro k
    have hS_step : S (k + 1) - S k = oneConvChi d (k + 1) := by
      dsimp [S]
      have hins : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hins, Finset.sum_insert (by simp)]; ring
    dsimp [E]; push_cast; linarith
  have hby_parts : ∀ n : ℕ,
      ∑ k ∈ Finset.range (n + 1), (E (k + 1) - E k) / ((k + 1 : ℕ) : ℝ) =
        E (n + 1) / ((n + 1 : ℕ) : ℝ) +
          ∑ m ∈ Finset.Icc 1 n, E m * (1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ)) := by
    intro n
    induction n with
    | zero => simp [hE0]
    | succ n ihn =>
      rw [Finset.sum_range_succ, ihn]
      have hins : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hins, Finset.sum_insert (by simp)]
      ring
  set C_rem : ℝ := (96 * d.natAbs : ℝ) + (96 * d.natAbs : ℝ) * (1 / (1 - (2 : ℝ) ^ (1 - (3 / 2 : ℝ))))
  have h2_lt1 : (2 : ℝ) ^ (1 - (3 / 2 : ℝ)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)
  have hCrem_nn : 0 ≤ C_rem := by
    dsimp [C_rem]
    have : 0 < 1 - (2 : ℝ) ^ (1 - (3 / 2 : ℝ)) := by linarith
    positivity
  refine ⟨max 1 (3 * LOneChi d + C_rem), le_max_left _ _, fun {M} hM => ?_⟩
  refine le_trans ?_ (le_max_right _ _)
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, M = n + 1 := ⟨M - 1, (Nat.sub_add_cancel hM).symm⟩
  have hdecomp :
      ∑ m ∈ Finset.Icc 1 (n + 1), oneConvChi d m / (m : ℝ) =
        LOneChi d * (∑ m ∈ Finset.Icc 1 (n + 1), 1 / (m : ℝ)) +
          ∑ k ∈ Finset.range (n + 1), (E (k + 1) - E k) / ((k + 1 : ℕ) : ℝ) := by
    rw [sum_Icc_one_eq_sum_range, sum_Icc_one_eq_sum_range, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hterm_E k, add_div, mul_one_div]
  rw [hdecomp, hby_parts n]
  have h1_part : |LOneChi d * (∑ m ∈ Finset.Icc 1 (n + 1), 1 / (m : ℝ)) -
      LOneChi d * Real.log ((n + 1 : ℕ) : ℝ)| ≤ 3 * LOneChi d := by
    rw [← mul_sub, abs_mul, abs_of_pos (LOneChi_pos hd_sq), mul_comm]
    exact mul_le_mul_of_nonneg_right (abs_sum_inv_sub_log_le (by omega)) (LOneChi_pos hd_sq).le
  have h2_end : |E (n + 1) / ((n + 1 : ℕ) : ℝ)| ≤ (96 * d.natAbs : ℝ) := by
    set M' : ℝ := ((n + 1 : ℕ) : ℝ)
    have hM'_ge1 : 1 ≤ M' := by dsimp [M']; exact_mod_cast (show 1 ≤ n + 1 by omega)
    have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one hM'_ge1
    rw [abs_div, abs_of_pos hM'_pos]
    have hsq_le : Real.sqrt M' + 1 ≤ 2 * M' := by
      have : Real.sqrt M' ≤ M' := by
        rw [Real.sqrt_le_left hM'_pos.le]; nlinarith
      linarith
    calc |E (n + 1)| / M'
        ≤ ((48 * d.natAbs : ℝ) * (Real.sqrt M' + 1)) / M' :=
          div_le_div_of_nonneg_right (hE_bound (n + 1)) hM'_pos.le
      _ ≤ ((48 * d.natAbs : ℝ) * (2 * M')) / M' :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hsq_le (by positivity)) hM'_pos.le
      _ = (96 * d.natAbs : ℝ) := by field_simp [hM'_pos.ne']; ring
  have h3_sum : |∑ m ∈ Finset.Icc 1 n, E m * (1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ))| ≤
      (96 * d.natAbs : ℝ) * (1 / (1 - (2 : ℝ) ^ (1 - (3 / 2 : ℝ)))) := by
    have hterm_le : ∀ m ∈ Finset.Icc 1 n,
        |E m * (1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ))| ≤
          (96 * d.natAbs : ℝ) * (m : ℝ) ^ (-(3 / 2 : ℝ)) := by
      intro m hm
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
      have hm_pos : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le zero_lt_one hm_ge1
      have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hdiff_nn : 0 ≤ 1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) :=
        sub_nonneg.mpr (one_div_le_one_div_of_le hm_pos (by exact_mod_cast Nat.le_succ m))
      have hdiff_le : 1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) ≤ (m : ℝ) ^ (-(2 : ℝ)) := by
        have h1 : 1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) = 1 / ((m : ℝ) * ((m + 1 : ℕ) : ℝ)) := by
          push_cast; field_simp [hm_pos.ne', (show (m : ℝ) + 1 ≠ 0 by linarith)]; ring
        have h2 : (m : ℝ) ^ (-(2 : ℝ)) = 1 / (m : ℝ) ^ 2 := by
          rw [Real.rpow_neg hm_pos.le, inv_eq_one_div]
          norm_cast
        rw [h1, h2]
        have hle_mul : (m : ℝ) ^ 2 ≤ (m : ℝ) * ((m + 1 : ℕ) : ℝ) := by
          push_cast; nlinarith
        exact one_div_le_one_div_of_le (sq_pos_of_pos hm_pos) hle_mul
      have hsq_rpow : Real.sqrt (m : ℝ) + 1 ≤ 2 * (m : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow]
        have : 1 ≤ Real.sqrt (m : ℝ) := by rw [Real.le_sqrt zero_le_one hm_pos.le]; linarith
        linarith
      rw [abs_mul, abs_of_nonneg hdiff_nn]
      calc |E m| * (1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ))
          ≤ ((48 * d.natAbs : ℝ) * (2 * (m : ℝ) ^ (1 / 2 : ℝ))) * (m : ℝ) ^ (-(2 : ℝ)) :=
            mul_le_mul
              (le_trans (hE_bound m) (mul_le_mul_of_nonneg_left hsq_rpow (by positivity)))
              hdiff_le hdiff_nn (by positivity)
        _ = (96 * d.natAbs : ℝ) * ((m : ℝ) ^ (1 / 2 : ℝ) * (m : ℝ) ^ (-(2 : ℝ))) := by ring
        _ = (96 * d.natAbs : ℝ) * (m : ℝ) ^ (-(3 / 2 : ℝ)) := by
            rw [← Real.rpow_add hm_pos]; norm_num
    calc |∑ m ∈ Finset.Icc 1 n, E m * (1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ))|
        ≤ ∑ m ∈ Finset.Icc 1 n, |E m * (1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ Finset.Icc 1 n, (96 * d.natAbs : ℝ) * (m : ℝ) ^ (-(3 / 2 : ℝ)) :=
          Finset.sum_le_sum hterm_le
      _ = (96 * d.natAbs : ℝ) * ∑ m ∈ Finset.Icc 1 n, (m : ℝ) ^ (-(3 / 2 : ℝ)) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (96 * d.natAbs : ℝ) * (1 / (1 - (2 : ℝ) ^ (1 - (3 / 2 : ℝ)))) :=
          mul_le_mul_of_nonneg_left (sum_rpow_neg_Icc_le (by norm_num : (1 : ℝ) < 3 / 2) n)
            (by positivity)
  have htri1 := abs_add_le
    (LOneChi d * (∑ m ∈ Finset.Icc 1 (n + 1), 1 / (m : ℝ)) - LOneChi d * Real.log ((n + 1 : ℕ) : ℝ))
    (E (n + 1) / ((n + 1 : ℕ) : ℝ) +
      ∑ m ∈ Finset.Icc 1 n, E m * (1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ)))
  have htri2 := abs_add_le (E (n + 1) / ((n + 1 : ℕ) : ℝ))
    (∑ m ∈ Finset.Icc 1 n, E m * (1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ)))
  have hrew_sub :
      (LOneChi d * (∑ m ∈ Finset.Icc 1 (n + 1), 1 / (m : ℝ)) +
        (E (n + 1) / ((n + 1 : ℕ) : ℝ) +
          ∑ m ∈ Finset.Icc 1 n, E m * (1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ)))) -
        LOneChi d * Real.log ((n + 1 : ℕ) : ℝ) =
      (LOneChi d * (∑ m ∈ Finset.Icc 1 (n + 1), 1 / (m : ℝ)) -
        LOneChi d * Real.log ((n + 1 : ℕ) : ℝ)) +
        (E (n + 1) / ((n + 1 : ℕ) : ℝ) +
          ∑ m ∈ Finset.Icc 1 n, E m * (1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ))) := by ring
  rw [hrew_sub]
  dsimp [C_rem]; linarith

private lemma log_two_le_one : Real.log 2 ≤ 1 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  linarith

private lemma abs_sum_oneConvChi_div_interval_approx {d : ℤ} (hd_sq : ¬ IsSquare d) :
    ∃ C_int : ℝ, 1 ≤ C_int ∧ ∀ {R_lo R_hi : ℝ}, 0 < R_lo → 0 < R_hi →
      |(∑ v3 ∈ Finset.Icc (max 1 ⌈R_lo⌉₊) ⌊R_hi⌋₊, oneConvChi d v3 / (v3 : ℝ)) -
        LOneChi d * max (Real.log R_hi - Real.log (max 1 R_lo)) 0| ≤ C_int := by
  obtain ⟨C_har, hChar_ge1, hChar⟩ := abs_sum_oneConvChi_div_Icc_one_le hd_sq
  have hL_pos : 0 < LOneChi d := LOneChi_pos hd_sq
  refine ⟨2 * C_har + 3 * LOneChi d, by linarith, fun {R_lo R_hi} hRlo hRhi => ?_⟩
  set A : ℕ := max 1 ⌈R_lo⌉₊
  set M : ℕ := ⌊R_hi⌋₊
  set r_lo : ℝ := max 1 R_lo
  have hA1 : 1 ≤ A := le_max_left 1 _
  have hrlo1 : 1 ≤ r_lo := le_max_left 1 _
  have hrlo_pos : 0 < r_lo := lt_of_lt_of_le zero_lt_one hrlo1
  -- Relate (A : ℝ) to r_lo: r_lo ≤ A < r_lo + 1 and 0 ≤ log A - log r_lo ≤ 1
  have hA_rlo : r_lo ≤ (A : ℝ) ∧ (A : ℝ) < r_lo + 1 ∧
      0 ≤ Real.log (A : ℝ) - Real.log r_lo ∧ Real.log (A : ℝ) - Real.log r_lo ≤ 1 := by
    by_cases hle1 : R_lo ≤ 1
    · have hr1 : r_lo = 1 := max_eq_left hle1
      have hceil_le1 : ⌈R_lo⌉₊ ≤ 1 := Nat.ceil_le.mpr (by simpa using hle1)
      have hA_eq1 : A = 1 := max_eq_left hceil_le1
      rw [hr1, hA_eq1]
      simp
    · push_neg at hle1
      have hr_eq : r_lo = R_lo := max_eq_right hle1.le
      have hceil_ge1 : 1 ≤ ⌈R_lo⌉₊ := by
        by_contra hlt
        have h0 : ⌈R_lo⌉₊ = 0 := by omega
        have : R_lo ≤ (0 : ℕ) := Nat.ceil_le.mp (h0 ▸ le_rfl)
        simp at this; linarith
      have hA_eq : A = ⌈R_lo⌉₊ := max_eq_right hceil_ge1
      rw [hr_eq, hA_eq]
      have hlo : R_lo ≤ (⌈R_lo⌉₊ : ℝ) := Nat.le_ceil R_lo
      have hhi : (⌈R_lo⌉₊ : ℝ) < R_lo + 1 := Nat.ceil_lt_add_one hRlo.le
      have h2r : (⌈R_lo⌉₊ : ℝ) ≤ 2 * R_lo := by linarith
      refine ⟨hlo, hhi, sub_nonneg.mpr (Real.log_le_log hRlo hlo), ?_⟩
      have hlog_le := Real.log_le_log (lt_of_lt_of_le hRlo hlo) h2r
      rw [Real.log_mul two_ne_zero hRlo.ne'] at hlog_le
      have := log_two_le_one
      linarith
  by_cases hAM : A ≤ M
  · -- First bound |(∑_{v3=A}^M ...) - LOneChi d * (log M - log A)| ≤ 2 * C_har + LOneChi d
    have hM1 : 1 ≤ M := le_trans hA1 hAM
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
    have hA_pos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA1
    have hsum_AM :
        |(∑ v3 ∈ Finset.Icc A M, oneConvChi d v3 / (v3 : ℝ)) -
          LOneChi d * (Real.log (M : ℝ) - Real.log (A : ℝ))| ≤
        2 * C_har + LOneChi d := by
      by_cases hA_eq1 : A = 1
      · rw [hA_eq1, Nat.cast_one, Real.log_one, sub_zero]
        have := hChar hM1
        linarith
      · have hA_ge2 : 2 ≤ A := by omega
        have hA1_pos : 1 ≤ A - 1 := by omega
        have hsub_set : Finset.Icc 1 (A - 1) ⊆ Finset.Icc 1 M :=
          Finset.Icc_subset_Icc_right (by omega)
        have hsdiff_eq : Finset.Icc 1 M \ Finset.Icc 1 (A - 1) = Finset.Icc A M := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_Icc]; omega
        have hsplit : ∑ v3 ∈ Finset.Icc A M, oneConvChi d v3 / (v3 : ℝ) =
            (∑ v3 ∈ Finset.Icc 1 M, oneConvChi d v3 / (v3 : ℝ)) -
              (∑ v3 ∈ Finset.Icc 1 (A - 1), oneConvChi d v3 / (v3 : ℝ)) := by
          rw [← hsdiff_eq, ← Finset.sum_sdiff hsub_set]; ring
        rw [hsplit]
        have h1 := hChar hM1
        have h2 := hChar hA1_pos
        have hlog_step : |Real.log (A : ℝ) - Real.log ((A - 1 : ℕ) : ℝ)| ≤ 1 := by
          have hAp : ((A - 1 : ℕ) + 1 : ℕ) = A := Nat.sub_add_cancel hA1
          have hst := inv_sub_log_step_bounds hA1_pos
          rw [hAp] at hst
          have hnn : 0 ≤ Real.log (A : ℝ) - Real.log ((A - 1 : ℕ) : ℝ) :=
            sub_nonneg.mpr (Real.log_le_log (by exact_mod_cast hA1_pos) (by exact_mod_cast (Nat.sub_le A 1)))
          have hinv1 : 1 / ((A - 1 : ℕ) : ℝ) ≤ 1 :=
            div_le_one_of_le₀ (by exact_mod_cast hA1_pos) (by positivity)
          rw [abs_of_nonneg hnn]; linarith
        have hrew :
            ((∑ v3 ∈ Finset.Icc 1 M, oneConvChi d v3 / (v3 : ℝ)) -
              (∑ v3 ∈ Finset.Icc 1 (A - 1), oneConvChi d v3 / (v3 : ℝ))) -
              LOneChi d * (Real.log (M : ℝ) - Real.log (A : ℝ)) =
            ((∑ v3 ∈ Finset.Icc 1 M, oneConvChi d v3 / (v3 : ℝ)) - LOneChi d * Real.log (M : ℝ)) -
              ((∑ v3 ∈ Finset.Icc 1 (A - 1), oneConvChi d v3 / (v3 : ℝ)) -
                LOneChi d * Real.log ((A - 1 : ℕ) : ℝ)) +
              LOneChi d * (Real.log (A : ℝ) - Real.log ((A - 1 : ℕ) : ℝ)) := by ring
        rw [hrew]
        have t1 := abs_add_le
          (((∑ v3 ∈ Finset.Icc 1 M, oneConvChi d v3 / (v3 : ℝ)) - LOneChi d * Real.log (M : ℝ)) -
            ((∑ v3 ∈ Finset.Icc 1 (A - 1), oneConvChi d v3 / (v3 : ℝ)) -
              LOneChi d * Real.log ((A - 1 : ℕ) : ℝ)))
          (LOneChi d * (Real.log (A : ℝ) - Real.log ((A - 1 : ℕ) : ℝ)))
        have t2 := abs_sub
          ((∑ v3 ∈ Finset.Icc 1 M, oneConvChi d v3 / (v3 : ℝ)) - LOneChi d * Real.log (M : ℝ))
          ((∑ v3 ∈ Finset.Icc 1 (A - 1), oneConvChi d v3 / (v3 : ℝ)) -
            LOneChi d * Real.log ((A - 1 : ℕ) : ℝ))
        have t3 : |LOneChi d * (Real.log (A : ℝ) - Real.log ((A - 1 : ℕ) : ℝ))| ≤ LOneChi d := by
          rw [abs_mul, abs_of_pos hL_pos]
          exact le_trans (mul_le_mul_of_nonneg_left hlog_step hL_pos.le) (by linarith)
        linarith
    -- Compare log M - log A with max (log R_hi - log r_lo) 0
    have hM_le_Rhi : (M : ℝ) ≤ R_hi := Nat.floor_le hRhi.le
    have hRhi_lt : R_hi < (M : ℝ) + 1 := Nat.lt_floor_add_one R_hi
    have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
    have hRhi_le_2M : R_hi ≤ 2 * (M : ℝ) := by linarith
    have hlogM_diff_nn : 0 ≤ Real.log R_hi - Real.log (M : ℝ) :=
      sub_nonneg.mpr (Real.log_le_log hM_pos hM_le_Rhi)
    have hlogM_diff_le1 : Real.log R_hi - Real.log (M : ℝ) ≤ 1 := by
      have h1 := Real.log_le_log hRhi hRhi_le_2M
      rw [Real.log_mul two_ne_zero hM_pos.ne'] at h1
      have := log_two_le_one
      linarith
    have hrlo_le_Rhi : r_lo ≤ R_hi :=
      le_trans hA_rlo.1 (le_trans (by exact_mod_cast hAM) hM_le_Rhi)
    have hmax_eq : max (Real.log R_hi - Real.log r_lo) 0 = Real.log R_hi - Real.log r_lo :=
      max_eq_left (sub_nonneg.mpr (Real.log_le_log hrlo_pos hrlo_le_Rhi))
    rw [hmax_eq]
    have hlog_err : |(Real.log (M : ℝ) - Real.log (A : ℝ)) - (Real.log R_hi - Real.log r_lo)| ≤ 2 := by
      rw [abs_le]; constructor <;> linarith [hA_rlo.2.2.1, hA_rlo.2.2.2]
    have hrew2 :
        (∑ v3 ∈ Finset.Icc A M, oneConvChi d v3 / (v3 : ℝ)) -
          LOneChi d * (Real.log R_hi - Real.log r_lo) =
        ((∑ v3 ∈ Finset.Icc A M, oneConvChi d v3 / (v3 : ℝ)) -
          LOneChi d * (Real.log (M : ℝ) - Real.log (A : ℝ))) +
        LOneChi d * ((Real.log (M : ℝ) - Real.log (A : ℝ)) - (Real.log R_hi - Real.log r_lo)) := by
      ring
    rw [hrew2]
    have t1 := abs_add_le
      ((∑ v3 ∈ Finset.Icc A M, oneConvChi d v3 / (v3 : ℝ)) -
        LOneChi d * (Real.log (M : ℝ) - Real.log (A : ℝ)))
      (LOneChi d * ((Real.log (M : ℝ) - Real.log (A : ℝ)) - (Real.log R_hi - Real.log r_lo)))
    have t2 : |LOneChi d * ((Real.log (M : ℝ) - Real.log (A : ℝ)) - (Real.log R_hi - Real.log r_lo))| ≤
        2 * LOneChi d := by
      rw [abs_mul, abs_of_pos hL_pos, mul_comm]
      exact mul_le_mul_of_nonneg_right hlog_err hL_pos.le
    linarith
  · -- M < A: Finset.Icc A M = ∅ and R_hi < M + 1 ≤ A < r_lo + 1 ≤ 2 * r_lo
    have hMA : M < A := Nat.lt_of_not_le hAM
    have hempty : Finset.Icc A M = ∅ := Finset.Icc_eq_empty_of_lt hMA
    rw [hempty, Finset.sum_empty, zero_sub, abs_neg]
    have hMA_cast : (M : ℝ) + 1 ≤ (A : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hMA)
    have hRhi_lt_2rlo : R_hi < 2 * r_lo := by
      have h1 : R_hi < (M : ℝ) + 1 := Nat.lt_floor_add_one R_hi
      linarith [hA_rlo.2.1]
    have hlog_le1 : Real.log R_hi - Real.log r_lo ≤ 1 := by
      have h1 := Real.log_le_log hRhi hRhi_lt_2rlo.le
      rw [Real.log_mul two_ne_zero hrlo_pos.ne'] at h1
      have := log_two_le_one
      linarith
    have hmax_le1 : max (Real.log R_hi - Real.log r_lo) 0 ≤ 1 :=
      max_le hlog_le1 zero_le_one
    have hmax_nn : 0 ≤ max (Real.log R_hi - Real.log r_lo) 0 := le_max_right _ _
    rw [abs_of_nonneg (mul_nonneg hL_pos.le hmax_nn)]
    have hprod_le : LOneChi d * max (Real.log R_hi - Real.log r_lo) 0 ≤ LOneChi d * 1 :=
      mul_le_mul_of_nonneg_left hmax_le1 hL_pos.le
    linarith

/-- Unshifted continuous `t₃`-slice length of the effective-cone polytope on `[0, 1]²`. -/
private def sliceLen (t1 t2 : ℝ) : ℝ :=
  max (min ((1 + t2 - 2 * t1) / 2) ((1 + t1 - 2 * t2) / 2) - max 0 (2 * t1 + 2 * t2 - 1)) 0

private def rLo (B T3 : ℝ) (u1 u2 u3 v1 v2 : ℕ) : ℝ :=
  (T3 * ((u1 * v1 : ℕ) : ℝ) ^ 2 * ((u2 * v2 : ℕ) : ℝ) ^ 2) / (B * (u3 : ℝ))

private def rHi (B T3 : ℝ) (u1 u2 u3 v1 v2 : ℕ) : ℝ :=
  min (Real.sqrt ((B * ((u2 * v2 : ℕ) : ℝ)) / (T3 * ((u1 * v1 : ℕ) : ℝ) ^ 2 * (u3 : ℝ) ^ 2)))
      (Real.sqrt ((B * ((u1 * v1 : ℕ) : ℝ)) / (T3 * ((u2 * v2 : ℕ) : ℝ) ^ 2 * (u3 : ℝ) ^ 2)))

private lemma outerNatPolytope_auto_le_floor {B T3 : ℝ} (hB1 : 1 ≤ B) (hT3 : 1 ≤ T3)
    {w1 w2 M0 : ℕ} (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2) (hM0 : 1 ≤ M0)
    (h1 : T3 * (w1 : ℝ) ^ 2 * (w2 : ℝ) ^ 2 ≤ B * (M0 : ℝ))
    (h2 : T3 * (w1 : ℝ) ^ 2 * (M0 : ℝ) ^ 2 ≤ B * (w2 : ℝ))
    (h3 : T3 * (w2 : ℝ) ^ 2 * (M0 : ℝ) ^ 2 ≤ B * (w1 : ℝ)) :
    w1 ≤ ⌊B⌋₊ ∧ w2 ≤ ⌊B⌋₊ ∧ M0 ≤ ⌊B⌋₊ := by
  have hB_nn : 0 ≤ B := le_trans zero_le_one hB1
  have hw1_r : (1 : ℝ) ≤ (w1 : ℝ) := by exact_mod_cast hw1
  have hw2_r : (1 : ℝ) ≤ (w2 : ℝ) := by exact_mod_cast hw2
  have hM0_r : (1 : ℝ) ≤ (M0 : ℝ) := by exact_mod_cast hM0
  have hB2_le_B4 : B ^ 2 ≤ B ^ 4 := pow_le_pow_right₀ hB1 (by decide)
  have hbound : ∀ {a b c : ℝ}, 1 ≤ a → 1 ≤ b → 1 ≤ c →
      T3 * a ^ 2 * b ^ 2 ≤ B * c → T3 * a ^ 2 * c ^ 2 ≤ B * b → a ≤ B := by
    intro a b c ha hb hc hab hac
    have hprod : (T3 * a ^ 2 * b ^ 2) * (T3 * a ^ 2 * c ^ 2) ≤ (B * c) * (B * b) :=
      mul_le_mul hab hac (by positivity) (by positivity)
    have hbc_pos : 0 < b * c := by positivity
    have ha4_bc : a ^ 4 * (b * c) ≤ B ^ 2 * (b * c) := by
      have hge1 : 1 ≤ T3 ^ 2 * b * c :=
        one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hT3) hb) hc
      calc a ^ 4 * (b * c) = 1 * (a ^ 4 * (b * c)) := (one_mul _).symm
        _ ≤ (T3 ^ 2 * b * c) * (a ^ 4 * (b * c)) :=
            mul_le_mul_of_nonneg_right hge1 (by positivity)
        _ = (T3 * a ^ 2 * b ^ 2) * (T3 * a ^ 2 * c ^ 2) := by ring
        _ ≤ (B * c) * (B * b) := hprod
        _ = B ^ 2 * (b * c) := by ring
    have ha4 : a ^ 4 ≤ B ^ 4 := le_trans (le_of_mul_le_mul_right ha4_bc hbc_pos) hB2_le_B4
    by_contra hgt
    push_neg at hgt
    have : B ^ 4 < a ^ 4 := pow_lt_pow_left₀ hgt hB_nn (by decide)
    linarith
  exact ⟨Nat.le_floor (hbound hw1_r hw2_r hM0_r h1 h2),
    Nat.le_floor (hbound hw2_r hw1_r hM0_r (by nlinarith) h3),
    Nat.le_floor (hbound hM0_r hw1_r hw2_r (by nlinarith) (by nlinarith))⟩

private lemma mem_v3_interval_iff {B T3 : ℝ} (hB1 : 1 ≤ B) (hT3 : 1 ≤ T3)
    {u1 u2 u3 v1 v2 : ℕ} (hu1 : 1 ≤ u1) (hu2 : 1 ≤ u2) (hu3 : 1 ≤ u3)
    (hv1 : 1 ≤ v1) (hv2 : 1 ≤ v2) (v3 : ℕ) :
    v3 ∈ Finset.Icc (max 1 ⌈rLo B T3 u1 u2 u3 v1 v2⌉₊) ⌊rHi B T3 u1 u2 u3 v1 v2⌋₊ ↔
      1 ≤ v3 ∧ (u1 * v1, u2 * v2, u3 * v3) ∈ outerNatPolytope B T3 := by
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one hB1
  have hT3_pos : 0 < T3 := lt_of_lt_of_le zero_lt_one hT3
  have hw1_pos : 1 ≤ u1 * v1 := Nat.mul_pos hu1 hv1
  have hw2_pos : 1 ≤ u2 * v2 := Nat.mul_pos hu2 hv2
  have hw1_r : (0 : ℝ) < ((u1 * v1 : ℕ) : ℝ) := by exact_mod_cast hw1_pos
  have hw2_r : (0 : ℝ) < ((u2 * v2 : ℕ) : ℝ) := by exact_mod_cast hw2_pos
  have hu3_r : (0 : ℝ) < (u3 : ℝ) := by exact_mod_cast hu3
  have hrHi_nn : 0 ≤ rHi B T3 u1 u2 u3 v1 v2 := by
    unfold rHi; exact le_min (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [Finset.mem_Icc, max_le_iff, Nat.ceil_le, Nat.le_floor_iff hrHi_nn]
  unfold rLo rHi outerNatPolytope
  rw [le_min_iff, div_le_iff₀ (mul_pos hB_pos hu3_r)]
  constructor
  · rintro ⟨⟨hv3_1, hP1⟩, hP2_sq, hP3_sq⟩
    have h1 : T3 * ((u1 * v1 : ℕ) : ℝ) ^ 2 * ((u2 * v2 : ℕ) : ℝ) ^ 2 ≤
        B * ((u3 * v3 : ℕ) : ℝ) := by
      push_cast at hP1 ⊢; linarith
    have h2 : T3 * ((u1 * v1 : ℕ) : ℝ) ^ 2 * ((u3 * v3 : ℕ) : ℝ) ^ 2 ≤
        B * ((u2 * v2 : ℕ) : ℝ) := by
      have hsq := (Real.le_sqrt (Nat.cast_nonneg v3) (by positivity)).mp hP2_sq
      rw [le_div_iff₀ (by positivity)] at hsq
      push_cast at hsq ⊢; linarith
    have h3 : T3 * ((u2 * v2 : ℕ) : ℝ) ^ 2 * ((u3 * v3 : ℕ) : ℝ) ^ 2 ≤
        B * ((u1 * v1 : ℕ) : ℝ) := by
      have hsq := (Real.le_sqrt (Nat.cast_nonneg v3) (by positivity)).mp hP3_sq
      rw [le_div_iff₀ (by positivity)] at hsq
      push_cast at hsq ⊢; linarith
    obtain ⟨h1N, h2N, h3N⟩ :=
      outerNatPolytope_auto_le_floor hB1 hT3 hw1_pos hw2_pos (Nat.mul_pos hu3 hv3_1) h1 h2 h3
    refine ⟨hv3_1, Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨hw1_pos, h1N⟩, Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨hw2_pos, h2N⟩, Finset.mem_Icc.mpr ⟨Nat.mul_pos hu3 hv3_1, h3N⟩⟩⟩,
      h1, h2, h3⟩⟩
  · rintro ⟨hv3_1, hmem⟩
    rcases Finset.mem_filter.mp hmem with ⟨_, h1, h2, h3⟩
    refine ⟨⟨hv3_1, by push_cast at h1 ⊢; linarith⟩, ?_, ?_⟩
    · rw [Real.le_sqrt (Nat.cast_nonneg v3) (by positivity), le_div_iff₀ (by positivity)]
      push_cast at h2 ⊢; linarith
    · rw [Real.le_sqrt (Nat.cast_nonneg v3) (by positivity), le_div_iff₀ (by positivity)]
      push_cast at h3 ⊢; linarith

private lemma outerNatPolytope_conv_eq {d : ℤ} (hd : d ≠ 0) {B T3 : ℝ}
    (hB1 : 1 ≤ B) (hT3 : 1 ≤ T3) :
    let N : ℕ := ⌊B⌋₊
    ∑ t ∈ outerNatPolytope B T3,
      normSieveWeight d t.1 t.2.1 t.2.2 / ((t.1 : ℝ) * (t.2.1 : ℝ) * (t.2.2 : ℝ)) =
    ∑ u ∈ Finset.Icc 1 N ×ˢ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N),
      (normConvH d u.1 u.2.1 u.2.2 / ((u.1 : ℝ) * (u.2.1 : ℝ) * (u.2.2 : ℝ))) *
        ∑ v1 ∈ Finset.Icc 1 N, ∑ v2 ∈ Finset.Icc 1 N,
          (1 / ((v1 : ℝ) * (v2 : ℝ))) *
            ∑ v3 ∈ Finset.Icc (max 1 ⌈rLo B T3 u.1 u.2.1 u.2.2 v1 v2⌉₊)
              ⌊rHi B T3 u.1 u.2.1 u.2.2 v1 v2⌋₊,
              oneConvChi d v3 / (v3 : ℝ) := by
  intro N
  -- Expand LHS via normSieveWeight_eq_sum_divisors_normConvH
  have hlhs :
      ∑ t ∈ outerNatPolytope B T3,
        normSieveWeight d t.1 t.2.1 t.2.2 / ((t.1 : ℝ) * (t.2.1 : ℝ) * (t.2.2 : ℝ)) =
      ∑ p ∈ (outerNatPolytope B T3).sigma
        (fun t => t.1.divisors ×ˢ (t.2.1.divisors ×ˢ t.2.2.divisors)),
        (normConvH d p.2.1 p.2.2.1 p.2.2.2 * oneConvChi d (p.1.2.2 / p.2.2.2)) /
          ((p.1.1 : ℝ) * (p.1.2.1 : ℝ) * (p.1.2.2 : ℝ)) := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun t ht => ?_
    rcases Finset.mem_filter.mp ht with ⟨hbox, _⟩
    rw [Finset.mem_product, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc, Finset.mem_Icc] at hbox
    rw [normSieveWeight_eq_sum_divisors_normConvH hd hbox.1.1 hbox.2.1.1 hbox.2.2.1,
      Finset.sum_product]
    simp_rw [Finset.sum_product, Finset.sum_div]
  set Cube := Finset.Icc 1 N ×ˢ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N)
  let RhsSet := Cube.sigma fun u =>
    (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).sigma fun v12 =>
      Finset.Icc (max 1 ⌈rLo B T3 u.1 u.2.1 u.2.2 v12.1 v12.2⌉₊)
        ⌊rHi B T3 u.1 u.2.1 u.2.2 v12.1 v12.2⌋₊
  have hrhs :
      (∑ u ∈ Cube,
        (normConvH d u.1 u.2.1 u.2.2 / ((u.1 : ℝ) * (u.2.1 : ℝ) * (u.2.2 : ℝ))) *
          ∑ v1 ∈ Finset.Icc 1 N, ∑ v2 ∈ Finset.Icc 1 N,
            (1 / ((v1 : ℝ) * (v2 : ℝ))) *
              ∑ v3 ∈ Finset.Icc (max 1 ⌈rLo B T3 u.1 u.2.1 u.2.2 v1 v2⌉₊)
                ⌊rHi B T3 u.1 u.2.1 u.2.2 v1 v2⌋₊,
                oneConvChi d v3 / (v3 : ℝ)) =
      ∑ q ∈ RhsSet,
        (normConvH d q.1.1 q.1.2.1 q.1.2.2 * oneConvChi d q.2.2) /
          (((q.1.1 * q.2.1.1 : ℕ) : ℝ) * ((q.1.2.1 * q.2.1.2 : ℕ) : ℝ) *
            ((q.1.2.2 * q.2.2 : ℕ) : ℝ)) := by
    dsimp [RhsSet]
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_sigma, Finset.sum_product, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v1 _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v2 _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v3 _ => ?_
    push_cast; ring
  rw [hlhs, hrhs]
  symm
  refine Finset.sum_bij
    (fun q _ => ⟨(q.1.1 * q.2.1.1, q.1.2.1 * q.2.1.2, q.1.2.2 * q.2.2), q.1⟩)
    ?_ ?_ ?_ ?_
  · rintro ⟨⟨u1, u2, u3⟩, ⟨⟨v1, v2⟩, v3⟩⟩ hq
    dsimp [RhsSet] at hq
    rcases Finset.mem_sigma.mp hq with ⟨huC, hqv⟩
    rcases Finset.mem_sigma.mp hqv with ⟨hv12, hv3⟩
    rw [Finset.mem_product, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc, Finset.mem_Icc] at huC
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hv12
    obtain ⟨hv3_1, hpoly⟩ :=
      (mem_v3_interval_iff hB1 hT3 huC.1.1 huC.2.1.1 huC.2.2.1 hv12.1.1 hv12.2.1 v3).mp hv3
    refine Finset.mem_sigma.mpr ⟨hpoly, Finset.mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨dvd_mul_right u1 v1,
        mul_ne_zero (Nat.ne_of_gt huC.1.1) (Nat.ne_of_gt hv12.1.1)⟩,
       Finset.mem_product.mpr
        ⟨Nat.mem_divisors.mpr ⟨dvd_mul_right u2 v2,
          mul_ne_zero (Nat.ne_of_gt huC.2.1.1) (Nat.ne_of_gt hv12.2.1)⟩,
         Nat.mem_divisors.mpr ⟨dvd_mul_right u3 v3,
          mul_ne_zero (Nat.ne_of_gt huC.2.2.1) (Nat.ne_of_gt hv3_1)⟩⟩⟩⟩
  · rintro ⟨⟨u1, u2, u3⟩, ⟨⟨v1, v2⟩, v3⟩⟩ hq1 ⟨⟨u1', u2', u3'⟩, ⟨⟨v1', v2'⟩, v3'⟩⟩ hq2 heq
    dsimp [RhsSet] at hq1
    rcases Finset.mem_sigma.mp hq1 with ⟨huC, _⟩
    rw [Finset.mem_product, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc, Finset.mem_Icc] at huC
    have hfst := (Sigma.mk.inj heq).1
    have hsnd : (u1, u2, u3) = (u1', u2', u3') := eq_of_heq (Sigma.mk.inj heq).2
    rcases Prod.mk.inj hsnd with ⟨rfl, hsnd2⟩
    rcases Prod.mk.inj hsnd2 with ⟨rfl, rfl⟩
    rcases Prod.mk.inj hfst with ⟨hm1, hfst2⟩
    rcases Prod.mk.inj hfst2 with ⟨hm2, hm3⟩
    have hv1_eq : v1 = v1' := Nat.eq_of_mul_eq_mul_left huC.1.1 hm1
    have hv2_eq : v2 = v2' := Nat.eq_of_mul_eq_mul_left huC.2.1.1 hm2
    have hv3_eq : v3 = v3' := Nat.eq_of_mul_eq_mul_left huC.2.2.1 hm3
    subst hv1_eq; subst hv2_eq; subst hv3_eq; rfl
  · rintro ⟨⟨w1, w2, M0⟩, ⟨u1, u2, u3⟩⟩ hp
    rcases Finset.mem_sigma.mp hp with ⟨hpoly, hdiv⟩
    rcases Finset.mem_filter.mp hpoly with ⟨hbox, _⟩
    rw [Finset.mem_product, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc, Finset.mem_Icc] at hbox
    rw [Finset.mem_product, Finset.mem_product, Nat.mem_divisors, Nat.mem_divisors,
      Nat.mem_divisors] at hdiv
    set v1 := w1 / u1
    set v2 := w2 / u2
    set v3 := M0 / u3
    have hw1_eq : u1 * v1 = w1 := Nat.mul_div_cancel' hdiv.1.1
    have hw2_eq : u2 * v2 = w2 := Nat.mul_div_cancel' hdiv.2.1.1
    have hM0_eq : u3 * v3 = M0 := Nat.mul_div_cancel' hdiv.2.2.1
    have hu1_pos : 1 ≤ u1 := Nat.pos_of_dvd_of_pos hdiv.1.1 hbox.1.1
    have hu2_pos : 1 ≤ u2 := Nat.pos_of_dvd_of_pos hdiv.2.1.1 hbox.2.1.1
    have hu3_pos : 1 ≤ u3 := Nat.pos_of_dvd_of_pos hdiv.2.2.1 hbox.2.2.1
    have hu1_le : u1 ≤ N := le_trans (Nat.le_of_dvd hbox.1.1 hdiv.1.1) hbox.1.2
    have hu2_le : u2 ≤ N := le_trans (Nat.le_of_dvd hbox.2.1.1 hdiv.2.1.1) hbox.2.1.2
    have hu3_le : u3 ≤ N := le_trans (Nat.le_of_dvd hbox.2.2.1 hdiv.2.2.1) hbox.2.2.2
    have hv1_pos : 1 ≤ v1 := Nat.pos_of_ne_zero fun hz =>
      Nat.ne_of_gt hbox.1.1 (by rw [← hw1_eq, hz, mul_zero])
    have hv2_pos : 1 ≤ v2 := Nat.pos_of_ne_zero fun hz =>
      Nat.ne_of_gt hbox.2.1.1 (by rw [← hw2_eq, hz, mul_zero])
    have hv3_pos : 1 ≤ v3 := Nat.pos_of_ne_zero fun hz =>
      Nat.ne_of_gt hbox.2.2.1 (by rw [← hM0_eq, hz, mul_zero])
    have hv1_le : v1 ≤ N := le_trans (Nat.div_le_self w1 u1) hbox.1.2
    have hv2_le : v2 ≤ N := le_trans (Nat.div_le_self w2 u2) hbox.2.1.2
    have hv3_mem : v3 ∈ Finset.Icc (max 1 ⌈rLo B T3 u1 u2 u3 v1 v2⌉₊)
        ⌊rHi B T3 u1 u2 u3 v1 v2⌋₊ := by
      rw [mem_v3_interval_iff hB1 hT3 hu1_pos hu2_pos hu3_pos hv1_pos hv2_pos v3,
        hw1_eq, hw2_eq, hM0_eq]
      exact ⟨hv3_pos, hpoly⟩
    refine ⟨⟨(u1, u2, u3), ⟨(v1, v2), v3⟩⟩, ?_, ?_⟩
    · dsimp [RhsSet]
      exact Finset.mem_sigma.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hu1_pos, hu1_le⟩,
          Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hu2_pos, hu2_le⟩,
            Finset.mem_Icc.mpr ⟨hu3_pos, hu3_le⟩⟩⟩,
         Finset.mem_sigma.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hv1_pos, hv1_le⟩,
            Finset.mem_Icc.mpr ⟨hv2_pos, hv2_le⟩⟩, hv3_mem⟩⟩
    · dsimp only
      rw [hw1_eq, hw2_eq, hM0_eq]
  · rintro ⟨⟨u1, u2, u3⟩, ⟨⟨v1, v2⟩, v3⟩⟩ hq
    dsimp [RhsSet] at hq
    rcases Finset.mem_sigma.mp hq with ⟨huC, _⟩
    rw [Finset.mem_product, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc, Finset.mem_Icc] at huC
    dsimp only
    rw [Nat.mul_div_cancel_left v3 huC.2.2.1]

private lemma abs_max_sub_max_le (a1 b1 a2 b2 : ℝ) :
    |max a1 b1 - max a2 b2| ≤ max |a1 - a2| |b1 - b2| := by
  rw [abs_le]
  constructor
  · have h1 : a2 ≤ a1 + max |a1 - a2| |b1 - b2| := by
      have := le_trans (neg_le_abs (a1 - a2)) (le_max_left _ |b1 - b2|); linarith
    have h2 : b2 ≤ b1 + max |a1 - a2| |b1 - b2| := by
      have := le_trans (neg_le_abs (b1 - b2)) (le_max_right |a1 - a2| _); linarith
    have hm : max a2 b2 ≤ max a1 b1 + max |a1 - a2| |b1 - b2| :=
      max_le (le_trans h1 (add_le_add (le_max_left a1 b1) le_rfl))
        (le_trans h2 (add_le_add (le_max_right a1 b1) le_rfl))
    linarith
  · have h1 : a1 ≤ a2 + max |a1 - a2| |b1 - b2| := by
      have := le_trans (le_abs_self (a1 - a2)) (le_max_left _ |b1 - b2|); linarith
    have h2 : b1 ≤ b2 + max |a1 - a2| |b1 - b2| := by
      have := le_trans (le_abs_self (b1 - b2)) (le_max_right |a1 - a2| _); linarith
    have hm : max a1 b1 ≤ max a2 b2 + max |a1 - a2| |b1 - b2| :=
      max_le (le_trans h1 (add_le_add (le_max_left a2 b2) le_rfl))
        (le_trans h2 (add_le_add (le_max_right a2 b2) le_rfl))
    linarith

private lemma abs_min_sub_min_le (a1 b1 a2 b2 : ℝ) :
    |min a1 b1 - min a2 b2| ≤ max |a1 - a2| |b1 - b2| := by
  have h : min a1 b1 - min a2 b2 = -(max (-a1) (-b1) - max (-a2) (-b2)) := by
    simp only [min_def, max_def]; split_ifs <;> linarith
  rw [h, abs_neg]
  have hm := abs_max_sub_max_le (-a1) (-b1) (-a2) (-b2)
  have e1 : |-a1 - -a2| = |a1 - a2| := by rw [← abs_neg]; ring_nf
  have e2 : |-b1 - -b2| = |b1 - b2| := by rw [← abs_neg]; ring_nf
  rwa [e1, e2] at hm

private lemma abs_log_unshift_le {B T3 : ℝ} (hB : 16 ≤ B) (hT3 : 1 ≤ T3)
    {u1 u2 u3 v1 v2 : ℕ} (hu1 : 1 ≤ u1) (hu2 : 1 ≤ u2) (hu3 : 1 ≤ u3)
    (hv1 : 1 ≤ v1) (hv2 : 1 ≤ v2) :
    |max (Real.log (rHi B T3 u1 u2 u3 v1 v2) - Real.log (max 1 (rLo B T3 u1 u2 u3 v1 v2))) 0 -
      Real.log B * sliceLen (Real.log (v1 : ℝ) / Real.log B) (Real.log (v2 : ℝ) / Real.log B)| ≤
    2 * Real.log T3 + 4 * Real.log ((u1 : ℝ) * (u2 : ℝ) * (u3 : ℝ)) := by
  have hB_pos : 0 < B := by linarith
  have hT3_pos : 0 < T3 := lt_of_lt_of_le zero_lt_one hT3
  obtain ⟨_, hL2, _⟩ := log_bounds_of_ge_sixteen hB
  set L : ℝ := Real.log B
  have hL_pos : 0 < L := by linarith
  have hu1_r : (1 : ℝ) ≤ (u1 : ℝ) := by exact_mod_cast hu1
  have hu2_r : (1 : ℝ) ≤ (u2 : ℝ) := by exact_mod_cast hu2
  have hu3_r : (1 : ℝ) ≤ (u3 : ℝ) := by exact_mod_cast hu3
  have hv1_r : (1 : ℝ) ≤ (v1 : ℝ) := by exact_mod_cast hv1
  have hv2_r : (1 : ℝ) ≤ (v2 : ℝ) := by exact_mod_cast hv2
  have hu1_pos : (0 : ℝ) < (u1 : ℝ) := lt_of_lt_of_le zero_lt_one hu1_r
  have hu2_pos : (0 : ℝ) < (u2 : ℝ) := lt_of_lt_of_le zero_lt_one hu2_r
  have hu3_pos : (0 : ℝ) < (u3 : ℝ) := lt_of_lt_of_le zero_lt_one hu3_r
  have hv1_pos : (0 : ℝ) < (v1 : ℝ) := lt_of_lt_of_le zero_lt_one hv1_r
  have hv2_pos : (0 : ℝ) < (v2 : ℝ) := lt_of_lt_of_le zero_lt_one hv2_r
  have hlogT3_nn : 0 ≤ Real.log T3 := Real.log_nonneg hT3
  have hlogu1_nn : 0 ≤ Real.log (u1 : ℝ) := Real.log_nonneg hu1_r
  have hlogu2_nn : 0 ≤ Real.log (u2 : ℝ) := Real.log_nonneg hu2_r
  have hlogu3_nn : 0 ≤ Real.log (u3 : ℝ) := Real.log_nonneg hu3_r
  have hlogu_sum : Real.log ((u1 : ℝ) * (u2 : ℝ) * (u3 : ℝ)) =
      Real.log (u1 : ℝ) + Real.log (u2 : ℝ) + Real.log (u3 : ℝ) := by
    rw [Real.log_mul (mul_ne_zero hu1_pos.ne' hu2_pos.ne') hu3_pos.ne',
      Real.log_mul hu1_pos.ne' hu2_pos.ne']
  -- 1. Rewrite L * sliceLen
  have hL_slice :
      L * sliceLen (Real.log (v1 : ℝ) / L) (Real.log (v2 : ℝ) / L) =
        max (min ((L + Real.log (v2 : ℝ) - 2 * Real.log (v1 : ℝ)) / 2)
                 ((L + Real.log (v1 : ℝ) - 2 * Real.log (v2 : ℝ)) / 2) -
             max 0 (2 * Real.log (v1 : ℝ) + 2 * Real.log (v2 : ℝ) - L)) 0 := by
    unfold sliceLen
    rw [mul_max_of_nonneg _ _ hL_pos.le, mul_zero, mul_sub,
      mul_min_of_nonneg _ _ hL_pos.le, mul_max_of_nonneg _ _ hL_pos.le, mul_zero]
    congr 2
    · congr 1 <;> (field_simp [hL_pos.ne']; try ring)
    · congr 1; field_simp [hL_pos.ne']; try ring
  rw [hL_slice]
  -- 2. Compute Real.log (max 1 rLo) = max 0 (Real.log rLo)
  have hrLo_pos : 0 < rLo B T3 u1 u2 u3 v1 v2 := by
    unfold rLo; positivity
  have hlog_max_rLo : Real.log (max 1 (rLo B T3 u1 u2 u3 v1 v2)) =
      max 0 (Real.log (rLo B T3 u1 u2 u3 v1 v2)) := by
    by_cases h1 : 1 ≤ rLo B T3 u1 u2 u3 v1 v2
    · rw [max_eq_right h1, max_eq_right (Real.log_nonneg h1)]
    · push_neg at h1
      rw [max_eq_left h1.le, Real.log_one, max_eq_left (Real.log_nonpos hrLo_pos.le h1.le)]
  have hlog_rLo :
      Real.log (rLo B T3 u1 u2 u3 v1 v2) =
        (2 * Real.log (v1 : ℝ) + 2 * Real.log (v2 : ℝ) - L) +
          (Real.log T3 + 2 * Real.log (u1 : ℝ) + 2 * Real.log (u2 : ℝ) - Real.log (u3 : ℝ)) := by
    unfold rLo
    push_cast
    rw [Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul hB_pos.ne' hu3_pos.ne',
      Real.log_pow, Real.log_pow,
      Real.log_mul hu1_pos.ne' hv1_pos.ne',
      Real.log_mul hu2_pos.ne' hv2_pos.ne']
    dsimp [L]; push_cast; ring
  -- 3. Compute Real.log rHi = min (Real.log arg1) (Real.log arg2)
  set arg1 : ℝ := (B * ((u2 * v2 : ℕ) : ℝ)) / (T3 * ((u1 * v1 : ℕ) : ℝ) ^ 2 * (u3 : ℝ) ^ 2)
  set arg2 : ℝ := (B * ((u1 * v1 : ℕ) : ℝ)) / (T3 * ((u2 * v2 : ℕ) : ℝ) ^ 2 * (u3 : ℝ) ^ 2)
  have harg1_pos : 0 < arg1 := by dsimp [arg1]; positivity
  have harg2_pos : 0 < arg2 := by dsimp [arg2]; positivity
  have hlog_rHi :
      Real.log (rHi B T3 u1 u2 u3 v1 v2) =
        min ((Real.log arg1) / 2) ((Real.log arg2) / 2) := by
    unfold rHi
    change Real.log (min (Real.sqrt arg1) (Real.sqrt arg2)) = _
    by_cases hle : Real.sqrt arg1 ≤ Real.sqrt arg2
    · have hlog_le : Real.log (Real.sqrt arg1) ≤ Real.log (Real.sqrt arg2) :=
        Real.log_le_log (Real.sqrt_pos.mpr harg1_pos) hle
      rw [Real.log_sqrt harg1_pos.le, Real.log_sqrt harg2_pos.le] at hlog_le
      rw [min_eq_left hle, Real.log_sqrt harg1_pos.le, min_eq_left hlog_le]
    · push_neg at hle
      have hlog_le : Real.log (Real.sqrt arg2) ≤ Real.log (Real.sqrt arg1) :=
        Real.log_le_log (Real.sqrt_pos.mpr harg2_pos) hle.le
      rw [Real.log_sqrt harg1_pos.le, Real.log_sqrt harg2_pos.le] at hlog_le
      rw [min_eq_right hle.le, Real.log_sqrt harg2_pos.le, min_eq_right hlog_le]
  have hlog_arg1 : (Real.log arg1) / 2 =
      (L + Real.log (v2 : ℝ) - 2 * Real.log (v1 : ℝ)) / 2 +
        (Real.log (u2 : ℝ) - Real.log T3 - 2 * Real.log (u1 : ℝ) - 2 * Real.log (u3 : ℝ)) / 2 := by
    dsimp [arg1]; push_cast
    rw [Real.log_div (by positivity) (by positivity),
      Real.log_mul hB_pos.ne' (by positivity),
      Real.log_mul hu2_pos.ne' hv2_pos.ne',
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul hT3_pos.ne' (by positivity),
      Real.log_pow, Real.log_pow,
      Real.log_mul hu1_pos.ne' hv1_pos.ne']
    dsimp [L]; push_cast; ring
  have hlog_arg2 : (Real.log arg2) / 2 =
      (L + Real.log (v1 : ℝ) - 2 * Real.log (v2 : ℝ)) / 2 +
        (Real.log (u1 : ℝ) - Real.log T3 - 2 * Real.log (u2 : ℝ) - 2 * Real.log (u3 : ℝ)) / 2 := by
    dsimp [arg2]; push_cast
    rw [Real.log_div (by positivity) (by positivity),
      Real.log_mul hB_pos.ne' (by positivity),
      Real.log_mul hu1_pos.ne' hv1_pos.ne',
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul hT3_pos.ne' (by positivity),
      Real.log_pow, Real.log_pow,
      Real.log_mul hu2_pos.ne' hv2_pos.ne']
    dsimp [L]; push_cast; ring
  rw [hlog_max_rLo, hlog_rHi, hlog_arg1, hlog_arg2, hlog_rLo, hlogu_sum]
  -- Combine via abs_max_sub_max_le and abs_min_sub_min_le
  set hiA := min ((L + Real.log (v2 : ℝ) - 2 * Real.log (v1 : ℝ)) / 2 +
        (Real.log (u2 : ℝ) - Real.log T3 - 2 * Real.log (u1 : ℝ) - 2 * Real.log (u3 : ℝ)) / 2)
      ((L + Real.log (v1 : ℝ) - 2 * Real.log (v2 : ℝ)) / 2 +
        (Real.log (u1 : ℝ) - Real.log T3 - 2 * Real.log (u2 : ℝ) - 2 * Real.log (u3 : ℝ)) / 2)
  set hiB := min ((L + Real.log (v2 : ℝ) - 2 * Real.log (v1 : ℝ)) / 2)
      ((L + Real.log (v1 : ℝ) - 2 * Real.log (v2 : ℝ)) / 2)
  set loA := max 0 ((2 * Real.log (v1 : ℝ) + 2 * Real.log (v2 : ℝ) - L) +
      (Real.log T3 + 2 * Real.log (u1 : ℝ) + 2 * Real.log (u2 : ℝ) - Real.log (u3 : ℝ)))
  set loB := max 0 (2 * Real.log (v1 : ℝ) + 2 * Real.log (v2 : ℝ) - L)
  have h_outer : |max (hiA - loA) 0 - max (hiB - loB) 0| ≤ |(hiA - loA) - (hiB - loB)| := by
    have h := abs_max_sub_max_le (hiA - loA) 0 (hiB - loB) 0
    simpa only [sub_zero, abs_zero, max_eq_left (abs_nonneg ((hiA - loA) - (hiB - loB)))] using h
  have h_hi : |hiA - hiB| ≤
      Real.log T3 + 2 * (Real.log (u1 : ℝ) + Real.log (u2 : ℝ) + Real.log (u3 : ℝ)) := by
    have hm := abs_min_sub_min_le
      ((L + Real.log (v2 : ℝ) - 2 * Real.log (v1 : ℝ)) / 2 +
        (Real.log (u2 : ℝ) - Real.log T3 - 2 * Real.log (u1 : ℝ) - 2 * Real.log (u3 : ℝ)) / 2)
      ((L + Real.log (v1 : ℝ) - 2 * Real.log (v2 : ℝ)) / 2 +
        (Real.log (u1 : ℝ) - Real.log T3 - 2 * Real.log (u2 : ℝ) - 2 * Real.log (u3 : ℝ)) / 2)
      ((L + Real.log (v2 : ℝ) - 2 * Real.log (v1 : ℝ)) / 2)
      ((L + Real.log (v1 : ℝ) - 2 * Real.log (v2 : ℝ)) / 2)
    simp only [add_sub_cancel_left] at hm
    refine le_trans hm (max_le ?_ ?_)
    · rw [abs_le]; constructor <;> linarith
    · rw [abs_le]; constructor <;> linarith
  have h_lo : |loA - loB| ≤
      Real.log T3 + 2 * (Real.log (u1 : ℝ) + Real.log (u2 : ℝ) + Real.log (u3 : ℝ)) := by
    have hm := abs_max_sub_max_le 0
      ((2 * Real.log (v1 : ℝ) + 2 * Real.log (v2 : ℝ) - L) +
        (Real.log T3 + 2 * Real.log (u1 : ℝ) + 2 * Real.log (u2 : ℝ) - Real.log (u3 : ℝ)))
      0 (2 * Real.log (v1 : ℝ) + 2 * Real.log (v2 : ℝ) - L)
    simp only [sub_self, abs_zero, add_sub_cancel_left] at hm
    refine le_trans hm (max_le (by positivity) ?_)
    rw [abs_le]; constructor <;> linarith
  have h_sub : |(hiA - loA) - (hiB - loB)| ≤ |hiA - hiB| + |loA - loB| := by
    rw [show (hiA - loA) - (hiB - loB) = (hiA - hiB) - (loA - loB) by ring]
    exact abs_sub _ _
  linarith

/-! ### Section 4: Pure Elementary 2D Telescoping of `sliceLen` and Final Polytope Theorem -/

private def clampI (a b x : ℝ) : ℝ := min b (max a x)

private lemma clampI_of_le_left {a b x : ℝ} (hab : a ≤ b) (hx : x ≤ a) :
    clampI a b x = a := by
  unfold clampI
  rw [max_eq_left hx, min_eq_right hab]

private lemma clampI_of_ge_right {a b x : ℝ} (hab : a ≤ b) (hx : b ≤ x) :
    clampI a b x = b := by
  unfold clampI
  rw [max_eq_right (le_trans hab hx), min_eq_left hx]

private lemma clampI_mem {a b x : ℝ} (hab : a ≤ b) :
    a ≤ clampI a b x ∧ clampI a b x ≤ b := by
  unfold clampI
  exact ⟨le_min hab (le_max_left a x), min_le_left b (max a x)⟩

private lemma clampI_mono {a b u v : ℝ} (huv : u ≤ v) :
    clampI a b u ≤ clampI a b v := by
  unfold clampI
  exact min_le_min_left b (max_le_max_left a huv)

private lemma clampI_add_max {a b x : ℝ} (hab : a ≤ b) :
    clampI a b x + max b x = b + max a x := by
  unfold clampI
  have hm : max b (max a x) = max b x := by
    rw [← max_assoc, max_eq_left hab]
  have hsum := min_add_max b (max a x)
  rwa [hm] at hsum

private lemma clampI_sub_inside {a b u v : ℝ} (huv : u ≤ v) (hlt : clampI a b u < clampI a b v) :
    u ≤ clampI a b u ∧ clampI a b v ≤ v := by
  unfold clampI at hlt ⊢
  have hub : u ≤ b := by
    by_contra hbu
    push_neg at hbu
    have hbv : b ≤ v := le_trans hbu.le huv
    have h1 : min b (max a u) = b := min_eq_left (le_trans hbu.le (le_max_right a u))
    have h2 : min b (max a v) = b := min_eq_left (le_trans hbv (le_max_right a v))
    linarith
  have hav : a ≤ v := by
    by_contra hva
    push_neg at hva
    have hua : u ≤ a := le_trans huv hva.le
    have h1 : max a u = a := max_eq_left hua
    have h2 : max a v = a := max_eq_left hva.le
    rw [h1, h2] at hlt
    exact lt_irrefl _ hlt
  exact ⟨le_min hub (le_max_right a u),
    le_trans (min_le_right b (max a v)) (by rw [max_eq_right hav])⟩

private def trap3 (p1 p2 p3 : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ((clampI 0 p1 x - 0) * (f 0 + f (clampI 0 p1 x)) +
    (clampI p1 p2 x - p1) * (f p1 + f (clampI p1 p2 x)) +
    (clampI p2 p3 x - p2) * (f p2 + f (clampI p2 p3 x))) / 2

private lemma trap3_zero {p1 p2 p3 : ℝ} (hp1 : 0 ≤ p1) (hp2 : p1 ≤ p2) (hp3 : p2 ≤ p3)
    (f : ℝ → ℝ) : trap3 p1 p2 p3 f 0 = 0 := by
  unfold trap3
  rw [clampI_of_le_left hp1 le_rfl, clampI_of_le_left hp2 hp1,
    clampI_of_le_left hp3 (le_trans hp1 hp2)]
  ring

private lemma trap3_of_ge {p1 p2 p3 x : ℝ} (hp1 : 0 ≤ p1) (hp2 : p1 ≤ p2) (hp3 : p2 ≤ p3)
    (hx : p3 ≤ x) (f : ℝ → ℝ) :
    trap3 p1 p2 p3 f x =
      ((p1 - 0) * (f 0 + f p1) + (p2 - p1) * (f p1 + f p2) + (p3 - p2) * (f p2 + f p3)) / 2 := by
  unfold trap3
  rw [clampI_of_ge_right hp1 (le_trans hp2 (le_trans hp3 hx)),
    clampI_of_ge_right hp2 (le_trans hp3 hx),
    clampI_of_ge_right hp3 hx]

private lemma abs_trap1_piece_sub_le {a b u v : ℝ} (hab : a ≤ b) (huv : u ≤ v)
    {f : ℝ → ℝ} (hlip : ∀ x y, |f x - f y| ≤ 4 * |x - y|)
    (haff : ∃ α β : ℝ, ∀ x, a ≤ x → x ≤ b → f x = α + β * x) :
    let u' := clampI a b u
    let v' := clampI a b v
    |((v' - a) * (f a + f v') - (u' - a) * (f a + f u')) / 2 - (v' - u') * f u| ≤
      4 * (v' - u') * (v - u) := by
  intro u' v'
  obtain ⟨α, β, hαβ⟩ := haff
  have hu'_mem := clampI_mem (x := u) hab
  have hv'_mem := clampI_mem (x := v) hab
  have hu'v' : u' ≤ v' := clampI_mono huv
  have htrap_id :
      ((v' - a) * (f a + f v') - (u' - a) * (f a + f u')) / 2 =
        (v' - u') * (f u' + f v') / 2 := by
    rw [hαβ a le_rfl hab, hαβ u' hu'_mem.1 hu'_mem.2, hαβ v' hv'_mem.1 hv'_mem.2]
    ring
  rw [htrap_id]
  rcases eq_or_lt_of_le hu'v' with heq | hlt
  · rw [heq]; simp
  · obtain ⟨hu_le, hv'_le⟩ := clampI_sub_inside huv hlt
    have hdiff_u' : |f u' - f u| ≤ 4 * (v - u) :=
      calc |f u' - f u| ≤ 4 * |u' - u| := hlip u' u
        _ = 4 * (u' - u) := by rw [abs_of_nonneg (by linarith)]
        _ ≤ 4 * (v - u) := by linarith
    have hdiff_v' : |f v' - f u| ≤ 4 * (v - u) :=
      calc |f v' - f u| ≤ 4 * |v' - u| := hlip v' u
        _ = 4 * (v' - u) := by rw [abs_of_nonneg (by linarith)]
        _ ≤ 4 * (v - u) := by linarith
    have hrew : (v' - u') * (f u' + f v') / 2 - (v' - u') * f u =
        (v' - u') * ((f u' - f u + (f v' - f u)) / 2) := by ring
    rw [hrew, abs_mul, abs_of_pos (by linarith : 0 < v' - u'), abs_div,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hsum_abs := abs_add_le (f u' - f u) (f v' - f u)
    have hmid : |f u' - f u + (f v' - f u)| / 2 ≤ 4 * (v - u) := by linarith
    calc (v' - u') * (|f u' - f u + (f v' - f u)| / 2)
        ≤ (v' - u') * (4 * (v - u)) := mul_le_mul_of_nonneg_left hmid (by linarith)
      _ = 4 * (v' - u') * (v - u) := by ring

private lemma abs_trap3_sub_le {p1 p2 p3 u v : ℝ}
    (hp1 : 0 ≤ p1) (hp2 : p1 ≤ p2) (hp3 : p2 ≤ p3) (hu0 : 0 ≤ u) (huv : u ≤ v)
    {f : ℝ → ℝ} (hlip : ∀ x y, |f x - f y| ≤ 4 * |x - y|)
    (hzero : ∀ x, p3 ≤ x → f x = 0)
    (haff1 : ∃ α β : ℝ, ∀ x, 0 ≤ x → x ≤ p1 → f x = α + β * x)
    (haff2 : ∃ α β : ℝ, ∀ x, p1 ≤ x → x ≤ p2 → f x = α + β * x)
    (haff3 : ∃ α β : ℝ, ∀ x, p2 ≤ x → x ≤ p3 → f x = α + β * x) :
    |(trap3 p1 p2 p3 f v - trap3 p1 p2 p3 f u) - (v - u) * f u| ≤ 4 * (v - u) ^ 2 := by
  have hdecomp :
      (clampI 0 p1 v - clampI 0 p1 u) + (clampI p1 p2 v - clampI p1 p2 u) +
        (clampI p2 p3 v - clampI p2 p3 u) + (max p3 v - max p3 u) = v - u := by
    have c1v := clampI_add_max (x := v) hp1
    have c2v := clampI_add_max (x := v) hp2
    have c3v := clampI_add_max (x := v) hp3
    have c1u := clampI_add_max (x := u) hp1
    have c2u := clampI_add_max (x := u) hp2
    have c3u := clampI_add_max (x := u) hp3
    have hmu : max 0 u = u := max_eq_right hu0
    have hmv : max 0 v = v := max_eq_right (le_trans hu0 huv)
    linarith
  have b1 := abs_trap1_piece_sub_le hp1 huv hlip haff1
  have b2 := abs_trap1_piece_sub_le hp2 huv hlip haff2
  have b3 := abs_trap1_piece_sub_le hp3 huv hlip haff3
  have b4 : |-(max p3 v - max p3 u) * f u| ≤ 4 * (max p3 v - max p3 u) * (v - u) := by
    have hle_m : max p3 u ≤ max p3 v := max_le_max_left p3 huv
    rcases eq_or_lt_of_le hle_m with heq | hlt
    · rw [heq]; simp
    · have hmv_eq : max p3 v = v := by
        by_contra hne
        have hvp : v ≤ p3 := le_of_not_ge fun h => hne (max_eq_right h)
        have h1 : max p3 v = p3 := max_eq_left hvp
        have h2 : max p3 u = p3 := max_eq_left (le_trans huv hvp)
        linarith
      have hfu0 : f (max p3 u) = 0 := hzero _ (le_max_left p3 u)
      have hu_le_m : u ≤ max p3 u := le_max_right p3 u
      have hm_le_v : max p3 u ≤ v := hmv_eq ▸ hle_m
      have hfu_le : |f u| ≤ 4 * (v - u) := by
        calc |f u| = |f u - f (max p3 u)| := by rw [hfu0, sub_zero]
          _ ≤ 4 * |u - max p3 u| := hlip u (max p3 u)
          _ = 4 * (max p3 u - u) := by rw [← abs_neg, neg_sub, abs_of_nonneg (by linarith)]
          _ ≤ 4 * (v - u) := by linarith
      rw [neg_mul, abs_neg, abs_mul, abs_of_pos (by linarith : 0 < max p3 v - max p3 u)]
      calc (max p3 v - max p3 u) * |f u|
          ≤ (max p3 v - max p3 u) * (4 * (v - u)) :=
            mul_le_mul_of_nonneg_left hfu_le (by linarith)
        _ = 4 * (max p3 v - max p3 u) * (v - u) := by ring
  have hsplit_trap :
      (trap3 p1 p2 p3 f v - trap3 p1 p2 p3 f u) - (v - u) * f u =
        (((clampI 0 p1 v - 0) * (f 0 + f (clampI 0 p1 v)) -
            (clampI 0 p1 u - 0) * (f 0 + f (clampI 0 p1 u))) / 2 -
          (clampI 0 p1 v - clampI 0 p1 u) * f u) +
        (((clampI p1 p2 v - p1) * (f p1 + f (clampI p1 p2 v)) -
            (clampI p1 p2 u - p1) * (f p1 + f (clampI p1 p2 u))) / 2 -
          (clampI p1 p2 v - clampI p1 p2 u) * f u) +
        (((clampI p2 p3 v - p2) * (f p2 + f (clampI p2 p3 v)) -
            (clampI p2 p3 u - p2) * (f p2 + f (clampI p2 p3 u))) / 2 -
          (clampI p2 p3 v - clampI p2 p3 u) * f u) +
        (-(max p3 v - max p3 u) * f u) := by
    unfold trap3
    rw [← hdecomp]
    ring
  rw [hsplit_trap]
  set A1 := ((clampI 0 p1 v - 0) * (f 0 + f (clampI 0 p1 v)) -
      (clampI 0 p1 u - 0) * (f 0 + f (clampI 0 p1 u))) / 2 - (clampI 0 p1 v - clampI 0 p1 u) * f u
  set A2 := ((clampI p1 p2 v - p1) * (f p1 + f (clampI p1 p2 v)) -
      (clampI p1 p2 u - p1) * (f p1 + f (clampI p1 p2 u))) / 2 - (clampI p1 p2 v - clampI p1 p2 u) * f u
  set A3 := ((clampI p2 p3 v - p2) * (f p2 + f (clampI p2 p3 v)) -
      (clampI p2 p3 u - p2) * (f p2 + f (clampI p2 p3 u))) / 2 - (clampI p2 p3 v - clampI p2 p3 u) * f u
  set A4 := -(max p3 v - max p3 u) * f u
  have t1 := abs_add_le (A1 + A2 + A3) A4
  have t2 := abs_add_le (A1 + A2) A3
  have t3 := abs_add_le A1 A2
  have hsum4 :
      4 * (clampI 0 p1 v - clampI 0 p1 u) * (v - u) +
        4 * (clampI p1 p2 v - clampI p1 p2 u) * (v - u) +
        4 * (clampI p2 p3 v - clampI p2 p3 u) * (v - u) +
        4 * (max p3 v - max p3 u) * (v - u) = 4 * (v - u) ^ 2 := by
    calc 4 * (clampI 0 p1 v - clampI 0 p1 u) * (v - u) +
          4 * (clampI p1 p2 v - clampI p1 p2 u) * (v - u) +
          4 * (clampI p2 p3 v - clampI p2 p3 u) * (v - u) +
          4 * (max p3 v - max p3 u) * (v - u)
        = 4 * ((clampI 0 p1 v - clampI 0 p1 u) + (clampI p1 p2 v - clampI p1 p2 u) +
            (clampI p2 p3 v - clampI p2 p3 u) + (max p3 v - max p3 u)) * (v - u) := by ring
      _ = 4 * (v - u) ^ 2 := by rw [hdecomp]; ring
  linarith

private lemma sliceLen_bounds {t1 t2 : ℝ} (ht1 : 0 ≤ t1) (ht2 : 0 ≤ t2) :
    0 ≤ sliceLen t1 t2 ∧ sliceLen t1 t2 ≤ 1 := by
  unfold sliceLen
  refine ⟨le_max_right _ _, max_le ?_ zero_le_one⟩
  have hmin_le : min ((1 + t2 - 2 * t1) / 2) ((1 + t1 - 2 * t2) / 2) ≤ 1 := by
    have h1 := min_le_left ((1 + t2 - 2 * t1) / 2) ((1 + t1 - 2 * t2) / 2)
    have h2 := min_le_right ((1 + t2 - 2 * t1) / 2) ((1 + t1 - 2 * t2) / 2)
    linarith
  have hmax_nn : 0 ≤ max 0 (2 * t1 + 2 * t2 - 1) := le_max_left _ _
  linarith

private lemma sliceLen_lipschitz_fst (t2 x y : ℝ) :
    |sliceLen x t2 - sliceLen y t2| ≤ 4 * |x - y| := by
  unfold sliceLen
  have h0 : |max (min ((1 + t2 - 2 * x) / 2) ((1 + x - 2 * t2) / 2) - max 0 (2 * x + 2 * t2 - 1)) 0 -
      max (min ((1 + t2 - 2 * y) / 2) ((1 + y - 2 * t2) / 2) - max 0 (2 * y + 2 * t2 - 1)) 0| ≤
      |(min ((1 + t2 - 2 * x) / 2) ((1 + x - 2 * t2) / 2) - max 0 (2 * x + 2 * t2 - 1)) -
        (min ((1 + t2 - 2 * y) / 2) ((1 + y - 2 * t2) / 2) - max 0 (2 * y + 2 * t2 - 1))| := by
    have h := abs_max_sub_max_le
      (min ((1 + t2 - 2 * x) / 2) ((1 + x - 2 * t2) / 2) - max 0 (2 * x + 2 * t2 - 1)) 0
      (min ((1 + t2 - 2 * y) / 2) ((1 + y - 2 * t2) / 2) - max 0 (2 * y + 2 * t2 - 1)) 0
    simp only [sub_self, abs_zero] at h
    exact le_trans h (max_le le_rfl (abs_nonneg _))
  have h1 := abs_min_sub_min_le
    ((1 + t2 - 2 * x) / 2) ((1 + x - 2 * t2) / 2)
    ((1 + t2 - 2 * y) / 2) ((1 + y - 2 * t2) / 2)
  have e1 : |(1 + t2 - 2 * x) / 2 - (1 + t2 - 2 * y) / 2| = |x - y| := by
    rw [show (1 + t2 - 2 * x) / 2 - (1 + t2 - 2 * y) / 2 = -(x - y) by ring, abs_neg]
  have e2 : |(1 + x - 2 * t2) / 2 - (1 + y - 2 * t2) / 2| ≤ |x - y| := by
    rw [show (1 + x - 2 * t2) / 2 - (1 + y - 2 * t2) / 2 = (x - y) / 2 by ring,
      abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [abs_nonneg (x - y)]
  have hmin_b : |min ((1 + t2 - 2 * x) / 2) ((1 + x - 2 * t2) / 2) -
      min ((1 + t2 - 2 * y) / 2) ((1 + y - 2 * t2) / 2)| ≤ |x - y| := by
    rw [e1] at h1; exact le_trans h1 (max_le le_rfl e2)
  have h2 : |max 0 (2 * x + 2 * t2 - 1) - max 0 (2 * y + 2 * t2 - 1)| ≤ 2 * |x - y| := by
    have hm := abs_max_sub_max_le 0 (2 * x + 2 * t2 - 1) 0 (2 * y + 2 * t2 - 1)
    have e3 : |(2 * x + 2 * t2 - 1) - (2 * y + 2 * t2 - 1)| = 2 * |x - y| := by
      rw [show (2 * x + 2 * t2 - 1) - (2 * y + 2 * t2 - 1) = 2 * (x - y) by ring,
        abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    simp only [sub_self, abs_zero, e3] at hm
    exact le_trans hm (max_le (by positivity) le_rfl)
  have hsub := abs_sub
    (min ((1 + t2 - 2 * x) / 2) ((1 + x - 2 * t2) / 2) -
      min ((1 + t2 - 2 * y) / 2) ((1 + y - 2 * t2) / 2))
    (max 0 (2 * x + 2 * t2 - 1) - max 0 (2 * y + 2 * t2 - 1))
  have hrew :
      (min ((1 + t2 - 2 * x) / 2) ((1 + x - 2 * t2) / 2) - max 0 (2 * x + 2 * t2 - 1)) -
        (min ((1 + t2 - 2 * y) / 2) ((1 + y - 2 * t2) / 2) - max 0 (2 * y + 2 * t2 - 1)) =
      (min ((1 + t2 - 2 * x) / 2) ((1 + x - 2 * t2) / 2) -
        min ((1 + t2 - 2 * y) / 2) ((1 + y - 2 * t2) / 2)) -
      (max 0 (2 * x + 2 * t2 - 1) - max 0 (2 * y + 2 * t2 - 1)) := by ring
  rw [hrew] at h0
  linarith [abs_nonneg (x - y)]

/-- Exact 1D cross-sectional area `∫_0^1 sliceLen(t₁, t₂) dt₁` for `t₂ ≥ 0`. -/
private def H2 (t : ℝ) : ℝ :=
  if t ≤ 1 / 3 then 1 / 8 + t / 4 - (11 / 8) * t ^ 2
  else if t ≤ 1 / 2 then 1 / 2 - 2 * t + 2 * t ^ 2
  else 0

private lemma sliceLen_case_le_lo0 {x t2 : ℝ} (hxt : x ≤ t2) (hlo : x + t2 ≤ 1 / 2)
    (hsupp : 2 * t2 - x ≤ 1) : sliceLen x t2 = (1 + x - 2 * t2) / 2 := by
  have h1 : max 0 (2 * x + 2 * t2 - 1) = 0 := max_eq_left (by linarith)
  have h2 : min ((1 + t2 - 2 * x) / 2) ((1 + x - 2 * t2) / 2) = (1 + x - 2 * t2) / 2 :=
    min_eq_right (by linarith)
  unfold sliceLen; rw [h1, h2, sub_zero, max_eq_left (by linarith)]

private lemma sliceLen_case_ge_lo0 {x t2 : ℝ} (htx : t2 ≤ x) (hlo : x + t2 ≤ 1 / 2)
    (hsupp : 2 * x - t2 ≤ 1) : sliceLen x t2 = (1 + t2 - 2 * x) / 2 := by
  have h1 : max 0 (2 * x + 2 * t2 - 1) = 0 := max_eq_left (by linarith)
  have h2 : min ((1 + t2 - 2 * x) / 2) ((1 + x - 2 * t2) / 2) = (1 + t2 - 2 * x) / 2 :=
    min_eq_left (by linarith)
  unfold sliceLen; rw [h1, h2, sub_zero, max_eq_left (by linarith)]

private lemma sliceLen_case_le_lo1 {x t2 : ℝ} (hxt : x ≤ t2) (hlo : 1 / 2 ≤ x + t2)
    (hsupp : x + 2 * t2 ≤ 1) : sliceLen x t2 = (3 - 6 * t2) / 2 + -(3 / 2) * x := by
  have h1 : max 0 (2 * x + 2 * t2 - 1) = 2 * x + 2 * t2 - 1 := max_eq_right (by linarith)
  have h2 : min ((1 + t2 - 2 * x) / 2) ((1 + x - 2 * t2) / 2) = (1 + x - 2 * t2) / 2 :=
    min_eq_right (by linarith)
  unfold sliceLen; rw [h1, h2, max_eq_left (by linarith)]; ring

private lemma sliceLen_case_ge_lo1 {x t2 : ℝ} (htx : t2 ≤ x) (hlo : 1 / 2 ≤ x + t2)
    (hsupp : 2 * x + t2 ≤ 1) : sliceLen x t2 = (3 - 3 * t2) / 2 + -3 * x := by
  have h1 : max 0 (2 * x + 2 * t2 - 1) = 2 * x + 2 * t2 - 1 := max_eq_right (by linarith)
  have h2 : min ((1 + t2 - 2 * x) / 2) ((1 + x - 2 * t2) / 2) = (1 + t2 - 2 * x) / 2 :=
    min_eq_left (by linarith)
  unfold sliceLen; rw [h1, h2, max_eq_left (by linarith)]; ring

private lemma sliceLen_eq_zero_of_outside {x t2 : ℝ} (hx0 : 0 ≤ x) (ht2 : 0 ≤ t2)
    (hout : 1 ≤ 2 * x + t2 ∨ 1 ≤ x + 2 * t2) : sliceLen x t2 = 0 := by
  unfold sliceLen
  refine max_eq_right ?_
  have hmin1 := min_le_left ((1 + t2 - 2 * x) / 2) ((1 + x - 2 * t2) / 2)
  have hmin2 := min_le_right ((1 + t2 - 2 * x) / 2) ((1 + x - 2 * t2) / 2)
  have hmax1 : 0 ≤ max 0 (2 * x + 2 * t2 - 1) := le_max_left _ _
  have hmax2 : 2 * x + 2 * t2 - 1 ≤ max 0 (2 * x + 2 * t2 - 1) := le_max_right _ _
  rcases hout with h1 | h2 <;> linarith

private lemma exists_antideriv_sliceLen {t2 : ℝ} (ht2 : 0 ≤ t2) :
    ∃ G : ℝ → ℝ, G 0 = 0 ∧ (∀ x, 1 ≤ x → G x = H2 t2) ∧
      ∀ {u v : ℝ}, 0 ≤ u → u ≤ v → |(G v - G u) - (v - u) * sliceLen u t2| ≤ 4 * (v - u) ^ 2 := by
  by_cases hc1 : t2 ≤ 1 / 4
  · refine ⟨trap3 t2 (1 / 2 - t2) ((1 - t2) / 2) (fun x => sliceLen x t2), ?_, ?_, ?_⟩
    · exact trap3_zero ht2 (by linarith) (by linarith) _
    · intro x hx
      rw [trap3_of_ge ht2 (by linarith) (by linarith) (by linarith)]
      have f0 : sliceLen 0 t2 = (1 - 2 * t2) / 2 := by
        rw [sliceLen_case_le_lo0 ht2 (by linarith) (by linarith)]; ring
      have fp1 : sliceLen t2 t2 = (1 - t2) / 2 := by
        rw [sliceLen_case_ge_lo0 le_rfl (by linarith) (by linarith)]; ring
      have fp2 : sliceLen (1 / 2 - t2) t2 = (3 * t2) / 2 := by
        rw [sliceLen_case_ge_lo0 (by linarith) (by linarith) (by linarith)]; ring
      have fp3 : sliceLen ((1 - t2) / 2) t2 = 0 :=
        sliceLen_eq_zero_of_outside (by linarith) ht2 (Or.inl (by linarith))
      rw [f0, fp1, fp2, fp3]
      unfold H2; rw [if_pos (by linarith)]; ring
    · intro u v hu0 huv
      refine abs_trap3_sub_le ht2 (by linarith) (by linarith) hu0 huv
        (sliceLen_lipschitz_fst t2) ?_ ?_ ?_ ?_
      · intro x hx
        exact sliceLen_eq_zero_of_outside (by linarith) ht2 (Or.inl (by linarith))
      · refine ⟨(1 - 2 * t2) / 2, 1 / 2, fun x hx0 hxt => ?_⟩
        rw [sliceLen_case_le_lo0 hxt (by linarith) (by linarith)]; ring
      · refine ⟨(1 + t2) / 2, -1, fun x hxt hx2 => ?_⟩
        rw [sliceLen_case_ge_lo0 hxt (by linarith) (by linarith)]; ring
      · refine ⟨(3 - 3 * t2) / 2, -3, fun x hx2 hx3 => ?_⟩
        exact sliceLen_case_ge_lo1 (by linarith) (by linarith) (by linarith)
  · push_neg at hc1
    by_cases hc2 : t2 ≤ 1 / 3
    · refine ⟨trap3 (1 / 2 - t2) t2 ((1 - t2) / 2) (fun x => sliceLen x t2), ?_, ?_, ?_⟩
      · exact trap3_zero (by linarith) (by linarith) (by linarith) _
      · intro x hx
        rw [trap3_of_ge (by linarith) (by linarith) (by linarith) (by linarith)]
        have f0 : sliceLen 0 t2 = (1 - 2 * t2) / 2 := by
          rw [sliceLen_case_le_lo0 ht2 (by linarith) (by linarith)]; ring
        have fp1 : sliceLen (1 / 2 - t2) t2 = (3 - 6 * t2) / 4 := by
          rw [sliceLen_case_le_lo0 (by linarith) (by linarith) (by linarith)]; ring
        have fp2 : sliceLen t2 t2 = (3 - 9 * t2) / 2 := by
          rw [sliceLen_case_ge_lo1 le_rfl (by linarith) (by linarith)]; ring
        have fp3 : sliceLen ((1 - t2) / 2) t2 = 0 :=
          sliceLen_eq_zero_of_outside (by linarith) ht2 (Or.inl (by linarith))
        rw [f0, fp1, fp2, fp3]
        unfold H2; rw [if_pos hc2]; ring
      · intro u v hu0 huv
        refine abs_trap3_sub_le (by linarith) (by linarith) (by linarith) hu0 huv
          (sliceLen_lipschitz_fst t2) ?_ ?_ ?_ ?_
        · intro x hx
          exact sliceLen_eq_zero_of_outside (by linarith) ht2 (Or.inl (by linarith))
        · refine ⟨(1 - 2 * t2) / 2, 1 / 2, fun x hx0 hx1 => ?_⟩
          rw [sliceLen_case_le_lo0 (by linarith) (by linarith) (by linarith)]; ring
        · refine ⟨(3 - 6 * t2) / 2, -(3 / 2), fun x hx1 hx2 => ?_⟩
          exact sliceLen_case_le_lo1 hx2 (by linarith) (by linarith)
        · refine ⟨(3 - 3 * t2) / 2, -3, fun x hx2 hx3 => ?_⟩
          exact sliceLen_case_ge_lo1 hx2 (by linarith) (by linarith)
    · push_neg at hc2
      by_cases hc3 : t2 ≤ 1 / 2
      · refine ⟨trap3 (1 / 2 - t2) (1 - 2 * t2) (1 - 2 * t2) (fun x => sliceLen x t2), ?_, ?_, ?_⟩
        · exact trap3_zero (by linarith) (by linarith) le_rfl _
        · intro x hx
          rw [trap3_of_ge (by linarith) (by linarith) le_rfl (by linarith)]
          have f0 : sliceLen 0 t2 = (1 - 2 * t2) / 2 := by
            rw [sliceLen_case_le_lo0 ht2 (by linarith) (by linarith)]; ring
          have fp1 : sliceLen (1 / 2 - t2) t2 = (3 - 6 * t2) / 4 := by
            rw [sliceLen_case_le_lo0 (by linarith) (by linarith) (by linarith)]; ring
          have fp2 : sliceLen (1 - 2 * t2) t2 = 0 :=
            sliceLen_eq_zero_of_outside (by linarith) ht2 (Or.inr (by linarith))
          rw [f0, fp1, fp2]
          unfold H2; rw [if_neg (by linarith), if_pos hc3]; ring
        · intro u v hu0 huv
          refine abs_trap3_sub_le (by linarith) (by linarith) le_rfl hu0 huv
            (sliceLen_lipschitz_fst t2) ?_ ?_ ?_ ?_
          · intro x hx
            exact sliceLen_eq_zero_of_outside (by linarith) ht2 (Or.inr (by linarith))
          · refine ⟨(1 - 2 * t2) / 2, 1 / 2, fun x hx0 hx1 => ?_⟩
            rw [sliceLen_case_le_lo0 (by linarith) (by linarith) (by linarith)]; ring
          · refine ⟨(3 - 6 * t2) / 2, -(3 / 2), fun x hx1 hx2 => ?_⟩
            exact sliceLen_case_le_lo1 (by linarith) (by linarith) (by linarith)
          · refine ⟨0, 0, fun x hx1 hx2 => ?_⟩
            rw [sliceLen_eq_zero_of_outside (by linarith) ht2 (Or.inr (by linarith))]; ring
      · push_neg at hc3
        refine ⟨fun _ => 0, rfl, ?_, ?_⟩
        · intro _ _; unfold H2; rw [if_neg (by linarith), if_neg (by linarith)]
        · intro u v hu0 huv
          have h0 : sliceLen u t2 = 0 :=
            sliceLen_eq_zero_of_outside hu0 ht2 (Or.inr (by linarith))
          rw [h0, mul_zero, sub_self, sub_zero, abs_zero]
          positivity

/-- Explicit cubic antiderivative of `H2` on `[0, ∞)`, satisfying `F2 0 = 0` and `F2 x = 1 / 24`
for all `x ≥ 1 / 2`. -/
private def F2 (x : ℝ) : ℝ :=
  let u1 := clampI 0 (1 / 3) x
  let u2 := clampI (1 / 3) (1 / 2) x
  (u1 / 8 + u1 ^ 2 / 8 - (11 / 24) * u1 ^ 3) +
    ((u2 / 2 - u2 ^ 2 + (2 / 3) * u2 ^ 3) -
      ((1 / 3 : ℝ) / 2 - (1 / 3 : ℝ) ^ 2 + (2 / 3) * (1 / 3 : ℝ) ^ 3))

private lemma F2_zero : F2 0 = 0 := by
  unfold F2
  rw [clampI_of_le_left (by norm_num) le_rfl, clampI_of_le_left (by norm_num) (by norm_num)]
  norm_num

private lemma F2_of_half_le {x : ℝ} (hx : 1 / 2 ≤ x) : F2 x = alphaPeyre := by
  unfold F2 alphaPeyre
  rw [clampI_of_ge_right (by norm_num) (by linarith), clampI_of_ge_right (by norm_num) hx]
  norm_num

private lemma H2_lipschitz {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |H2 x - H2 y| ≤ 2 * |x - y| := by
  have hp1 : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ 1 / 3 → |H2 b - H2 a| ≤ 2 * (b - a) := by
    intro a b ha hab hb
    unfold H2; rw [if_pos hb, if_pos (le_trans hab hb)]
    have h1 : (1 / 8 + b / 4 - (11 / 8) * b ^ 2) - (1 / 8 + a / 4 - (11 / 8) * a ^ 2) =
        (b - a) * (1 / 4 - (11 / 8) * (a + b)) := by ring
    rw [h1, abs_mul, abs_of_nonneg (by linarith), mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (by linarith)
    rw [abs_le]; constructor <;> linarith
  have hp2 : ∀ {a b : ℝ}, 1 / 3 ≤ a → a ≤ b → b ≤ 1 / 2 →
      |(1 / 2 - 2 * b + 2 * b ^ 2) - (1 / 2 - 2 * a + 2 * a ^ 2)| ≤ 2 * (b - a) := by
    intro a b ha hab hb
    have h1 : (1 / 2 - 2 * b + 2 * b ^ 2) - (1 / 2 - 2 * a + 2 * a ^ 2) =
        (b - a) * (-2 + 2 * (a + b)) := by ring
    rw [h1, abs_mul, abs_of_nonneg (by linarith), mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (by linarith)
    rw [abs_le]; constructor <;> linarith
  have hH2_p2 : ∀ {z : ℝ}, 1 / 3 ≤ z → z ≤ 1 / 2 → H2 z = 1 / 2 - 2 * z + 2 * z ^ 2 := by
    intro z hz1 hz2
    rcases eq_or_lt_of_le hz1 with rfl | hgt
    · unfold H2; rw [if_pos le_rfl]; norm_num
    · unfold H2; rw [if_neg (by linarith), if_pos hz2]
  have hH2_p3 : ∀ {z : ℝ}, 1 / 2 ≤ z → H2 z = 0 := by
    intro z hz
    rcases eq_or_lt_of_le hz with rfl | hgt
    · unfold H2; rw [if_neg (by norm_num), if_pos le_rfl]; norm_num
    · unfold H2; rw [if_neg (by linarith), if_neg (by linarith)]
  have hord : ∀ {u v : ℝ}, 0 ≤ u → u ≤ v → |H2 v - H2 u| ≤ 2 * (v - u) := by
    intro u v hu huv
    set q1 := clampI 0 (1 / 3) u
    set r1 := clampI 0 (1 / 3) v
    set q2 := clampI (1 / 3) (1 / 2) u
    set r2 := clampI (1 / 3) (1 / 2) v
    have hq1 := clampI_mem (x := u) (by norm_num : (0 : ℝ) ≤ 1 / 3)
    have hr1 := clampI_mem (x := v) (by norm_num : (0 : ℝ) ≤ 1 / 3)
    have hq2 := clampI_mem (x := u) (by norm_num : (1 / 3 : ℝ) ≤ 1 / 2)
    have hr2 := clampI_mem (x := v) (by norm_num : (1 / 3 : ℝ) ≤ 1 / 2)
    have h1 : |H2 r1 - H2 q1| ≤ 2 * (r1 - q1) := hp1 hq1.1 (clampI_mono huv) hr1.2
    have h2 : |H2 r2 - H2 q2| ≤ 2 * (r2 - q2) := by
      rw [hH2_p2 hr2.1 hr2.2, hH2_p2 hq2.1 hq2.2]
      exact hp2 hq2.1 (clampI_mono huv) hr2.2
    have hsum_val : H2 v - H2 u = (H2 r1 - H2 q1) + (H2 r2 - H2 q2) := by
      have hval : ∀ {z : ℝ}, 0 ≤ z →
          H2 z = H2 (clampI 0 (1 / 3) z) + H2 (clampI (1 / 3) (1 / 2) z) - H2 (1 / 3) := by
        intro z hz0
        by_cases hz1 : z ≤ 1 / 3
        · have c1 : clampI 0 (1 / 3) z = z := by
            unfold clampI; rw [max_eq_right hz0, min_eq_right hz1]
          have c2 : clampI (1 / 3) (1 / 2) z = 1 / 3 := clampI_of_le_left (by norm_num) hz1
          rw [c1, c2]; ring
        · push_neg at hz1
          by_cases hz2 : z ≤ 1 / 2
          · have c1 : clampI 0 (1 / 3) z = 1 / 3 := clampI_of_ge_right (by norm_num) hz1.le
            have c2 : clampI (1 / 3) (1 / 2) z = z := by
              unfold clampI; rw [max_eq_right hz1.le, min_eq_right hz2]
            rw [c1, c2]; ring
          · push_neg at hz2
            rw [clampI_of_ge_right (by norm_num) (by linarith),
              clampI_of_ge_right (by norm_num) hz2.le,
              hH2_p3 hz2.le, hH2_p3 le_rfl]
            ring
      rw [hval (le_trans hu huv), hval hu]; ring
    have hlen_le : (r1 - q1) + (r2 - q2) ≤ v - u := by
      have decomp := clampI_add_max (x := v) (by norm_num : (0 : ℝ) ≤ 1 / 3)
      have decomp2 := clampI_add_max (x := v) (by norm_num : (1 / 3 : ℝ) ≤ 1 / 2)
      have udecomp := clampI_add_max (x := u) (by norm_num : (0 : ℝ) ≤ 1 / 3)
      have udecomp2 := clampI_add_max (x := u) (by norm_num : (1 / 3 : ℝ) ≤ 1 / 2)
      have hmu : max 0 u = u := max_eq_right hu
      have hmv : max 0 v = v := max_eq_right (le_trans hu huv)
      have hm_le : max (1 / 2) u ≤ max (1 / 2) v := max_le_max_left (1 / 2) huv
      dsimp [q1, r1, q2, r2]; linarith
    rw [hsum_val]
    have htri := abs_add_le (H2 r1 - H2 q1) (H2 r2 - H2 q2)
    linarith
  rcases le_total x y with hxy | hyx
  · rw [abs_sub_comm, abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact hord hx hxy
  · rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact hord hy hyx

private lemma abs_F2_sub_le {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    |(F2 v - F2 u) - (v - u) * H2 u| ≤ 4 * (v - u) ^ 2 := by
  set u1 := clampI 0 (1 / 3) u
  set v1 := clampI 0 (1 / 3) v
  set u2 := clampI (1 / 3) (1 / 2) u
  set v2 := clampI (1 / 3) (1 / 2) v
  set u3 := max (1 / 2) u
  set v3 := max (1 / 2) v
  have hu1_mem := clampI_mem (x := u) (by norm_num : (0 : ℝ) ≤ 1 / 3)
  have hv1_mem := clampI_mem (x := v) (by norm_num : (0 : ℝ) ≤ 1 / 3)
  have hu2_mem := clampI_mem (x := u) (by norm_num : (1 / 3 : ℝ) ≤ 1 / 2)
  have hv2_mem := clampI_mem (x := v) (by norm_num : (1 / 3 : ℝ) ≤ 1 / 2)
  have hu1v1 : u1 ≤ v1 := clampI_mono huv
  have hu2v2 : u2 ≤ v2 := clampI_mono huv
  have hu3v3 : u3 ≤ v3 := max_le_max_left (1 / 2) huv
  have hdecomp : (v1 - u1) + (v2 - u2) + (v3 - u3) = v - u := by
    have c1v := clampI_add_max (x := v) (by norm_num : (0 : ℝ) ≤ 1 / 3)
    have c2v := clampI_add_max (x := v) (by norm_num : (1 / 3 : ℝ) ≤ 1 / 2)
    have c1u := clampI_add_max (x := u) (by norm_num : (0 : ℝ) ≤ 1 / 3)
    have c2u := clampI_add_max (x := u) (by norm_num : (1 / 3 : ℝ) ≤ 1 / 2)
    have hmu : max 0 u = u := max_eq_right hu
    have hmv : max 0 v = v := max_eq_right (le_trans hu huv)
    dsimp [u1, v1, u2, v2, u3, v3]; linarith
  -- Piece 1 on [0, 1/3]
  have b1 : |((v1 / 8 + v1 ^ 2 / 8 - (11 / 24) * v1 ^ 3) -
      (u1 / 8 + u1 ^ 2 / 8 - (11 / 24) * u1 ^ 3)) - (v1 - u1) * H2 u| ≤
      4 * (v1 - u1) * (v - u) := by
    rcases eq_or_lt_of_le hu1v1 with heq | hlt
    · rw [heq]; simp
    · obtain ⟨hu_le, hv1_le⟩ := clampI_sub_inside huv hlt
      have hH2_u1 : H2 u1 = 1 / 8 + u1 / 4 - (11 / 8) * u1 ^ 2 := by
        unfold H2; rw [if_pos hu1_mem.2]
      have hpoly : ((v1 / 8 + v1 ^ 2 / 8 - (11 / 24) * v1 ^ 3) -
          (u1 / 8 + u1 ^ 2 / 8 - (11 / 24) * u1 ^ 3)) - (v1 - u1) * H2 u1 =
          (v1 - u1) ^ 2 * (1 / 8 - (11 / 24) * (2 * u1 + v1)) := by
        rw [hH2_u1]; ring
      have hrem1 : |(v1 - u1) ^ 2 * (1 / 8 - (11 / 24) * (2 * u1 + v1))| ≤
          2 * (v1 - u1) * (v - u) := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
        have hcoef : |1 / 8 - (11 / 24) * (2 * u1 + v1)| ≤ 2 := by
          rw [abs_le]; constructor <;> linarith [hu1_mem.1, hu1_mem.2, hv1_mem.1, hv1_mem.2]
        have hlen : v1 - u1 ≤ v - u := by linarith
        calc (v1 - u1) ^ 2 * |1 / 8 - (11 / 24) * (2 * u1 + v1)|
            ≤ (v1 - u1) ^ 2 * 2 := mul_le_mul_of_nonneg_left hcoef (sq_nonneg _)
          _ = 2 * (v1 - u1) * (v1 - u1) := by ring
          _ ≤ 2 * (v1 - u1) * (v - u) :=
              mul_le_mul_of_nonneg_left hlen (by linarith)
      have hlip1 : |(v1 - u1) * (H2 u1 - H2 u)| ≤ 2 * (v1 - u1) * (v - u) := by
        rw [abs_mul, abs_of_pos (by linarith : 0 < v1 - u1)]
        have hl : |H2 u1 - H2 u| ≤ 2 * (v - u) :=
          calc |H2 u1 - H2 u| ≤ 2 * |u1 - u| := H2_lipschitz hu1_mem.1 hu
            _ = 2 * (u1 - u) := by rw [abs_of_nonneg (by linarith)]
            _ ≤ 2 * (v - u) := by linarith
        calc (v1 - u1) * |H2 u1 - H2 u|
            ≤ (v1 - u1) * (2 * (v - u)) := mul_le_mul_of_nonneg_left hl (by linarith)
          _ = 2 * (v1 - u1) * (v - u) := by ring
      have hrew : ((v1 / 8 + v1 ^ 2 / 8 - (11 / 24) * v1 ^ 3) -
          (u1 / 8 + u1 ^ 2 / 8 - (11 / 24) * u1 ^ 3)) - (v1 - u1) * H2 u =
          (v1 - u1) ^ 2 * (1 / 8 - (11 / 24) * (2 * u1 + v1)) +
            (v1 - u1) * (H2 u1 - H2 u) := by
        rw [← hpoly]; ring
      rw [hrew]
      have htri := abs_add_le
        ((v1 - u1) ^ 2 * (1 / 8 - (11 / 24) * (2 * u1 + v1)))
        ((v1 - u1) * (H2 u1 - H2 u))
      linarith
  -- Piece 2 on [1/3, 1/2]
  have b2 : |((v2 / 2 - v2 ^ 2 + (2 / 3) * v2 ^ 3) -
      (u2 / 2 - u2 ^ 2 + (2 / 3) * u2 ^ 3)) - (v2 - u2) * H2 u| ≤
      4 * (v2 - u2) * (v - u) := by
    rcases eq_or_lt_of_le hu2v2 with heq | hlt
    · rw [heq]; simp
    · obtain ⟨hu_le, hv2_le⟩ := clampI_sub_inside huv hlt
      have hH2_u2 : H2 u2 = 1 / 2 - 2 * u2 + 2 * u2 ^ 2 := by
        rcases eq_or_lt_of_le hu2_mem.1 with heq3 | hgt3
        · have hu2_eq : u2 = 1 / 3 := heq3.symm
          rw [hu2_eq]; unfold H2; rw [if_pos le_rfl]; norm_num
        · unfold H2; rw [if_neg (by linarith), if_pos hu2_mem.2]
      have hpoly : ((v2 / 2 - v2 ^ 2 + (2 / 3) * v2 ^ 3) -
          (u2 / 2 - u2 ^ 2 + (2 / 3) * u2 ^ 3)) - (v2 - u2) * H2 u2 =
          (v2 - u2) ^ 2 * (-1 + (2 / 3) * (2 * u2 + v2)) := by
        rw [hH2_u2]; ring
      have hrem2 : |(v2 - u2) ^ 2 * (-1 + (2 / 3) * (2 * u2 + v2))| ≤
          2 * (v2 - u2) * (v - u) := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
        have hcoef : |-1 + (2 / 3) * (2 * u2 + v2)| ≤ 2 := by
          rw [abs_le]; constructor <;> linarith [hu2_mem.1, hu2_mem.2, hv2_mem.1, hv2_mem.2]
        have hlen : v2 - u2 ≤ v - u := by linarith
        calc (v2 - u2) ^ 2 * |-1 + (2 / 3) * (2 * u2 + v2)|
            ≤ (v2 - u2) ^ 2 * 2 := mul_le_mul_of_nonneg_left hcoef (sq_nonneg _)
          _ = 2 * (v2 - u2) * (v2 - u2) := by ring
          _ ≤ 2 * (v2 - u2) * (v - u) :=
              mul_le_mul_of_nonneg_left hlen (by linarith)
      have hlip2 : |(v2 - u2) * (H2 u2 - H2 u)| ≤ 2 * (v2 - u2) * (v - u) := by
        rw [abs_mul, abs_of_pos (by linarith : 0 < v2 - u2)]
        have hu2_nn : 0 ≤ u2 := le_trans (by norm_num) hu2_mem.1
        have hl : |H2 u2 - H2 u| ≤ 2 * (v - u) :=
          calc |H2 u2 - H2 u| ≤ 2 * |u2 - u| := H2_lipschitz hu2_nn hu
            _ = 2 * (u2 - u) := by rw [abs_of_nonneg (by linarith)]
            _ ≤ 2 * (v - u) := by linarith
        calc (v2 - u2) * |H2 u2 - H2 u|
            ≤ (v2 - u2) * (2 * (v - u)) := mul_le_mul_of_nonneg_left hl (by linarith)
          _ = 2 * (v2 - u2) * (v - u) := by ring
      have hrew : ((v2 / 2 - v2 ^ 2 + (2 / 3) * v2 ^ 3) -
          (u2 / 2 - u2 ^ 2 + (2 / 3) * u2 ^ 3)) - (v2 - u2) * H2 u =
          (v2 - u2) ^ 2 * (-1 + (2 / 3) * (2 * u2 + v2)) +
            (v2 - u2) * (H2 u2 - H2 u) := by
        rw [← hpoly]; ring
      rw [hrew]
      have htri := abs_add_le
        ((v2 - u2) ^ 2 * (-1 + (2 / 3) * (2 * u2 + v2)))
        ((v2 - u2) * (H2 u2 - H2 u))
      linarith
  -- Piece 3 on [1/2, ∞)
  have b3 : |-(v3 - u3) * H2 u| ≤ 4 * (v3 - u3) * (v - u) := by
    rcases eq_or_lt_of_le hu3v3 with heq | hlt
    · rw [heq]; simp
    · have hv3_eq : v3 = v := by
        by_contra hne
        have hv_le : v ≤ 1 / 2 := le_of_not_ge fun h => hne (max_eq_right h)
        have h1 : v3 = 1 / 2 := max_eq_left hv_le
        have h2 : u3 = 1 / 2 := max_eq_left (le_trans huv hv_le)
        linarith
      have hH2_u3 : H2 u3 = 0 := by
        have hge : 1 / 2 ≤ u3 := le_max_left _ _
        rcases eq_or_lt_of_le hge with heq2 | hgt2
        · have hu3_eq : u3 = 1 / 2 := heq2.symm
          rw [hu3_eq]; unfold H2; rw [if_neg (by norm_num), if_pos le_rfl]; norm_num
        · unfold H2; rw [if_neg (by linarith), if_neg (by linarith)]
      have hu_le_u3 : u ≤ u3 := le_max_right _ _
      have hu3_le_v : u3 ≤ v := hv3_eq ▸ hu3v3
      have hu3_nn : 0 ≤ u3 := le_trans hu hu_le_u3
      have hHu_le : |H2 u| ≤ 2 * (v - u) :=
        calc |H2 u| = |H2 u - H2 u3| := by rw [hH2_u3, sub_zero]
          _ ≤ 2 * |u - u3| := H2_lipschitz hu hu3_nn
          _ = 2 * (u3 - u) := by rw [← abs_neg, neg_sub, abs_of_nonneg (by linarith)]
          _ ≤ 2 * (v - u) := by linarith
      rw [neg_mul, abs_neg, abs_mul, abs_of_pos (by linarith : 0 < v3 - u3)]
      calc (v3 - u3) * |H2 u|
          ≤ (v3 - u3) * (2 * (v - u)) := mul_le_mul_of_nonneg_left hHu_le (by linarith)
        _ ≤ 4 * (v3 - u3) * (v - u) := by nlinarith
  have hsplit : (F2 v - F2 u) - (v - u) * H2 u =
      (((v1 / 8 + v1 ^ 2 / 8 - (11 / 24) * v1 ^ 3) -
          (u1 / 8 + u1 ^ 2 / 8 - (11 / 24) * u1 ^ 3)) - (v1 - u1) * H2 u) +
      (((v2 / 2 - v2 ^ 2 + (2 / 3) * v2 ^ 3) -
          (u2 / 2 - u2 ^ 2 + (2 / 3) * u2 ^ 3)) - (v2 - u2) * H2 u) +
      (-(v3 - u3) * H2 u) := by
    unfold F2
    dsimp only
    change ((v1 / 8 + v1 ^ 2 / 8 - (11 / 24) * v1 ^ 3 +
        ((v2 / 2 - v2 ^ 2 + (2 / 3) * v2 ^ 3) -
          ((1 / 3 : ℝ) / 2 - (1 / 3 : ℝ) ^ 2 + (2 / 3) * (1 / 3 : ℝ) ^ 3))) -
      (u1 / 8 + u1 ^ 2 / 8 - (11 / 24) * u1 ^ 3 +
        ((u2 / 2 - u2 ^ 2 + (2 / 3) * u2 ^ 3) -
          ((1 / 3 : ℝ) / 2 - (1 / 3 : ℝ) ^ 2 + (2 / 3) * (1 / 3 : ℝ) ^ 3)))) -
      (v - u) * H2 u = _
    rw [← hdecomp]
    ring
  rw [hsplit]
  have t1 := abs_add_le
    ((((v1 / 8 + v1 ^ 2 / 8 - (11 / 24) * v1 ^ 3) -
        (u1 / 8 + u1 ^ 2 / 8 - (11 / 24) * u1 ^ 3)) - (v1 - u1) * H2 u) +
      (((v2 / 2 - v2 ^ 2 + (2 / 3) * v2 ^ 3) -
        (u2 / 2 - u2 ^ 2 + (2 / 3) * u2 ^ 3)) - (v2 - u2) * H2 u))
    (-(v3 - u3) * H2 u)
  have t2 := abs_add_le
    (((v1 / 8 + v1 ^ 2 / 8 - (11 / 24) * v1 ^ 3) -
        (u1 / 8 + u1 ^ 2 / 8 - (11 / 24) * u1 ^ 3)) - (v1 - u1) * H2 u)
    (((v2 / 2 - v2 ^ 2 + (2 / 3) * v2 ^ 3) -
        (u2 / 2 - u2 ^ 2 + (2 / 3) * u2 ^ 3)) - (v2 - u2) * H2 u)
  have hsum4 : 4 * (v1 - u1) * (v - u) + 4 * (v2 - u2) * (v - u) + 4 * (v3 - u3) * (v - u) =
      4 * (v - u) ^ 2 := by
    calc 4 * (v1 - u1) * (v - u) + 4 * (v2 - u2) * (v - u) + 4 * (v3 - u3) * (v - u)
        = 4 * ((v1 - u1) + (v2 - u2) + (v3 - u3)) * (v - u) := by ring
      _ = 4 * (v - u) ^ 2 := by rw [hdecomp]; ring
  linarith

private lemma abs_sum_sliceLen_2D_approx {B : ℝ} (hB : 16 ≤ B) :
    let N : ℕ := ⌊B⌋₊
    let L : ℝ := Real.log B
    |(∑ v1 ∈ Finset.Icc 1 N, ∑ v2 ∈ Finset.Icc 1 N,
        (1 / ((v1 : ℝ) * (v2 : ℝ))) * sliceLen (Real.log (v1 : ℝ) / L) (Real.log (v2 : ℝ) / L)) -
      alphaPeyre * L ^ 2| ≤ 40 * L := by
  intro N L
  have hB_pos : 0 < B := by linarith
  obtain ⟨_, hL2, _⟩ := log_bounds_of_ge_sixteen hB
  have hL_pos : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hN1 : 1 ≤ N := Nat.le_floor (show ((1 : ℕ) : ℝ) ≤ B by norm_num; linarith)
  let x : ℕ → ℝ := fun k => Real.log ((k + 1 : ℕ) : ℝ) / L
  have hx0 : x 0 = 0 := by dsimp [x]; simp
  have hx_nn : ∀ k : ℕ, 0 ≤ x k := fun k =>
    div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ k + 1 by omega))) hL_pos.le
  have hx_mono : ∀ k : ℕ, x k ≤ x (k + 1) := fun k =>
    div_le_div_of_nonneg_right
      (Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ (k + 1))) hL_pos.le
  have hxN_ge1 : 1 ≤ x N := by
    dsimp [x]
    rw [one_le_div hL_pos]
    have hlt : B < ((N + 1 : ℕ) : ℝ) := by push_cast; exact Nat.lt_floor_add_one B
    exact Real.log_le_log hB_pos hlt.le
  let Δ : ℕ → ℝ := fun v => Real.log ((v + 1 : ℕ) : ℝ) - Real.log (v : ℝ)
  have hΔ_nn : ∀ {v : ℕ}, 1 ≤ v → 0 ≤ Δ v := fun {v} hv =>
    sub_nonneg.mpr (Real.log_le_log (by exact_mod_cast hv) (by exact_mod_cast Nat.le_succ v))
  have hΔ_le : ∀ {v : ℕ}, 1 ≤ v → Δ v ≤ 1 / (v : ℝ) := fun {v} hv => by
    have := (inv_sub_log_step_bounds hv).1; dsimp [Δ]; linarith
  have hsum_inv_le : ∑ v ∈ Finset.Icc 1 N, 1 / (v : ℝ) ≤ 2 * L := by
    have h1 := sum_inv_Icc_le_log N
    have hmax : max (N : ℝ) 1 = (N : ℝ) := max_eq_left (by exact_mod_cast hN1)
    rw [hmax] at h1
    have hlogN : Real.log (N : ℝ) ≤ L :=
      Real.log_le_log (by exact_mod_cast hN1) (Nat.floor_le hB_pos.le)
    linarith
  have hsum_Δ_le : ∑ v ∈ Finset.Icc 1 N, Δ v ≤ 2 * L :=
    le_trans (Finset.sum_le_sum fun v hv => hΔ_le (Finset.mem_Icc.mp hv).1) hsum_inv_le
  have hsum_x_sq_le : ∑ k ∈ Finset.range N, (x (k + 1) - x k) ^ 2 ≤ 2 / L ^ 2 := by
    have hrew : ∑ k ∈ Finset.range N, (x (k + 1) - x k) ^ 2 =
        (1 / L ^ 2) * ∑ v ∈ Finset.Icc 1 N, (Δ v) ^ 2 := by
      rw [sum_Icc_one_eq_sum_range, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp [x, Δ]; field_simp [hL_pos.ne']
    rw [hrew]
    have hsq_le : ∑ v ∈ Finset.Icc 1 N, (Δ v) ^ 2 ≤ 2 :=
      le_trans
        (Finset.sum_le_sum fun v hv =>
          pow_le_pow_left₀ (hΔ_nn (Finset.mem_Icc.mp hv).1) (hΔ_le (Finset.mem_Icc.mp hv).1) 2)
        (by
          have : ∑ v ∈ Finset.Icc 1 N, (1 / (v : ℝ)) ^ 2 = ∑ v ∈ Finset.Icc 1 N, 1 / (v : ℝ) ^ 2 :=
            Finset.sum_congr rfl fun _ _ => one_div_pow _ 2
          rw [this]; exact sum_inv_sq_le_two N)
    calc (1 / L ^ 2) * ∑ v ∈ Finset.Icc 1 N, (Δ v) ^ 2
        ≤ (1 / L ^ 2) * 2 := mul_le_mul_of_nonneg_left hsq_le (by positivity)
      _ = 2 / L ^ 2 := by ring
  -- Step 1: Replace 1 / (v1 * v2) by Δ v1 * Δ v2
  have hstep1 :
      |(∑ v1 ∈ Finset.Icc 1 N, ∑ v2 ∈ Finset.Icc 1 N,
          (1 / ((v1 : ℝ) * (v2 : ℝ))) * sliceLen (Real.log (v1 : ℝ) / L) (Real.log (v2 : ℝ) / L)) -
        (∑ v1 ∈ Finset.Icc 1 N, ∑ v2 ∈ Finset.Icc 1 N,
          (Δ v1 * Δ v2) * sliceLen (Real.log (v1 : ℝ) / L) (Real.log (v2 : ℝ) / L))| ≤
      8 * L := by
    rw [← Finset.sum_sub_distrib]
    have hpt : ∀ v1 ∈ Finset.Icc 1 N, ∀ v2 ∈ Finset.Icc 1 N,
        |((1 / ((v1 : ℝ) * (v2 : ℝ))) * sliceLen (Real.log (v1 : ℝ) / L) (Real.log (v2 : ℝ) / L)) -
          ((Δ v1 * Δ v2) * sliceLen (Real.log (v1 : ℝ) / L) (Real.log (v2 : ℝ) / L))| ≤
        (1 / (v1 : ℝ) ^ 2) * (1 / (v2 : ℝ)) + (Δ v1) * (1 / (v2 : ℝ) ^ 2) := by
      intro v1 hv1 v2 hv2
      have hv1_1 : 1 ≤ v1 := (Finset.mem_Icc.mp hv1).1
      have hv2_1 : 1 ≤ v2 := (Finset.mem_Icc.mp hv2).1
      have hsb := sliceLen_bounds
        (div_nonneg (Real.log_nonneg (by exact_mod_cast hv1_1 : (1 : ℝ) ≤ (v1 : ℝ))) hL_pos.le)
        (div_nonneg (Real.log_nonneg (by exact_mod_cast hv2_1 : (1 : ℝ) ≤ (v2 : ℝ))) hL_pos.le)
      rw [← sub_mul, abs_mul, abs_of_nonneg hsb.1]
      have hsplit_w : 1 / ((v1 : ℝ) * (v2 : ℝ)) - Δ v1 * Δ v2 =
          (1 / (v1 : ℝ) - Δ v1) * (1 / (v2 : ℝ)) + Δ v1 * (1 / (v2 : ℝ) - Δ v2) := by ring
      rw [hsplit_w]
      have b1 := inv_sub_log_step_bounds hv1_1
      have b2 := inv_sub_log_step_bounds hv2_1
      have hnn_w : 0 ≤ (1 / (v1 : ℝ) - Δ v1) * (1 / (v2 : ℝ)) + Δ v1 * (1 / (v2 : ℝ) - Δ v2) :=
        add_nonneg (mul_nonneg b1.1 (by positivity)) (mul_nonneg (hΔ_nn hv1_1) b2.1)
      rw [abs_of_nonneg hnn_w]
      have hw_le : (1 / (v1 : ℝ) - Δ v1) * (1 / (v2 : ℝ)) + Δ v1 * (1 / (v2 : ℝ) - Δ v2) ≤
          (1 / (v1 : ℝ) ^ 2) * (1 / (v2 : ℝ)) + Δ v1 * (1 / (v2 : ℝ) ^ 2) :=
        add_le_add (mul_le_mul_of_nonneg_right b1.2 (by positivity))
          (mul_le_mul_of_nonneg_left b2.2 (hΔ_nn hv1_1))
      calc ((1 / (v1 : ℝ) - Δ v1) * (1 / (v2 : ℝ)) + Δ v1 * (1 / (v2 : ℝ) - Δ v2)) *
            sliceLen (Real.log (v1 : ℝ) / L) (Real.log (v2 : ℝ) / L)
          ≤ ((1 / (v1 : ℝ) ^ 2) * (1 / (v2 : ℝ)) + Δ v1 * (1 / (v2 : ℝ) ^ 2)) * 1 :=
            mul_le_mul hw_le hsb.2 hsb.1 (hnn_w.trans hw_le)
        _ = (1 / (v1 : ℝ) ^ 2) * (1 / (v2 : ℝ)) + Δ v1 * (1 / (v2 : ℝ) ^ 2) := mul_one _
    calc |∑ v1 ∈ Finset.Icc 1 N,
            ((∑ v2 ∈ Finset.Icc 1 N, (1 / ((v1 : ℝ) * (v2 : ℝ))) *
                sliceLen (Real.log (v1 : ℝ) / L) (Real.log (v2 : ℝ) / L)) -
              (∑ v2 ∈ Finset.Icc 1 N, (Δ v1 * Δ v2) *
                sliceLen (Real.log (v1 : ℝ) / L) (Real.log (v2 : ℝ) / L)))|
        ≤ ∑ v1 ∈ Finset.Icc 1 N, ∑ v2 ∈ Finset.Icc 1 N,
            |((1 / ((v1 : ℝ) * (v2 : ℝ))) *
                sliceLen (Real.log (v1 : ℝ) / L) (Real.log (v2 : ℝ) / L)) -
              ((Δ v1 * Δ v2) * sliceLen (Real.log (v1 : ℝ) / L) (Real.log (v2 : ℝ) / L))| := by
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun v1 _ => ?_)
          rw [← Finset.sum_sub_distrib]; exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ v1 ∈ Finset.Icc 1 N, ∑ v2 ∈ Finset.Icc 1 N,
            ((1 / (v1 : ℝ) ^ 2) * (1 / (v2 : ℝ)) + Δ v1 * (1 / (v2 : ℝ) ^ 2)) :=
          Finset.sum_le_sum fun v1 hv1 => Finset.sum_le_sum fun v2 hv2 => hpt v1 hv1 v2 hv2
      _ = (∑ v1 ∈ Finset.Icc 1 N, 1 / (v1 : ℝ) ^ 2) * (∑ v2 ∈ Finset.Icc 1 N, 1 / (v2 : ℝ)) +
            (∑ v1 ∈ Finset.Icc 1 N, Δ v1) * (∑ v2 ∈ Finset.Icc 1 N, 1 / (v2 : ℝ) ^ 2) := by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      _ ≤ 2 * (2 * L) + (2 * L) * 2 :=
          add_le_add
            (mul_le_mul (sum_inv_sq_le_two N) hsum_inv_le
              (Finset.sum_nonneg fun _ _ => by positivity) (by norm_num))
            (mul_le_mul hsum_Δ_le (sum_inv_sq_le_two N)
              (Finset.sum_nonneg fun _ _ => by positivity) (mul_nonneg zero_le_two hL_pos.le))
      _ = 8 * L := by ring
  -- Step 2: Telescope inner v1 sum at fixed t2 ≥ 0
  have h1D_slice : ∀ {t2 : ℝ}, 0 ≤ t2 →
      |(∑ k ∈ Finset.range N, (x (k + 1) - x k) * sliceLen (x k) t2) - H2 t2| ≤ 8 / L ^ 2 := by
    intro t2 ht2
    obtain ⟨G, hG0, hG1, hG_step⟩ := exists_antideriv_sliceLen ht2
    have htel_G : H2 t2 = ∑ k ∈ Finset.range N, (G (x (k + 1)) - G (x k)) := by
      have h := Finset.sum_range_sub (fun k => G (x k)) N
      rw [hG1 (x N) hxN_ge1, hx0, hG0, sub_zero] at h
      exact h.symm
    rw [htel_G, ← Finset.sum_sub_distrib]
    calc |∑ k ∈ Finset.range N, ((x (k + 1) - x k) * sliceLen (x k) t2 - (G (x (k + 1)) - G (x k)))|
        ≤ ∑ k ∈ Finset.range N, |(G (x (k + 1)) - G (x k)) - (x (k + 1) - x k) * sliceLen (x k) t2| := by
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun k _ => ?_)
          rw [abs_sub_comm]
      _ ≤ ∑ k ∈ Finset.range N, 4 * (x (k + 1) - x k) ^ 2 :=
          Finset.sum_le_sum fun k _ => hG_step (hx_nn k) (hx_mono k)
      _ = 4 * ∑ k ∈ Finset.range N, (x (k + 1) - x k) ^ 2 := (Finset.mul_sum _ _ _).symm
      _ ≤ 4 * (2 / L ^ 2) := mul_le_mul_of_nonneg_left hsum_x_sq_le (by norm_num)
      _ = 8 / L ^ 2 := by ring
  -- Step 3: Telescope outer H2 sum
  have h1D_H2 :
      |(∑ j ∈ Finset.range N, (x (j + 1) - x j) * H2 (x j)) - alphaPeyre| ≤ 8 / L ^ 2 := by
    have htel_F2 : alphaPeyre = ∑ j ∈ Finset.range N, (F2 (x (j + 1)) - F2 (x j)) := by
      have h := Finset.sum_range_sub (fun j => F2 (x j)) N
      rw [F2_of_half_le (le_trans (by norm_num) hxN_ge1), hx0, F2_zero, sub_zero] at h
      exact h.symm
    rw [htel_F2, ← Finset.sum_sub_distrib]
    calc |∑ j ∈ Finset.range N, ((x (j + 1) - x j) * H2 (x j) - (F2 (x (j + 1)) - F2 (x j)))|
        ≤ ∑ j ∈ Finset.range N, |(F2 (x (j + 1)) - F2 (x j)) - (x (j + 1) - x j) * H2 (x j)| := by
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j _ => ?_)
          rw [abs_sub_comm]
      _ ≤ ∑ j ∈ Finset.range N, 4 * (x (j + 1) - x j) ^ 2 :=
          Finset.sum_le_sum fun j _ => abs_F2_sub_le (hx_nn j) (hx_mono j)
      _ = 4 * ∑ j ∈ Finset.range N, (x (j + 1) - x j) ^ 2 := (Finset.mul_sum _ _ _).symm
      _ ≤ 4 * (2 / L ^ 2) := mul_le_mul_of_nonneg_left hsum_x_sq_le (by norm_num)
      _ = 8 / L ^ 2 := by ring
  -- Combine Step 2 and Step 3 on the Δ-weighted double sum
  have hΔ_2D_eq :
      (∑ v1 ∈ Finset.Icc 1 N, ∑ v2 ∈ Finset.Icc 1 N,
        (Δ v1 * Δ v2) * sliceLen (Real.log (v1 : ℝ) / L) (Real.log (v2 : ℝ) / L)) =
      L ^ 2 * ∑ j ∈ Finset.range N, (x (j + 1) - x j) *
        (∑ k ∈ Finset.range N, (x (k + 1) - x k) * sliceLen (x k) (x j)) := by
    rw [Finset.sum_comm]
    rw [sum_Icc_one_eq_sum_range, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [sum_Icc_one_eq_sum_range, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp [x, Δ]; field_simp [hL_pos.ne']
  have hstep2 :
      |(∑ v1 ∈ Finset.Icc 1 N, ∑ v2 ∈ Finset.Icc 1 N,
          (Δ v1 * Δ v2) * sliceLen (Real.log (v1 : ℝ) / L) (Real.log (v2 : ℝ) / L)) -
        alphaPeyre * L ^ 2| ≤ 24 * L := by
    rw [hΔ_2D_eq]
    set S_x := ∑ j ∈ Finset.range N, (x (j + 1) - x j) *
        (∑ k ∈ Finset.range N, (x (k + 1) - x k) * sliceLen (x k) (x j))
    set S_H := ∑ j ∈ Finset.range N, (x (j + 1) - x j) * H2 (x j)
    have hdiff_xH : |S_x - S_H| ≤ 16 / L ^ 2 := by
      dsimp [S_x, S_H]
      rw [← Finset.sum_sub_distrib]
      have hsum_xj : ∑ j ∈ Finset.range N, (x (j + 1) - x j) ≤ 2 := by
        have hrew : ∑ j ∈ Finset.range N, (x (j + 1) - x j) =
            (1 / L) * ∑ v ∈ Finset.Icc 1 N, Δ v := by
          rw [sum_Icc_one_eq_sum_range, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          dsimp [x, Δ]; field_simp [hL_pos.ne']
        rw [hrew]
        calc (1 / L) * ∑ v ∈ Finset.Icc 1 N, Δ v
            ≤ (1 / L) * (2 * L) := mul_le_mul_of_nonneg_left hsum_Δ_le (by positivity)
          _ = 2 := by field_simp [hL_pos.ne']
      calc |∑ j ∈ Finset.range N, ((x (j + 1) - x j) *
              (∑ k ∈ Finset.range N, (x (k + 1) - x k) * sliceLen (x k) (x j)) -
              (x (j + 1) - x j) * H2 (x j))|
          ≤ ∑ j ∈ Finset.range N, (x (j + 1) - x j) *
              |(∑ k ∈ Finset.range N, (x (k + 1) - x k) * sliceLen (x k) (x j)) - H2 (x j)| := by
            refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j _ => ?_)
            rw [← mul_sub, abs_mul, abs_of_nonneg (sub_nonneg.mpr (hx_mono j))]
        _ ≤ ∑ j ∈ Finset.range N, (x (j + 1) - x j) * (8 / L ^ 2) :=
            Finset.sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_left (h1D_slice (hx_nn j)) (sub_nonneg.mpr (hx_mono j))
        _ = (∑ j ∈ Finset.range N, (x (j + 1) - x j)) * (8 / L ^ 2) :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ 2 * (8 / L ^ 2) := mul_le_mul_of_nonneg_right hsum_xj (by positivity)
        _ = 16 / L ^ 2 := by ring
    have htot_norm : |S_x - alphaPeyre| ≤ 24 / L ^ 2 := by
      have t := abs_sub_le S_x S_H alphaPeyre
      have : 16 / L ^ 2 + 8 / L ^ 2 = 24 / L ^ 2 := by ring
      linarith
    have hscale : |L ^ 2 * S_x - alphaPeyre * L ^ 2| = L ^ 2 * |S_x - alphaPeyre| := by
      rw [show L ^ 2 * S_x - alphaPeyre * L ^ 2 = L ^ 2 * (S_x - alphaPeyre) by ring,
        abs_mul, abs_of_pos (sq_pos_of_pos hL_pos)]
    rw [hscale]
    calc L ^ 2 * |S_x - alphaPeyre|
        ≤ L ^ 2 * (24 / L ^ 2) := mul_le_mul_of_nonneg_left htot_norm (sq_nonneg L)
      _ = 24 := by field_simp [hL_pos.ne']
      _ ≤ 24 * L := by linarith
  have htri := abs_sub_le
    (∑ v1 ∈ Finset.Icc 1 N, ∑ v2 ∈ Finset.Icc 1 N,
      (1 / ((v1 : ℝ) * (v2 : ℝ))) * sliceLen (Real.log (v1 : ℝ) / L) (Real.log (v2 : ℝ) / L))
    (∑ v1 ∈ Finset.Icc 1 N, ∑ v2 ∈ Finset.Icc 1 N,
      (Δ v1 * Δ v2) * sliceLen (Real.log (v1 : ℝ) / L) (Real.log (v2 : ℝ) / L))
    (alphaPeyre * L ^ 2)
  linarith

private lemma log_le_four_rpow_quarter {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ 4 * x ^ (1 / 4 : ℝ) := by
  have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx (1 / 4 : ℝ))
  rw [Real.log_rpow hx] at h1
  linarith

/-- **Main 3D Polytope Harmonic Asymptotic**:
Evaluates `baseSieveConst d · ∑_{(w₁, w₂, M₀) ∈ outerNatPolytope B (shaveT3 B)} normSieveWeight d w₁ w₂ M₀ / (w₁ w₂ M₀)`
as `alphaPeyre · eulerProductAdic d · (log B)³ + O_d((log B)² log log B)`. -/
theorem sum_outerNatPolytope_normSieveWeight_approx {d : ℤ} (hd_sq : ¬ IsSquare d) :
    ∃ C_poly : ℝ, 0 < C_poly ∧ ∀ B : ℝ, 16 ≤ B →
      |baseSieveConst d *
          (∑ t ∈ outerNatPolytope B (shaveT3 B),
            normSieveWeight d t.1 t.2.1 t.2.2 /
              ((t.1 : ℝ) * (t.2.1 : ℝ) * (t.2.2 : ℝ))) -
        alphaPeyre * eulerProductAdic d * (Real.log B) ^ 3| ≤
        C_poly * (Real.log B) ^ 2 * Real.log (Real.log B) := by
  have hd : d ≠ 0 := fun h0 => hd_sq ⟨0, by rw [h0]; ring⟩
  obtain ⟨C_H, hCH_ge1, hCH⟩ := sum_cube_normConvH_bounds hd_sq
  obtain ⟨C_int, hCint_ge1, hCint⟩ := abs_sum_oneConvChi_div_interval_approx hd_sq
  have hbase_pos : 0 < baseSieveConst d := baseSieveConst_pos d
  have hL1_pos : 0 < LOneChi d := LOneChi_pos hd_sq
  set C_pt : ℝ := C_int + 120000 * LOneChi d
  have hCpt_pos : 0 < C_pt := by dsimp [C_pt]; positivity
  set C_poly : ℝ := baseSieveConst d *
    (8 * C_pt * C_H + 40 * C_H * LOneChi d + 8 * C_H * LOneChi d * alphaPeyre)
  have hCpoly_pos : 0 < C_poly := by
    dsimp [C_poly]; unfold alphaPeyre; positivity
  refine ⟨C_poly, hCpoly_pos, fun B hB => ?_⟩
  have hB1 : 1 ≤ B := by linarith
  have hB_pos : 0 < B := by linarith
  obtain ⟨_, hL2, h1_llB⟩ := log_bounds_of_ge_sixteen hB
  have hT3_ge1 : 1 ≤ shaveT3 B := (cutoff_bounds_of_ge_sixteen hB).2.2.2.2.1
  set N : ℕ := ⌊B⌋₊
  set L : ℝ := Real.log B
  set Cube := Finset.Icc 1 N ×ˢ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N)
  have hL_pos : 0 < L := by linarith
  have hll_ge1 : 1 ≤ Real.log L := h1_llB.le
  have hN1 : 1 ≤ N := Nat.le_floor (show ((1 : ℕ) : ℝ) ≤ B by norm_num; linarith)
  obtain ⟨hcube_34, hcube_lim⟩ := hCH hN1
  have hcube_1 :
      ∑ u ∈ Cube, |normConvH d u.1 u.2.1 u.2.2| / ((u.1 : ℝ) * (u.2.1 : ℝ) * (u.2.2 : ℝ)) ≤ C_H := by
    refine le_trans (Finset.sum_le_sum fun u hu => ?_) hcube_34
    rw [Finset.mem_product, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc, Finset.mem_Icc] at hu
    have hX1 : (1 : ℝ) ≤ (u.1 : ℝ) * (u.2.1 : ℝ) * (u.2.2 : ℝ) :=
      one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (by exact_mod_cast hu.1.1) (by exact_mod_cast hu.2.1.1))
        (by exact_mod_cast hu.2.2.1)
    have hrp : ((u.1 : ℝ) * (u.2.1 : ℝ) * (u.2.2 : ℝ)) ^ (3 / 4 : ℝ) ≤
        (u.1 : ℝ) * (u.2.1 : ℝ) * (u.2.2 : ℝ) := by
      conv_rhs => rw [← Real.rpow_one ((u.1 : ℝ) * (u.2.1 : ℝ) * (u.2.2 : ℝ))]
      exact Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
    exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hrp
  set S_poly : ℝ := ∑ t ∈ outerNatPolytope B (shaveT3 B),
    normSieveWeight d t.1 t.2.1 t.2.2 / ((t.1 : ℝ) * (t.2.1 : ℝ) * (t.2.2 : ℝ))
  have hS_poly_eq : S_poly =
      ∑ u ∈ Cube, (normConvH d u.1 u.2.1 u.2.2 / ((u.1 : ℝ) * (u.2.1 : ℝ) * (u.2.2 : ℝ))) *
        ∑ v1 ∈ Finset.Icc 1 N, ∑ v2 ∈ Finset.Icc 1 N,
          (1 / ((v1 : ℝ) * (v2 : ℝ))) *
            ∑ v3 ∈ Finset.Icc (max 1 ⌈rLo B (shaveT3 B) u.1 u.2.1 u.2.2 v1 v2⌉₊)
              ⌊rHi B (shaveT3 B) u.1 u.2.1 u.2.2 v1 v2⌋₊,
              oneConvChi d v3 / (v3 : ℝ) :=
    outerNatPolytope_conv_eq hd hB1 hT3_ge1
  set S_2D : ℝ := ∑ v1 ∈ Finset.Icc 1 N, ∑ v2 ∈ Finset.Icc 1 N,
    (1 / ((v1 : ℝ) * (v2 : ℝ))) * sliceLen (Real.log (v1 : ℝ) / L) (Real.log (v2 : ℝ) / L)
  set S_cube : ℝ := ∑ u ∈ Cube,
    normConvH d u.1 u.2.1 u.2.2 / ((u.1 : ℝ) * (u.2.1 : ℝ) * (u.2.2 : ℝ))
  have hlogT3 : Real.log (shaveT3 B) = 60000 * Real.log L := by
    unfold shaveT3; rw [Real.log_pow]; push_cast; rfl
  have hsum_v12_le : ∑ v1 ∈ Finset.Icc 1 N, ∑ v2 ∈ Finset.Icc 1 N,
      1 / ((v1 : ℝ) * (v2 : ℝ)) ≤ 4 * L ^ 2 := by
    have hfac : ∑ v1 ∈ Finset.Icc 1 N, ∑ v2 ∈ Finset.Icc 1 N, 1 / ((v1 : ℝ) * (v2 : ℝ)) =
        (∑ v ∈ Finset.Icc 1 N, 1 / (v : ℝ)) ^ 2 := by
      rw [sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun v1 _ => Finset.sum_congr rfl fun v2 _ => by ring
    rw [hfac]
    have h1 := sum_inv_Icc_le_log N
    rw [max_eq_left (by exact_mod_cast hN1)] at h1
    have hlogN : Real.log (N : ℝ) ≤ L :=
      Real.log_le_log (by exact_mod_cast hN1) (Nat.floor_le hB_pos.le)
    have hle2L : ∑ v ∈ Finset.Icc 1 N, 1 / (v : ℝ) ≤ 2 * L := by linarith
    have hnn : 0 ≤ ∑ v ∈ Finset.Icc 1 N, 1 / (v : ℝ) :=
      Finset.sum_nonneg fun _ _ => by positivity
    calc (∑ v ∈ Finset.Icc 1 N, 1 / (v : ℝ)) ^ 2
        ≤ (2 * L) ^ 2 := pow_le_pow_left₀ hnn hle2L 2
      _ = 4 * L ^ 2 := by ring
  have hE1 : |S_poly - S_cube * (LOneChi d * L * S_2D)| ≤
      8 * C_pt * C_H * L ^ 2 * Real.log L := by
    rw [hS_poly_eq]
    have hprod_expand : S_cube * (LOneChi d * L * S_2D) =
        ∑ u ∈ Cube, (normConvH d u.1 u.2.1 u.2.2 / ((u.1 : ℝ) * (u.2.1 : ℝ) * (u.2.2 : ℝ))) *
          ∑ v1 ∈ Finset.Icc 1 N, ∑ v2 ∈ Finset.Icc 1 N,
            (1 / ((v1 : ℝ) * (v2 : ℝ))) *
              (LOneChi d * L * sliceLen (Real.log (v1 : ℝ) / L) (Real.log (v2 : ℝ) / L)) := by
      dsimp [S_cube, S_2D]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => ?_
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v1 _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun v2 _ => by ring
    rw [hprod_expand, ← Finset.sum_sub_distrib]
    have hu_err : ∀ u ∈ Cube,
        |(normConvH d u.1 u.2.1 u.2.2 / ((u.1 : ℝ) * (u.2.1 : ℝ) * (u.2.2 : ℝ))) *
            (∑ v1 ∈ Finset.Icc 1 N, ∑ v2 ∈ Finset.Icc 1 N,
              (1 / ((v1 : ℝ) * (v2 : ℝ))) *
                ∑ v3 ∈ Finset.Icc (max 1 ⌈rLo B (shaveT3 B) u.1 u.2.1 u.2.2 v1 v2⌉₊)
                  ⌊rHi B (shaveT3 B) u.1 u.2.1 u.2.2 v1 v2⌋₊,
                  oneConvChi d v3 / (v3 : ℝ)) -
          (normConvH d u.1 u.2.1 u.2.2 / ((u.1 : ℝ) * (u.2.1 : ℝ) * (u.2.2 : ℝ))) *
            (∑ v1 ∈ Finset.Icc 1 N, ∑ v2 ∈ Finset.Icc 1 N,
              (1 / ((v1 : ℝ) * (v2 : ℝ))) *
                (LOneChi d * L * sliceLen (Real.log (v1 : ℝ) / L) (Real.log (v2 : ℝ) / L)))| ≤
        (4 * C_pt * L ^ 2 * Real.log L) *
            (|normConvH d u.1 u.2.1 u.2.2| / ((u.1 : ℝ) * (u.2.1 : ℝ) * (u.2.2 : ℝ))) +
          (4 * C_pt * L ^ 2) *
            (|normConvH d u.1 u.2.1 u.2.2| /
              (((u.1 : ℝ) * (u.2.1 : ℝ) * (u.2.2 : ℝ)) ^ (3 / 4 : ℝ))) := by
      intro u hu
      rw [Finset.mem_product, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc, Finset.mem_Icc] at hu
      set X : ℝ := (u.1 : ℝ) * (u.2.1 : ℝ) * (u.2.2 : ℝ)
      have hX_pos : 0 < X := by
        dsimp [X]
        have : (0 : ℝ) < (u.1 : ℝ) := by exact_mod_cast hu.1.1
        have : (0 : ℝ) < (u.2.1 : ℝ) := by exact_mod_cast hu.2.1.1
        have : (0 : ℝ) < (u.2.2 : ℝ) := by exact_mod_cast hu.2.2.1
        positivity
      rw [← mul_sub, abs_mul, abs_div, abs_of_pos hX_pos]
      have hv_pt : ∀ v1 ∈ Finset.Icc 1 N, ∀ v2 ∈ Finset.Icc 1 N,
          |(∑ v3 ∈ Finset.Icc (max 1 ⌈rLo B (shaveT3 B) u.1 u.2.1 u.2.2 v1 v2⌉₊)
              ⌊rHi B (shaveT3 B) u.1 u.2.1 u.2.2 v1 v2⌋₊,
              oneConvChi d v3 / (v3 : ℝ)) -
            (LOneChi d * L * sliceLen (Real.log (v1 : ℝ) / L) (Real.log (v2 : ℝ) / L))| ≤
          C_pt * (Real.log L + X ^ (1 / 4 : ℝ)) := by
        intro v1 hv1 v2 hv2
        have hv1_1 : 1 ≤ v1 := (Finset.mem_Icc.mp hv1).1
        have hv2_1 : 1 ≤ v2 := (Finset.mem_Icc.mp hv2).1
        have hT3_pos : 0 < shaveT3 B := lt_of_lt_of_le zero_lt_one hT3_ge1
        have hrLo_pos : 0 < rLo B (shaveT3 B) u.1 u.2.1 u.2.2 v1 v2 := by
          unfold rLo
          have : (0 : ℝ) < ((u.1 * v1 : ℕ) : ℝ) := by exact_mod_cast (Nat.mul_pos hu.1.1 hv1_1)
          have : (0 : ℝ) < ((u.2.1 * v2 : ℕ) : ℝ) := by exact_mod_cast (Nat.mul_pos hu.2.1.1 hv2_1)
          have : (0 : ℝ) < (u.2.2 : ℝ) := by exact_mod_cast hu.2.2.1
          positivity
        have hrHi_pos : 0 < rHi B (shaveT3 B) u.1 u.2.1 u.2.2 v1 v2 := by
          unfold rHi
          have : (0 : ℝ) < ((u.1 * v1 : ℕ) : ℝ) := by exact_mod_cast (Nat.mul_pos hu.1.1 hv1_1)
          have : (0 : ℝ) < ((u.2.1 * v2 : ℕ) : ℝ) := by exact_mod_cast (Nat.mul_pos hu.2.1.1 hv2_1)
          have : (0 : ℝ) < (u.2.2 : ℝ) := by exact_mod_cast hu.2.2.1
          exact lt_min (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_pos.mpr (by positivity))
        have b_int := hCint hrLo_pos hrHi_pos
        have b_un := abs_log_unshift_le hB hT3_ge1 hu.1.1 hu.2.1.1 hu.2.2.1 hv1_1 hv2_1
        have hlogX : Real.log X ≤ 4 * X ^ (1 / 4 : ℝ) := log_le_four_rpow_quarter hX_pos
        have htri := abs_sub_le
          (∑ v3 ∈ Finset.Icc (max 1 ⌈rLo B (shaveT3 B) u.1 u.2.1 u.2.2 v1 v2⌉₊)
            ⌊rHi B (shaveT3 B) u.1 u.2.1 u.2.2 v1 v2⌋₊, oneConvChi d v3 / (v3 : ℝ))
          (LOneChi d * max (Real.log (rHi B (shaveT3 B) u.1 u.2.1 u.2.2 v1 v2) -
            Real.log (max 1 (rLo B (shaveT3 B) u.1 u.2.1 u.2.2 v1 v2))) 0)
          (LOneChi d * L * sliceLen (Real.log (v1 : ℝ) / L) (Real.log (v2 : ℝ) / L))
        have hscale_un :
            |LOneChi d * max (Real.log (rHi B (shaveT3 B) u.1 u.2.1 u.2.2 v1 v2) -
                Real.log (max 1 (rLo B (shaveT3 B) u.1 u.2.1 u.2.2 v1 v2))) 0 -
              LOneChi d * L * sliceLen (Real.log (v1 : ℝ) / L) (Real.log (v2 : ℝ) / L)| ≤
            LOneChi d * (2 * Real.log (shaveT3 B) + 4 * Real.log X) := by
          rw [show LOneChi d * L * sliceLen (Real.log (v1 : ℝ) / L) (Real.log (v2 : ℝ) / L) =
              LOneChi d * (L * sliceLen (Real.log (v1 : ℝ) / L) (Real.log (v2 : ℝ) / L)) by ring,
            ← mul_sub, abs_mul, abs_of_pos hL1_pos]
          exact mul_le_mul_of_nonneg_left b_un hL1_pos.le
        rw [hlogT3] at hscale_un
        have hX_rpow_nn : 0 ≤ X ^ (1 / 4 : ℝ) := Real.rpow_nonneg hX_pos.le _
        have hmul1 : LOneChi d * (2 * (60000 * Real.log L) + 4 * Real.log X) ≤
            120000 * LOneChi d * Real.log L + 16 * LOneChi d * X ^ (1 / 4 : ℝ) := by
          have h4 : LOneChi d * (4 * Real.log X) ≤ LOneChi d * (16 * X ^ (1 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_left (by linarith) hL1_pos.le
          linarith
        have hmul2 : C_int ≤ C_int * Real.log L := le_mul_of_one_le_right (by linarith) hll_ge1
        have hmul3 : 16 * LOneChi d * X ^ (1 / 4 : ℝ) ≤ C_pt * X ^ (1 / 4 : ℝ) := by
          dsimp [C_pt]
          exact mul_le_mul_of_nonneg_right (by linarith) hX_rpow_nn
        have hmul4 : C_int * Real.log L + 120000 * LOneChi d * Real.log L = C_pt * Real.log L := by
          dsimp [C_pt]; ring
        have hmul5 : C_pt * Real.log L + C_pt * X ^ (1 / 4 : ℝ) =
            C_pt * (Real.log L + X ^ (1 / 4 : ℝ)) := by ring
        linarith
      have hv_sum :
          |(∑ v1 ∈ Finset.Icc 1 N, ∑ v2 ∈ Finset.Icc 1 N,
              (1 / ((v1 : ℝ) * (v2 : ℝ))) *
                ∑ v3 ∈ Finset.Icc (max 1 ⌈rLo B (shaveT3 B) u.1 u.2.1 u.2.2 v1 v2⌉₊)
                  ⌊rHi B (shaveT3 B) u.1 u.2.1 u.2.2 v1 v2⌋₊,
                  oneConvChi d v3 / (v3 : ℝ)) -
            (∑ v1 ∈ Finset.Icc 1 N, ∑ v2 ∈ Finset.Icc 1 N,
              (1 / ((v1 : ℝ) * (v2 : ℝ))) *
                (LOneChi d * L * sliceLen (Real.log (v1 : ℝ) / L) (Real.log (v2 : ℝ) / L)))| ≤
          (4 * L ^ 2) * (C_pt * (Real.log L + X ^ (1 / 4 : ℝ))) := by
        rw [← Finset.sum_sub_distrib]
        calc |∑ v1 ∈ Finset.Icc 1 N,
                ((∑ v2 ∈ Finset.Icc 1 N, (1 / ((v1 : ℝ) * (v2 : ℝ))) *
                    ∑ v3 ∈ Finset.Icc (max 1 ⌈rLo B (shaveT3 B) u.1 u.2.1 u.2.2 v1 v2⌉₊)
                      ⌊rHi B (shaveT3 B) u.1 u.2.1 u.2.2 v1 v2⌋₊, oneConvChi d v3 / (v3 : ℝ)) -
                  (∑ v2 ∈ Finset.Icc 1 N, (1 / ((v1 : ℝ) * (v2 : ℝ))) *
                    (LOneChi d * L * sliceLen (Real.log (v1 : ℝ) / L) (Real.log (v2 : ℝ) / L))))|
            ≤ ∑ v1 ∈ Finset.Icc 1 N, ∑ v2 ∈ Finset.Icc 1 N,
                (1 / ((v1 : ℝ) * (v2 : ℝ))) * (C_pt * (Real.log L + X ^ (1 / 4 : ℝ))) := by
              refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun v1 hv1 => ?_)
              rw [← Finset.sum_sub_distrib]
              refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun v2 hv2 => ?_)
              rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
              exact mul_le_mul_of_nonneg_left (hv_pt v1 hv1 v2 hv2) (by positivity)
          _ = (∑ v1 ∈ Finset.Icc 1 N, ∑ v2 ∈ Finset.Icc 1 N, 1 / ((v1 : ℝ) * (v2 : ℝ))) *
                (C_pt * (Real.log L + X ^ (1 / 4 : ℝ))) := by
              simp_rw [← Finset.sum_mul]
          _ ≤ (4 * L ^ 2) * (C_pt * (Real.log L + X ^ (1 / 4 : ℝ))) :=
              mul_le_mul_of_nonneg_right hsum_v12_le (by positivity)
      have hX_split : X ^ (1 / 4 : ℝ) / X = (X ^ (3 / 4 : ℝ))⁻¹ := by
        have hx1 : X = X ^ (1 / 4 : ℝ) * X ^ (3 / 4 : ℝ) := by
          rw [← Real.rpow_add hX_pos]; norm_num
        conv_lhs => arg 2; rw [hx1]
        rw [div_mul_eq_div_div, div_self (Real.rpow_pos_of_pos hX_pos _).ne', one_div]
      calc (|normConvH d u.1 u.2.1 u.2.2| / X) *
            |(∑ v1 ∈ Finset.Icc 1 N, ∑ v2 ∈ Finset.Icc 1 N,
                (1 / ((v1 : ℝ) * (v2 : ℝ))) *
                  ∑ v3 ∈ Finset.Icc (max 1 ⌈rLo B (shaveT3 B) u.1 u.2.1 u.2.2 v1 v2⌉₊)
                    ⌊rHi B (shaveT3 B) u.1 u.2.1 u.2.2 v1 v2⌋₊,
                    oneConvChi d v3 / (v3 : ℝ)) -
              (∑ v1 ∈ Finset.Icc 1 N, ∑ v2 ∈ Finset.Icc 1 N,
                (1 / ((v1 : ℝ) * (v2 : ℝ))) *
                  (LOneChi d * L * sliceLen (Real.log (v1 : ℝ) / L) (Real.log (v2 : ℝ) / L)))|
          ≤ (|normConvH d u.1 u.2.1 u.2.2| / X) *
              ((4 * L ^ 2) * (C_pt * (Real.log L + X ^ (1 / 4 : ℝ)))) :=
            mul_le_mul_of_nonneg_left hv_sum (by positivity)
        _ = (4 * C_pt * L ^ 2 * Real.log L) * (|normConvH d u.1 u.2.1 u.2.2| / X) +
              (4 * C_pt * L ^ 2) * (|normConvH d u.1 u.2.1 u.2.2| * (X ^ (1 / 4 : ℝ) / X)) := by
            ring
        _ = (4 * C_pt * L ^ 2 * Real.log L) * (|normConvH d u.1 u.2.1 u.2.2| / X) +
              (4 * C_pt * L ^ 2) * (|normConvH d u.1 u.2.1 u.2.2| / X ^ (3 / 4 : ℝ)) := by
            rw [hX_split, ← div_eq_mul_inv]
    calc |∑ u ∈ Cube,
            ((normConvH d u.1 u.2.1 u.2.2 / ((u.1 : ℝ) * (u.2.1 : ℝ) * (u.2.2 : ℝ))) *
                (∑ v1 ∈ Finset.Icc 1 N, ∑ v2 ∈ Finset.Icc 1 N,
                  (1 / ((v1 : ℝ) * (v2 : ℝ))) *
                    ∑ v3 ∈ Finset.Icc (max 1 ⌈rLo B (shaveT3 B) u.1 u.2.1 u.2.2 v1 v2⌉₊)
                      ⌊rHi B (shaveT3 B) u.1 u.2.1 u.2.2 v1 v2⌋₊,
                      oneConvChi d v3 / (v3 : ℝ)) -
              (normConvH d u.1 u.2.1 u.2.2 / ((u.1 : ℝ) * (u.2.1 : ℝ) * (u.2.2 : ℝ))) *
                (∑ v1 ∈ Finset.Icc 1 N, ∑ v2 ∈ Finset.Icc 1 N,
                  (1 / ((v1 : ℝ) * (v2 : ℝ))) *
                    (LOneChi d * L * sliceLen (Real.log (v1 : ℝ) / L) (Real.log (v2 : ℝ) / L))))|
        ≤ ∑ u ∈ Cube,
            ((4 * C_pt * L ^ 2 * Real.log L) *
                (|normConvH d u.1 u.2.1 u.2.2| / ((u.1 : ℝ) * (u.2.1 : ℝ) * (u.2.2 : ℝ))) +
              (4 * C_pt * L ^ 2) *
                (|normConvH d u.1 u.2.1 u.2.2| /
                  (((u.1 : ℝ) * (u.2.1 : ℝ) * (u.2.2 : ℝ)) ^ (3 / 4 : ℝ)))) :=
          le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum hu_err)
      _ = (4 * C_pt * L ^ 2 * Real.log L) *
            (∑ u ∈ Cube, |normConvH d u.1 u.2.1 u.2.2| / ((u.1 : ℝ) * (u.2.1 : ℝ) * (u.2.2 : ℝ))) +
          (4 * C_pt * L ^ 2) *
            (∑ u ∈ Cube, |normConvH d u.1 u.2.1 u.2.2| /
              (((u.1 : ℝ) * (u.2.1 : ℝ) * (u.2.2 : ℝ)) ^ (3 / 4 : ℝ))) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ (4 * C_pt * L ^ 2 * Real.log L) * C_H + (4 * C_pt * L ^ 2) * C_H :=
          add_le_add
            (mul_le_mul_of_nonneg_left hcube_1 (by positivity))
            (mul_le_mul_of_nonneg_left hcube_34 (by positivity))
      _ ≤ 8 * C_pt * C_H * L ^ 2 * Real.log L := by
          have h1 : (4 * C_pt * L ^ 2) * C_H ≤ (4 * C_pt * L ^ 2) * C_H * Real.log L :=
            le_mul_of_one_le_right (by positivity) hll_ge1
          have h2 : (4 * C_pt * L ^ 2 * Real.log L) * C_H + (4 * C_pt * L ^ 2) * C_H * Real.log L =
              8 * C_pt * C_H * L ^ 2 * Real.log L := by ring
          linarith
  have hScube_abs : |S_cube| ≤ C_H :=
    le_trans (Finset.abs_sum_le_sum_abs _ _)
      (le_trans (Finset.sum_le_sum fun u _ => by
        have hden : |((u.1 : ℝ) * (u.2.1 : ℝ) * (u.2.2 : ℝ))| =
            (u.1 : ℝ) * (u.2.1 : ℝ) * (u.2.2 : ℝ) :=
          abs_of_nonneg (by positivity)
        rw [abs_div, hden]) hcube_1)
  have hE2 : |S_cube * (LOneChi d * L * S_2D) - S_cube * (LOneChi d * alphaPeyre * L ^ 3)| ≤
      40 * C_H * LOneChi d * L ^ 2 * Real.log L := by
    have h2D := abs_sum_sliceLen_2D_approx hB
    have hrew : S_cube * (LOneChi d * L * S_2D) - S_cube * (LOneChi d * alphaPeyre * L ^ 3) =
        S_cube * (LOneChi d * L) * (S_2D - alphaPeyre * L ^ 2) := by ring
    rw [hrew, abs_mul, abs_mul, abs_of_pos (mul_pos hL1_pos hL_pos)]
    calc |S_cube| * (LOneChi d * L) * |S_2D - alphaPeyre * L ^ 2|
        ≤ C_H * (LOneChi d * L) * (40 * L) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hScube_abs (by positivity))
            h2D (abs_nonneg _) (by positivity)
      _ = (40 * C_H * LOneChi d * L ^ 2) * 1 := by ring
      _ ≤ (40 * C_H * LOneChi d * L ^ 2) * Real.log L :=
          mul_le_mul_of_nonneg_left hll_ge1 (by positivity)
      _ = 40 * C_H * LOneChi d * L ^ 2 * Real.log L := by ring
  have hE3 :
      |S_cube * (LOneChi d * alphaPeyre * L ^ 3) -
        (eulerProductAdic d / baseSieveConst d) * alphaPeyre * L ^ 3| ≤
      8 * C_H * LOneChi d * alphaPeyre * L ^ 2 * Real.log L := by
    have halpha_pos : 0 < alphaPeyre := by unfold alphaPeyre; norm_num
    have hrew :
        S_cube * (LOneChi d * alphaPeyre * L ^ 3) -
          (eulerProductAdic d / baseSieveConst d) * alphaPeyre * L ^ 3 =
        (S_cube - eulerProductAdic d / (baseSieveConst d * LOneChi d)) *
          (LOneChi d * alphaPeyre * L ^ 3) := by
      field_simp [hbase_pos.ne', hL1_pos.ne']
    have hrhs_pos : 0 < LOneChi d * alphaPeyre * L ^ 3 := by positivity
    rw [hrew, abs_mul, abs_of_pos hrhs_pos]
    have hN_rpow_L : (N : ℝ) ^ (-(1 / 4 : ℝ)) * L ≤ 8 := by
      have hB_lt_2N : B ≤ 2 * (N : ℝ) := by
        have h1 : B < (N : ℝ) + 1 := Nat.lt_floor_add_one B
        have h2 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
        linarith
      have hL_le : L ≤ 4 * (2 * (N : ℝ)) ^ (1 / 4 : ℝ) :=
        le_trans (Real.log_le_log hB_pos hB_lt_2N)
          (log_le_four_rpow_quarter (by positivity))
      have h2_quarter : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := by
        conv_rhs => rw [← Real.rpow_one (2 : ℝ)]
        exact Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
      have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
      rw [Real.mul_rpow zero_le_two hN_pos.le] at hL_le
      have hL_8 : L ≤ 8 * (N : ℝ) ^ (1 / 4 : ℝ) := by
        calc L ≤ 4 * ((2 : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ)) := hL_le
          _ ≤ 4 * (2 * (N : ℝ) ^ (1 / 4 : ℝ)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right h2_quarter (Real.rpow_nonneg hN_pos.le _))
                (by norm_num)
          _ = 8 * (N : ℝ) ^ (1 / 4 : ℝ) := by ring
      calc (N : ℝ) ^ (-(1 / 4 : ℝ)) * L
          ≤ (N : ℝ) ^ (-(1 / 4 : ℝ)) * (8 * (N : ℝ) ^ (1 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_left hL_8 (Real.rpow_nonneg hN_pos.le _)
        _ = 8 * ((N : ℝ) ^ (-(1 / 4 : ℝ)) * (N : ℝ) ^ (1 / 4 : ℝ)) := by ring
        _ = 8 := by rw [← Real.rpow_add hN_pos]; norm_num
    calc |S_cube - eulerProductAdic d / (baseSieveConst d * LOneChi d)| *
          (LOneChi d * alphaPeyre * L ^ 3)
        ≤ (C_H * (N : ℝ) ^ (-(1 / 4 : ℝ))) * (LOneChi d * alphaPeyre * L ^ 3) :=
          mul_le_mul_of_nonneg_right hcube_lim hrhs_pos.le
      _ = (C_H * LOneChi d * alphaPeyre * L ^ 2) * ((N : ℝ) ^ (-(1 / 4 : ℝ)) * L) := by ring
      _ ≤ (C_H * LOneChi d * alphaPeyre * L ^ 2) * 8 :=
          mul_le_mul_of_nonneg_left hN_rpow_L (by positivity)
      _ ≤ (C_H * LOneChi d * alphaPeyre * L ^ 2 * 8) * Real.log L :=
          le_mul_of_one_le_right (by positivity) hll_ge1
      _ = 8 * C_H * LOneChi d * alphaPeyre * L ^ 2 * Real.log L := by ring
  have htot_unscaled :
      |S_poly - (eulerProductAdic d / baseSieveConst d) * alphaPeyre * L ^ 3| ≤
        (8 * C_pt * C_H + 40 * C_H * LOneChi d + 8 * C_H * LOneChi d * alphaPeyre) *
          L ^ 2 * Real.log L := by
    have t1 := abs_sub_le S_poly (S_cube * (LOneChi d * L * S_2D))
      ((eulerProductAdic d / baseSieveConst d) * alphaPeyre * L ^ 3)
    have t2 := abs_sub_le (S_cube * (LOneChi d * L * S_2D))
      (S_cube * (LOneChi d * alphaPeyre * L ^ 3))
      ((eulerProductAdic d / baseSieveConst d) * alphaPeyre * L ^ 3)
    have hsum_rhs :
        8 * C_pt * C_H * L ^ 2 * Real.log L +
          40 * C_H * LOneChi d * L ^ 2 * Real.log L +
          8 * C_H * LOneChi d * alphaPeyre * L ^ 2 * Real.log L =
        (8 * C_pt * C_H + 40 * C_H * LOneChi d + 8 * C_H * LOneChi d * alphaPeyre) *
          L ^ 2 * Real.log L := by ring
    linarith
  have hscale_base :
      baseSieveConst d * S_poly - alphaPeyre * eulerProductAdic d * L ^ 3 =
        baseSieveConst d *
          (S_poly - (eulerProductAdic d / baseSieveConst d) * alphaPeyre * L ^ 3) := by
    field_simp [hbase_pos.ne']
  change |baseSieveConst d * S_poly - alphaPeyre * eulerProductAdic d * L ^ 3| ≤
    C_poly * L ^ 2 * Real.log L
  rw [hscale_base, abs_mul, abs_of_pos hbase_pos]
  calc baseSieveConst d *
        |S_poly - (eulerProductAdic d / baseSieveConst d) * alphaPeyre * L ^ 3|
      ≤ baseSieveConst d *
          ((8 * C_pt * C_H + 40 * C_H * LOneChi d + 8 * C_H * LOneChi d * alphaPeyre) *
            L ^ 2 * Real.log L) :=
        mul_le_mul_of_nonneg_left htot_unscaled hbase_pos.le
    _ = C_poly * L ^ 2 * Real.log L := by dsimp [C_poly]; ring

end QuinticDelPezzoManin
