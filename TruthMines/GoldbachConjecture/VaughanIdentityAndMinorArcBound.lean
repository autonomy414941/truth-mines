/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.GoldbachConjecture.MajorArcFourthMomentAndCancellation

/-!
# Vaughan's Identity, Vinogradov's Minor-Arc Exponential-Sum Bound, and the Binary Goldbach Exceptional Set

Advances Phase 8 of the binary strong Goldbach campaign (`GoldbachStatement`) by establishing the
unconditional Vaughan–Vinogradov minor-arc exponential-sum estimate on `oddVonMangoldt`, the
complete Farey major/minor-arc Dirichlet dichotomy (including non-squarefree small denominators
via `ramanujanSum q 1 = 0`), uniform positivity of the cutoff singular series across arbitrary
modulus thresholds `Q_* ≥ 2`, and the zero-density exceptional-set reduction:

1. **Non-Squarefree Ramanujan Vanishing, Complete Farey Major Arcs & Uniform Cutoff Singular
   Series Positivity**
   (`ramanujanSum_one_eq_zero_of_not_squarefree`,
   `majorArcLocalModel_eq_zero_of_not_squarefree`,
   `one_le_cutoffSingularSeries_two_mul`,
   `fareyMajorArcs`,
   `fareyMajorArcFreq_injOn`,
   `abs_arcMainTerm_fareyMajorArcs_sub_cutoffSingularSeries_mul_archimedean_le_harmonic`,
   `dirichlet_rational_approx`,
   `exists_coprime_approx_of_not_mem_fareyMajorArcs`):
   * Proves `ramanujanSum q 1 = 0` whenever `¬ Squarefree q`, so adding non-squarefree denominators
     `1 ≤ q ≤ Q_*` to the Farey major arcs leaves the Hardy–Littlewood singular-series main term
     unchanged while sealing every small-denominator rational neighborhood against the minor arcs.
   * Proves unconditionally that for **every** cutoff `Q_* ≥ 2` and **every** `m : ℕ`,
     `1 ≤ cutoffSingularSeries Q_* (2 * m)`.
   * Proves Dirichlet's pigeonhole rational-approximation theorem on `ℤ / Mℤ` and deduces that
     every minor-arc frequency `r ∈ range M \ fareyMajorArcs M Q_* H` admits a coprime rational
     approximation `(q, a)` with `Q_* < q ≤ Q` and `|(q * r : ℤ) - (a * M : ℤ)| * Q < M`.
2. **Exact Pointwise & Exponential-Sum Vaughan Identity**
   (`norm_expSum_oddVonMangoldt_sub_vonMangoldt_le`,
   `vonMangoldt_eq_vaughan_decomp`,
   `expSum_vonMangoldt_eq_vaughan_sum`):
   * Decomposes `Λ(n)` (`n ≥ 1`) unconditionally via 4-quadrant divisor inclusion-exclusion on
     `{(m, d) : m * d ∣ n}` at arbitrary cutoffs `(U, V)` and reindexes `expSum M X (fun n => Λ n) r`
     into Type 0, Type I_A, Type I_B, and bilinear Type II exponential sums.
3. **Vinogradov's Linear & Bilinear Geometric-Series Bounds & Unconditional Minor-Arc Sup-Norm**
   (`vinogradov_block_sum_le`,
   `vinogradov_interval_sum_le`,
   `vinogradov_initial_segment_sum_le`,
   `sum_Icc_divisors_card_sq_le`,
   `norm_expSum_oddVonMangoldt_le_of_coprime_approx`,
   `norm_expSum_oddVonMangoldt_le_on_fareyMinorArcs`):
   * Establishes Vinogradov's progression and hyperbolic geometric-series bounds, Abel log-telescoping
     for Type I_B, the Ramanujan bound `∑_{k=1}^L τ(k)^2 ≤ L (1 + log L)^3`, and dyadic
     Cauchy–Schwarz for Type II at `U = V = ⌊X^{1/4}⌋` (`Nat.sqrt (Nat.sqrt X)`), yielding an
     explicit unconditional `O(X (1 + log X)^4 (Q_*^{-1/2} + X^{-1/8}))` minor-arc bound with zero
     `Real.rpow` dependencies.
4. **Quantitative Dyadic Exceptional-Set Bound & Siegel–Walfisz Zero-Density Theorem**
   (`card_dyadicGoldbachFailures_le_of_fareyAP`,
   `SiegelWalfiszOddAP`,
   `tendsto_goldbachFailuresUpTo_div_self_zero_of_siegelWalfisz`):
   * Combines the Farey major-arc harmonic approximation and unconditional minor-arc sup-norm bound
     with `card_dyadicGoldbachFailures_mul_sq_le_minorArc_l4` and
     `tendsto_goldbachFailuresUpTo_div_self_zero_of_dyadic` to prove natural-density zero of binary
     Goldbach exceptions (`(goldbachFailuresUpTo X).card / X → 0`) under `SiegelWalfiszOddAP`.
-/

@[expose] public noncomputable section

namespace TruthMines.GoldbachConjecture

open Finset
open scoped BigOperators ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius
open TruthMines.Core.NumberTheory.ExplicitPrimeBounds
open TruthMines.Core.NumberTheory.Sieve

/-! ## 1. Non-Squarefree Ramanujan Vanishing, Complete Farey Major Arcs & Dirichlet Dichotomy -/

/-- When `q` is not squarefree, `c_q(1) = μ(q) = 0`: grouping reduced residues `a mod (p * m)`
(`q = p * m` with `p ∣ m`) into fibers `b + j * m` (`0 ≤ j < p`) annihilates each fiber via the
complete `p`-th root-of-unity sum `∑_{j = 0}^{p - 1} e_p(-j) = 0`. -/
theorem ramanujanSum_one_eq_zero_of_not_squarefree {q : ℕ} (hnsq : ¬ Squarefree q) :
    ramanujanSum q 1 = 0 := by
  by_cases hq0 : q = 0
  · subst hq0
    unfold ramanujanSum
    simp
  · have hq_pos : 0 < q := Nat.pos_of_ne_zero hq0
    rw [Nat.squarefree_iff_prime_squarefree] at hnsq
    push Not at hnsq
    rcases hnsq with ⟨p, hp, hpp_dvd⟩
    have hp_dvd_q : p ∣ q := dvd_trans ⟨p, rfl⟩ hpp_dvd
    set m : ℕ := q / p
    have hpm : p * m = q := Nat.mul_div_cancel' hp_dvd_q
    have hm_pos : 0 < m := Nat.pos_of_ne_zero fun hm0 => hq0 (by rw [← hpm, hm0, mul_zero])
    have hp_dvd_m : p ∣ m := by
      rcases hpp_dvd with ⟨k, hk⟩
      have h1 : p * m = p * (p * k) := by rw [hpm, hk]; ring
      exact ⟨k, Nat.eq_of_mul_eq_mul_left hp.pos h1⟩
    -- Since `p ∣ m` and `q = p * m`, `q.Coprime a ↔ m.Coprime a`.
    have hcop_iff : ∀ a : ℕ, q.Coprime a ↔ m.Coprime a := by
      intro a
      rw [← hpm]
      constructor
      · exact fun h => h.coprime_dvd_left ⟨p, mul_comm p m⟩
      · intro hm_cop
        exact Nat.Coprime.mul_left (hm_cop.coprime_dvd_left hp_dvd_m) hm_cop
    -- Evaluate `(ramanujanSum q 1 : ℂ)` via `sum_coprime_eChar_neg_eq_ramanujanSum`.
    have hcomplex := sum_coprime_eChar_neg_eq_ramanujanSum hq_pos hq_pos dvd_rfl 1
    rw [Nat.div_self hq_pos] at hcomplex
    let Sm := (range m).filter m.Coprime
    let Sq := (range q).filter q.Coprime
    let φ : ℕ × ℕ → ℕ := fun bj => bj.1 + bj.2 * m
    have hbij : Sq = (Sm ×ˢ range p).image φ := by
      ext a
      simp only [Sq, Sm, mem_filter, mem_range, mem_image, mem_product, φ]
      constructor
      · rintro ⟨ha_lt, hcop⟩
        have hm_cop : m.Coprime a := (hcop_iff a).mp hcop
        refine ⟨(a % m, a / m), ⟨⟨Nat.mod_lt a hm_pos, ?_⟩, ?_⟩, ?_⟩
        · rwa [Nat.Coprime, Nat.gcd_rec, Nat.gcd_comm, ← Nat.Coprime] at hm_cop
        · have hlt_pm : a < m * p := by rwa [mul_comm, hpm]
          exact Nat.div_lt_of_lt_mul hlt_pm
        · dsimp only
          have hdiv := Nat.div_add_mod a m
          linarith
      · rintro ⟨⟨b, j⟩, ⟨⟨hb_lt, hb_cop⟩, hj_lt⟩, rfl⟩
        dsimp only
        refine ⟨?_, ?_⟩
        · have hj_le : j + 1 ≤ p := hj_lt
          have h1 : b + j * m < m + j * m := Nat.add_lt_add_right hb_lt (j * m)
          have h2 : m + j * m = (j + 1) * m := by ring
          have h3 : (j + 1) * m ≤ p * m := Nat.mul_le_mul_right m hj_le
          rw [hpm] at h3
          omega
        · rw [hcop_iff]
          rwa [Nat.Coprime, Nat.gcd_add_mul_right_right, ← Nat.Coprime]
    have hinj : Set.InjOn φ (((Sm ×ˢ range p : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) := by
      intro ⟨b₁, j₁⟩ h₁ ⟨b₂, j₂⟩ h₂ heq
      have hb₁ : b₁ < m := mem_range.mp (mem_filter.mp (mem_product.mp (mem_coe.mp h₁)).1).1
      have hb₂ : b₂ < m := mem_range.mp (mem_filter.mp (mem_product.mp (mem_coe.mp h₂)).1).1
      dsimp only [φ] at heq
      have hmod₁ : (b₁ + j₁ * m) % m = b₁ := by
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb₁]
      have hmod₂ : (b₂ + j₂ * m) % m = b₂ := by
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb₂]
      have hb_eq : b₁ = b₂ := by rw [← hmod₁, heq, hmod₂]
      subst hb_eq
      have hjm : j₁ * m = j₂ * m := Nat.add_left_cancel heq
      exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_right hm_pos hjm)
    -- The `j`-fiber sum `∑ j ∈ range p, eChar p (-j)` vanishes for prime `p ≥ 2`.
    have hroot_sum : ∑ j ∈ range p, eChar p (-(j : ℤ)) = 0 := by
      set ζ : ℂ := eChar p (-1)
      have hpow : ∀ j : ℕ, eChar p (-(j : ℤ)) = ζ ^ j := by
        intro j
        induction j with
        | zero => simp [eChar_zero]
        | succ k ih =>
          have hk : -((k + 1 : ℕ) : ℤ) = -(k : ℤ) + (-1 : ℤ) := by push_cast; ring
          rw [hk, eChar_add, ih, pow_succ]
      simp_rw [hpow]
      have hgeom : (ζ - 1) * ∑ j ∈ range p, ζ ^ j = ζ ^ p - 1 := mul_geom_sum ζ p
      have hζp : ζ ^ p = 1 := by
        rw [← hpow p]
        have hpz : -(p : ℤ) = (0 : ℤ) + (-1 : ℤ) * (p : ℤ) := by ring
        rw [hpz, eChar_add_int_mul p hp.pos, eChar_zero]
      rw [hζp, sub_self] at hgeom
      have hζ_ne : ζ - 1 ≠ 0 := by
        intro h0
        have hge := norm_eChar_sub_one_ge hp.pos (k := -1) (by simp)
          (by simpa using (by exact_mod_cast hp.two_le : (2 : ℤ) ≤ (p : ℤ)))
        change 4 * ((|(-1 : ℤ)| : ℤ) : ℝ) / (p : ℝ) ≤ ‖ζ - 1‖ at hge
        rw [h0, norm_zero] at hge
        simp only [abs_neg, abs_one, Int.cast_one, mul_one] at hge
        have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
        have : (0 : ℝ) < 4 / (p : ℝ) := div_pos (by norm_num) hpR
        linarith
      exact (mul_eq_zero.mp hgeom).resolve_left hζ_ne
    have hsum_zero :
        ∑ a ∈ Sq, eChar q (-(((a * 1 : ℕ) : ℤ) * ((1 : ℕ) : ℤ))) = 0 := by
      rw [hbij, sum_image hinj, sum_product]
      refine sum_eq_zero fun b _ => ?_
      have hpt : ∀ j ∈ range p,
          eChar q (-(((φ (b, j) * 1 : ℕ) : ℤ) * ((1 : ℕ) : ℤ))) =
            eChar q (-(b : ℤ)) * eChar p (-(j : ℤ)) := by
        intro j _
        dsimp only [φ]
        have harg : -((((b + j * m) * 1 : ℕ) : ℤ) * ((1 : ℕ) : ℤ)) =
            -(b : ℤ) + -((j * m : ℕ) : ℤ) := by push_cast; ring
        rw [harg, eChar_add]
        congr 1
        unfold eChar
        congr 1
        have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
        have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
        have hqR : (q : ℝ) = (p : ℝ) * (m : ℝ) := by exact_mod_cast hpm.symm
        have hr : 2 * Real.pi * ((-((j * m : ℕ) : ℤ) : ℤ) : ℝ) / (q : ℝ) =
            2 * Real.pi * ((-(j : ℤ) : ℤ) : ℝ) / (p : ℝ) := by
          rw [hqR]; push_cast; field_simp [hpR, hmR]
        exact congrArg (fun x : ℝ => (x : ℂ) * Complex.I) hr
      rw [sum_congr rfl hpt, ← mul_sum, hroot_sum, mul_zero]
    change ∑ a ∈ Sq, _ = _ at hcomplex
    rw [hsum_zero] at hcomplex
    exact Complex.ofReal_eq_zero.mp hcomplex.symm

/-- `majorArcLocalModel M X q h` vanishes identically whenever `¬ Squarefree q`. -/
theorem majorArcLocalModel_eq_zero_of_not_squarefree (M X : ℕ) {q : ℕ}
    (hnsq : ¬ Squarefree q) (h : ℤ) :
    majorArcLocalModel M X q h = 0 := by
  unfold majorArcLocalModel
  rw [ramanujanSum_one_eq_zero_of_not_squarefree hnsq, zero_div, Complex.ofReal_zero, zero_mul]

/-! ### 1A. Uniform Positivity of the Cutoff Singular Series `cutoffSingularSeries Q_* (2 * m)` -/

/-- Cutoff binary Goldbach singular series summing over all squarefree denominators `1 ≤ q ≤ Q_*`:
`𝔖_{≤ Q_*}(N) = ∑_{1 ≤ q ≤ Q_*, Squarefree q} c_q(N) / φ(q)^2`. -/
def cutoffSingularSeries (Q_star N : ℕ) : ℝ :=
  ∑ q ∈ (Icc 1 Q_star).filter Squarefree,
    ramanujanSum q N / (q.totient : ℝ) ^ 2

private lemma sum_Icc_inv_sq_tail_le {H : ℕ} (hH : 1 ≤ H) (U : ℕ) :
    ∑ u ∈ Icc (H + 1) U, (1 / ((u : ℝ) ^ 2)) ≤ 1 / (H : ℝ) := by
  have hHR : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
  suffices hstrong :
      (∑ u ∈ Icc (H + 1) U, (1 / ((u : ℝ) ^ 2))) ≤
        1 / (H : ℝ) - if H + 1 ≤ U then 1 / (U : ℝ) else 1 / (H : ℝ) by
    split_ifs at hstrong with hle
    · have hUR : (0 : ℝ) ≤ 1 / (U : ℝ) := by positivity
      linarith
    · have hHR_nn : (0 : ℝ) ≤ 1 / (H : ℝ) := by positivity
      linarith
  induction U with
  | zero =>
    simp
  | succ k ih =>
    by_cases hle : H + 1 ≤ k + 1
    · have hIcc : Icc (H + 1) (k + 1) = insert (k + 1) (Icc (H + 1) k) := by
        ext x; simp only [mem_Icc, mem_insert]; omega
      rw [hIcc, sum_insert (by simp [mem_Icc])]
      simp only [hle, ↓reduceIte]
      by_cases hle_k : H + 1 ≤ k
      · simp only [hle_k, ↓reduceIte] at ih
        have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
        have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
        have hstep : 1 / (((k + 1 : ℕ) : ℝ) ^ 2) ≤ 1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) := by
          rw [div_sub_div _ _ hk_pos.ne' hk1_pos.ne']
          have hnum : 1 * ((k + 1 : ℕ) : ℝ) - (k : ℝ) * 1 = 1 := by push_cast; ring
          rw [hnum, div_le_div_iff₀ (sq_pos_of_pos hk1_pos) (mul_pos hk_pos hk1_pos)]
          push_cast; nlinarith
        linarith
      · have hHk : H = k := by omega
        subst hHk
        have hnot_H : ¬ (H + 1 ≤ H) := by omega
        simp only [hnot_H, ↓reduceIte] at ih
        have hH1_pos : (0 : ℝ) < ((H + 1 : ℕ) : ℝ) := by positivity
        have hstep : 1 / (((H + 1 : ℕ) : ℝ) ^ 2) ≤ 1 / (H : ℝ) - 1 / ((H + 1 : ℕ) : ℝ) := by
          rw [div_sub_div _ _ hHR.ne' hH1_pos.ne']
          have hnum : 1 * ((H + 1 : ℕ) : ℝ) - (H : ℝ) * 1 = 1 := by push_cast; ring
          rw [hnum, div_le_div_iff₀ (sq_pos_of_pos hH1_pos) (mul_pos hHR hH1_pos)]
          push_cast; nlinarith
        linarith
    · have hemp : Icc (H + 1) (k + 1) = ∅ := Icc_eq_empty hle
      rw [hemp, sum_empty]
      simp [hle]

private lemma sum_sqfree_divisors_inv_totient_sq_eq_prod {P : Finset ℕ}
    (hpr : ∀ p ∈ P, Nat.Prime p) :
    ∑ u ∈ (∏ p ∈ P, p).divisors.filter Squarefree, (1 / (u.totient : ℝ) ^ 2) =
      ∏ p ∈ P, (1 + 1 / ((p - 1 : ℕ) : ℝ) ^ 2) := by
  classical
  induction P using Finset.induction_on with
  | empty =>
    have hf : (1 : ℕ).divisors.filter Squarefree = {1} := by
      ext d
      simp only [Nat.divisors_one, mem_filter, mem_singleton]
      exact ⟨fun h => h.1, fun h => ⟨h, h ▸ squarefree_one⟩⟩
    rw [prod_empty, prod_empty, hf, sum_singleton]
    simp
  | @insert p T hpT ih =>
    have hp : Nat.Prime p := hpr p (mem_insert_self p T)
    have hT : ∀ r ∈ T, Nat.Prime r := fun r hr => hpr r (mem_insert_of_mem hr)
    set M_T : ℕ := ∏ r ∈ T, r
    have hcop_pM : p.Coprime M_T :=
      Nat.Coprime.prod_right fun r hr =>
        (Nat.coprime_primes hp (hT r hr)).mpr fun heq => hpT (heq ▸ hr)
    have hM_ne : M_T ≠ 0 := prod_ne_zero_iff.mpr fun r hr => (hT r hr).ne_zero
    have hsq_p : Squarefree p := hp.squarefree
    rw [prod_insert hpT, prod_insert hpT, ← ih hT]
    let S_T := M_T.divisors.filter Squarefree
    let S_pT := (p * M_T).divisors.filter Squarefree
    have hpart : S_pT = S_T ∪ S_T.image (fun u => p * u) := by
      ext d
      simp only [S_pT, S_T, mem_filter, Nat.mem_divisors, mem_union, mem_image]
      constructor
      · rintro ⟨⟨hdvd, _⟩, hsq_d⟩
        by_cases hpd : p ∣ d
        · rcases hpd with ⟨u, rfl⟩
          have hu_dvd : u ∣ M_T := Nat.dvd_of_mul_dvd_mul_left hp.pos hdvd
          have hsq_u : Squarefree u := (Nat.squarefree_mul_iff.mp hsq_d).2.2
          exact Or.inr ⟨u, ⟨⟨hu_dvd, hM_ne⟩, hsq_u⟩, rfl⟩
        · have hcop_pd : p.Coprime d := hp.coprime_iff_not_dvd.mpr hpd
          have hd_M : d ∣ M_T := hcop_pd.symm.dvd_of_dvd_mul_left hdvd
          exact Or.inl ⟨⟨hd_M, hM_ne⟩, hsq_d⟩
      · rintro (⟨⟨hd_M, _⟩, hsq_d⟩ | ⟨u, ⟨⟨hu_M, _⟩, hsq_u⟩, rfl⟩)
        · exact ⟨⟨dvd_mul_of_dvd_right hd_M p, mul_ne_zero hp.ne_zero hM_ne⟩, hsq_d⟩
        · refine ⟨⟨Nat.mul_dvd_mul_left p hu_M, mul_ne_zero hp.ne_zero hM_ne⟩, ?_⟩
          exact Nat.squarefree_mul_iff.mpr ⟨hcop_pM.coprime_dvd_right hu_M, hsq_p, hsq_u⟩
    have hdisj : Disjoint S_T (S_T.image (fun u => p * u)) := by
      rw [disjoint_left]
      intro d hd₁ hd₂
      rcases mem_image.mp hd₂ with ⟨u, _, rfl⟩
      have hd_M : p * u ∣ M_T := (Nat.mem_divisors.mp (mem_filter.mp hd₁).1).1
      have hp_M : p ∣ M_T := dvd_trans ⟨u, rfl⟩ hd_M
      have hp1 : p ∣ Nat.gcd p M_T := Nat.dvd_gcd dvd_rfl hp_M
      rw [hcop_pM.gcd_eq_one] at hp1
      exact hp.not_dvd_one hp1
    have hinj : Set.InjOn (fun u => p * u) (S_T : Set ℕ) :=
      fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hp.pos h
    change ∑ u ∈ S_pT, _ = (1 + 1 / ((p - 1 : ℕ) : ℝ) ^ 2) * ∑ u ∈ S_T, _
    rw [hpart, sum_union hdisj, sum_image hinj]
    have hpt : ∀ u ∈ S_T,
        (1 / ((p * u).totient : ℝ) ^ 2) =
          (1 / ((p - 1 : ℕ) : ℝ) ^ 2) * (1 / (u.totient : ℝ) ^ 2) := by
      intro u hu
      have hu_M : u ∣ M_T := (Nat.mem_divisors.mp (mem_filter.mp hu).1).1
      have hcop_pu : p.Coprime u := hcop_pM.coprime_dvd_right hu_M
      rw [Nat.totient_mul hcop_pu, Nat.totient_prime hp]
      push_cast; ring
    rw [sum_congr rfl hpt, ← mul_sum]
    ring

private lemma sum_odd_squarefree_inv_totient_sq_le (U : ℕ) :
    ∑ u ∈ (Icc 3 U).filter (fun u => Odd u ∧ Squarefree u), (1 / (u.totient : ℝ) ^ 2) ≤
      (1033 / 2112 : ℝ) := by
  classical
  let P : Finset ℕ := (Icc 3 U).filter (fun p => Nat.Prime p ∧ Odd p)
  have hP_pr : ∀ p ∈ P, Nat.Prime p := fun p hp => (mem_filter.mp hp).2.1
  set Q_odd : ℕ := ∏ p ∈ P, p
  have hQ_ne : Q_odd ≠ 0 := prod_ne_zero_iff.mpr fun p hp => (hP_pr p hp).ne_zero
  -- Every odd squarefree `u ∈ Icc 3 U` belongs to `(Q_odd.divisors.filter Squarefree).erase 1`.
  have hsub :
      (Icc 3 U).filter (fun u => Odd u ∧ Squarefree u) ⊆
        (Q_odd.divisors.filter Squarefree).erase 1 := by
    intro u hu
    rcases mem_filter.mp hu with ⟨huI, hodd_u, hsq_u⟩
    rcases mem_Icc.mp huI with ⟨hu3, huU⟩
    refine mem_erase.mpr ⟨by omega, mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨?_, hQ_ne⟩, hsq_u⟩⟩
    rw [← Nat.prod_primeFactors_of_squarefree hsq_u]
    refine Finset.prod_dvd_prod_of_subset u.primeFactors P (fun p => p) ?_
    intro p hp
    have hpr_p : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    have hp_dvd_u : p ∣ u := Nat.dvd_of_mem_primeFactors hp
    have hodd_p : Odd p := hodd_u.of_dvd_nat hp_dvd_u
    have hp_ne2 : p ≠ 2 := fun h2 => by subst h2; obtain ⟨k, hk⟩ := hodd_p; omega
    have hp3 : 3 ≤ p := by
      have h2 := hpr_p.two_le
      omega
    have hpU : p ≤ U := (Nat.le_of_dvd (by omega) hp_dvd_u).trans huU
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp3, hpU⟩, hpr_p, hodd_p⟩
  have h1_mem : (1 : ℕ) ∈ Q_odd.divisors.filter Squarefree :=
    mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨one_dvd _, hQ_ne⟩, squarefree_one⟩
  have hsum_le_prod :
      (∑ u ∈ (Icc 3 U).filter (fun u => Odd u ∧ Squarefree u), (1 / (u.totient : ℝ) ^ 2)) + 1 ≤
        ∏ p ∈ P, (1 + 1 / ((p - 1 : ℕ) : ℝ) ^ 2) := by
    calc
      (∑ u ∈ (Icc 3 U).filter (fun u => Odd u ∧ Squarefree u), (1 / (u.totient : ℝ) ^ 2)) + 1
          ≤ (∑ u ∈ (Q_odd.divisors.filter Squarefree).erase 1, (1 / (u.totient : ℝ) ^ 2)) +
              (1 / ((1 : ℕ).totient : ℝ) ^ 2) := by
            have h1_val : (1 / ((1 : ℕ).totient : ℝ) ^ 2) = 1 := by simp
            rw [h1_val]
            exact add_le_add_left
              (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity) 1
      _ = ∑ u ∈ Q_odd.divisors.filter Squarefree, (1 / (u.totient : ℝ) ^ 2) :=
            sum_erase_add _ _ h1_mem
      _ = ∏ p ∈ P, (1 + 1 / ((p - 1 : ℕ) : ℝ) ^ 2) :=
            sum_sqfree_divisors_inv_totient_sq_eq_prod hP_pr
  -- Bound `∏ p ∈ P, (1 + 1 / (p - 1)^2) ≤ (5/4) * (17/16) * (37/36) * (12/11) = 3145 / 2112`.
  let g : ℕ → ℝ := fun p => 1 + 1 / ((p - 1 : ℕ) : ℝ) ^ 2
  have hg_nn : ∀ p : ℕ, 0 ≤ g p := fun p => by dsimp [g]; positivity
  let P₁ := P.erase 3
  let P₂ := P₁.erase 5
  let P₃ := P₂.erase 7
  have hstep3 : ∏ p ∈ P, g p ≤ (5 / 4 : ℝ) * ∏ p ∈ P₁, g p := by
    by_cases h3 : 3 ∈ P
    · rw [← prod_erase_mul P g h3, mul_comm]
      have hg3 : g 3 = 5 / 4 := by dsimp [g]; norm_num
      rw [hg3]
    · have heq : P₁ = P := erase_eq_of_notMem h3
      rw [heq]
      have hnn : 0 ≤ ∏ p ∈ P, g p := prod_nonneg fun p _ => hg_nn p
      linarith
  have hstep5 : ∏ p ∈ P₁, g p ≤ (17 / 16 : ℝ) * ∏ p ∈ P₂, g p := by
    by_cases h5 : 5 ∈ P₁
    · rw [← prod_erase_mul P₁ g h5, mul_comm]
      have hg5 : g 5 = 17 / 16 := by dsimp [g]; norm_num
      rw [hg5]
    · have heq : P₂ = P₁ := erase_eq_of_notMem h5
      rw [heq]
      have hnn : 0 ≤ ∏ p ∈ P₁, g p := prod_nonneg fun p _ => hg_nn p
      linarith
  have hstep7 : ∏ p ∈ P₂, g p ≤ (37 / 36 : ℝ) * ∏ p ∈ P₃, g p := by
    by_cases h7 : 7 ∈ P₂
    · rw [← prod_erase_mul P₂ g h7, mul_comm]
      have hg7 : g 7 = 37 / 36 := by dsimp [g]; norm_num
      rw [hg7]
    · have heq : P₃ = P₂ := erase_eq_of_notMem h7
      rw [heq]
      have hnn : 0 ≤ ∏ p ∈ P₂, g p := prod_nonneg fun p _ => hg_nn p
      linarith
  -- Every `p ∈ P₃` is an odd prime `≥ 11` (`p ≤ U`), so `k = (p - 1) / 2 ∈ Icc 4 U`.
  have hstep_tail : ∏ p ∈ P₃, g p ≤ (12 / 11 : ℝ) := by
    let halfMap : ℕ → ℕ := fun p => (p - 1) / 2
    have hP₃_props : ∀ p ∈ P₃, 11 ≤ p ∧ p ≤ U ∧ Odd p := by
      intro p hp
      have hp2 := mem_of_mem_erase hp
      have hp1 := mem_of_mem_erase hp2
      have hp0 := mem_of_mem_erase hp1
      have hne7 : p ≠ 7 := ne_of_mem_erase hp
      have hne5 : p ≠ 5 := ne_of_mem_erase hp2
      have hne3 : p ≠ 3 := ne_of_mem_erase hp1
      rcases mem_filter.mp hp0 with ⟨hpI, hpr_p, hodd_p⟩
      rcases mem_Icc.mp hpI with ⟨hp3, hpU⟩
      have hnp9 : ¬ Nat.Prime 9 := by decide
      have hne9 : p ≠ 9 := fun h9 => by subst h9; exact hnp9 hpr_p
      rcases hodd_p with ⟨j, hj⟩
      refine ⟨by omega, hpU, ⟨j, hj⟩⟩
    have hpt_exp : ∀ p ∈ P₃, g p ≤ Real.exp ((1 / 4 : ℝ) * (1 / ((halfMap p : ℝ) ^ 2))) := by
      intro p hp
      rcases hP₃_props p hp with ⟨hp11, _, ⟨j, hj⟩⟩
      have hhalf : halfMap p = j := by dsimp [halfMap]; omega
      have hpm1 : p - 1 = 2 * halfMap p := by omega
      have heq_g : g p = 1 + (1 / 4 : ℝ) * (1 / ((halfMap p : ℝ) ^ 2)) := by
        dsimp [g]
        rw [hpm1]
        push_cast
        ring
      rw [heq_g, add_comm]
      exact Real.add_one_le_exp _
    have hinj_half : Set.InjOn halfMap (P₃ : Set ℕ) := by
      intro p₁ h₁ p₂ h₂ heq
      rcases (hP₃_props p₁ (mem_coe.mp h₁)).2.2 with ⟨j₁, hj₁⟩
      rcases (hP₃_props p₂ (mem_coe.mp h₂)).2.2 with ⟨j₂, hj₂⟩
      dsimp [halfMap] at heq
      omega
    have himg_sub : P₃.image halfMap ⊆ Icc 4 U := by
      intro k hk
      rcases mem_image.mp hk with ⟨p, hp, rfl⟩
      rcases hP₃_props p hp with ⟨hp11, hpU, _⟩
      dsimp [halfMap]
      exact mem_Icc.mpr ⟨by omega, by omega⟩
    have hexp_sum :
        ∑ p ∈ P₃, (1 / 4 : ℝ) * (1 / ((halfMap p : ℝ) ^ 2)) ≤ (1 / 12 : ℝ) := by
      calc
        ∑ p ∈ P₃, (1 / 4 : ℝ) * (1 / ((halfMap p : ℝ) ^ 2))
            = (1 / 4 : ℝ) * ∑ k ∈ P₃.image halfMap, (1 / ((k : ℝ) ^ 2)) := by
              rw [sum_image hinj_half, ← mul_sum]
        _ ≤ (1 / 4 : ℝ) * ∑ k ∈ Icc 4 U, (1 / ((k : ℝ) ^ 2)) :=
              mul_le_mul_of_nonneg_left
                (sum_le_sum_of_subset_of_nonneg himg_sub fun _ _ _ => by positivity)
                (by norm_num)
        _ ≤ (1 / 4 : ℝ) * (1 / (3 : ℝ)) :=
              mul_le_mul_of_nonneg_left (sum_Icc_inv_sq_tail_le (H := 3) (by decide) U) (by norm_num)
        _ = (1 / 12 : ℝ) := by norm_num
    have hexp_12 : Real.exp (1 / 12 : ℝ) ≤ (12 / 11 : ℝ) := by
      have h1 := Real.add_one_le_exp (-(1 / 12 : ℝ))
      have h2 : (-1 / 12 : ℝ) + 1 = 11 / 12 := by norm_num
      have h3 : (11 / 12 : ℝ) ≤ Real.exp (-(1 / 12 : ℝ)) := by linarith
      rw [Real.exp_neg] at h3
      have hexp_pos : 0 < Real.exp (1 / 12 : ℝ) := Real.exp_pos _
      have hmul := mul_le_mul_of_nonneg_right h3 hexp_pos.le
      rw [inv_mul_cancel₀ hexp_pos.ne'] at hmul
      linarith
    calc
      ∏ p ∈ P₃, g p
          ≤ ∏ p ∈ P₃, Real.exp ((1 / 4 : ℝ) * (1 / ((halfMap p : ℝ) ^ 2))) := by
            gcongr with p hp
            exact hpt_exp p hp
      _ = Real.exp (∑ p ∈ P₃, (1 / 4 : ℝ) * (1 / ((halfMap p : ℝ) ^ 2))) :=
            (Real.exp_sum P₃ _).symm
      _ ≤ Real.exp (1 / 12 : ℝ) := Real.exp_le_exp.mpr hexp_sum
      _ ≤ (12 / 11 : ℝ) := hexp_12
  have hprod_le : ∏ p ∈ P, g p ≤ (3145 / 2112 : ℝ) := by
    have hnn₃ : 0 ≤ ∏ p ∈ P₃, g p := prod_nonneg fun p _ => hg_nn p
    have hnn₂ : 0 ≤ ∏ p ∈ P₂, g p := prod_nonneg fun p _ => hg_nn p
    have hnn₁ : 0 ≤ ∏ p ∈ P₁, g p := prod_nonneg fun p _ => hg_nn p
    nlinarith [hstep3, hstep5, hstep7, hstep_tail]
  change (∑ u ∈ _, _) + 1 ≤ ∏ p ∈ P, g p at hsum_le_prod
  linarith

private lemma ramanujanSum_eq_totient_of_squarefree_of_dvd {g N : ℕ}
    (hsq : Squarefree g) (hdvd : g ∣ N) :
    ramanujanSum g N = (g.totient : ℝ) := by
  have hprod : ∏ p ∈ g.primeFactors, p = g := Nat.prod_primeFactors_of_squarefree hsq
  have hpr : ∀ p ∈ g.primeFactors, Nat.Prime p ∧ p ∣ N :=
    fun p hp => ⟨Nat.prime_of_mem_primeFactors hp, (Nat.dvd_of_mem_primeFactors hp).trans hdvd⟩
  rw [← hprod]
  revert hpr
  generalize g.primeFactors = S
  intro hpr
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp [ramanujanSum_one]
  | @insert p T hpT ih =>
    rcases hpr p (mem_insert_self p T) with ⟨hp, hpN⟩
    have hT : ∀ r ∈ T, Nat.Prime r ∧ r ∣ N := fun r hr => hpr r (mem_insert_of_mem hr)
    have hcop : p.Coprime (∏ r ∈ T, r) :=
      Nat.Coprime.prod_right fun r hr =>
        (Nat.coprime_primes hp (hT r hr).1).mpr fun heq => hpT (heq ▸ hr)
    rw [prod_insert hpT, ramanujanSum_mul_of_coprime hcop, Nat.totient_mul hcop,
      Nat.totient_prime hp, ramanujanSum_prime hp N]
    simp only [hpN, ↓reduceIte]
    rw [ih hT]
    push_cast; rfl

private lemma ramanujanSum_sq_eq_one_of_squarefree_of_coprime {u N : ℕ}
    (hsq : Squarefree u) (hcopN : u.Coprime N) :
    (ramanujanSum u N) ^ 2 = 1 := by
  have hprod : ∏ p ∈ u.primeFactors, p = u := Nat.prod_primeFactors_of_squarefree hsq
  have hpr : ∀ p ∈ u.primeFactors, Nat.Prime p ∧ ¬ (p ∣ N) := by
    intro p hp
    have hpr_p := Nat.prime_of_mem_primeFactors hp
    refine ⟨hpr_p, fun hpN => ?_⟩
    have hp1 : p ∣ Nat.gcd u N := Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) hpN
    rw [hcopN.gcd_eq_one] at hp1
    exact hpr_p.not_dvd_one hp1
  rw [← hprod]
  revert hpr
  generalize u.primeFactors = S
  intro hpr
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp [ramanujanSum_one]
  | @insert p T hpT ih =>
    rcases hpr p (mem_insert_self p T) with ⟨hp, hnpN⟩
    have hT : ∀ r ∈ T, Nat.Prime r ∧ ¬ (r ∣ N) := fun r hr => hpr r (mem_insert_of_mem hr)
    have hcop : p.Coprime (∏ r ∈ T, r) :=
      Nat.Coprime.prod_right fun r hr =>
        (Nat.coprime_primes hp (hT r hr).1).mpr fun heq => hpT (heq ▸ hr)
    rw [prod_insert hpT, ramanujanSum_mul_of_coprime hcop, mul_pow, ih hT, mul_one,
      ramanujanSum_prime hp N]
    simp only [hnpN, ↓reduceIte]
    norm_num

/-- **Uniform Cutoff Singular-Series Positivity (`1 ≤ cutoffSingularSeries Q_* (2 * m)`)**:
for **every** denominator cutoff `Q_* ≥ 2` and **every** `m : ℕ`, grouping squarefree `q ≤ Q_*`
by `g = gcd(q, 2 * m)` shows that every `g`-fiber is strictly positive (`≥ 1079 / 2112 > 1 / 2`)
and `{1, 2}` alone already contribute `≥ 1079 / 1056 > 1`. -/
theorem one_le_cutoffSingularSeries_two_mul {Q_star : ℕ} (hQ : 2 ≤ Q_star) (m : ℕ) :
    (1 : ℝ) ≤ cutoffSingularSeries Q_star (2 * m) := by
  classical
  have hsq2 : Squarefree (2 : ℕ) := Nat.prime_two.squarefree
  by_cases hm0 : m = 0
  · subst hm0
    unfold cutoffSingularSeries
    simp only [mul_zero]
    have hpt_nn : ∀ q ∈ (Icc 1 Q_star).filter Squarefree,
        0 ≤ ramanujanSum q 0 / (q.totient : ℝ) ^ 2 := by
      intro q hq
      have hdiv0 : q ∣ 0 := dvd_zero q
      rw [ramanujanSum_eq_totient_of_squarefree_of_dvd (mem_filter.mp hq).2 hdiv0]
      positivity
    have hsub : ({1, 2} : Finset ℕ) ⊆ (Icc 1 Q_star).filter Squarefree := by
      intro q hq
      simp only [mem_insert, mem_singleton] at hq
      rcases hq with rfl | rfl
      · exact mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, by omega⟩, squarefree_one⟩
      · exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, hQ⟩, hsq2⟩
    have hge := sum_le_sum_of_subset_of_nonneg hsub fun q hq _ => hpt_nn q hq
    rw [sum_insert (by decide), sum_singleton,
      ramanujanSum_eq_totient_of_squarefree_of_dvd squarefree_one (dvd_zero 1),
      ramanujanSum_eq_totient_of_squarefree_of_dvd hsq2 (dvd_zero 2)] at hge
    have ht1 : (1 : ℕ).totient = 1 := by decide
    have ht2 : (2 : ℕ).totient = 1 := by decide
    rw [ht1, ht2] at hge
    norm_num at hge
    linarith
  · have h2m_ne : 2 * m ≠ 0 := by omega
    have h2m_pos : 0 < 2 * m := by omega
    let S := (Icc 1 Q_star).filter Squarefree
    let G := (2 * m).divisors.filter (fun g => g ≤ Q_star ∧ Squarefree g)
    have hmaps : ∀ q ∈ S, Nat.gcd q (2 * m) ∈ G := by
      intro q hq
      rcases mem_filter.mp hq with ⟨hqI, hsq_q⟩
      rcases mem_Icc.mp hqI with ⟨hq1, hqQ⟩
      have hgdvd_q : Nat.gcd q (2 * m) ∣ q := Nat.gcd_dvd_left q (2 * m)
      have hgdvd_2m : Nat.gcd q (2 * m) ∣ 2 * m := Nat.gcd_dvd_right q (2 * m)
      exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hgdvd_2m, h2m_ne⟩,
        (Nat.le_of_dvd hq1 hgdvd_q).trans hqQ, hsq_q.squarefree_of_dvd hgdvd_q⟩
    unfold cutoffSingularSeries
    change 1 ≤ ∑ q ∈ S, ramanujanSum q (2 * m) / (q.totient : ℝ) ^ 2
    rw [← sum_fiberwise_of_maps_to hmaps]
    -- Show each fiber `g ∈ G` has sum `≥ (1 / g.totient) * (1079 / 2112)`.
    have hfiber_ge : ∀ g ∈ G,
        (1 / (g.totient : ℝ)) * (1079 / 2112 : ℝ) ≤
          ∑ q ∈ S.filter (fun q => Nat.gcd q (2 * m) = g),
            ramanujanSum q (2 * m) / (q.totient : ℝ) ^ 2 := by
      intro g hg
      rcases mem_filter.mp hg with ⟨hg_div, hgQ, hsq_g⟩
      have hg_2m : g ∣ 2 * m := (Nat.mem_divisors.mp hg_div).1
      have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos hg_2m h2m_pos
      let Ug := (Icc 1 (Q_star / g)).filter (fun u => Squarefree u ∧ u.Coprime (2 * m))
      -- Bijection `u ∈ Ug ↦ g * u ∈ S.filter (fun q => Nat.gcd q (2 * m) = g)`.
      have hbij_g :
          S.filter (fun q => Nat.gcd q (2 * m) = g) = Ug.image (fun u => g * u) := by
        ext q
        simp only [S, Ug, mem_filter, mem_Icc, mem_image]
        constructor
        · rintro ⟨⟨⟨hq1, hqQ⟩, hsq_q⟩, hgcd⟩
          set u : ℕ := q / g
          have hgu : g * u = q := Nat.mul_div_cancel' (hgcd ▸ Nat.gcd_dvd_left q (2 * m))
          have hsq_split := Nat.squarefree_mul_iff.mp (hgu ▸ hsq_q)
          have hu_pos : 0 < u := Nat.pos_of_ne_zero fun hu0 => by
            rw [hu0, mul_zero] at hgu; omega
          have hu_le : u ≤ Q_star / g := (Nat.le_div_iff_mul_le hg_pos).mpr (by rw [mul_comm, hgu]; exact hqQ)
          have hu_cop : u.Coprime (2 * m) := by
            have h1 : Nat.gcd (u * g) ((2 * m / g) * g) = g := by
              rw [mul_comm u g, hgu, Nat.div_mul_cancel hg_2m, hgcd]
            rw [Nat.gcd_mul_right] at h1
            have h2 : Nat.gcd u (2 * m / g) = 1 :=
              Nat.eq_of_mul_eq_mul_right hg_pos (by rw [h1, one_mul])
            have h2m_eq : 2 * m = g * (2 * m / g) := (Nat.mul_div_cancel' hg_2m).symm
            rw [h2m_eq]
            exact hsq_split.1.symm.mul_right h2
          exact ⟨u, ⟨⟨hu_pos, hu_le⟩, hsq_split.2.2, hu_cop⟩, hgu⟩
        · rintro ⟨u, ⟨⟨hu1, huQ⟩, hsq_u, hu_cop⟩, rfl⟩
          have hcop_gu : g.Coprime u := (hu_cop.coprime_dvd_right hg_2m).symm
          have hgu_le : g * u ≤ Q_star := by
            rw [mul_comm]; exact (Nat.le_div_iff_mul_le hg_pos).mp huQ
          have hgcd_gu : Nat.gcd (g * u) (2 * m) = g := by
            have h2m_eq : 2 * m = (2 * m / g) * g := (Nat.div_mul_cancel hg_2m).symm
            have hu_cop' : u.Coprime (2 * m / g) :=
              hu_cop.coprime_dvd_right (Nat.div_dvd_of_dvd hg_2m)
            rw [h2m_eq, mul_comm g u, Nat.gcd_mul_right, hu_cop'.gcd_eq_one, one_mul]
          exact ⟨⟨⟨Nat.mul_pos hg_pos hu1, hgu_le⟩,
            Nat.squarefree_mul_iff.mpr ⟨hcop_gu, hsq_g, hsq_u⟩⟩, hgcd_gu⟩
      have hinj_g : Set.InjOn (fun u => g * u) (Ug : Set ℕ) :=
        fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hg_pos h
      rw [hbij_g, sum_image hinj_g]
      have hpt_u : ∀ u ∈ Ug,
          ramanujanSum (g * u) (2 * m) / ((g * u).totient : ℝ) ^ 2 =
            (1 / (g.totient : ℝ)) * (ramanujanSum u (2 * m) / (u.totient : ℝ) ^ 2) := by
        intro u hu
        rcases mem_filter.mp hu with ⟨_, _, hu_cop⟩
        have hcop_gu : g.Coprime u := (hu_cop.coprime_dvd_right hg_2m).symm
        rw [ramanujanSum_mul_of_coprime hcop_gu, Nat.totient_mul hcop_gu,
          ramanujanSum_eq_totient_of_squarefree_of_dvd hsq_g hg_2m]
        have hgt_ne : (g.totient : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hg_pos).ne'
        push_cast
        field_simp [hgt_ne]
      rw [sum_congr rfl hpt_u, ← mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      -- Split `1 ∈ Ug` from `Ug.erase 1`.
      have h1_Ug : (1 : ℕ) ∈ Ug := by
        refine mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, ?_⟩, squarefree_one, Nat.coprime_one_left _⟩
        exact (Nat.le_div_iff_mul_le hg_pos).mpr (by simpa using hgQ)
      rw [← sum_erase_add Ug _ h1_Ug]
      have hval1 : ramanujanSum 1 (2 * m) / ((1 : ℕ).totient : ℝ) ^ 2 = 1 := by
        have ht1 : (1 : ℕ).totient = 1 := by decide
        rw [ramanujanSum_one, ht1]; norm_num
      rw [hval1]
      -- Bound `∑ u ∈ Ug.erase 1, -(ramanujanSum u (2*m) / φ(u)^2) ≤ 1033 / 2112`.
      have herase_sub :
          Ug.erase 1 ⊆ (Icc 3 Q_star).filter (fun u => Odd u ∧ Squarefree u) := by
        intro u hu
        have hne1 : u ≠ 1 := ne_of_mem_erase hu
        rcases mem_filter.mp (mem_of_mem_erase hu) with ⟨huI, hsq_u, hu_cop⟩
        rcases mem_Icc.mp huI with ⟨hu1, huQg⟩
        have hu_odd : Odd u := by
          rw [Nat.odd_iff]
          by_contra hmod0
          have h2u : 2 ∣ u := Nat.dvd_of_mod_eq_zero (by omega)
          have h2_gcd : 2 ∣ Nat.gcd u (2 * m) := Nat.dvd_gcd h2u ⟨m, rfl⟩
          rw [hu_cop.gcd_eq_one] at h2_gcd
          norm_num at h2_gcd
        have hu_ne2 : u ≠ 2 := fun h2 => by subst h2; obtain ⟨k, hk⟩ := hu_odd; omega
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, huQg.trans (Nat.div_le_self Q_star g)⟩,
          hu_odd, hsq_u⟩
      have hneg_le :
          ∑ u ∈ Ug.erase 1, (-(ramanujanSum u (2 * m) / (u.totient : ℝ) ^ 2)) ≤
            (1033 / 2112 : ℝ) := by
        calc
          ∑ u ∈ Ug.erase 1, (-(ramanujanSum u (2 * m) / (u.totient : ℝ) ^ 2))
              ≤ ∑ u ∈ Ug.erase 1, (1 / (u.totient : ℝ) ^ 2) := by
                refine sum_le_sum fun u hu => ?_
                rcases mem_filter.mp (mem_of_mem_erase hu) with ⟨_, hsq_u, hu_cop⟩
                have hsq1 := ramanujanSum_sq_eq_one_of_squarefree_of_coprime hsq_u hu_cop
                have hge_neg1 : (-1 : ℝ) ≤ ramanujanSum u (2 * m) := by nlinarith [hsq1]
                have hdiv := div_le_div_of_nonneg_right
                  (neg_le_neg hge_neg1) (sq_nonneg (u.totient : ℝ))
                simpa [neg_div] using hdiv
          _ ≤ ∑ u ∈ (Icc 3 Q_star).filter (fun u => Odd u ∧ Squarefree u),
                (1 / (u.totient : ℝ) ^ 2) :=
                sum_le_sum_of_subset_of_nonneg herase_sub fun _ _ _ => by positivity
          _ ≤ (1033 / 2112 : ℝ) := sum_odd_squarefree_inv_totient_sq_le Q_star
      rw [sum_neg_distrib] at hneg_le
      linarith
    have h12_sub : ({1, 2} : Finset ℕ) ⊆ G := by
      intro g hg
      simp only [mem_insert, mem_singleton] at hg
      rcases hg with rfl | rfl
      · exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨one_dvd _, h2m_ne⟩, by omega, squarefree_one⟩
      · exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨⟨m, rfl⟩, h2m_ne⟩, hQ, hsq2⟩
    have hG_ge :
        ∑ g ∈ ({1, 2} : Finset ℕ), (1 / (g.totient : ℝ)) * (1079 / 2112 : ℝ) ≤
          ∑ g ∈ G, ∑ q ∈ S.filter (fun q => Nat.gcd q (2 * m) = g),
            ramanujanSum q (2 * m) / (q.totient : ℝ) ^ 2 := by
      calc
        ∑ g ∈ ({1, 2} : Finset ℕ), (1 / (g.totient : ℝ)) * (1079 / 2112 : ℝ)
            ≤ ∑ g ∈ G, (1 / (g.totient : ℝ)) * (1079 / 2112 : ℝ) :=
              sum_le_sum_of_subset_of_nonneg h12_sub fun _ _ _ => by positivity
        _ ≤ ∑ g ∈ G, ∑ q ∈ S.filter (fun q => Nat.gcd q (2 * m) = g),
              ramanujanSum q (2 * m) / (q.totient : ℝ) ^ 2 :=
              sum_le_sum hfiber_ge
    rw [sum_insert (by decide), sum_singleton] at hG_ge
    have ht1 : (1 : ℕ).totient = 1 := by decide
    have ht2 : (2 : ℕ).totient = 1 := by decide
    rw [ht1, ht2] at hG_ge
    norm_num at hG_ge
    linarith

/-! ### 1B. Complete Farey Major Arcs `fareyMajorArcs M Q_* H` & Dirichlet Pigeonhole Dichotomy -/

/-- Complete Farey major-arc parameter triples `(q, a, h)` of denominator cutoff `Q_*` and
Archimedean half-width `H`, summing over **all** `1 ≤ q ≤ Q_*` (both squarefree and
non-squarefree), reduced residues `0 ≤ a < q` (`q.Coprime a`), and `-H ≤ h ≤ H`. -/
def fareyMajorArcTriples (Q_star H : ℕ) : Finset (ℕ × ℕ × ℤ) :=
  (Icc 1 Q_star).biUnion fun q =>
    ((range q).filter q.Coprime).biUnion fun a =>
      (Icc (-(H : ℤ)) (H : ℤ)).image fun h => (q, a, h)

theorem mem_fareyMajorArcTriples {Q_star H : ℕ} {t : ℕ × ℕ × ℤ} :
    t ∈ fareyMajorArcTriples Q_star H ↔
      t.1 ∈ Icc 1 Q_star ∧
        t.2.1 ∈ (range t.1).filter t.1.Coprime ∧
        t.2.2 ∈ Icc (-(H : ℤ)) (H : ℤ) := by
  rcases t with ⟨q, a, h⟩
  unfold fareyMajorArcTriples
  simp only [mem_biUnion, mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨q', hq', a', ha', h', hh', rfl, rfl, rfl⟩
    exact ⟨hq', ha', hh'⟩
  · rintro ⟨hq, ha, hh⟩
    exact ⟨q, hq, a, ha, h, hh, rfl, rfl, rfl⟩

/-- Complete Farey major-arc frequency subset of `range M` covering every rational denominator
`1 ≤ q ≤ Q_*` (including non-squarefree `q` where `majorArcLocalModel = 0`). -/
def fareyMajorArcs (M Q_star H : ℕ) : Finset ℕ :=
  (fareyMajorArcTriples Q_star H).image (majorArcFreq M)

theorem fareyMajorArcs_subset_range {M Q_star H : ℕ} (hM : 0 < M) :
    fareyMajorArcs M Q_star H ⊆ range M := by
  intro r hr
  rcases mem_image.mp hr with ⟨t, _, rfl⟩
  exact modNat_mem_range hM _

/-- **Farey Major-Arc Disjointness (`Q_*^2 * (2 * H + 1) ≤ M`)**:
whenever every `q ∈ Icc 1 Q_*` divides `M`, `1 ≤ Q_*`, and `Q_*^2 * (2 * H + 1) ≤ M`, distinct
Farey centers `a₁ / q₁ ≠ a₂ / q₂` (`1 ≤ q₁, q₂ ≤ Q_*`) are separated by at least
`M / (q₁ * q₂) ≥ M / Q_*^2 ≥ 2 * H + 1`, so `majorArcFreq M` is injective on
`fareyMajorArcTriples Q_* H` (independently of how large `M` or `Q_*!` is). -/
theorem fareyMajorArcFreq_injOn {M Q_star H : ℕ} (hQ : 1 ≤ Q_star)
    (hdvdM : ∀ q ∈ Icc 1 Q_star, q ∣ M)
    (hsep : Q_star ^ 2 * (2 * H + 1) ≤ M) :
    Set.InjOn (majorArcFreq M) (fareyMajorArcTriples Q_star H : Set (ℕ × ℕ × ℤ)) := by
  have hM_pos : 0 < M := lt_of_lt_of_le (Nat.mul_pos (Nat.pow_pos hQ) (by omega)) hsep
  intro ⟨q₁, a₁, h₁⟩ ht₁ ⟨q₂, a₂, h₂⟩ ht₂ heq
  rcases mem_fareyMajorArcTriples.mp ht₁ with ⟨hq₁_I, ha₁_mem, hh₁_mem⟩
  rcases mem_fareyMajorArcTriples.mp ht₂ with ⟨hq₂_I, ha₂_mem, hh₂_mem⟩
  dsimp only at hq₁_I ha₁_mem hh₁_mem hq₂_I ha₂_mem hh₂_mem
  rcases mem_Icc.mp hq₁_I with ⟨hq₁_pos, hq₁_le⟩
  rcases mem_Icc.mp hq₂_I with ⟨hq₂_pos, hq₂_le⟩
  rcases mem_filter.mp ha₁_mem with ⟨ha₁_lt, hcop₁⟩
  rcases mem_filter.mp ha₂_mem with ⟨ha₂_lt, hcop₂⟩
  rw [mem_range] at ha₁_lt ha₂_lt
  rcases mem_Icc.mp hh₁_mem with ⟨hh₁_lo, hh₁_hi⟩
  rcases mem_Icc.mp hh₂_mem with ⟨hh₂_lo, hh₂_hi⟩
  have hq₁_M : q₁ * (M / q₁) = M := Nat.mul_div_cancel' (hdvdM q₁ hq₁_I)
  have hq₂_M : q₂ * (M / q₂) = M := Nat.mul_div_cancel' (hdvdM q₂ hq₂_I)
  have hmod_eq : (((a₁ * (M / q₁) : ℕ) : ℤ) + h₁) % (M : ℤ) =
      (((a₂ * (M / q₂) : ℕ) : ℤ) + h₂) % (M : ℤ) := by
    have hc := congr_arg (fun n : ℕ => (n : ℤ)) heq
    unfold majorArcFreq at hc
    dsimp only at hc
    rwa [cast_modNat hM_pos, cast_modNat hM_pos] at hc
  have hdvd_diff :
      (M : ℤ) ∣ ((((a₁ * (M / q₁) : ℕ) : ℤ) + h₁) - (((a₂ * (M / q₂) : ℕ) : ℤ) + h₂)) := by
    have h1 := Int.emod_add_mul_ediv (((a₁ * (M / q₁) : ℕ) : ℤ) + h₁) (M : ℤ)
    have h2 := Int.emod_add_mul_ediv (((a₂ * (M / q₂) : ℕ) : ℤ) + h₂) (M : ℤ)
    refine ⟨(((a₁ * (M / q₁) : ℕ) : ℤ) + h₁) / (M : ℤ) -
      (((a₂ * (M / q₂) : ℕ) : ℤ) + h₂) / (M : ℤ), ?_⟩
    linarith
  rcases hdvd_diff with ⟨c, hc⟩
  -- Multiply `hc` by `q₁ * q₂` so every center term becomes an integer multiple of `M`.
  have hq1_center : (q₁ : ℤ) * (q₂ : ℤ) * ((a₁ * (M / q₁) : ℕ) : ℤ) =
      (a₁ : ℤ) * (q₂ : ℤ) * (M : ℤ) := by
    have hnat : q₁ * q₂ * (a₁ * (M / q₁)) = a₁ * q₂ * M := by
      calc
        q₁ * q₂ * (a₁ * (M / q₁)) = a₁ * q₂ * (q₁ * (M / q₁)) := by ring
        _ = a₁ * q₂ * M := by rw [hq₁_M]
    exact_mod_cast hnat
  have hq2_center : (q₁ : ℤ) * (q₂ : ℤ) * ((a₂ * (M / q₂) : ℕ) : ℤ) =
      (a₂ : ℤ) * (q₁ : ℤ) * (M : ℤ) := by
    have hnat : q₁ * q₂ * (a₂ * (M / q₂)) = a₂ * q₁ * M := by
      calc
        q₁ * q₂ * (a₂ * (M / q₂)) = a₂ * q₁ * (q₂ * (M / q₂)) := by ring
        _ = a₂ * q₁ * M := by rw [hq₂_M]
    exact_mod_cast hnat
  have hmul_eq :
      ((a₁ : ℤ) * (q₂ : ℤ) - (a₂ : ℤ) * (q₁ : ℤ) - c * (q₁ : ℤ) * (q₂ : ℤ)) * (M : ℤ) =
        (q₁ : ℤ) * (q₂ : ℤ) * (h₂ - h₁) := by
    have h1 := congr_arg (fun z : ℤ => (q₁ : ℤ) * (q₂ : ℤ) * z) hc
    linarith [hq1_center, hq2_center]
  set K : ℤ := (a₁ : ℤ) * (q₂ : ℤ) - (a₂ : ℤ) * (q₁ : ℤ) - c * (q₁ : ℤ) * (q₂ : ℤ)
  have hK0 : K = 0 := by
    by_contra hKne
    have hK1 : (1 : ℤ) ≤ |K| := Int.one_le_abs hKne
    have hMZ_pos : (0 : ℤ) < (M : ℤ) := by exact_mod_cast hM_pos
    have habs_ge : (M : ℤ) ≤ |(q₁ : ℤ) * (q₂ : ℤ) * (h₂ - h₁)| := by
      have hKM : |K * (M : ℤ)| = |(q₁ : ℤ) * (q₂ : ℤ) * (h₂ - h₁)| := congrArg abs hmul_eq
      rw [abs_mul, abs_of_pos hMZ_pos] at hKM
      have hm1 : 1 * (M : ℤ) ≤ |K| * (M : ℤ) := Int.mul_le_mul_of_nonneg_right hK1 hMZ_pos.le
      linarith
    have hqq_le : q₁ * q₂ ≤ Q_star ^ 2 := by
      rw [sq]; exact Nat.mul_le_mul hq₁_le hq₂_le
    have hqqZ_le : (q₁ : ℤ) * (q₂ : ℤ) ≤ ((Q_star ^ 2 : ℕ) : ℤ) := by exact_mod_cast hqq_le
    have hh_abs : |h₂ - h₁| ≤ 2 * (H : ℤ) := by rw [abs_le]; omega
    have habs_lt : |(q₁ : ℤ) * (q₂ : ℤ) * (h₂ - h₁)| < (M : ℤ) := by
      have hqq_nn : (0 : ℤ) ≤ (q₁ : ℤ) * (q₂ : ℤ) := by positivity
      have heq_abs : |(q₁ : ℤ) * (q₂ : ℤ) * (h₂ - h₁)| =
          ((q₁ : ℤ) * (q₂ : ℤ)) * |h₂ - h₁| := by
        rw [abs_mul, abs_of_nonneg hqq_nn]
      rw [heq_abs]
      have hprod_le : ((q₁ : ℤ) * (q₂ : ℤ)) * |h₂ - h₁| ≤
          ((Q_star ^ 2 : ℕ) : ℤ) * (2 * (H : ℤ)) :=
        mul_le_mul hqqZ_le hh_abs (abs_nonneg _) (by positivity)
      have hsepZ : ((Q_star ^ 2 : ℕ) : ℤ) * (2 * (H : ℤ) + 1) ≤ (M : ℤ) := by
        exact_mod_cast hsep
      have hQsq_pos : (1 : ℤ) ≤ ((Q_star ^ 2 : ℕ) : ℤ) := by
        exact_mod_cast Nat.pow_pos hQ
      have hstrict : ((Q_star ^ 2 : ℕ) : ℤ) * (2 * (H : ℤ)) <
          ((Q_star ^ 2 : ℕ) : ℤ) * (2 * (H : ℤ) + 1) := by
        linarith
      linarith
    omega
  have hh_eq : h₁ = h₂ := by
    change K * (M : ℤ) = (q₁ : ℤ) * (q₂ : ℤ) * (h₂ - h₁) at hmul_eq
    rw [hK0, zero_mul] at hmul_eq
    have hq1Z : (q₁ : ℤ) ≠ 0 := by omega
    have hq2Z : (q₂ : ℤ) ≠ 0 := by omega
    have hsub0 : h₂ - h₁ = 0 :=
      ((mul_eq_zero.mp hmul_eq.symm).resolve_left (mul_ne_zero hq1Z hq2Z))
    omega
  have hc_eq : c * ((q₁ : ℤ) * (q₂ : ℤ)) = (a₁ : ℤ) * (q₂ : ℤ) - (a₂ : ℤ) * (q₁ : ℤ) := by
    dsimp only [K] at hK0; linarith
  have hc0 : c = 0 := by
    by_contra hcne
    have hc1 : (1 : ℤ) ≤ |c| := Int.one_le_abs hcne
    have hqqZ_pos : (0 : ℤ) < (q₁ : ℤ) * (q₂ : ℤ) := by positivity
    have habs_ge : (q₁ : ℤ) * (q₂ : ℤ) ≤ |(a₁ : ℤ) * (q₂ : ℤ) - (a₂ : ℤ) * (q₁ : ℤ)| := by
      have hc_abs : |c * ((q₁ : ℤ) * (q₂ : ℤ))| =
          |(a₁ : ℤ) * (q₂ : ℤ) - (a₂ : ℤ) * (q₁ : ℤ)| := congrArg abs hc_eq
      rw [abs_mul, abs_of_pos hqqZ_pos] at hc_abs
      have hm1 : 1 * ((q₁ : ℤ) * (q₂ : ℤ)) ≤ |c| * ((q₁ : ℤ) * (q₂ : ℤ)) :=
        Int.mul_le_mul_of_nonneg_right hc1 hqqZ_pos.le
      linarith
    have ha1q2 : (a₁ : ℤ) * (q₂ : ℤ) < (q₁ : ℤ) * (q₂ : ℤ) := by
      exact_mod_cast Nat.mul_lt_mul_of_pos_right ha₁_lt hq₂_pos
    have ha2q1 : (a₂ : ℤ) * (q₁ : ℤ) < (q₂ : ℤ) * (q₁ : ℤ) := by
      exact_mod_cast Nat.mul_lt_mul_of_pos_right ha₂_lt hq₁_pos
    have ha1q2_nn : (0 : ℤ) ≤ (a₁ : ℤ) * (q₂ : ℤ) := by positivity
    have ha2q1_nn : (0 : ℤ) ≤ (a₂ : ℤ) * (q₁ : ℤ) := by positivity
    have hcomm_qq : (q₂ : ℤ) * (q₁ : ℤ) = (q₁ : ℤ) * (q₂ : ℤ) := mul_comm _ _
    have habs_lt : |(a₁ : ℤ) * (q₂ : ℤ) - (a₂ : ℤ) * (q₁ : ℤ)| < (q₁ : ℤ) * (q₂ : ℤ) := by
      rw [abs_lt]; constructor <;> linarith
    omega
  have haq_eq : a₁ * q₂ = a₂ * q₁ := by
    rw [hc0, zero_mul] at hc_eq
    have hz : (a₁ : ℤ) * (q₂ : ℤ) = (a₂ : ℤ) * (q₁ : ℤ) := by linarith
    exact_mod_cast hz
  have hq1_dvd_q2 : q₁ ∣ q₂ := hcop₁.dvd_of_dvd_mul_left ⟨a₂, by rw [haq_eq, mul_comm]⟩
  have hq2_dvd_q1 : q₂ ∣ q₁ := hcop₂.dvd_of_dvd_mul_left ⟨a₁, by rw [← haq_eq, mul_comm]⟩
  have hq_eq : q₁ = q₂ := Nat.dvd_antisymm hq1_dvd_q2 hq2_dvd_q1
  subst hq_eq
  have ha_eq : a₁ = a₂ := Nat.eq_of_mul_eq_mul_right hq₁_pos haq_eq
  subst ha_eq hh_eq
  rfl

/-- Triple-sum expansion over `fareyMajorArcs M Q_* H`. -/
theorem sum_fareyMajorArcs_eq {α : Type*} [AddCommMonoid α] {M Q_star H : ℕ}
    (hQ : 1 ≤ Q_star) (hdvdM : ∀ q ∈ Icc 1 Q_star, q ∣ M)
    (hsep : Q_star ^ 2 * (2 * H + 1) ≤ M) (F : ℕ → α) :
    ∑ r ∈ fareyMajorArcs M Q_star H, F r =
      ∑ q ∈ Icc 1 Q_star,
        ∑ a ∈ (range q).filter q.Coprime,
          ∑ h ∈ Icc (-(H : ℤ)) (H : ℤ),
            F (majorArcFreq M (q, a, h)) := by
  unfold fareyMajorArcs
  rw [sum_image (fareyMajorArcFreq_injOn hQ hdvdM hsep)]
  unfold fareyMajorArcTriples
  rw [sum_biUnion]
  · refine sum_congr rfl fun q _ => ?_
    rw [sum_biUnion]
    · refine sum_congr rfl fun a _ => ?_
      rw [sum_image]
      intro h₁ _ h₂ _ heq
      exact (Prod.mk.inj (Prod.mk.inj heq).2).2
    · intro a₁ _ a₂ _ hne s hs₁ hs₂ t ht
      rcases mem_image.mp (hs₁ ht) with ⟨h₁, _, heq₁⟩
      rcases mem_image.mp (hs₂ ht) with ⟨h₂, _, heq₂⟩
      rw [← heq₁] at heq₂
      exact (hne (Prod.mk.inj (Prod.mk.inj heq₂).2).1.symm).elim
  · intro q₁ _ q₂ _ hne s hs₁ hs₂ t ht
    have h1 := hs₁ ht
    have h2 := hs₂ ht
    simp only [mem_biUnion, mem_image] at h1 h2
    rcases h1 with ⟨a₁, _, h₁, _, rfl⟩
    rcases h2 with ⟨a₂, _, h₂, _, heq⟩
    exact (hne (Prod.mk.inj heq).1.symm).elim

/-- **`(q, h)`-Harmonic Major-Arc Approximation on Complete Farey Major Arcs**:
because `majorArcLocalModel M X q h = 0` for non-squarefree `q`, the Hardy–Littlewood model sum
over **all** `1 ≤ q ≤ Q_*` equals `cutoffSingularSeries Q_* N * archimedeanKernelIntegral M X H N`,
and `arcMainTerm` on `fareyMajorArcs M Q_* H` approximates it within
`∑ q ∈ Icc 1 Q_*, majorArcModulusHarmonicError M X H E q`. -/
theorem abs_arcMainTerm_fareyMajorArcs_sub_cutoffSingularSeries_mul_archimedean_le_harmonic
    {M X Q_star H N : ℕ} (hQ : 1 ≤ Q_star)
    (hdvdM : ∀ q ∈ Icc 1 Q_star, q ∣ M)
    (hH : 1 ≤ H) (hsep : Q_star ^ 2 * (2 * H + 1) ≤ M)
    {E : ℕ → ℝ} (hE_nn : ∀ q ∈ Icc 1 Q_star, 0 ≤ E q)
    (hSW : ∀ q ∈ Icc 1 Q_star, ∀ b ∈ (range q).filter q.Coprime,
      ∀ t ∈ Icc 1 (X - 1), |oddPrimeCountAP t q b - (t : ℝ) / (q.totient : ℝ)| ≤ E q) :
    |arcMainTerm M X oddVonMangoldt (fareyMajorArcs M Q_star H) N -
        cutoffSingularSeries Q_star N * archimedeanKernelIntegral M X H N| ≤
      ∑ q ∈ Icc 1 Q_star, majorArcModulusHarmonicError M X H E q := by
  have h2H_le_M : 2 * H ≤ M := by
    have h1 : 1 * (2 * H + 1) ≤ Q_star ^ 2 * (2 * H + 1) :=
      Nat.mul_le_mul_right _ (Nat.pow_pos hQ)
    omega
  have hM_pos : 0 < M := by omega
  have hMR_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
  -- Exact factorization of the model sum over `q ∈ Icc 1 Q_*`.
  have hmodel_eq :
      ((1 / (M : ℂ)) *
        ∑ q ∈ Icc 1 Q_star,
          ∑ a ∈ (range q).filter q.Coprime,
            ∑ h ∈ Icc (-(H : ℤ)) (H : ℤ),
              (majorArcLocalModel M X q h) ^ 2 *
                eChar M (-((majorArcFreq M (q, a, h) : ℤ) * (N : ℤ)))).re =
      cutoffSingularSeries Q_star N * archimedeanKernelIntegral M X H N := by
    have hsq_only :
        ∑ q ∈ Icc 1 Q_star,
          ∑ a ∈ (range q).filter q.Coprime,
            ∑ h ∈ Icc (-(H : ℤ)) (H : ℤ),
              (majorArcLocalModel M X q h) ^ 2 *
                eChar M (-((majorArcFreq M (q, a, h) : ℤ) * (N : ℤ))) =
        ∑ q ∈ (Icc 1 Q_star).filter Squarefree,
          ∑ a ∈ (range q).filter q.Coprime,
            ∑ h ∈ Icc (-(H : ℤ)) (H : ℤ),
              (majorArcLocalModel M X q h) ^ 2 *
                eChar M (-((majorArcFreq M (q, a, h) : ℤ) * (N : ℤ))) := by
      symm
      refine sum_subset (filter_subset _ _) fun q hqI hnot => ?_
      have hnsq : ¬ Squarefree q := fun hsq => hnot (mem_filter.mpr ⟨hqI, hsq⟩)
      refine sum_eq_zero fun a _ => sum_eq_zero fun h _ => ?_
      rw [majorArcLocalModel_eq_zero_of_not_squarefree M X hnsq h]
      simp
    rw [hsq_only]
    have hfactor :
        ∑ q ∈ (Icc 1 Q_star).filter Squarefree,
          ∑ a ∈ (range q).filter q.Coprime,
            ∑ h ∈ Icc (-(H : ℤ)) (H : ℤ),
              (majorArcLocalModel M X q h) ^ 2 *
                eChar M (-((majorArcFreq M (q, a, h) : ℤ) * (N : ℤ))) =
        ((cutoffSingularSeries Q_star N : ℝ) : ℂ) *
          ∑ h ∈ Icc (-(H : ℤ)) (H : ℤ),
            (flatExpSum M X h) ^ 2 * eChar M (-(h * (N : ℤ))) := by
      unfold cutoffSingularSeries
      rw [Complex.ofReal_sum, sum_mul]
      refine sum_congr rfl fun q hq => ?_
      rcases mem_filter.mp hq with ⟨hqI, hsq⟩
      have hq_pos : 0 < q := (mem_Icc.mp hqI).1
      have hq_dvd_M : q ∣ M := hdvdM q hqI
      have hc1_sq : (ramanujanSum q 1) ^ 2 = 1 := ramanujanSum_one_sq_of_squarefree hsq
      have hloc_sq : ∀ h : ℤ,
          (majorArcLocalModel M X q h) ^ 2 =
            ((1 / (q.totient : ℝ) ^ 2 : ℝ) : ℂ) * (flatExpSum M X h) ^ 2 := by
        intro h
        unfold majorArcLocalModel
        rw [mul_pow, ← Complex.ofReal_pow, div_pow, hc1_sq]
      have hpt_ah : ∀ a h,
          (majorArcLocalModel M X q h) ^ 2 *
            eChar M (-((majorArcFreq M (q, a, h) : ℤ) * (N : ℤ))) =
          (((1 / (q.totient : ℝ) ^ 2 : ℝ) : ℂ) *
            eChar M (-(((a * (M / q) : ℕ) : ℤ) * (N : ℤ)))) *
            ((flatExpSum M X h) ^ 2 * eChar M (-(h * (N : ℤ)))) := by
        intro a h
        rw [hloc_sq h]
        unfold majorArcFreq
        dsimp only
        rw [eChar_neg_modNat_mul hM_pos]
        have hsplit : -((((a * (M / q) : ℕ) : ℤ) + h) * (N : ℤ)) =
            -(((a * (M / q) : ℕ) : ℤ) * (N : ℤ)) + -(h * (N : ℤ)) := by ring
        rw [hsplit, eChar_add]
        ring
      simp_rw [hpt_ah, ← mul_sum]
      rw [← sum_mul, ← mul_sum, sum_coprime_eChar_neg_eq_ramanujanSum hM_pos hq_pos hq_dvd_M N]
      congr 1
      push_cast; ring
    rw [hfactor]
    have hassoc :
        (1 / (M : ℂ)) * (((cutoffSingularSeries Q_star N : ℝ) : ℂ) *
          ∑ h ∈ Icc (-(H : ℤ)) (H : ℤ),
            (flatExpSum M X h) ^ 2 * eChar M (-(h * (N : ℤ)))) =
        ((cutoffSingularSeries Q_star N : ℝ) : ℂ) *
          ((1 / (M : ℂ)) * ∑ h ∈ Icc (-(H : ℤ)) (H : ℤ),
            (flatExpSum M X h) ^ 2 * eChar M (-(h * (N : ℤ)))) := by ring
    rw [hassoc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rfl
  rw [← hmodel_eq]
  unfold arcMainTerm arcComplexSum
  rw [sum_fareyMajorArcs_eq hQ hdvdM hsep, ← Complex.sub_re, ← mul_sub]
  calc
    |((1 / (M : ℂ)) *
        (∑ q ∈ Icc 1 Q_star, ∑ a ∈ (range q).filter q.Coprime, ∑ h ∈ Icc (-(H : ℤ)) (H : ℤ),
            (expSum M X oddVonMangoldt (majorArcFreq M (q, a, h))) ^ 2 *
              eChar M (-((majorArcFreq M (q, a, h) : ℤ) * (N : ℤ))) -
          ∑ q ∈ Icc 1 Q_star, ∑ a ∈ (range q).filter q.Coprime, ∑ h ∈ Icc (-(H : ℤ)) (H : ℤ),
            (majorArcLocalModel M X q h) ^ 2 *
              eChar M (-((majorArcFreq M (q, a, h) : ℤ) * (N : ℤ))))).re|
        ≤ ∑ q ∈ Icc 1 Q_star,
            (1 / (M : ℝ)) *
              ∑ a ∈ (range q).filter q.Coprime, ∑ h ∈ Icc (-(H : ℤ)) (H : ℤ),
                ‖(expSum M X oddVonMangoldt (majorArcFreq M (q, a, h))) ^ 2 -
                  (majorArcLocalModel M X q h) ^ 2‖ := by
          refine (Complex.abs_re_le_norm _).trans ?_
          rw [← sum_sub_distrib, norm_mul, norm_div, norm_one, Complex.norm_natCast, ← mul_sum]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine (norm_sum_le _ _).trans (sum_le_sum fun q _ => ?_)
          rw [← sum_sub_distrib]
          refine (norm_sum_le _ _).trans (sum_le_sum fun a _ => ?_)
          rw [← sum_sub_distrib]
          refine (norm_sum_le _ _).trans (sum_le_sum fun h _ => ?_)
          rw [← sub_mul, norm_mul, norm_eChar, mul_one]
    _ ≤ ∑ q ∈ Icc 1 Q_star, majorArcModulusHarmonicError M X H E q := by
          refine sum_le_sum fun q hq => ?_
          have hq_pos : 0 < q := (mem_Icc.mp hq).1
          have hq_dvd_M : q ∣ M := hdvdM q hq
          have htot_pos : (0 : ℝ) < (q.totient : ℝ) :=
            by exact_mod_cast (Nat.totient_pos.mpr hq_pos)
          set A_q : ℝ := ((q.primeFactors.erase 2).card : ℝ) * Real.log ((X - 1 : ℕ) : ℝ) +
            (q.totient : ℝ) * E q
          set B_q : ℝ := 2 * Real.pi * (q.totient : ℝ) * E q * ((X - 1 : ℕ) : ℝ) / (M : ℝ)
          have hA_nn : 0 ≤ A_q := by
            dsimp [A_q]
            have hlog_nn : 0 ≤ Real.log ((X - 1 : ℕ) : ℝ) := by
              by_cases hX1 : X - 1 = 0
              · rw [hX1]; simp
              · exact Real.log_nonneg (by exact_mod_cast (Nat.pos_of_ne_zero hX1))
            have hEq_nn := hE_nn q hq
            positivity
          have hB_nn : 0 ≤ B_q := by
            dsimp [B_q]; have hEq_nn := hE_nn q hq; positivity
          -- Notice `‖majorArcLocalModel M X q h‖ ≤ ‖flatExpSum M X h‖ / q.totient` holds for BOTH
          -- squarefree `q` (with equality) and non-squarefree `q` (where LHS = 0)!
          have hL_le : ∀ h : ℤ,
              ‖majorArcLocalModel M X q h‖ ≤ ‖flatExpSum M X h‖ / (q.totient : ℝ) := by
            intro h
            by_cases hsq : Squarefree q
            · exact (norm_majorArcLocalModel_eq hq_pos hsq h).le
            · rw [majorArcLocalModel_eq_zero_of_not_squarefree M X hsq h, norm_zero]
              exact div_nonneg (norm_nonneg _) htot_pos.le
          have hpt_a : ∀ a ∈ (range q).filter q.Coprime,
              ∑ h ∈ Icc (-(H : ℤ)) (H : ℤ),
                ‖(expSum M X oddVonMangoldt (majorArcFreq M (q, a, h))) ^ 2 -
                  (majorArcLocalModel M X q h) ^ 2‖ ≤
              ((2 * H + 1 : ℕ) : ℝ) * (A_q + B_q * (H : ℝ)) ^ 2 +
                (2 / (q.totient : ℝ)) *
                  (A_q * ∑ h ∈ Icc (-(H : ℤ)) (H : ℤ), ‖flatExpSum M X h‖ +
                    B_q * ∑ h ∈ Icc (-(H : ℤ)) (H : ℤ), ((|h| : ℤ) : ℝ) * ‖flatExpSum M X h‖) := by
            intro a ha
            have ha_cop : q.Coprime a := (mem_filter.mp ha).2
            have hpt_h : ∀ h ∈ Icc (-(H : ℤ)) (H : ℤ),
                ‖(expSum M X oddVonMangoldt (majorArcFreq M (q, a, h))) ^ 2 -
                  (majorArcLocalModel M X q h) ^ 2‖ ≤
                (A_q + B_q * (H : ℝ)) ^ 2 +
                  (2 / (q.totient : ℝ)) *
                    (A_q * ‖flatExpSum M X h‖ + B_q * (((|h| : ℤ) : ℝ) * ‖flatExpSum M X h‖)) := by
              intro h hh
              set Err := oddMajorArcPointError M X q a h
              set L_mod := majorArcLocalModel M X q h
              have hexp_eq : expSum M X oddVonMangoldt (majorArcFreq M (q, a, h)) = L_mod + Err := by
                dsimp [Err, L_mod, oddMajorArcPointError]; ring
              have hdiff_sq : (L_mod + Err) ^ 2 - L_mod ^ 2 = Err ^ 2 + 2 * L_mod * Err := by ring
              rw [hexp_eq, hdiff_sq]
              have herr_pt := norm_oddMajorArcPointError_le_oddPrimeCountAP hM_pos hq_pos hq_dvd_M
                ha_cop h (hE_nn q hq) (hSW q hq)
              have herr_eq :
                  ((q.primeFactors.erase 2).card : ℝ) * Real.log ((X - 1 : ℕ) : ℝ) +
                    (q.totient : ℝ) * E q *
                      (1 + 2 * Real.pi * ((|h| : ℤ) : ℝ) * ((X - 1 : ℕ) : ℝ) / (M : ℝ)) =
                  A_q + B_q * ((|h| : ℤ) : ℝ) := by
                dsimp [A_q, B_q]; ring
              rw [herr_eq] at herr_pt
              rcases mem_Icc.mp hh with ⟨hh1, hh2⟩
              have habs_h : ((|h| : ℤ) : ℝ) ≤ (H : ℝ) := by
                exact_mod_cast (abs_le.mpr ⟨hh1, hh2⟩)
              have herr_H : ‖Err‖ ≤ A_q + B_q * (H : ℝ) :=
                herr_pt.trans (by nlinarith [mul_le_mul_of_nonneg_left habs_h hB_nn])
              have h1 : ‖Err ^ 2‖ ≤ (A_q + B_q * (H : ℝ)) ^ 2 := by
                rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) herr_H 2
              have h2 : ‖(2 : ℂ) * L_mod * Err‖ ≤
                  (2 / (q.totient : ℝ)) *
                    (A_q * ‖flatExpSum M X h‖ + B_q * (((|h| : ℤ) : ℝ) * ‖flatExpSum M X h‖)) := by
                have h2_norm : ‖(2 : ℂ) * L_mod * Err‖ = 2 * ‖L_mod‖ * ‖Err‖ := by
                  rw [norm_mul, norm_mul, Complex.norm_ofNat]
                rw [h2_norm]
                have h2L : 2 * ‖L_mod‖ ≤ 2 * (‖flatExpSum M X h‖ / (q.totient : ℝ)) :=
                  mul_le_mul_of_nonneg_left (hL_le h) (by norm_num)
                have h2L_nn : 0 ≤ 2 * (‖flatExpSum M X h‖ / (q.totient : ℝ)) := by positivity
                have hm := mul_le_mul h2L herr_pt (norm_nonneg Err) h2L_nn
                exact hm.trans_eq (by ring)
              exact (norm_add_le _ _).trans (add_le_add h1 h2)
            calc
              ∑ h ∈ Icc (-(H : ℤ)) (H : ℤ),
                  ‖(expSum M X oddVonMangoldt (majorArcFreq M (q, a, h))) ^ 2 -
                    (majorArcLocalModel M X q h) ^ 2‖
                  ≤ ∑ h ∈ Icc (-(H : ℤ)) (H : ℤ),
                      ((A_q + B_q * (H : ℝ)) ^ 2 +
                        (2 / (q.totient : ℝ)) *
                          (A_q * ‖flatExpSum M X h‖ +
                            B_q * (((|h| : ℤ) : ℝ) * ‖flatExpSum M X h‖))) := sum_le_sum hpt_h
              _ = ((2 * H + 1 : ℕ) : ℝ) * (A_q + B_q * (H : ℝ)) ^ 2 +
                    (2 / (q.totient : ℝ)) *
                      (A_q * ∑ h ∈ Icc (-(H : ℤ)) (H : ℤ), ‖flatExpSum M X h‖ +
                        B_q * ∑ h ∈ Icc (-(H : ℤ)) (H : ℤ),
                          ((|h| : ℤ) : ℝ) * ‖flatExpSum M X h‖) := by
                    rw [sum_add_distrib, sum_const, Int.card_Icc]
                    have hcard_Z : ((H : ℤ) + 1 - -(H : ℤ)).toNat = 2 * H + 1 := by omega
                    rw [hcard_Z, nsmul_eq_mul, ← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum]
          have hsum_a := (sum_le_sum hpt_a).trans_eq (by
            rw [sum_const, ← Nat.totient_eq_card_coprime q, nsmul_eq_mul])
          have hharm1 := sum_Icc_norm_flatExpSum_le_harmonic (X := X) hM_pos hH h2H_le_M
          have hharm2 := sum_Icc_abs_mul_norm_flatExpSum_le (X := X) hM_pos h2H_le_M
          have hcomb_h :
              A_q * ∑ h ∈ Icc (-(H : ℤ)) (H : ℤ), ‖flatExpSum M X h‖ +
                B_q * ∑ h ∈ Icc (-(H : ℤ)) (H : ℤ), ((|h| : ℤ) : ℝ) * ‖flatExpSum M X h‖ ≤
              A_q * (((X - 1 : ℕ) : ℝ) + (M : ℝ) * (1 + Real.log (H : ℝ))) +
                B_q * ((M : ℝ) * (H : ℝ)) :=
            add_le_add (mul_le_mul_of_nonneg_left hharm1 hA_nn)
              (mul_le_mul_of_nonneg_left hharm2 hB_nn)
          have htot_step :
              (1 / (M : ℝ)) *
                ((q.totient : ℝ) *
                  (((2 * H + 1 : ℕ) : ℝ) * (A_q + B_q * (H : ℝ)) ^ 2 +
                    (2 / (q.totient : ℝ)) *
                      (A_q * (((X - 1 : ℕ) : ℝ) + (M : ℝ) * (1 + Real.log (H : ℝ))) +
                        B_q * ((M : ℝ) * (H : ℝ))))) =
              majorArcModulusHarmonicError M X H E q := by
            unfold majorArcModulusHarmonicError
            dsimp only [A_q, B_q]
            field_simp [hMR_pos.ne', htot_pos.ne']
            ring
          calc
            (1 / (M : ℝ)) *
                ∑ a ∈ (range q).filter q.Coprime, ∑ h ∈ Icc (-(H : ℤ)) (H : ℤ),
                  ‖(expSum M X oddVonMangoldt (majorArcFreq M (q, a, h))) ^ 2 -
                    (majorArcLocalModel M X q h) ^ 2‖
                ≤ (1 / (M : ℝ)) *
                    ((q.totient : ℝ) *
                      (((2 * H + 1 : ℕ) : ℝ) * (A_q + B_q * (H : ℝ)) ^ 2 +
                        (2 / (q.totient : ℝ)) *
                          (A_q * ∑ h ∈ Icc (-(H : ℤ)) (H : ℤ), ‖flatExpSum M X h‖ +
                            B_q * ∑ h ∈ Icc (-(H : ℤ)) (H : ℤ),
                              ((|h| : ℤ) : ℝ) * ‖flatExpSum M X h‖))) :=
                  mul_le_mul_of_nonneg_left hsum_a (by positivity)
            _ ≤ (1 / (M : ℝ)) *
                    ((q.totient : ℝ) *
                      (((2 * H + 1 : ℕ) : ℝ) * (A_q + B_q * (H : ℝ)) ^ 2 +
                        (2 / (q.totient : ℝ)) *
                          (A_q * (((X - 1 : ℕ) : ℝ) + (M : ℝ) * (1 + Real.log (H : ℝ))) +
                            B_q * ((M : ℝ) * (H : ℝ))))) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_left
                      (add_le_add_right
                        (mul_le_mul_of_nonneg_left hcomb_h (by positivity)) _)
                      htot_pos.le)
                    (by positivity)
            _ = majorArcModulusHarmonicError M X H E q := htot_step

/-- **Dirichlet's Pigeonhole Rational-Approximation Theorem on `ℤ / Mℤ`**:
for every `M > 0`, `Q > 0`, and `r : ℕ`, there exist `1 ≤ q ≤ Q` and `a : ℕ` with `q.Coprime a`
such that `|((q * r : ℕ) : ℤ) - ((a * M : ℕ) : ℤ)| * (Q : ℤ) < (M : ℤ)`. -/
theorem dirichlet_rational_approx (M r Q : ℕ) (hM : 0 < M) (hQ : 0 < Q) :
    ∃ q a : ℕ, 1 ≤ q ∧ q ≤ Q ∧ q.Coprime a ∧
      |((q * r : ℕ) : ℤ) - ((a * M : ℕ) : ℤ)| * (Q : ℤ) < (M : ℤ) := by
  let bucket : ℕ → ℕ := fun t => ((t * r) % M) * Q / M
  have hmaps : Set.MapsTo bucket (Icc 0 Q : Set ℕ) (range Q : Set ℕ) := by
    intro t _
    rw [mem_coe, mem_range]
    dsimp [bucket]
    have hlt : ((t * r) % M) * Q < M * Q := Nat.mul_lt_mul_of_pos_right (Nat.mod_lt _ hM) hQ
    exact Nat.div_lt_of_lt_mul hlt
  have hcard : (range Q).card < (Icc 0 Q).card := by
    rw [card_range, Nat.card_Icc]
    omega
  obtain ⟨x, hx, y, hy, hne, hbeq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  -- Order the colliding pair as `t₁ < t₂` inside `Icc 0 Q`.
  have hord : ∃ t₁ ∈ Icc 0 Q, ∃ t₂ ∈ Icc 0 Q, t₁ < t₂ ∧ bucket t₁ = bucket t₂ := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨x, hx, y, hy, hlt, hbeq⟩
    · exact ⟨y, hy, x, hx, hgt, hbeq.symm⟩
  rcases hord with ⟨t₁, ht₁, t₂, ht₂, hlt, hbuck⟩
  rcases mem_Icc.mp ht₁ with ⟨_, ht₁_le⟩
  rcases mem_Icc.mp ht₂ with ⟨_, ht₂_le⟩
  set q₀ : ℕ := t₂ - t₁
  have hq₀_pos : 1 ≤ q₀ := by omega
  have hq₀_le : q₀ ≤ Q := by omega
  set q₁ : ℕ := (t₁ * r) / M
  set q₂ : ℕ := (t₂ * r) / M
  set rem₁ : ℕ := (t₁ * r) % M
  set rem₂ : ℕ := (t₂ * r) % M
  have hq₁_le_q₂ : q₁ ≤ q₂ := Nat.div_le_div_right (Nat.mul_le_mul_right r (le_of_lt hlt))
  set a₀ : ℕ := q₂ - q₁
  -- Both `rem₁ * Q` and `rem₂ * Q` lie in `[b * M, (b + 1) * M)` where `b = bucket t₁`.
  set b : ℕ := bucket t₁
  have hrem₁_lo : b * M ≤ rem₁ * Q := by
    have h1 := Nat.div_mul_le_self (rem₁ * Q) M
    dsimp [b, bucket, rem₁] at h1 ⊢
    exact h1
  have hrem₁_hi : rem₁ * Q < (b + 1) * M := by
    have h1 := Nat.div_add_mod (rem₁ * Q) M
    have h2 : (rem₁ * Q) % M < M := Nat.mod_lt _ hM
    have h3 : (rem₁ * Q) / M = b := rfl
    rw [h3] at h1
    nlinarith
  have hrem₂_lo : b * M ≤ rem₂ * Q := by
    have h1 := Nat.div_mul_le_self (rem₂ * Q) M
    have h3 : (rem₂ * Q) / M = b := hbuck.symm
    rw [h3] at h1
    exact h1
  have hrem₂_hi : rem₂ * Q < (b + 1) * M := by
    have h1 := Nat.div_add_mod (rem₂ * Q) M
    have h2 : (rem₂ * Q) % M < M := Nat.mod_lt _ hM
    have h3 : (rem₂ * Q) / M = b := hbuck.symm
    rw [h3] at h1
    nlinarith
  have hdiff_eq : ((q₀ * r : ℕ) : ℤ) - ((a₀ * M : ℕ) : ℤ) = (rem₂ : ℤ) - (rem₁ : ℤ) := by
    have hd₁ : M * q₁ + rem₁ = t₁ * r := Nat.div_add_mod (t₁ * r) M
    have hd₂ : M * q₂ + rem₂ = t₂ * r := Nat.div_add_mod (t₂ * r) M
    have hsub_t : t₁ + q₀ = t₂ := by dsimp [q₀]; omega
    have hsub_q : q₁ + a₀ = q₂ := by dsimp [a₀]; omega
    have hnat : q₀ * r + (M * q₁ + rem₁) = (M * (q₁ + a₀)) + rem₂ := by
      calc
        q₀ * r + (M * q₁ + rem₁) = q₀ * r + t₁ * r := by rw [hd₁]
        _ = (t₁ + q₀) * r := by ring
        _ = t₂ * r := by rw [hsub_t]
        _ = M * q₂ + rem₂ := hd₂.symm
        _ = M * (q₁ + a₀) + rem₂ := by rw [hsub_q]
    have hz : ((q₀ * r : ℕ) : ℤ) + ((M : ℤ) * (q₁ : ℤ) + (rem₁ : ℤ)) =
        (M : ℤ) * ((q₁ : ℤ) + (a₀ : ℤ)) + (rem₂ : ℤ) := by exact_mod_cast hnat
    push_cast
    linarith
  have habs_lt : |((q₀ * r : ℕ) : ℤ) - ((a₀ * M : ℕ) : ℤ)| * (Q : ℤ) < (M : ℤ) := by
    rw [hdiff_eq]
    have hlo₁ : (b : ℤ) * (M : ℤ) ≤ (rem₁ : ℤ) * (Q : ℤ) := by exact_mod_cast hrem₁_lo
    have hhi₁ : (rem₁ : ℤ) * (Q : ℤ) < ((b : ℤ) + 1) * (M : ℤ) := by exact_mod_cast hrem₁_hi
    have hlo₂ : (b : ℤ) * (M : ℤ) ≤ (rem₂ : ℤ) * (Q : ℤ) := by exact_mod_cast hrem₂_lo
    have hhi₂ : (rem₂ : ℤ) * (Q : ℤ) < ((b : ℤ) + 1) * (M : ℤ) := by exact_mod_cast hrem₂_hi
    have hmul_abs : |(rem₂ : ℤ) - (rem₁ : ℤ)| * (Q : ℤ) =
        |(rem₂ : ℤ) * (Q : ℤ) - (rem₁ : ℤ) * (Q : ℤ)| := by
      have hQZ : (0 : ℤ) ≤ (Q : ℤ) := by positivity
      rw [← sub_mul, abs_mul, abs_of_nonneg hQZ]
    rw [hmul_abs, abs_lt]
    constructor <;> linarith
  -- Reduce `(q₀, a₀)` to lowest terms `(q, a)`.
  set g : ℕ := Nat.gcd q₀ a₀
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left a₀ hq₀_pos
  set q : ℕ := q₀ / g
  set a : ℕ := a₀ / g
  have hgq : g * q = q₀ := Nat.mul_div_cancel' (Nat.gcd_dvd_left q₀ a₀)
  have hga : g * a = a₀ := Nat.mul_div_cancel' (Nat.gcd_dvd_right q₀ a₀)
  have hq_pos : 1 ≤ q := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hgq; omega
  have hq_le_Q : q ≤ Q := (Nat.div_le_self q₀ g).trans hq₀_le
  have hcop : q.Coprime a := Nat.coprime_div_gcd_div_gcd hg_pos
  refine ⟨q, a, hq_pos, hq_le_Q, hcop, ?_⟩
  have hscale : ((q₀ * r : ℕ) : ℤ) - ((a₀ * M : ℕ) : ℤ) =
      (g : ℤ) * (((q * r : ℕ) : ℤ) - ((a * M : ℕ) : ℤ)) := by
    rw [← hgq, ← hga]
    push_cast; ring
  rw [hscale, abs_mul, abs_of_pos (by exact_mod_cast hg_pos : (0 : ℤ) < (g : ℤ))] at habs_lt
  have hg1 : (1 : ℤ) ≤ (g : ℤ) := by exact_mod_cast hg_pos
  have hnn : (0 : ℤ) ≤ |((q * r : ℕ) : ℤ) - ((a * M : ℕ) : ℤ)| * (Q : ℤ) := by positivity
  nlinarith

/-- **Complete Farey Major/Minor-Arc Dichotomy**:
whenever `0 < M`, `1 ≤ Q`, `M ≤ (H + 1) * Q`, and every `q ∈ Icc 1 Q_*` divides `M`, every
minor-arc frequency `r ∈ range M \ fareyMajorArcs M Q_* H` admits a coprime rational approximation
`(q, a)` with **`Q_* < q ≤ Q`** and `|((q * r : ℕ) : ℤ) - ((a * M : ℕ) : ℤ)| * (Q : ℤ) < (M : ℤ)`. -/
theorem exists_coprime_approx_of_not_mem_fareyMajorArcs {M Q_star H Q r : ℕ}
    (hM : 0 < M) (hQ : 0 < Q) (hcover : M ≤ (H + 1) * Q)
    (hdvdM : ∀ q ∈ Icc 1 Q_star, q ∣ M)
    (hr : r ∈ range M \ fareyMajorArcs M Q_star H) :
    ∃ q a : ℕ, Q_star < q ∧ q ≤ Q ∧ q.Coprime a ∧
      |((q * r : ℕ) : ℤ) - ((a * M : ℕ) : ℤ)| * (Q : ℤ) < (M : ℤ) := by
  rcases mem_sdiff.mp hr with ⟨hr_range, hr_not⟩
  have hr_lt : r < M := mem_range.mp hr_range
  obtain ⟨q, a, hq1, hqQ, hcop, habs⟩ := dirichlet_rational_approx M r Q hM hQ
  refine ⟨q, a, ?_, hqQ, hcop, habs⟩
  by_contra hnot_gt
  have hq_le_Qs : q ≤ Q_star := by omega
  have hq_Icc : q ∈ Icc 1 Q_star := mem_Icc.mpr ⟨hq1, hq_le_Qs⟩
  have hq_M : q * (M / q) = M := Nat.mul_div_cancel' (hdvdM q hq_Icc)
  set d : ℕ := M / q
  set h : ℤ := (r : ℤ) - ((a * d : ℕ) : ℤ)
  have hfactor : ((q * r : ℕ) : ℤ) - ((a * M : ℕ) : ℤ) = (q : ℤ) * h := by
    have haM : a * M = q * (a * d) := by
      calc
        a * M = a * (q * d) := by rw [hq_M]
        _ = q * (a * d) := by ring
    dsimp only [h]
    rw [haM]; push_cast; ring
  rw [hfactor, abs_mul, abs_of_pos (by exact_mod_cast hq1 : (0 : ℤ) < (q : ℤ))] at habs
  have hcoverZ : (M : ℤ) ≤ ((H : ℤ) + 1) * (Q : ℤ) := by exact_mod_cast hcover
  have hq1Z : (1 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq1
  have hQZ : (1 : ℤ) ≤ (Q : ℤ) := by exact_mod_cast hQ
  have hhQ_lt : |h| * (Q : ℤ) < ((H : ℤ) + 1) * (Q : ℤ) := by
    have hle : |h| * (Q : ℤ) ≤ (q : ℤ) * |h| * (Q : ℤ) := by
      have : (0 : ℤ) ≤ |h| * (Q : ℤ) := by positivity
      nlinarith
    linarith
  have hh_lt : |h| < (H : ℤ) + 1 := by nlinarith
  have hh_Icc : h ∈ Icc (-(H : ℤ)) (H : ℤ) := by
    rw [mem_Icc]
    have habs_le : |h| ≤ (H : ℤ) := by omega
    exact ⟨(abs_le.mp habs_le).1, (abs_le.mp habs_le).2⟩
  -- Wrap `a` modulo `q` (`a' = a % q ∈ (range q).filter q.Coprime`), landing in `fareyMajorArcs`!
  set a' : ℕ := a % q
  have ha'_mem : a' ∈ (range q).filter q.Coprime := by
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt a hq1), ?_⟩
    dsimp [a']
    rwa [Nat.Coprime, Nat.gcd_rec, Nat.gcd_comm, ← Nat.Coprime] at hcop
  have hfreq_eq : majorArcFreq M (q, a', h) = r := by
    unfold majorArcFreq modNat
    dsimp only
    have hadiv : a = q * (a / q) + a' := (Nat.div_add_mod a q).symm
    have had_eq : a * d = a' * d + (a / q) * M := by
      calc
        a * d = (q * (a / q) + a') * d := by nth_rw 1 [hadiv]
        _ = a' * d + (a / q) * (q * d) := by ring
        _ = a' * d + (a / q) * M := by rw [hq_M]
    have hz : ((a' * d : ℕ) : ℤ) + h = (r : ℤ) + (-((a / q : ℕ) : ℤ)) * (M : ℤ) := by
      dsimp [h]
      have hc : ((a * d : ℕ) : ℤ) = ((a' * d : ℕ) : ℤ) + ((a / q : ℕ) : ℤ) * (M : ℤ) := by
        exact_mod_cast had_eq
      linarith
    rw [hz, Int.add_mul_emod_self_right,
      Int.emod_eq_of_lt (Nat.cast_nonneg r) (by exact_mod_cast hr_lt), Int.toNat_natCast]
  refine hr_not (mem_image.mpr ⟨(q, a', h), ?_, hfreq_eq⟩)
  rw [mem_fareyMajorArcTriples]
  exact ⟨hq_Icc, ha'_mem, hh_Icc⟩


/-! ## 2. Exact Pointwise & Exponential-Sum Vaughan Identity -/

/-- Even-prime-power discrepancy between `expSum M X oddVonMangoldt r` and
`expSum M X (fun n => Λ n) r`: bounded unconditionally by `⌊log₂(X - 1)⌋ * log 2`. -/
theorem norm_expSum_oddVonMangoldt_sub_vonMangoldt_le (M X r : ℕ) :
    ‖expSum M X oddVonMangoldt r - expSum M X (fun n => Λ n) r‖ ≤
      (Nat.log 2 (X - 1) : ℝ) * Real.log 2 := by
  classical
  have hdiff :
      expSum M X oddVonMangoldt r - expSum M X (fun n => Λ n) r =
        -∑ n ∈ (Icc 1 (X - 1)).filter Even,
          (Λ n : ℂ) * eChar M ((r : ℤ) * (n : ℤ)) := by
    unfold expSum
    rw [sum_filter, ← neg_sub, neg_inj, ← sum_sub_distrib]
    refine sum_congr rfl fun n _ => ?_
    rw [oddVonMangoldt_eq_ite_even]
    split_ifs <;> simp
  rw [hdiff, norm_neg]
  calc
    ‖∑ n ∈ (Icc 1 (X - 1)).filter Even, (Λ n : ℂ) * eChar M ((r : ℤ) * (n : ℤ))‖
        ≤ ∑ n ∈ (Icc 1 (X - 1)).filter Even, ‖(Λ n : ℂ) * eChar M ((r : ℤ) * (n : ℤ))‖ :=
          norm_sum_le _ _
    _ = ∑ n ∈ (Icc 1 (X - 1)).filter Even, Λ n := by
          refine sum_congr rfl fun n _ => ?_
          rw [norm_mul, norm_eChar, mul_one, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    _ = (Nat.log 2 (X - 1) : ℝ) * Real.log 2 :=
          sum_even_vonMangoldt_eq_natLog_mul_log_two (X - 1)

/-- Möbius divisor-sum identity over `ℝ`: `∑_{d ∣ k} μ(d) = 1` if `k = 1`, and `0` otherwise. -/
theorem sum_divisors_moebius_eq_ite (k : ℕ) :
    ∑ d ∈ k.divisors, (μ d : ℝ) = if k = 1 then 1 else 0 := by
  have hz : (μ * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) k =
      (1 : ArithmeticFunction ℤ) k := by
    rw [ArithmeticFunction.moebius_mul_coe_zeta]
  rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at hz
  have hr := congrArg (fun z : ℤ => (z : ℝ)) hz
  push_cast at hr
  exact hr

/-- 2-factor divisor pairs `(m, d)` of `n` (`m * d ∣ n`). -/
def divisorPairs (n : ℕ) : Finset (ℕ × ℕ) :=
  (n.divisors ×ˢ n.divisors).filter (fun p => p.1 * p.2 ∣ n)

theorem mem_divisorPairs_iff {n : ℕ} (hn : n ≠ 0) {p : ℕ × ℕ} :
    p ∈ divisorPairs n ↔ p.1 * p.2 ∣ n := by
  unfold divisorPairs
  simp only [mem_filter, mem_product, Nat.mem_divisors]
  constructor
  · exact fun h => h.2
  · intro hdvd
    exact ⟨⟨⟨dvd_trans ⟨p.2, rfl⟩ hdvd, hn⟩, ⟨dvd_trans ⟨p.1, mul_comm _ _⟩ hdvd, hn⟩⟩, hdvd⟩

/-- Vaughan Term 0 (`m ≤ U` boundary contribution): `Λ(n)` for `n ≤ U`, `0` otherwise. -/
def vaughanTerm0 (U n : ℕ) : ℝ :=
  if n ≤ U then Λ n else 0

/-- Vaughan Type I_B term (`d ≤ V` logarithmic divisor sum):
`∑_{d ∣ n, d ≤ V} μ(d) log(n / d)`. -/
def vaughanTypeIB (V n : ℕ) : ℝ :=
  ∑ d ∈ n.divisors.filter (· ≤ V), (μ d : ℝ) * Real.log ((n / d : ℕ) : ℝ)

/-- Vaughan Type I_A term (`m ≤ U` and `d ≤ V` truncated convolution):
`∑_{m * d ∣ n, m ≤ U, d ≤ V} Λ(m) μ(d)`. -/
def vaughanTypeIA (U V n : ℕ) : ℝ :=
  ∑ p ∈ (divisorPairs n).filter (fun p => p.1 ≤ U ∧ p.2 ≤ V), Λ p.1 * (μ p.2 : ℝ)

/-- Vaughan Type II bilinear term (`m > U` and `d > V`):
`∑_{m * d ∣ n, U < m, V < d} Λ(m) μ(d)`. -/
def vaughanTypeII (U V n : ℕ) : ℝ :=
  ∑ p ∈ (divisorPairs n).filter (fun p => U < p.1 ∧ V < p.2), Λ p.1 * (μ p.2 : ℝ)

private lemma divisorPairs_fiber_fst {n m : ℕ} (hn : n ≠ 0) (hm : m ∈ n.divisors) :
    (divisorPairs n).filter (fun p => p.1 = m) =
      (n / m).divisors.image (fun d => (m, d)) := by
  have hm_dvd : m ∣ n := (Nat.mem_divisors.mp hm).1
  have hm_pos : 0 < m := Nat.pos_of_dvd_of_pos hm_dvd (Nat.pos_of_ne_zero hn)
  have hnm_ne : n / m ≠ 0 := fun h0 => by
    have hmul := Nat.mul_div_cancel' hm_dvd
    rw [h0, mul_zero] at hmul; exact hn hmul.symm
  ext ⟨m', d⟩
  simp only [mem_filter, mem_divisorPairs_iff hn, mem_image, Nat.mem_divisors, Prod.mk.injEq]
  constructor
  · rintro ⟨hdvd, hm_eq⟩
    rw [hm_eq] at hdvd ⊢
    refine ⟨d, ⟨?_, hnm_ne⟩, rfl, rfl⟩
    have h1 : m * d ∣ m * (n / m) := by rwa [Nat.mul_div_cancel' hm_dvd]
    exact (Nat.mul_dvd_mul_iff_left hm_pos).mp h1
  · rintro ⟨d', ⟨hd', _⟩, h1_eq, h2_eq⟩
    rw [← h1_eq, ← h2_eq]
    refine ⟨?_, rfl⟩
    have h1 : m * d' ∣ m * (n / m) := Nat.mul_dvd_mul_left m hd'
    rwa [Nat.mul_div_cancel' hm_dvd] at h1

private lemma divisorPairs_fiber_snd {n d : ℕ} (hn : n ≠ 0) (hd : d ∈ n.divisors) :
    (divisorPairs n).filter (fun p => p.2 = d) =
      (n / d).divisors.image (fun m => (m, d)) := by
  have hd_dvd : d ∣ n := (Nat.mem_divisors.mp hd).1
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd (Nat.pos_of_ne_zero hn)
  have hnd_ne : n / d ≠ 0 := fun h0 => by
    have hmul := Nat.mul_div_cancel' hd_dvd
    rw [h0, mul_zero] at hmul; exact hn hmul.symm
  ext ⟨m, d'⟩
  simp only [mem_filter, mem_divisorPairs_iff hn, mem_image, Nat.mem_divisors, Prod.mk.injEq]
  constructor
  · rintro ⟨hdvd, hd_eq⟩
    rw [hd_eq] at hdvd ⊢
    refine ⟨m, ⟨?_, hnd_ne⟩, rfl, rfl⟩
    have h1 : d * m ∣ d * (n / d) := by rw [mul_comm d m, Nat.mul_div_cancel' hd_dvd]; exact hdvd
    exact (Nat.mul_dvd_mul_iff_left hd_pos).mp h1
  · rintro ⟨m', ⟨hm', _⟩, h1_eq, h2_eq⟩
    rw [← h1_eq, ← h2_eq]
    refine ⟨?_, rfl⟩
    have h1 : d * m' ∣ d * (n / d) := Nat.mul_dvd_mul_left d hm'
    rwa [mul_comm d m', Nat.mul_div_cancel' hd_dvd] at h1

/-- **Exact Pointwise Vaughan Identity (`1 ≤ n`, arbitrary cutoffs `U, V : ℕ`)**:
`Λ(n) = vaughanTerm0 U n + vaughanTypeIB V n - vaughanTypeIA U V n + vaughanTypeII U V n`. -/
theorem vonMangoldt_eq_vaughan_decomp (U V : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    Λ n = vaughanTerm0 U n + vaughanTypeIB V n - vaughanTypeIA U V n + vaughanTypeII U V n := by
  classical
  have hn0 : n ≠ 0 := by omega
  let S := divisorPairs n
  let f : ℕ × ℕ → ℝ := fun p => Λ p.1 * (μ p.2 : ℝ)
  -- 1. 4-quadrant inclusion-exclusion on `S`.
  have hie :
      ∑ p ∈ S, f p =
        (∑ p ∈ S.filter (fun p => p.1 ≤ U), f p) +
          (∑ p ∈ S.filter (fun p => p.2 ≤ V), f p) -
          (∑ p ∈ S.filter (fun p => p.1 ≤ U ∧ p.2 ≤ V), f p) +
          (∑ p ∈ S.filter (fun p => U < p.1 ∧ V < p.2), f p) := by
    simp only [sum_filter]
    have hpt : ∀ p ∈ S,
        f p =
          (if p.1 ≤ U then f p else 0) +
            ((if p.2 ≤ V then f p else 0) -
              (if p.1 ≤ U ∧ p.2 ≤ V then f p else 0)) +
            (if U < p.1 ∧ V < p.2 then f p else 0) := by
      intro p _
      by_cases hU : p.1 ≤ U <;> by_cases hV : p.2 ≤ V
      · have hnotU : ¬ (U < p.1) := by omega
        simp [hU, hV, hnotU]
      · have hgtV : V < p.2 := by omega
        have hnotU : ¬ (U < p.1) := by omega
        simp [hU, hV, hgtV, hnotU]
      · have hgtU : U < p.1 := by omega
        have hnotV : ¬ (V < p.2) := by omega
        simp [hU, hV, hgtU, hnotV]
      · have hgtU : U < p.1 := by omega
        have hgtV : V < p.2 := by omega
        simp [hU, hV, hgtU, hgtV]
    rw [sum_congr rfl hpt, sum_add_distrib, sum_add_distrib, sum_sub_distrib]
    ring
  -- 2. Evaluate `m`-fibers: for any `m ∈ n.divisors`, `∑_{p ∈ S, p.1 = m} f p = if m = n then Λ n else 0`.
  have hfiber_m : ∀ m ∈ n.divisors,
      ∑ p ∈ S.filter (fun p => p.1 = m), f p = if m = n then Λ n else 0 := by
    intro m hm
    have hm_dvd : m ∣ n := (Nat.mem_divisors.mp hm).1
    dsimp only [S]
    rw [divisorPairs_fiber_fst hn0 hm, sum_image (fun d₁ _ d₂ _ h => (Prod.mk.inj h).2)]
    dsimp only [f]
    rw [← mul_sum, sum_divisors_moebius_eq_ite (n / m)]
    have hdiv1_iff : n / m = 1 ↔ m = n := by
      constructor
      · intro h1
        have hmul := Nat.mul_div_cancel' hm_dvd
        rw [h1, mul_one] at hmul; exact hmul
      · rintro rfl; exact Nat.div_self hn
    by_cases hmn : m = n
    · subst hmn
      simp [Nat.div_self hn]
    · have hne1 : n / m ≠ 1 := fun h1 => hmn (hdiv1_iff.mp h1)
      simp [hmn, hne1]
  -- Total sum over `S` equals `Λ n`.
  have htot : ∑ p ∈ S, f p = Λ n := by
    have hmaps : ∀ p ∈ S, p.1 ∈ n.divisors := fun p hp =>
      (mem_product.mp (mem_filter.mp hp).1).1
    rw [← sum_fiberwise_of_maps_to hmaps, sum_congr rfl hfiber_m]
    have hn_mem : n ∈ n.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, hn0⟩
    rw [sum_ite_eq' n.divisors n (fun _ => Λ n)]
    simp [hn_mem]
  -- `{p.1 ≤ U}` sum equals `vaughanTerm0 U n`.
  have hterm0 : ∑ p ∈ S.filter (fun p => p.1 ≤ U), f p = vaughanTerm0 U n := by
    let MU := n.divisors.filter (· ≤ U)
    have hmaps : ∀ p ∈ S.filter (fun p => p.1 ≤ U), p.1 ∈ MU := by
      intro p hp
      rcases mem_filter.mp hp with ⟨hpS, hpU⟩
      exact mem_filter.mpr ⟨(mem_product.mp (mem_filter.mp hpS).1).1, hpU⟩
    rw [← sum_fiberwise_of_maps_to hmaps]
    have hsub_fib : ∀ m ∈ MU,
        (S.filter (fun p => p.1 ≤ U)).filter (fun p => p.1 = m) =
          S.filter (fun p => p.1 = m) := by
      intro m hm
      have hmU : m ≤ U := (mem_filter.mp hm).2
      ext p
      simp only [mem_filter]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2 ▸ hmU⟩, h.2⟩⟩
    have hval_fib : ∀ m ∈ MU,
        ∑ p ∈ (S.filter (fun p => p.1 ≤ U)).filter (fun p => p.1 = m), f p =
          if m = n then Λ n else 0 := by
      intro m hm
      rw [hsub_fib m hm, hfiber_m m (mem_filter.mp hm).1]
    rw [sum_congr rfl hval_fib, sum_ite_eq' MU n (fun _ => Λ n)]
    unfold vaughanTerm0
    have hn_div : n ∈ n.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, hn0⟩
    by_cases hnU : n ≤ U
    · have hn_MU : n ∈ MU := mem_filter.mpr ⟨hn_div, hnU⟩
      simp [hnU, hn_MU]
    · have hn_nMU : n ∉ MU := fun h => hnU (mem_filter.mp h).2
      simp [hnU, hn_nMU]
  -- `{p.2 ≤ V}` sum equals `vaughanTypeIB V n`.
  have htermIB : ∑ p ∈ S.filter (fun p => p.2 ≤ V), f p = vaughanTypeIB V n := by
    let DV := n.divisors.filter (· ≤ V)
    have hmaps : ∀ p ∈ S.filter (fun p => p.2 ≤ V), p.2 ∈ DV := by
      intro p hp
      rcases mem_filter.mp hp with ⟨hpS, hpV⟩
      exact mem_filter.mpr ⟨(mem_product.mp (mem_filter.mp hpS).1).2, hpV⟩
    rw [← sum_fiberwise_of_maps_to hmaps]
    unfold vaughanTypeIB
    refine sum_congr rfl fun d hd => ?_
    rcases mem_filter.mp hd with ⟨hd_div, hdV⟩
    have hsub_fib :
        (S.filter (fun p => p.2 ≤ V)).filter (fun p => p.2 = d) =
          S.filter (fun p => p.2 = d) := by
      ext p
      simp only [mem_filter]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2 ▸ hdV⟩, h.2⟩⟩
    rw [hsub_fib]
    dsimp only [S]
    rw [divisorPairs_fiber_snd hn0 hd_div, sum_image (fun m₁ _ m₂ _ h => (Prod.mk.inj h).1)]
    dsimp only [f]
    rw [← sum_mul, ArithmeticFunction.vonMangoldt_sum, mul_comm]
  rw [htot, hterm0, htermIB] at hie
  exact hie

/-! ### 2B. Canonical Vaughan Dirichlet Coefficients & Exponential-Sum Reindexing -/

/-- Vaughan Type I_A Dirichlet coefficient at modulus `c`:
`α_{U, V}(c) = ∑_{m * d = c, m ≤ U, d ≤ V} Λ(m) μ(d)`. -/
def vaughanCoeffIA (U V c : ℕ) : ℝ :=
  ∑ p ∈ c.divisorsAntidiagonal.filter (fun p => p.1 ≤ U ∧ p.2 ≤ V),
    Λ p.1 * (μ p.2 : ℝ)

/-- Vaughan Type II second-factor Dirichlet coefficient at `k`:
`β_V(k) = ∑_{d ∣ k, V < d} μ(d)`. -/
def vaughanCoeffII (V k : ℕ) : ℝ :=
  ∑ d ∈ k.divisors.filter (fun d => V < d), (μ d : ℝ)

/-- **Logarithmic Bound on `vaughanCoeffIA` (Divisor-Free!)**:
because `|μ(d)| ≤ 1` and `∑_{m ∣ c} Λ(m) = log c`, `|vaughanCoeffIA U V c| ≤ Real.log c`
for every `c ≥ 1` (with no `τ(c)` loss). -/
theorem abs_vaughanCoeffIA_le_log (U V : ℕ) {c : ℕ} (hc : 1 ≤ c) :
    |vaughanCoeffIA U V c| ≤ Real.log (c : ℝ) := by
  unfold vaughanCoeffIA
  calc
    |∑ p ∈ c.divisorsAntidiagonal.filter (fun p => p.1 ≤ U ∧ p.2 ≤ V), Λ p.1 * (μ p.2 : ℝ)|
        ≤ ∑ p ∈ c.divisorsAntidiagonal.filter (fun p => p.1 ≤ U ∧ p.2 ≤ V),
            |Λ p.1 * (μ p.2 : ℝ)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ c.divisorsAntidiagonal, |Λ p.1 * (μ p.2 : ℝ)| :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => abs_nonneg _
    _ ≤ ∑ p ∈ c.divisorsAntidiagonal, Λ p.1 := by
          refine sum_le_sum fun p _ => ?_
          rw [abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
          have hm1 : |(μ p.2 : ℝ)| ≤ 1 := by
            have hz := ArithmeticFunction.abs_moebius_le_one (n := p.2)
            exact_mod_cast hz
          exact mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg hm1
    _ = ∑ m ∈ c.divisors, Λ m :=
          Nat.sum_divisorsAntidiagonal (fun m _ => Λ m)
    _ = Real.log (c : ℝ) := by
          have _ := hc
          exact ArithmeticFunction.vonMangoldt_sum

/-- Divisor-count bound on `vaughanCoeffII`: `|vaughanCoeffII V k| ≤ k.divisors.card`. -/
theorem abs_vaughanCoeffII_le_divisors_card (V k : ℕ) :
    |vaughanCoeffII V k| ≤ (k.divisors.card : ℝ) := by
  unfold vaughanCoeffII
  calc
    |∑ d ∈ k.divisors.filter (fun d => V < d), (μ d : ℝ)|
        ≤ ∑ d ∈ k.divisors.filter (fun d => V < d), |(μ d : ℝ)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ k.divisors, (1 : ℝ) := by
          refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            fun _ _ _ => abs_nonneg _).trans (sum_le_sum fun d _ => ?_)
          have hz := ArithmeticFunction.abs_moebius_le_one (n := d)
          exact_mod_cast hz
    _ = (k.divisors.card : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_one]

private lemma vaughanTypeIA_eq_sum_divisors (U V : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    vaughanTypeIA U V n =
      ∑ c ∈ n.divisors.filter (· ≤ U * V), vaughanCoeffIA U V c := by
  classical
  have hn0 : n ≠ 0 := by omega
  unfold vaughanTypeIA vaughanCoeffIA
  let P := (divisorPairs n).filter (fun p => p.1 ≤ U ∧ p.2 ≤ V)
  let C := n.divisors.filter (· ≤ U * V)
  have hmaps : ∀ p ∈ P, p.1 * p.2 ∈ C := by
    intro p hp
    rcases mem_filter.mp hp with ⟨hpD, hpU, hpV⟩
    have hdvd : p.1 * p.2 ∣ n := (mem_divisorPairs_iff hn0).mp hpD
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdvd, hn0⟩, Nat.mul_le_mul hpU hpV⟩
  rw [← sum_fiberwise_of_maps_to hmaps]
  refine sum_congr rfl fun c hc => ?_
  rcases mem_filter.mp hc with ⟨hc_div, _⟩
  have hc_dvd : c ∣ n := (Nat.mem_divisors.mp hc_div).1
  have hc_ne : c ≠ 0 := fun h0 => hn0 (eq_zero_of_zero_dvd (h0 ▸ hc_dvd))
  congr 1
  ext ⟨m, d⟩
  simp only [P, mem_filter, mem_divisorPairs_iff hn0, Nat.mem_divisorsAntidiagonal]
  constructor
  · rintro ⟨⟨_, hmU, hdV⟩, hprod⟩
    exact ⟨⟨hprod, hc_ne⟩, hmU, hdV⟩
  · rintro ⟨⟨hprod, _⟩, hmU, hdV⟩
    exact ⟨⟨hprod.symm ▸ hc_dvd, hmU, hdV⟩, hprod⟩

private lemma vaughanTypeII_eq_sum_divisors (U V : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    vaughanTypeII U V n =
      ∑ m ∈ n.divisors.filter (fun m => U < m),
        Λ m * vaughanCoeffII V (n / m) := by
  classical
  have hn0 : n ≠ 0 := by omega
  unfold vaughanTypeII vaughanCoeffII
  let P := (divisorPairs n).filter (fun p => U < p.1 ∧ V < p.2)
  let M_set := n.divisors.filter (fun m => U < m)
  have hmaps : ∀ p ∈ P, p.1 ∈ M_set := by
    intro p hp
    rcases mem_filter.mp hp with ⟨hpD, hpU, _⟩
    exact mem_filter.mpr ⟨(mem_product.mp (mem_filter.mp hpD).1).1, hpU⟩
  rw [← sum_fiberwise_of_maps_to hmaps]
  refine sum_congr rfl fun m hm => ?_
  rcases mem_filter.mp hm with ⟨hm_div, hmU⟩
  have hfib : P.filter (fun p => p.1 = m) =
      ((n / m).divisors.filter (fun d => V < d)).image (fun d => (m, d)) := by
    have hbase := divisorPairs_fiber_fst hn0 hm_div
    ext ⟨m', d⟩
    simp only [P, mem_filter, mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hpD, _, hdV⟩, hm_eq⟩
      rw [hm_eq] at hpD ⊢
      have hmem : (m, d) ∈ (divisorPairs n).filter (fun p => p.1 = m) :=
        mem_filter.mpr ⟨hpD, rfl⟩
      rw [hbase] at hmem
      rcases mem_image.mp hmem with ⟨d', hd'_div, heq_pair⟩
      have hd'_eq : d' = d := (Prod.mk.inj heq_pair).2
      rw [← hd'_eq]
      exact ⟨d', ⟨hd'_div, hd'_eq ▸ hdV⟩, rfl, rfl⟩
    · rintro ⟨d', ⟨hd'_div, hd'V⟩, h1_eq, h2_eq⟩
      rw [← h1_eq, ← h2_eq]
      have hmem : (m, d') ∈ (n / m).divisors.image (fun d => (m, d)) :=
        mem_image.mpr ⟨d', hd'_div, rfl⟩
      rw [← hbase] at hmem
      exact ⟨⟨(mem_filter.mp hmem).1, hmU, hd'V⟩, rfl⟩
  rw [hfib, sum_image (fun d₁ _ d₂ _ h => (Prod.mk.inj h).2)]
  dsimp only
  rw [← mul_sum]

/-- Universal divisor-sum swap on `[1, L]`:
`∑_{n = 1}^L ∑_{d ∣ n} G(d, n / d) = ∑_{d = 1}^L ∑_{k = 1}^{⌊L / d⌋} G(d, k)`. -/
private lemma sum_Icc_sum_divisors_eq {α : Type*} [AddCommMonoid α] (L : ℕ) (G : ℕ → ℕ → α) :
    ∑ n ∈ Icc 1 L, ∑ d ∈ n.divisors, G d (n / d) =
      ∑ d ∈ Icc 1 L, ∑ k ∈ Icc 1 (L / d), G d k := by
  classical
  rw [sum_sigma', sum_sigma']
  refine sum_bij (fun nd hnd => ⟨nd.2, nd.1 / nd.2⟩) ?_ ?_ ?_ ?_
  · intro ⟨n, d⟩ hnd
    rcases mem_sigma.mp hnd with ⟨hnI, hd_div⟩
    rcases mem_Icc.mp hnI with ⟨hn1, hnL⟩
    have hd_dvd : d ∣ n := (Nat.mem_divisors.mp hd_div).1
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd hn1
    have hd_le_n : d ≤ n := Nat.le_of_dvd hn1 hd_dvd
    have hdn_pos : 1 ≤ n / d := Nat.div_pos hd_le_n hd_pos
    have hdn_le : n / d ≤ L / d := Nat.div_le_div_right hnL
    exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨hd_pos, hd_le_n.trans hnL⟩, mem_Icc.mpr ⟨hdn_pos, hdn_le⟩⟩
  · intro ⟨n₁, d₁⟩ h₁ ⟨n₂, d₂⟩ h₂ heq
    have hd_eq : d₁ = d₂ := (Sigma.mk.inj_iff.mp heq).1
    subst hd_eq
    have hk_eq : n₁ / d₁ = n₂ / d₁ := eq_of_heq (Sigma.mk.inj_iff.mp heq).2
    have hd₁_dvd₁ : d₁ ∣ n₁ := (Nat.mem_divisors.mp (mem_sigma.mp h₁).2).1
    have hd₁_dvd₂ : d₁ ∣ n₂ := (Nat.mem_divisors.mp (mem_sigma.mp h₂).2).1
    have hn_eq : n₁ = n₂ := by
      rw [← Nat.mul_div_cancel' hd₁_dvd₁, hk_eq, Nat.mul_div_cancel' hd₁_dvd₂]
    subst hn_eq; rfl
  · intro ⟨d, k⟩ hdk
    rcases mem_sigma.mp hdk with ⟨hdI, hkI⟩
    rcases mem_Icc.mp hdI with ⟨hd1, _⟩
    rcases mem_Icc.mp hkI with ⟨hk1, hkLd⟩
    have hdk_pos : 1 ≤ d * k := Nat.mul_pos hd1 hk1
    have hdk_le : d * k ≤ L := by
      rw [mul_comm]; exact (Nat.le_div_iff_mul_le hd1).mp hkLd
    refine ⟨⟨d * k, d⟩, mem_sigma.mpr ⟨mem_Icc.mpr ⟨hdk_pos, hdk_le⟩,
      Nat.mem_divisors.mpr ⟨⟨k, rfl⟩, Nat.pos_iff_ne_zero.mp hdk_pos⟩⟩, ?_⟩
    simp [Nat.mul_div_right k hd1]
  · intro ⟨n, d⟩ _
    rfl

/-- **Exact Exponential-Sum Vaughan Identity**:
for all `M X U V r : ℕ`, `expSum M X (fun n => Λ n) r` decomposes identically into
Term 0 (`n ≤ min (X - 1) U`), Type I_B (`d ≤ min (X - 1) V`, weighted by `log k`),
`- Type I_A` (`c ≤ min (X - 1) (U * V)`, multiplying `flatExpSum`), and bilinear Type II
(`m ∈ Ioc U (X - 1)`, `k ∈ Ioc V ((X - 1) / m)`). -/
theorem expSum_vonMangoldt_eq_vaughan_sum (M X U V r : ℕ) :
    expSum M X (fun n => Λ n) r =
      (∑ n ∈ Icc 1 (min (X - 1) U), (Λ n : ℂ) * eChar M ((r : ℤ) * (n : ℤ))) +
        (∑ d ∈ Icc 1 (min (X - 1) V),
          ((μ d : ℝ) : ℂ) *
            ∑ k ∈ Icc 1 ((X - 1) / d),
              (Real.log (k : ℝ) : ℂ) * eChar M (((r * d : ℕ) : ℤ) * (k : ℤ))) -
        (∑ c ∈ Icc 1 (min (X - 1) (U * V)),
          (vaughanCoeffIA U V c : ℂ) * flatExpSum M ((X - 1) / c + 1) ((r * c : ℕ) : ℤ)) +
        (∑ m ∈ Ioc U (X - 1),
          (Λ m : ℂ) *
            ∑ k ∈ Ioc V ((X - 1) / m),
              (vaughanCoeffII V k : ℂ) * eChar M (((r * m : ℕ) : ℤ) * (k : ℤ))) := by
  classical
  set L : ℕ := X - 1
  unfold expSum
  change ∑ n ∈ Icc 1 L, _ = _
  have hpt : ∀ n ∈ Icc 1 L,
      (Λ n : ℂ) * eChar M ((r : ℤ) * (n : ℤ)) =
        (vaughanTerm0 U n : ℂ) * eChar M ((r : ℤ) * (n : ℤ)) +
          ((vaughanTypeIB V n : ℂ) * eChar M ((r : ℤ) * (n : ℤ)) -
            (vaughanTypeIA U V n : ℂ) * eChar M ((r : ℤ) * (n : ℤ))) +
          (vaughanTypeII U V n : ℂ) * eChar M ((r : ℤ) * (n : ℤ)) := by
    intro n hn
    rw [vonMangoldt_eq_vaughan_decomp U V (mem_Icc.mp hn).1]
    push_cast; ring
  rw [sum_congr rfl hpt, sum_add_distrib, sum_add_distrib, sum_sub_distrib]
  -- 1. Term 0:
  have h0 :
      ∑ n ∈ Icc 1 L, (vaughanTerm0 U n : ℂ) * eChar M ((r : ℤ) * (n : ℤ)) =
        ∑ n ∈ Icc 1 (min L U), (Λ n : ℂ) * eChar M ((r : ℤ) * (n : ℤ)) := by
    unfold vaughanTerm0
    have hfilt : (Icc 1 L).filter (· ≤ U) = Icc 1 (min L U) := by
      ext n; simp only [mem_filter, mem_Icc, le_min_iff]; tauto
    rw [← hfilt, sum_filter]
    refine sum_congr rfl fun n _ => ?_
    split_ifs <;> simp
  -- 2. Type I_B:
  have hIB :
      ∑ n ∈ Icc 1 L, (vaughanTypeIB V n : ℂ) * eChar M ((r : ℤ) * (n : ℤ)) =
        ∑ d ∈ Icc 1 (min L V),
          ((μ d : ℝ) : ℂ) *
            ∑ k ∈ Icc 1 (L / d),
              (Real.log (k : ℝ) : ℂ) * eChar M (((r * d : ℕ) : ℤ) * (k : ℤ)) := by
    have hexp : ∀ n ∈ Icc 1 L,
        (vaughanTypeIB V n : ℂ) * eChar M ((r : ℤ) * (n : ℤ)) =
          ∑ d ∈ n.divisors,
            if d ≤ V then
              ((μ d : ℝ) : ℂ) *
                ((Real.log ((n / d : ℕ) : ℝ) : ℂ) *
                  eChar M (((r * d : ℕ) : ℤ) * ((n / d : ℕ) : ℤ)))
            else 0 := by
      intro n _
      unfold vaughanTypeIB
      rw [Complex.ofReal_sum, sum_mul, sum_filter]
      refine sum_congr rfl fun d hd => ?_
      have hd_dvd : d ∣ n := (Nat.mem_divisors.mp hd).1
      have harg : (r : ℤ) * (n : ℤ) = ((r * d : ℕ) : ℤ) * ((n / d : ℕ) : ℤ) := by
        have hnat : r * n = (r * d) * (n / d) := by
          calc
            r * n = r * (d * (n / d)) := by rw [Nat.mul_div_cancel' hd_dvd]
            _ = (r * d) * (n / d) := by ring
        exact_mod_cast hnat
      split_ifs
      · rw [harg]; push_cast; ring
      · simp
    rw [sum_congr rfl hexp,
      sum_Icc_sum_divisors_eq L (fun d k =>
        if d ≤ V then
          ((μ d : ℝ) : ℂ) * ((Real.log (k : ℝ) : ℂ) * eChar M (((r * d : ℕ) : ℤ) * (k : ℤ)))
        else 0)]
    have hfilt : (Icc 1 L).filter (· ≤ V) = Icc 1 (min L V) := by
      ext d; simp only [mem_filter, mem_Icc, le_min_iff]; tauto
    rw [← hfilt, sum_filter]
    refine sum_congr rfl fun d _ => ?_
    split_ifs with hdV
    · rw [← mul_sum]
    · simp
  -- 3. Type I_A:
  have hIA :
      ∑ n ∈ Icc 1 L, (vaughanTypeIA U V n : ℂ) * eChar M ((r : ℤ) * (n : ℤ)) =
        ∑ c ∈ Icc 1 (min L (U * V)),
          (vaughanCoeffIA U V c : ℂ) * flatExpSum M (L / c + 1) ((r * c : ℕ) : ℤ) := by
    have hexp : ∀ n ∈ Icc 1 L,
        (vaughanTypeIA U V n : ℂ) * eChar M ((r : ℤ) * (n : ℤ)) =
          ∑ c ∈ n.divisors,
            if c ≤ U * V then
              (vaughanCoeffIA U V c : ℂ) *
                eChar M (((r * c : ℕ) : ℤ) * ((n / c : ℕ) : ℤ))
            else 0 := by
      intro n hn
      rw [vaughanTypeIA_eq_sum_divisors U V (mem_Icc.mp hn).1,
        Complex.ofReal_sum, sum_mul, sum_filter]
      refine sum_congr rfl fun c hc => ?_
      have hc_dvd : c ∣ n := (Nat.mem_divisors.mp hc).1
      have harg : (r : ℤ) * (n : ℤ) = ((r * c : ℕ) : ℤ) * ((n / c : ℕ) : ℤ) := by
        have hnat : r * n = (r * c) * (n / c) := by
          calc
            r * n = r * (c * (n / c)) := by rw [Nat.mul_div_cancel' hc_dvd]
            _ = (r * c) * (n / c) := by ring
        exact_mod_cast hnat
      split_ifs
      · rw [harg]
      · simp
    rw [sum_congr rfl hexp,
      sum_Icc_sum_divisors_eq L (fun c k =>
        if c ≤ U * V then
          (vaughanCoeffIA U V c : ℂ) * eChar M (((r * c : ℕ) : ℤ) * (k : ℤ))
        else 0)]
    have hfilt : (Icc 1 L).filter (· ≤ U * V) = Icc 1 (min L (U * V)) := by
      ext c; simp only [mem_filter, mem_Icc, le_min_iff]; tauto
    rw [← hfilt, sum_filter]
    refine sum_congr rfl fun c _ => ?_
    split_ifs with hcUV
    · rw [← mul_sum]
      unfold flatExpSum
      rw [Nat.add_sub_cancel]
    · simp
  -- 4. Type II:
  have hII :
      ∑ n ∈ Icc 1 L, (vaughanTypeII U V n : ℂ) * eChar M ((r : ℤ) * (n : ℤ)) =
        ∑ m ∈ Ioc U L,
          (Λ m : ℂ) *
            ∑ k ∈ Ioc V (L / m),
              (vaughanCoeffII V k : ℂ) * eChar M (((r * m : ℕ) : ℤ) * (k : ℤ)) := by
    have hexp : ∀ n ∈ Icc 1 L,
        (vaughanTypeII U V n : ℂ) * eChar M ((r : ℤ) * (n : ℤ)) =
          ∑ m ∈ n.divisors,
            if U < m then
              (Λ m : ℂ) * ((vaughanCoeffII V (n / m) : ℂ) *
                eChar M (((r * m : ℕ) : ℤ) * ((n / m : ℕ) : ℤ)))
            else 0 := by
      intro n hn
      rw [vaughanTypeII_eq_sum_divisors U V (mem_Icc.mp hn).1,
        Complex.ofReal_sum, sum_mul, sum_filter]
      refine sum_congr rfl fun m hm => ?_
      have hm_dvd : m ∣ n := (Nat.mem_divisors.mp hm).1
      have harg : (r : ℤ) * (n : ℤ) = ((r * m : ℕ) : ℤ) * ((n / m : ℕ) : ℤ) := by
        have hnat : r * n = (r * m) * (n / m) := by
          calc
            r * n = r * (m * (n / m)) := by rw [Nat.mul_div_cancel' hm_dvd]
            _ = (r * m) * (n / m) := by ring
        exact_mod_cast hnat
      split_ifs
      · rw [harg]; push_cast; ring
      · simp
    rw [sum_congr rfl hexp,
      sum_Icc_sum_divisors_eq L (fun m k =>
        if U < m then
          (Λ m : ℂ) * ((vaughanCoeffII V k : ℂ) * eChar M (((r * m : ℕ) : ℤ) * (k : ℤ)))
        else 0)]
    have hfilt_m : (Icc 1 L).filter (fun m => U < m) = Ioc U L := by
      ext m; simp only [mem_filter, mem_Icc, mem_Ioc]; omega
    rw [← hfilt_m, sum_filter]
    refine sum_congr rfl fun m _ => ?_
    split_ifs with hmU
    · rw [← mul_sum]
      congr 1
      -- Notice `vaughanCoeffII V k = 0` whenever `k ≤ V`!
      have hfilt_k : (Icc 1 (L / m)).filter (fun k => V < k) = Ioc V (L / m) := by
        ext k; simp only [mem_filter, mem_Icc, mem_Ioc]; omega
      rw [← hfilt_k, sum_filter]
      refine sum_congr rfl fun k hk => ?_
      by_cases hkV : V < k
      · simp [hkV]
      · have h0_coeff : vaughanCoeffII V k = 0 := by
          unfold vaughanCoeffII
          refine sum_eq_zero fun d hd => ?_
          rcases mem_filter.mp hd with ⟨hd_div, hdV⟩
          have hk1 : 1 ≤ k := (mem_Icc.mp hk).1
          have hd_le_k : d ≤ k := Nat.le_of_dvd hk1 (Nat.mem_divisors.mp hd_div).1
          omega
        simp [hkV, h0_coeff]
    · simp
  rw [h0, hIB, hIA, hII]
  ring


/-! ## 3. Vinogradov's Linear & Bilinear Geometric-Series Bounds & Minor-Arc Sup-Norm -/

/-- Minimal signed residue of `z : ℤ` modulo `M` in `(-M / 2, M / 2]`. -/
def symMod (M : ℕ) (z : ℤ) : ℤ :=
  if 2 * (z % (M : ℤ)) ≤ (M : ℤ) then z % (M : ℤ) else z % (M : ℤ) - (M : ℤ)

theorem two_mul_abs_symMod_le {M : ℕ} (hM : 0 < M) (z : ℤ) :
    2 * |symMod M z| ≤ (M : ℤ) := by
  have hMZ : (0 : ℤ) < (M : ℤ) := by exact_mod_cast hM
  have hnn : 0 ≤ z % (M : ℤ) := Int.emod_nonneg z hMZ.ne'
  have hlt : z % (M : ℤ) < (M : ℤ) := Int.emod_lt_of_pos z hMZ
  unfold symMod
  split_ifs with hle
  · rw [abs_of_nonneg hnn]; exact hle
  · rw [abs_of_neg (by omega)]; omega

theorem exists_symMod_add_mul (M : ℕ) (z : ℤ) :
    ∃ m : ℤ, z = symMod M z + m * (M : ℤ) := by
  unfold symMod
  have hdiv := (Int.emod_add_mul_ediv z (M : ℤ)).symm
  split_ifs with hle
  · refine ⟨z / (M : ℤ), ?_⟩; linarith
  · refine ⟨z / (M : ℤ) + 1, ?_⟩; linarith

theorem abs_symMod_neg {M : ℕ} (hM : 0 < M) (z : ℤ) :
    |symMod M (-z)| = |symMod M z| := by
  have hMZ : (0 : ℤ) < (M : ℤ) := by exact_mod_cast hM
  have hu_nn : 0 ≤ z % (M : ℤ) := Int.emod_nonneg z hMZ.ne'
  have hu_lt : z % (M : ℤ) < (M : ℤ) := Int.emod_lt_of_pos z hMZ
  by_cases hu0 : z % (M : ℤ) = 0
  · have hneg0 : (-z) % (M : ℤ) = 0 := by
      have hdvd : (M : ℤ) ∣ z := Int.dvd_of_emod_eq_zero hu0
      exact Int.emod_eq_zero_of_dvd (dvd_neg.mpr hdvd)
    unfold symMod
    rw [hu0, hneg0]
  · have hneg_mod : (-z) % (M : ℤ) = (M : ℤ) - (z % (M : ℤ)) := by
      have hdiv := (Int.emod_add_mul_ediv z (M : ℤ)).symm
      have heq : -z = ((M : ℤ) - (z % (M : ℤ))) + (-(z / (M : ℤ)) - 1) * (M : ℤ) := by
        linarith
      rw [heq, Int.add_mul_emod_self_right,
        Int.emod_eq_of_lt (by omega) (by omega)]
    unfold symMod
    rw [hneg_mod]
    set u : ℤ := z % (M : ℤ)
    split_ifs with c1 c2 c2
    · have heq_u : (M : ℤ) - u = u := by omega
      rw [heq_u]
    · rw [abs_of_nonneg (by omega), abs_of_neg (by omega)]; omega
    · have hsub : (M : ℤ) - u - (M : ℤ) = -u := by ring
      rw [hsub, abs_neg]
    · omega

/-- Canonical capped Vinogradov geometric-series majorant on `ℤ / Mℤ` at height `W : ℝ`:
`min(W, M / (2 |symMod M z|))` (equal to `W` when `symMod M z = 0`). -/
def vinogradovCap (M : ℕ) (W : ℝ) (z : ℤ) : ℝ :=
  if symMod M z = 0 then W else min W ((M : ℝ) / (2 * ((|symMod M z| : ℤ) : ℝ)))

theorem vinogradovCap_nonneg {M : ℕ} (hM : 0 < M) {W : ℝ} (hW : 0 ≤ W) (z : ℤ) :
    0 ≤ vinogradovCap M W z := by
  unfold vinogradovCap
  split_ifs with h0
  · exact hW
  · refine le_min hW ?_
    have hMR : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    have habs : (0 : ℝ) < ((|symMod M z| : ℤ) : ℝ) := by
      exact_mod_cast (abs_pos.mpr h0)
    positivity

theorem vinogradovCap_le (M : ℕ) (W : ℝ) (z : ℤ) :
    vinogradovCap M W z ≤ W := by
  unfold vinogradovCap
  split_ifs with h0
  · exact le_rfl
  · exact min_le_left _ _

theorem vinogradovCap_neg {M : ℕ} (hM : 0 < M) (W : ℝ) (z : ℤ) :
    vinogradovCap M W (-z) = vinogradovCap M W z := by
  unfold vinogradovCap
  have habs := abs_symMod_neg hM z
  have h0_iff : symMod M (-z) = 0 ↔ symMod M z = 0 := by
    rw [← abs_eq_zero, habs, abs_eq_zero]
  by_cases h0 : symMod M z = 0
  · have hn0 : symMod M (-z) = 0 := h0_iff.mpr h0
    simp [h0, hn0]
  · have hn0 : symMod M (-z) ≠ 0 := fun h => h0 (h0_iff.mp h)
    simp [h0, hn0, habs]

/-- Any `flatExpSum M Y z` with `(Y - 1 : ℝ) ≤ W` is bounded by `vinogradovCap M W z`. -/
theorem norm_flatExpSum_le_vinogradovCap {M : ℕ} (hM : 0 < M) (Y : ℕ) {W : ℝ}
    (hYW : ((Y - 1 : ℕ) : ℝ) ≤ W) (z : ℤ) :
    ‖flatExpSum M Y z‖ ≤ vinogradovCap M W z := by
  have hflat_sym : flatExpSum M Y z = flatExpSum M Y (symMod M z) := by
    rcases exists_symMod_add_mul M z with ⟨m, hm⟩
    unfold flatExpSum
    refine sum_congr rfl fun n _ => ?_
    have harg : z * (n : ℤ) = symMod M z * (n : ℤ) + (m * (n : ℤ)) * (M : ℤ) := by
      nth_rw 1 [hm]; ring
    rw [harg, eChar_add_int_mul M hM]
  have htriv : ‖flatExpSum M Y z‖ ≤ W := by
    unfold flatExpSum
    calc
      ‖∑ n ∈ Icc 1 (Y - 1), eChar M (z * (n : ℤ))‖
          ≤ ∑ n ∈ Icc 1 (Y - 1), ‖eChar M (z * (n : ℤ))‖ := norm_sum_le _ _
      _ = ((Y - 1 : ℕ) : ℝ) := by
            simp_rw [norm_eChar]
            rw [sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]; simp
      _ ≤ W := hYW
  unfold vinogradovCap
  split_ifs with h0
  · exact htriv
  · refine le_min htriv ?_
    rw [hflat_sym]
    exact norm_flatExpSum_le hM Y (Int.one_le_abs h0) (two_mul_abs_symMod_le hM z)

/-- Contiguous interval exponential sum `‖∑_{m ∈ Ioc A B} e_M(z m)‖` is bounded by
`vinogradovCap M W z` whenever `(B - A : ℝ) ≤ W`. -/
theorem norm_sum_Ioc_eChar_le_vinogradovCap {M : ℕ} (hM : 0 < M) (A B : ℕ) {W : ℝ}
    (hW : 0 ≤ W) (hBA : ((B - A : ℕ) : ℝ) ≤ W) (z : ℤ) :
    ‖∑ m ∈ Ioc A B, eChar M (z * (m : ℤ))‖ ≤ vinogradovCap M W z := by
  by_cases hlt : A < B
  · have hshift :
        ∑ m ∈ Ioc A B, eChar M (z * (m : ℤ)) =
          eChar M (z * (A : ℤ)) * flatExpSum M (B - A + 1) z := by
      unfold flatExpSum
      rw [Nat.add_sub_cancel, mul_sum]
      refine sum_bij (fun m _ => m - A) ?_ ?_ ?_ ?_
      · intro m hm
        rcases mem_Ioc.mp hm with ⟨hmA, hmB⟩
        exact mem_Icc.mpr ⟨by omega, by omega⟩
      · intro m₁ h₁ m₂ h₂ heq
        have hm₁ := (mem_Ioc.mp h₁).1
        have hm₂ := (mem_Ioc.mp h₂).1
        omega
      · intro u hu
        rcases mem_Icc.mp hu with ⟨hu1, huBA⟩
        exact ⟨A + u, mem_Ioc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro m hm
        have hmA : A ≤ m := le_of_lt (mem_Ioc.mp hm).1
        have harg : z * (m : ℤ) = z * (A : ℤ) + z * ((m - A : ℕ) : ℤ) := by
          have hc : (m : ℤ) = (A : ℤ) + ((m - A : ℕ) : ℤ) := by exact_mod_cast (Nat.add_sub_of_le hmA).symm
          rw [hc]; ring
        rw [harg, eChar_add]
    rw [hshift, norm_mul, norm_eChar, one_mul]
    exact norm_flatExpSum_le_vinogradovCap hM (B - A + 1) (by simpa using hBA) z
  · have hemp : Ioc A B = ∅ := Ioc_eq_empty hlt
    rw [hemp, sum_empty, norm_zero]
    exact vinogradovCap_nonneg hM hW z

/-- **Vinogradov's Single-Period Block Lemma (`q` consecutive steps)**:
under a coprime rational approximation `1 ≤ q ≤ Q`, `q.Coprime a`,
`|((q * r : ℕ) : ℤ) - ((a * M : ℕ) : ℤ)| * (Q : ℤ) < (M : ℤ)`, any block of `q` consecutive
multiples `c₀ + j` (`1 ≤ j ≤ q`) satisfies
`∑_{j = 1}^q vinogradovCap M W (r (c₀ + j)) ≤ 4 * W + q * (1 + log q)`. -/
theorem vinogradov_block_sum_le {M r Q q a : ℕ} (hM : 0 < M)
    (hq1 : 1 ≤ q) (hqQ : q ≤ Q) (hcop : q.Coprime a)
    (happrox : |((q * r : ℕ) : ℤ) - ((a * M : ℕ) : ℤ)| * (Q : ℤ) < (M : ℤ))
    {W : ℝ} (hW : 0 ≤ W) (c₀ : ℕ) :
    ∑ j ∈ Icc 1 q, vinogradovCap M W ((r : ℤ) * ((c₀ + j : ℕ) : ℤ)) ≤
      4 * W + (q : ℝ) * (1 + Real.log (q : ℝ)) := by
  classical
  have hMZ : (0 : ℤ) < (M : ℤ) := by exact_mod_cast hM
  have hqR_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  set δ : ℤ := ((q * r : ℕ) : ℤ) - ((a * M : ℕ) : ℤ)
  have hδq : |δ| * (q : ℤ) < (M : ℤ) := by
    have hle : |δ| * (q : ℤ) ≤ |δ| * (Q : ℤ) :=
      Int.mul_le_mul_of_nonneg_left (by exact_mod_cast hqQ) (abs_nonneg δ)
    linarith
  set z₀ : ℤ := ((r : ℤ) * (c₀ : ℤ)) % (M : ℤ)
  set qc₀ : ℤ := ((r : ℤ) * (c₀ : ℤ)) / (M : ℤ)
  have hrc₀ : (r : ℤ) * (c₀ : ℤ) = z₀ + qc₀ * (M : ℤ) := by
    have h1 := (Int.emod_add_mul_ediv ((r : ℤ) * (c₀ : ℤ)) (M : ℤ)).symm
    dsimp only [z₀, qc₀]; linarith
  -- Choose `m_j` so `(r : ℤ) * (c₀ + j) = k_j + m_j * M` where `k_j = symMod M (r * (c₀ + j))`.
  let k : ℕ → ℤ := fun j => symMod M ((r : ℤ) * ((c₀ + j : ℕ) : ℤ))
  let m_quot : ℕ → ℤ := fun j =>
    let w := (r : ℤ) * ((c₀ + j : ℕ) : ℤ)
    if 2 * (w % (M : ℤ)) ≤ (M : ℤ) then w / (M : ℤ) else w / (M : ℤ) + 1
  have hkm : ∀ j : ℕ, (r : ℤ) * ((c₀ + j : ℕ) : ℤ) = k j + m_quot j * (M : ℤ) := by
    intro j
    set w : ℤ := (r : ℤ) * ((c₀ + j : ℕ) : ℤ)
    have hdiv := (Int.emod_add_mul_ediv w (M : ℤ)).symm
    dsimp only [k, m_quot, symMod]
    change w = (if 2 * (w % (M : ℤ)) ≤ (M : ℤ) then w % (M : ℤ) else w % (M : ℤ) - (M : ℤ)) +
      (if 2 * (w % (M : ℤ)) ≤ (M : ℤ) then w / (M : ℤ) else w / (M : ℤ) + 1) * (M : ℤ)
    split_ifs <;> linarith
  let t : ℕ → ℤ := fun j => (j : ℤ) * (a : ℤ) + (q : ℤ) * (qc₀ - m_quot j)
  set Z₀ : ℤ := (q : ℤ) * z₀
  set s₀ : ℤ := Z₀ / (M : ℤ)
  set r₀ : ℤ := Z₀ % (M : ℤ)
  have hr₀_nn : 0 ≤ r₀ := Int.emod_nonneg Z₀ hMZ.ne'
  have hr₀_lt : r₀ < (M : ℤ) := Int.emod_lt_of_pos Z₀ hMZ
  let n_idx : ℕ → ℤ := fun j => s₀ + t j
  have hqk_eq : ∀ j : ℕ, (q : ℤ) * k j = n_idx j * (M : ℤ) + r₀ + (j : ℤ) * δ := by
    intro j
    have hZ₀ : Z₀ = r₀ + (M : ℤ) * s₀ := (Int.emod_add_mul_ediv Z₀ (M : ℤ)).symm
    have hqr : (q : ℤ) * (r : ℤ) = (a : ℤ) * (M : ℤ) + δ := by
      dsimp only [δ]; push_cast; ring
    have h1 := congrArg (fun x : ℤ => (q : ℤ) * x) (hkm j)
    have hlhs : (q : ℤ) * ((r : ℤ) * ((c₀ + j : ℕ) : ℤ)) =
        (q : ℤ) * ((r : ℤ) * (c₀ : ℤ)) + (j : ℤ) * ((q : ℤ) * (r : ℤ)) := by
      push_cast; ring
    rw [hlhs, hrc₀, hqr] at h1
    dsimp only [n_idx, t, Z₀] at hZ₀ ⊢
    linarith
  -- Injectivity of `n_idx` on `Icc 1 q`: `t j ≡ j * a (mod q)` and `q.Coprime a`.
  have hinj_n : Set.InjOn n_idx (Icc 1 q : Set ℕ) := by
    intro j₁ hj₁ j₂ hj₂ heq
    rcases mem_Icc.mp (mem_coe.mp hj₁) with ⟨hj₁_lo, hj₁_hi⟩
    rcases mem_Icc.mp (mem_coe.mp hj₂) with ⟨hj₂_lo, hj₂_hi⟩
    wlog hle : j₁ ≤ j₂ generalizing j₁ j₂
    · exact (this hj₂ hj₁ heq.symm hj₂_lo hj₂_hi hj₁_lo hj₁_hi (by omega)).symm
    have ht_eq : t j₁ = t j₂ := by dsimp only [n_idx] at heq; linarith
    have hmod_t : ∀ j : ℕ, t j % (q : ℤ) = (((j * a) % q : ℕ) : ℤ) := by
      intro j
      dsimp only [t]
      rw [mul_comm (q : ℤ) _, Int.add_mul_emod_self_right]
      exact_mod_cast rfl
    have hmod_nat : (j₁ * a) % q = (j₂ * a) % q := by
      have hz : (((j₁ * a) % q : ℕ) : ℤ) = (((j₂ * a) % q : ℕ) : ℤ) := by
        rw [← hmod_t j₁, ht_eq, hmod_t j₂]
      exact_mod_cast hz
    have hdvd_diff : q ∣ (j₂ - j₁) * a := by
      have hm1 := Nat.div_add_mod (j₁ * a) q
      have hm2 := Nat.div_add_mod (j₂ * a) q
      have hdiv_le : (j₁ * a) / q ≤ (j₂ * a) / q :=
        Nat.div_le_div_right (Nat.mul_le_mul_right a hle)
      have hsub : j₂ * a - j₁ * a = (j₂ - j₁) * a := (Nat.mul_sub_right_distrib j₂ j₁ a).symm
      refine ⟨(j₂ * a) / q - (j₁ * a) / q, ?_⟩
      rw [← hsub, Nat.mul_sub_left_distrib]
      omega
    have hq_dvd_sub : q ∣ (j₂ - j₁) := hcop.dvd_of_dvd_mul_right hdvd_diff
    by_cases hje : j₁ = j₂
    · exact hje
    · have hge : q ≤ j₂ - j₁ := Nat.le_of_dvd (by omega) hq_dvd_sub
      omega
  -- Partition `Icc 1 q` into `S_mid` (`-2 ≤ n_idx j ≤ 1`), `S_hi` (`2 ≤ n_idx j`), `S_lo` (`n_idx j ≤ -3`).
  let S_mid := (Icc 1 q).filter (fun j => -2 ≤ n_idx j ∧ n_idx j ≤ 1)
  let S_hi := (Icc 1 q).filter (fun j => 2 ≤ n_idx j)
  let S_lo := (Icc 1 q).filter (fun j => n_idx j ≤ -3)
  have hcover_S : Icc 1 q ⊆ S_mid ∪ (S_hi ∪ S_lo) := by
    intro j hj
    simp only [S_mid, S_hi, S_lo, mem_union, mem_filter]
    by_cases h2 : 2 ≤ n_idx j
    · exact Or.inr (Or.inl ⟨hj, h2⟩)
    · by_cases hm3 : n_idx j ≤ -3
      · exact Or.inr (Or.inr ⟨hj, hm3⟩)
      · exact Or.inl ⟨hj, by omega, by omega⟩
  -- 1. `S_mid` has at most 4 elements (`Icc (-2 : ℤ) 1`), contributing `≤ 4 * W`.
  have hmid_le :
      ∑ j ∈ S_mid, vinogradovCap M W ((r : ℤ) * ((c₀ + j : ℕ) : ℤ)) ≤ 4 * W := by
    have hcard4 : S_mid.card ≤ 4 := by
      have himg : S_mid.image n_idx ⊆ Icc (-2 : ℤ) 1 := by
        intro z hz
        rcases mem_image.mp hz with ⟨j, hj, rfl⟩
        exact mem_Icc.mpr (mem_filter.mp hj).2
      have hinj_mid : Set.InjOn n_idx (S_mid : Set ℕ) :=
        hinj_n.mono (coe_subset.mpr (filter_subset _ _))
      have hc := card_le_card himg
      rw [card_image_of_injOn hinj_mid, Int.card_Icc] at hc
      omega
    calc
      ∑ j ∈ S_mid, vinogradovCap M W ((r : ℤ) * ((c₀ + j : ℕ) : ℤ))
          ≤ ∑ _j ∈ S_mid, W := sum_le_sum fun j _ => vinogradovCap_le _ _ _
      _ = (S_mid.card : ℝ) * W := by rw [sum_const, nsmul_eq_mul]
      _ ≤ 4 * W := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard4) hW
  -- 2. `S_hi` (`2 ≤ n_idx j`): map `j ↦ (n_idx j - 1).toNat ∈ Icc 1 q`.
  let mapHi : ℕ → ℕ := fun j => (n_idx j - 1).toNat
  have hhi_le :
      ∑ j ∈ S_hi, vinogradovCap M W ((r : ℤ) * ((c₀ + j : ℕ) : ℤ)) ≤
        ((q : ℝ) / 2) * (1 + Real.log (q : ℝ)) := by
    have hhi_prop : ∀ j ∈ S_hi,
        mapHi j ∈ Icc 1 q ∧
          vinogradovCap M W ((r : ℤ) * ((c₀ + j : ℕ) : ℤ)) ≤
            ((q : ℝ) / 2) * ((mapHi j : ℝ)⁻¹) := by
      intro j hj
      rcases mem_filter.mp hj with ⟨hjI, hn2⟩
      rcases mem_Icc.mp hjI with ⟨hj1, hjq⟩
      have hjδ_abs : |(j : ℤ) * δ| < (M : ℤ) := by
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg j)]
        have h1 : (j : ℤ) * |δ| ≤ (q : ℤ) * |δ| :=
          Int.mul_le_mul_of_nonneg_right (by exact_mod_cast hjq) (abs_nonneg δ)
        linarith
      have hjδ_lo : -(M : ℤ) < (j : ℤ) * δ := (abs_lt.mp hjδ_abs).1
      have hqk_gt : (n_idx j - 1) * (M : ℤ) < (q : ℤ) * k j := by
        rw [hqk_eq j]; linarith
      have hnm1_pos : (1 : ℤ) ≤ n_idx j - 1 := by omega
      have hqk_pos : (0 : ℤ) < (q : ℤ) * k j :=
        lt_of_lt_of_le (Int.mul_pos (by omega) hMZ) hqk_gt.le
      have hkj_pos : 0 < k j := by
        by_contra hnp
        have : (q : ℤ) * k j ≤ 0 :=
          Int.mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg q) (by omega)
        omega
      have hkj_abs : |k j| = k j := abs_of_pos hkj_pos
      have h2k : 2 * |k j| ≤ (M : ℤ) := two_mul_abs_symMod_le hM _
      have hnm1_le_q : n_idx j - 1 ≤ (q : ℤ) := by
        have h1 : 2 * ((n_idx j - 1) * (M : ℤ)) < 2 * ((q : ℤ) * |k j|) := by
          rw [hkj_abs]; linarith
        have h2 : 2 * ((q : ℤ) * |k j|) ≤ (q : ℤ) * (M : ℤ) := by
          have hm := Int.mul_le_mul_of_nonneg_left h2k (Nat.cast_nonneg q)
          linarith
        have h3 : (2 * (n_idx j - 1)) * (M : ℤ) < (q : ℤ) * (M : ℤ) := by linarith
        have h4 : 2 * (n_idx j - 1) < (q : ℤ) :=
          lt_of_mul_lt_mul_right h3 hMZ.le
        omega
      have hmap_cast : ((mapHi j : ℕ) : ℤ) = n_idx j - 1 := by
        dsimp [mapHi]; exact Int.toNat_of_nonneg (by omega)
      have hmap_Icc : mapHi j ∈ Icc 1 q := by
        rw [mem_Icc]
        rw [← hmap_cast] at hnm1_pos hnm1_le_q
        exact ⟨by exact_mod_cast hnm1_pos, by exact_mod_cast hnm1_le_q⟩
      refine ⟨hmap_Icc, ?_⟩
      unfold vinogradovCap
      change (if k j = 0 then _ else _) ≤ _
      simp only [hkj_pos.ne', ↓reduceIte]
      refine (min_le_right _ _).trans ?_
      have hR_ineq : ((mapHi j : ℕ) : ℝ) * (M : ℝ) ≤ (q : ℝ) * ((|k j| : ℤ) : ℝ) := by
        have hz : ((mapHi j : ℕ) : ℤ) * (M : ℤ) ≤ (q : ℤ) * |k j| := by
          rw [hmap_cast, hkj_abs]; exact hqk_gt.le
        exact_mod_cast hz
      have hmapR_pos : (0 : ℝ) < (mapHi j : ℝ) := by exact_mod_cast (mem_Icc.mp hmap_Icc).1
      have hkR_pos : (0 : ℝ) < ((|k j| : ℤ) : ℝ) := by exact_mod_cast (hkj_abs.symm ▸ hkj_pos)
      rw [show ((q : ℝ) / 2) * (mapHi j : ℝ)⁻¹ = (q : ℝ) / (2 * (mapHi j : ℝ)) by ring]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    have hinj_hi : Set.InjOn mapHi (S_hi : Set ℕ) := by
      intro j₁ h₁ j₂ h₂ heq
      have hn1 : 2 ≤ n_idx j₁ := (mem_filter.mp (mem_coe.mp h₁)).2
      have hn2 : 2 ≤ n_idx j₂ := (mem_filter.mp (mem_coe.mp h₂)).2
      have hc := congrArg (fun u : ℕ => (u : ℤ)) heq
      dsimp only [mapHi] at hc
      rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)] at hc
      exact hinj_n (coe_subset.mpr (filter_subset _ _) h₁)
        (coe_subset.mpr (filter_subset _ _) h₂) (by omega)
    calc
      ∑ j ∈ S_hi, vinogradovCap M W ((r : ℤ) * ((c₀ + j : ℕ) : ℤ))
          ≤ ∑ j ∈ S_hi, ((q : ℝ) / 2) * ((mapHi j : ℝ)⁻¹) :=
            sum_le_sum fun j hj => (hhi_prop j hj).2
      _ = ((q : ℝ) / 2) * ∑ u ∈ S_hi.image mapHi, (u : ℝ)⁻¹ := by
            rw [sum_image hinj_hi, ← mul_sum]
      _ ≤ ((q : ℝ) / 2) * ∑ u ∈ Icc 1 q, (u : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_left
              (sum_le_sum_of_subset_of_nonneg
                (fun u hu => by rcases mem_image.mp hu with ⟨j, hj, rfl⟩; exact (hhi_prop j hj).1)
                fun _ _ _ => by positivity)
              (by positivity)
      _ ≤ ((q : ℝ) / 2) * (1 + Real.log (q : ℝ)) :=
            mul_le_mul_of_nonneg_left (sum_inv_le_log q hq1) (by positivity)
  -- 3. `S_lo` (`n_idx j ≤ -3`): map `j ↦ (-n_idx j - 2).toNat ∈ Icc 1 q`.
  let mapLo : ℕ → ℕ := fun j => (-n_idx j - 2).toNat
  have hlo_le :
      ∑ j ∈ S_lo, vinogradovCap M W ((r : ℤ) * ((c₀ + j : ℕ) : ℤ)) ≤
        ((q : ℝ) / 2) * (1 + Real.log (q : ℝ)) := by
    have hlo_prop : ∀ j ∈ S_lo,
        mapLo j ∈ Icc 1 q ∧
          vinogradovCap M W ((r : ℤ) * ((c₀ + j : ℕ) : ℤ)) ≤
            ((q : ℝ) / 2) * ((mapLo j : ℝ)⁻¹) := by
      intro j hj
      rcases mem_filter.mp hj with ⟨hjI, hnm3⟩
      rcases mem_Icc.mp hjI with ⟨hj1, hjq⟩
      have hjδ_abs : |(j : ℤ) * δ| < (M : ℤ) := by
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg j)]
        have h1 : (j : ℤ) * |δ| ≤ (q : ℤ) * |δ| :=
          Int.mul_le_mul_of_nonneg_right (by exact_mod_cast hjq) (abs_nonneg δ)
        linarith
      have hjδ_hi : (j : ℤ) * δ < (M : ℤ) := (abs_lt.mp hjδ_abs).2
      have hqk_lt : (q : ℤ) * k j < (n_idx j + 2) * (M : ℤ) := by
        rw [hqk_eq j]; linarith
      have hneg_pos : (1 : ℤ) ≤ -n_idx j - 2 := by omega
      have hqk_neg : (q : ℤ) * k j < 0 := by
        have h1 : (n_idx j + 2) * (M : ℤ) ≤ -(1 : ℤ) * (M : ℤ) :=
          Int.mul_le_mul_of_nonneg_right (by omega) hMZ.le
        linarith
      have hkj_neg : k j < 0 := by
        by_contra hnn
        have : (0 : ℤ) ≤ (q : ℤ) * k j :=
          Int.mul_nonneg (Nat.cast_nonneg q) (by omega)
        omega
      have hkj_abs : |k j| = -k j := abs_of_neg hkj_neg
      have hqk_abs_gt : (-n_idx j - 2) * (M : ℤ) < (q : ℤ) * |k j| := by
        rw [hkj_abs]; linarith
      have h2k : 2 * |k j| ≤ (M : ℤ) := two_mul_abs_symMod_le hM _
      have hneg_le_q : -n_idx j - 2 ≤ (q : ℤ) := by
        have h1 : 2 * ((-n_idx j - 2) * (M : ℤ)) < 2 * ((q : ℤ) * |k j|) := by linarith
        have h2 : 2 * ((q : ℤ) * |k j|) ≤ (q : ℤ) * (M : ℤ) := by
          have hm := Int.mul_le_mul_of_nonneg_left h2k (Nat.cast_nonneg q)
          linarith
        have h3 : (2 * (-n_idx j - 2)) * (M : ℤ) < (q : ℤ) * (M : ℤ) := by linarith
        have h4 : 2 * (-n_idx j - 2) < (q : ℤ) :=
          lt_of_mul_lt_mul_right h3 hMZ.le
        omega
      have hmap_cast : ((mapLo j : ℕ) : ℤ) = -n_idx j - 2 := by
        dsimp [mapLo]; exact Int.toNat_of_nonneg (by omega)
      have hmap_Icc : mapLo j ∈ Icc 1 q := by
        rw [mem_Icc]
        rw [← hmap_cast] at hneg_pos hneg_le_q
        exact ⟨by exact_mod_cast hneg_pos, by exact_mod_cast hneg_le_q⟩
      refine ⟨hmap_Icc, ?_⟩
      unfold vinogradovCap
      change (if k j = 0 then _ else _) ≤ _
      simp only [hkj_neg.ne, ↓reduceIte]
      refine (min_le_right _ _).trans ?_
      have hR_ineq : ((mapLo j : ℕ) : ℝ) * (M : ℝ) ≤ (q : ℝ) * ((|k j| : ℤ) : ℝ) := by
        have hz : ((mapLo j : ℕ) : ℤ) * (M : ℤ) ≤ (q : ℤ) * |k j| := by
          rw [hmap_cast]; exact hqk_abs_gt.le
        exact_mod_cast hz
      have hmapR_pos : (0 : ℝ) < (mapLo j : ℝ) := by exact_mod_cast (mem_Icc.mp hmap_Icc).1
      have hkR_pos : (0 : ℝ) < ((|k j| : ℤ) : ℝ) := by
        have hposZ : (0 : ℤ) < |k j| := by rw [hkj_abs]; omega
        exact_mod_cast hposZ
      rw [show ((q : ℝ) / 2) * (mapLo j : ℝ)⁻¹ = (q : ℝ) / (2 * (mapLo j : ℝ)) by ring]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    have hinj_lo : Set.InjOn mapLo (S_lo : Set ℕ) := by
      intro j₁ h₁ j₂ h₂ heq
      have hn1 : n_idx j₁ ≤ -3 := (mem_filter.mp (mem_coe.mp h₁)).2
      have hn2 : n_idx j₂ ≤ -3 := (mem_filter.mp (mem_coe.mp h₂)).2
      have hc := congrArg (fun u : ℕ => (u : ℤ)) heq
      dsimp only [mapLo] at hc
      rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)] at hc
      exact hinj_n (coe_subset.mpr (filter_subset _ _) h₁)
        (coe_subset.mpr (filter_subset _ _) h₂) (by omega)
    calc
      ∑ j ∈ S_lo, vinogradovCap M W ((r : ℤ) * ((c₀ + j : ℕ) : ℤ))
          ≤ ∑ j ∈ S_lo, ((q : ℝ) / 2) * ((mapLo j : ℝ)⁻¹) :=
            sum_le_sum fun j hj => (hlo_prop j hj).2
      _ = ((q : ℝ) / 2) * ∑ u ∈ S_lo.image mapLo, (u : ℝ)⁻¹ := by
            rw [sum_image hinj_lo, ← mul_sum]
      _ ≤ ((q : ℝ) / 2) * ∑ u ∈ Icc 1 q, (u : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_left
              (sum_le_sum_of_subset_of_nonneg
                (fun u hu => by rcases mem_image.mp hu with ⟨j, hj, rfl⟩; exact (hlo_prop j hj).1)
                fun _ _ _ => by positivity)
              (by positivity)
      _ ≤ ((q : ℝ) / 2) * (1 + Real.log (q : ℝ)) :=
            mul_le_mul_of_nonneg_left (sum_inv_le_log q hq1) (by positivity)
  have hdisj_hi_lo : Disjoint S_hi S_lo := by
    rw [disjoint_left]
    intro j h1 h2
    have a1 := (mem_filter.mp h1).2
    have a2 := (mem_filter.mp h2).2
    omega
  have hdisj_mid : Disjoint S_mid (S_hi ∪ S_lo) := by
    rw [disjoint_left]
    intro j h1 h2
    have a1 := (mem_filter.mp h1).2
    rcases mem_union.mp h2 with h2' | h2'
    · have a2 := (mem_filter.mp h2').2; omega
    · have a2 := (mem_filter.mp h2').2; omega
  calc
    ∑ j ∈ Icc 1 q, vinogradovCap M W ((r : ℤ) * ((c₀ + j : ℕ) : ℤ))
        ≤ ∑ j ∈ S_mid ∪ (S_hi ∪ S_lo), vinogradovCap M W ((r : ℤ) * ((c₀ + j : ℕ) : ℤ)) :=
          sum_le_sum_of_subset_of_nonneg hcover_S fun _ _ _ => vinogradovCap_nonneg hM hW _
    _ = (∑ j ∈ S_mid, vinogradovCap M W ((r : ℤ) * ((c₀ + j : ℕ) : ℤ))) +
          ((∑ j ∈ S_hi, vinogradovCap M W ((r : ℤ) * ((c₀ + j : ℕ) : ℤ))) +
            (∑ j ∈ S_lo, vinogradovCap M W ((r : ℤ) * ((c₀ + j : ℕ) : ℤ)))) := by
          rw [sum_union hdisj_mid, sum_union hdisj_hi_lo]
    _ ≤ 4 * W + (q : ℝ) * (1 + Real.log (q : ℝ)) := by linarith

/-- **Vinogradov's Contiguous Interval Sum Bound**:
partitioning `Ioc C₀ C₁` into at most `(C₁ - C₀) / q + 1` consecutive blocks of length `q` gives
`∑_{c ∈ Ioc C₀ C₁} vinogradovCap M W (r c) ≤ ((C₁ - C₀) / q + 1) * (4 * W + q * (1 + log q))`. -/
theorem vinogradov_interval_sum_le {M r Q q a : ℕ} (hM : 0 < M)
    (hq1 : 1 ≤ q) (hqQ : q ≤ Q) (hcop : q.Coprime a)
    (happrox : |((q * r : ℕ) : ℤ) - ((a * M : ℕ) : ℤ)| * (Q : ℤ) < (M : ℤ))
    {W : ℝ} (hW : 0 ≤ W) (C₀ C₁ : ℕ) :
    ∑ c ∈ Ioc C₀ C₁, vinogradovCap M W ((r : ℤ) * (c : ℤ)) ≤
      (((C₁ - C₀) / q + 1 : ℕ) : ℝ) * (4 * W + (q : ℝ) * (1 + Real.log (q : ℝ))) := by
  classical
  let B : ℕ := (C₁ - C₀) / q + 1
  let block (b : ℕ) : Finset ℕ := (Icc 1 q).image (fun j => C₀ + b * q + j)
  have hsub : Ioc C₀ C₁ ⊆ (range B).biUnion block := by
    intro c hc
    rcases mem_Ioc.mp hc with ⟨hc₀, hc₁⟩
    set u : ℕ := c - C₀ - 1
    have hu_lt : u < C₁ - C₀ := by omega
    set b : ℕ := u / q
    set j : ℕ := u % q + 1
    have hb_lt : b < B := by
      dsimp [b, B]
      have hle : u / q ≤ (C₁ - C₀) / q := Nat.div_le_div_right (le_of_lt hu_lt)
      omega
    have hj_Icc : j ∈ Icc 1 q := by
      dsimp [j]
      have hlt : u % q < q := Nat.mod_lt u hq1
      exact mem_Icc.mpr ⟨by omega, by omega⟩
    have hc_eq : C₀ + b * q + j = c := by
      have hdiv : b * q + u % q = u := by rw [mul_comm b q]; exact Nat.div_add_mod u q
      dsimp only [j, u] at hdiv ⊢
      omega
    exact mem_biUnion.mpr ⟨b, mem_range.mpr hb_lt, mem_image.mpr ⟨j, hj_Icc, hc_eq⟩⟩
  have hdisj_blocks : (range B : Set ℕ).PairwiseDisjoint block := by
    intro b₁ _ b₂ _ hne
    change Disjoint _ _
    rw [disjoint_left]
    intro c hc₁ hc₂
    rcases mem_image.mp hc₁ with ⟨j₁, hj₁, rfl⟩
    rcases mem_image.mp hc₂ with ⟨j₂, hj₂, heq⟩
    rcases mem_Icc.mp hj₁ with ⟨hj₁_1, hj₁_q⟩
    rcases mem_Icc.mp hj₂ with ⟨hj₂_1, hj₂_q⟩
    have hdiv₁ : (b₁ * q + (j₁ - 1)) / q = b₁ := by
      rw [mul_comm b₁ q, Nat.mul_add_div hq1, Nat.div_eq_of_lt (by omega), add_zero]
    have hdiv₂ : (b₂ * q + (j₂ - 1)) / q = b₂ := by
      rw [mul_comm b₂ q, Nat.mul_add_div hq1, Nat.div_eq_of_lt (by omega), add_zero]
    have harg_eq : b₁ * q + (j₁ - 1) = b₂ * q + (j₂ - 1) := by omega
    exact hne (by rw [← hdiv₁, harg_eq, hdiv₂])
  calc
    ∑ c ∈ Ioc C₀ C₁, vinogradovCap M W ((r : ℤ) * (c : ℤ))
        ≤ ∑ c ∈ (range B).biUnion block, vinogradovCap M W ((r : ℤ) * (c : ℤ)) :=
          sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => vinogradovCap_nonneg hM hW _
    _ = ∑ b ∈ range B, ∑ c ∈ block b, vinogradovCap M W ((r : ℤ) * (c : ℤ)) :=
          sum_biUnion hdisj_blocks
    _ ≤ ∑ _b ∈ range B, (4 * W + (q : ℝ) * (1 + Real.log (q : ℝ))) := by
          refine sum_le_sum fun b _ => ?_
          dsimp [block]
          have hinj : Set.InjOn (fun j => C₀ + b * q + j) (Icc 1 q : Set ℕ) :=
            fun _ _ _ _ h => by dsimp only at h; omega
          rw [sum_image hinj]
          exact vinogradov_block_sum_le hM hq1 hqQ hcop happrox hW (C₀ + b * q)
    _ = ((B : ℕ) : ℝ) * (4 * W + (q : ℝ) * (1 + Real.log (q : ℝ))) := by
          rw [sum_const, card_range, nsmul_eq_mul]

/-- **Vinogradov's Initial-Segment Zero-Peak Lemma (`1 ≤ c ≤ min (q - 1) (Q / 2)`)**:
because `1 ≤ c < q` and `q.Coprime a` force `c * a ≢ 0 (mod q)` while `2 * c ≤ Q` forces
`2 * |c * δ| < M`, no integer multiple of `M` is hit on `1 ≤ c ≤ min (q - 1) (Q / 2)`, giving
`∑_{c = 1}^{min C (min (q - 1) (Q / 2))} vinogradovCap M W (r c) ≤ 2 * q * (1 + log q)` with
**zero `W` term**. -/
theorem vinogradov_initial_segment_sum_le {M r Q q a : ℕ} (hM : 0 < M)
    (hq1 : 1 ≤ q) (_hqQ : q ≤ Q) (hcop : q.Coprime a)
    (happrox : |((q * r : ℕ) : ℤ) - ((a * M : ℕ) : ℤ)| * (Q : ℤ) < (M : ℤ))
    (W : ℝ) (C : ℕ) :
    ∑ c ∈ Icc 1 (min C (min (q - 1) (Q / 2))), vinogradovCap M W ((r : ℤ) * (c : ℤ)) ≤
      2 * (q : ℝ) * (1 + Real.log (q : ℝ)) := by
  classical
  have hMZ : (0 : ℤ) < (M : ℤ) := by exact_mod_cast hM
  set δ : ℤ := ((q * r : ℕ) : ℤ) - ((a * M : ℕ) : ℤ)
  let I_init := Icc 1 (min C (min (q - 1) (Q / 2)))
  let k : ℕ → ℤ := fun c => symMod M ((r : ℤ) * (c : ℤ))
  let m_quot : ℕ → ℤ := fun c =>
    let w := (r : ℤ) * (c : ℤ)
    if 2 * (w % (M : ℤ)) ≤ (M : ℤ) then w / (M : ℤ) else w / (M : ℤ) + 1
  have hkm : ∀ c : ℕ, (r : ℤ) * (c : ℤ) = k c + m_quot c * (M : ℤ) := by
    intro c
    set w : ℤ := (r : ℤ) * (c : ℤ)
    have hdiv := (Int.emod_add_mul_ediv w (M : ℤ)).symm
    dsimp only [k, m_quot, symMod]
    change w = (if 2 * (w % (M : ℤ)) ≤ (M : ℤ) then w % (M : ℤ) else w % (M : ℤ) - (M : ℤ)) +
      (if 2 * (w % (M : ℤ)) ≤ (M : ℤ) then w / (M : ℤ) else w / (M : ℤ) + 1) * (M : ℤ)
    split_ifs <;> linarith
  let t : ℕ → ℤ := fun c => (c : ℤ) * (a : ℤ) - (q : ℤ) * m_quot c
  have hqk_eq : ∀ c : ℕ, (q : ℤ) * k c = t c * (M : ℤ) + (c : ℤ) * δ := by
    intro c
    have hqr : (q : ℤ) * (r : ℤ) = (a : ℤ) * (M : ℤ) + δ := by
      dsimp only [δ]; push_cast; ring
    have h1 := congrArg (fun x : ℤ => (q : ℤ) * x) (hkm c)
    have hlhs : (q : ℤ) * ((r : ℤ) * (c : ℤ)) = (c : ℤ) * ((q : ℤ) * (r : ℤ)) := by ring
    rw [hlhs, hqr] at h1
    dsimp only [t]
    linarith
  have hinj_t : Set.InjOn t (I_init : Set ℕ) := by
    intro c₁ hc₁ c₂ hc₂ heq
    rcases mem_Icc.mp (mem_coe.mp hc₁) with ⟨hc₁_lo, hc₁_hi⟩
    rcases mem_Icc.mp (mem_coe.mp hc₂) with ⟨hc₂_lo, hc₂_hi⟩
    have hc₁_lt : c₁ < q := by
      have : c₁ ≤ q - 1 := le_trans hc₁_hi (le_trans (min_le_right _ _) (min_le_left _ _))
      omega
    have hc₂_lt : c₂ < q := by
      have : c₂ ≤ q - 1 := le_trans hc₂_hi (le_trans (min_le_right _ _) (min_le_left _ _))
      omega
    have hmod_t : ∀ c : ℕ, t c % (q : ℤ) = (((c * a) % q : ℕ) : ℤ) := by
      intro c
      dsimp only [t]
      have hrew : (c : ℤ) * (a : ℤ) - (q : ℤ) * m_quot c =
          (c : ℤ) * (a : ℤ) + (-m_quot c) * (q : ℤ) := by ring
      rw [hrew, Int.add_mul_emod_self_right]
      exact_mod_cast rfl
    have hmod_nat : (c₁ * a) % q = (c₂ * a) % q := by
      have hz : (((c₁ * a) % q : ℕ) : ℤ) = (((c₂ * a) % q : ℕ) : ℤ) := by
        rw [← hmod_t c₁, heq, hmod_t c₂]
      exact_mod_cast hz
    wlog hle : c₁ ≤ c₂ generalizing c₁ c₂
    · exact (this hc₂ hc₁ heq.symm hc₂_lo hc₂_hi hc₁_lo hc₁_hi hc₂_lt hc₁_lt hmod_nat.symm (by omega)).symm
    have hdvd_diff : q ∣ (c₂ - c₁) * a := by
      have hm1 := Nat.div_add_mod (c₁ * a) q
      have hm2 := Nat.div_add_mod (c₂ * a) q
      have hdiv_le : (c₁ * a) / q ≤ (c₂ * a) / q :=
        Nat.div_le_div_right (Nat.mul_le_mul_right a hle)
      have hsub : c₂ * a - c₁ * a = (c₂ - c₁) * a := (Nat.mul_sub_right_distrib c₂ c₁ a).symm
      refine ⟨(c₂ * a) / q - (c₁ * a) / q, ?_⟩
      rw [← hsub, Nat.mul_sub_left_distrib]
      omega
    have hq_dvd_sub : q ∣ (c₂ - c₁) := hcop.dvd_of_dvd_mul_right hdvd_diff
    by_cases hce : c₁ = c₂
    · exact hce
    · have hge : q ≤ c₂ - c₁ := Nat.le_of_dvd (by omega) hq_dvd_sub
      omega
  -- For every `c ∈ I_init`, `1 ≤ |t c| ≤ q` and `vinogradovCap M W (r * c) ≤ q / |t c|`.
  have hpt_init : ∀ c ∈ I_init,
      (|t c|).toNat ∈ Icc 1 q ∧
        vinogradovCap M W ((r : ℤ) * (c : ℤ)) ≤ (q : ℝ) * ((((|t c|).toNat : ℕ) : ℝ)⁻¹) := by
    intro c hc
    rcases mem_Icc.mp hc with ⟨hc1, hc_hi⟩
    have hc_qm1 : c ≤ q - 1 := le_trans hc_hi (le_trans (min_le_right _ _) (min_le_left _ _))
    have hc_Q2 : c ≤ Q / 2 := le_trans hc_hi (le_trans (min_le_right _ _) (min_le_right _ _))
    have hc_lt_q : c < q := by omega
    have h2c_le_Q : 2 * c ≤ Q := by omega
    -- `t c ≠ 0` because `q ∣ t c` would force `q ∣ c * a`, hence `q ∣ c`.
    have htc_ne : t c ≠ 0 := by
      intro ht0
      have hdvdZ : (q : ℤ) ∣ (c : ℤ) * (a : ℤ) := ⟨m_quot c, by dsimp [t] at ht0; linarith⟩
      have hdvdN : q ∣ c * a := by exact_mod_cast hdvdZ
      have hdvd_c : q ∣ c := hcop.dvd_of_dvd_mul_right hdvdN
      have : q ≤ c := Nat.le_of_dvd hc1 hdvd_c
      omega
    have htc_abs1 : (1 : ℤ) ≤ |t c| := Int.one_le_abs htc_ne
    -- `2 * |(c : ℤ) * δ| < (M : ℤ)`.
    have h2cδ : 2 * |(c : ℤ) * δ| < (M : ℤ) := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg c)]
      have h1 : (2 * (c : ℤ)) * |δ| ≤ (Q : ℤ) * |δ| :=
        Int.mul_le_mul_of_nonneg_right (by exact_mod_cast h2c_le_Q) (abs_nonneg δ)
      linarith
    -- Triangle inequality on `(q : ℤ) * k c = t c * M + c * δ`.
    have htri_lo : |t c| * (M : ℤ) - |(c : ℤ) * δ| ≤ (q : ℤ) * |k c| := by
      have h1 : |t c * (M : ℤ)| ≤ |(q : ℤ) * k c| + |-(c : ℤ) * δ| := by
        have heq : t c * (M : ℤ) = (q : ℤ) * k c + (-(c : ℤ) * δ) := by
          linarith [hqk_eq c]
        nth_rw 1 [heq]
        exact abs_add_le _ _
      have h1' : |t c| * (M : ℤ) ≤ (q : ℤ) * |k c| + |(c : ℤ) * δ| := by
        have hlhs : |t c * (M : ℤ)| = |t c| * (M : ℤ) := by rw [abs_mul, abs_of_pos hMZ]
        have hrhs1 : |(q : ℤ) * k c| = (q : ℤ) * |k c| := by
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg q)]
        have hrhs2 : |-(c : ℤ) * δ| = |(c : ℤ) * δ| := by
          rw [show -(c : ℤ) * δ = -((c : ℤ) * δ) by ring, abs_neg]
        linarith
      linarith
    have h2qk_gt : |t c| * (M : ℤ) < 2 * (q : ℤ) * |k c| := by
      have h1 : (2 * |t c| - 1) * (M : ℤ) < 2 * ((q : ℤ) * |k c|) := by linarith
      have h2 : |t c| * (M : ℤ) ≤ (2 * |t c| - 1) * (M : ℤ) :=
        Int.mul_le_mul_of_nonneg_right (by omega) hMZ.le
      linarith
    have hkc_ne : k c ≠ 0 := by
      intro hk0
      rw [hk0, abs_zero, mul_zero] at h2qk_gt
      have : (0 : ℤ) < |t c| * (M : ℤ) := Int.mul_pos htc_abs1 hMZ
      omega
    have h2k_le : 2 * |k c| ≤ (M : ℤ) := two_mul_abs_symMod_le hM _
    have htc_le_q : |t c| ≤ (q : ℤ) := by
      have h1 : |t c| * (M : ℤ) < (q : ℤ) * (M : ℤ) := by
        have hm := Int.mul_le_mul_of_nonneg_left h2k_le (Nat.cast_nonneg q)
        linarith
      exact le_of_lt (lt_of_mul_lt_mul_right h1 hMZ.le)
    have htoNat_cast : (((|t c|).toNat : ℕ) : ℤ) = |t c| :=
      Int.toNat_of_nonneg (abs_nonneg _)
    have hmem_Icc : (|t c|).toNat ∈ Icc 1 q := by
      rw [mem_Icc]
      rw [← htoNat_cast] at htc_abs1 htc_le_q
      exact ⟨by exact_mod_cast htc_abs1, by exact_mod_cast htc_le_q⟩
    refine ⟨hmem_Icc, ?_⟩
    unfold vinogradovCap
    change (if k c = 0 then _ else _) ≤ _
    simp only [hkc_ne, ↓reduceIte]
    refine (min_le_right _ _).trans ?_
    have hR_ineq : (((|t c|).toNat : ℕ) : ℝ) * (M : ℝ) ≤ 2 * (q : ℝ) * ((|k c| : ℤ) : ℝ) := by
      have hz : (((|t c|).toNat : ℕ) : ℤ) * (M : ℤ) ≤ 2 * (q : ℤ) * |k c| := by
        rw [htoNat_cast]; exact h2qk_gt.le
      exact_mod_cast hz
    have huR_pos : (0 : ℝ) < (((|t c|).toNat : ℕ) : ℝ) := by
      exact_mod_cast (mem_Icc.mp hmem_Icc).1
    have hkR_pos : (0 : ℝ) < ((|k c| : ℤ) : ℝ) := by
      exact_mod_cast (Int.one_le_abs hkc_ne)
    rw [show (q : ℝ) * ((((|t c|).toNat : ℕ) : ℝ)⁻¹) =
        (q : ℝ) / (((|t c|).toNat : ℕ) : ℝ) by ring]
    rw [div_le_div_iff₀ (by positivity) huR_pos]
    linarith
  -- Split `I_init` into `t c > 0` and `t c < 0`, each mapping injectively into `Icc 1 q`.
  let I_pos := I_init.filter (fun c => 0 < t c)
  let I_neg := I_init.filter (fun c => ¬ (0 < t c))
  rw [← sum_filter_add_sum_filter_not I_init (fun c => 0 < t c)]
  have hinj_pos : Set.InjOn (fun c => (|t c|).toNat) (I_pos : Set ℕ) := by
    intro c₁ h₁ c₂ h₂ heq
    have hp₁ : 0 < t c₁ := (mem_filter.mp (mem_coe.mp h₁)).2
    have hp₂ : 0 < t c₂ := (mem_filter.mp (mem_coe.mp h₂)).2
    have hc := congrArg (fun u : ℕ => (u : ℤ)) heq
    dsimp only at hc
    rw [Int.toNat_of_nonneg (abs_nonneg _), Int.toNat_of_nonneg (abs_nonneg _),
      abs_of_pos hp₁, abs_of_pos hp₂] at hc
    exact hinj_t (coe_subset.mpr (filter_subset _ _) h₁)
      (coe_subset.mpr (filter_subset _ _) h₂) hc
  have hinj_neg : Set.InjOn (fun c => (|t c|).toNat) (I_neg : Set ℕ) := by
    intro c₁ h₁ c₂ h₂ heq
    have hn₁ : t c₁ ≤ 0 := not_lt.mp (mem_filter.mp (mem_coe.mp h₁)).2
    have hn₂ : t c₂ ≤ 0 := not_lt.mp (mem_filter.mp (mem_coe.mp h₂)).2
    have hc := congrArg (fun u : ℕ => (u : ℤ)) heq
    dsimp only at hc
    rw [Int.toNat_of_nonneg (abs_nonneg _), Int.toNat_of_nonneg (abs_nonneg _),
      abs_of_nonpos hn₁, abs_of_nonpos hn₂] at hc
    exact hinj_t (coe_subset.mpr (filter_subset _ _) h₁)
      (coe_subset.mpr (filter_subset _ _) h₂) (by omega)
  have hpos_sum :
      ∑ c ∈ I_pos, vinogradovCap M W ((r : ℤ) * (c : ℤ)) ≤
        (q : ℝ) * (1 + Real.log (q : ℝ)) := by
    calc
      ∑ c ∈ I_pos, vinogradovCap M W ((r : ℤ) * (c : ℤ))
          ≤ ∑ c ∈ I_pos, (q : ℝ) * ((((|t c|).toNat : ℕ) : ℝ)⁻¹) :=
            sum_le_sum fun c hc => (hpt_init c (mem_filter.mp hc).1).2
      _ = (q : ℝ) * ∑ u ∈ I_pos.image (fun c => (|t c|).toNat), (u : ℝ)⁻¹ := by
            rw [sum_image hinj_pos, ← mul_sum]
      _ ≤ (q : ℝ) * ∑ u ∈ Icc 1 q, (u : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_left
              (sum_le_sum_of_subset_of_nonneg
                (fun u hu => by
                  rcases mem_image.mp hu with ⟨c, hc, rfl⟩
                  exact (hpt_init c (mem_filter.mp hc).1).1)
                fun _ _ _ => by positivity)
              (Nat.cast_nonneg q)
      _ ≤ (q : ℝ) * (1 + Real.log (q : ℝ)) :=
            mul_le_mul_of_nonneg_left (sum_inv_le_log q hq1) (Nat.cast_nonneg q)
  have hneg_sum :
      ∑ c ∈ I_neg, vinogradovCap M W ((r : ℤ) * (c : ℤ)) ≤
        (q : ℝ) * (1 + Real.log (q : ℝ)) := by
    calc
      ∑ c ∈ I_neg, vinogradovCap M W ((r : ℤ) * (c : ℤ))
          ≤ ∑ c ∈ I_neg, (q : ℝ) * ((((|t c|).toNat : ℕ) : ℝ)⁻¹) :=
            sum_le_sum fun c hc => (hpt_init c (mem_filter.mp hc).1).2
      _ = (q : ℝ) * ∑ u ∈ I_neg.image (fun c => (|t c|).toNat), (u : ℝ)⁻¹ := by
            rw [sum_image hinj_neg, ← mul_sum]
      _ ≤ (q : ℝ) * ∑ u ∈ Icc 1 q, (u : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_left
              (sum_le_sum_of_subset_of_nonneg
                (fun u hu => by
                  rcases mem_image.mp hu with ⟨c, hc, rfl⟩
                  exact (hpt_init c (mem_filter.mp hc).1).1)
                fun _ _ _ => by positivity)
              (Nat.cast_nonneg q)
      _ ≤ (q : ℝ) * (1 + Real.log (q : ℝ)) :=
            mul_le_mul_of_nonneg_left (sum_inv_le_log q hq1) (Nat.cast_nonneg q)
  change (∑ c ∈ I_pos, _) + (∑ c ∈ I_neg, _) ≤ _
  linarith

/-- **Discrete Abel Log-Telescoping Inequality for Type I_B**:
writing `log k = ∑_{j = 1}^{k - 1} (log(j + 1) - log j)` and swapping `(k, j)` proves
`‖∑_{k = 1}^K (log k) e_M(s k)‖ ≤ Real.log K * vinogradovCap M K s` for all `K : ℕ`. -/
theorem norm_sum_Icc_log_mul_eChar_le {M : ℕ} (hM : 0 < M) (K : ℕ) (s : ℤ) :
    ‖∑ k ∈ Icc 1 K, (Real.log (k : ℝ) : ℂ) * eChar M (s * (k : ℤ))‖ ≤
      Real.log (K : ℝ) * vinogradovCap M (K : ℝ) s := by
  by_cases hK1 : K ≤ 1
  · have hcases : K = 0 ∨ K = 1 := by omega
    rcases hcases with rfl | rfl
    · simp
    · simp
  · have hK2 : 2 ≤ K := by omega
    -- Pointwise telescoping `Real.log k = ∑ j ∈ Icc 1 (k - 1), (Real.log (j + 1) - Real.log j)` for `1 ≤ k`.
    have hlog_tele : ∀ m : ℕ,
        ∑ j ∈ Icc 1 m, (Real.log ((j + 1 : ℕ) : ℝ) - Real.log (j : ℝ)) =
          Real.log ((m + 1 : ℕ) : ℝ) := by
      intro m
      induction m with
      | zero => simp
      | succ u ih =>
        have hIcc : Icc 1 (u + 1) = insert (u + 1) (Icc 1 u) := by
          ext x; simp only [mem_Icc, mem_insert]; omega
        rw [hIcc, sum_insert (by simp [mem_Icc]), ih]
        ring
    have hswap :
        ∑ k ∈ Icc 1 K, (Real.log (k : ℝ) : ℂ) * eChar M (s * (k : ℤ)) =
          ∑ j ∈ Icc 1 (K - 1),
            ((Real.log ((j + 1 : ℕ) : ℝ) - Real.log (j : ℝ) : ℝ) : ℂ) *
              ∑ k ∈ Ioc j K, eChar M (s * (k : ℤ)) := by
      have hpt : ∀ k ∈ Icc 1 K,
          (Real.log (k : ℝ) : ℂ) * eChar M (s * (k : ℤ)) =
            ∑ j ∈ Icc 1 (K - 1),
              if j < k then
                ((Real.log ((j + 1 : ℕ) : ℝ) - Real.log (j : ℝ) : ℝ) : ℂ) *
                  eChar M (s * (k : ℤ))
              else 0 := by
        intro k hk
        rcases mem_Icc.mp hk with ⟨hk1, hkK⟩
        have hfilt : (Icc 1 (K - 1)).filter (· < k) = Icc 1 (k - 1) := by
          ext j; simp only [mem_filter, mem_Icc]; omega
        rw [← sum_filter, hfilt, ← sum_mul, ← Complex.ofReal_sum, hlog_tele (k - 1)]
        have hk_sub : k - 1 + 1 = k := by omega
        rw [hk_sub]
      rw [sum_congr rfl hpt, sum_comm]
      refine sum_congr rfl fun j _ => ?_
      have hfilt : (Icc 1 K).filter (fun k => j < k) = Ioc j K := by
        ext k; simp only [mem_filter, mem_Icc, mem_Ioc]; omega
      rw [← sum_filter, hfilt, ← mul_sum]
    rw [hswap]
    calc
      ‖∑ j ∈ Icc 1 (K - 1),
          ((Real.log ((j + 1 : ℕ) : ℝ) - Real.log (j : ℝ) : ℝ) : ℂ) *
            ∑ k ∈ Ioc j K, eChar M (s * (k : ℤ))‖
          ≤ ∑ j ∈ Icc 1 (K - 1),
              ‖((Real.log ((j + 1 : ℕ) : ℝ) - Real.log (j : ℝ) : ℝ) : ℂ) *
                ∑ k ∈ Ioc j K, eChar M (s * (k : ℤ))‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Icc 1 (K - 1),
            (Real.log ((j + 1 : ℕ) : ℝ) - Real.log (j : ℝ)) *
              vinogradovCap M (K : ℝ) s := by
            refine sum_le_sum fun j hj => ?_
            rcases mem_Icc.mp hj with ⟨hj1, _⟩
            have hdiff_nn : 0 ≤ Real.log ((j + 1 : ℕ) : ℝ) - Real.log (j : ℝ) := by
              have hjR_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj1
              have hjR_le : (j : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : j ≤ j + 1)
              have hle := Real.log_le_log hjR_pos hjR_le
              linarith
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hdiff_nn]
            exact mul_le_mul_of_nonneg_left
              (norm_sum_Ioc_eChar_le_vinogradovCap hM j K (Nat.cast_nonneg K)
                (by exact_mod_cast (Nat.sub_le K j)) s)
              hdiff_nn
      _ = Real.log (K : ℝ) * vinogradovCap M (K : ℝ) s := by
            rw [← sum_mul, hlog_tele (K - 1)]
            have hK_sub : K - 1 + 1 = K := by omega
            rw [hK_sub]


theorem vinogradovCap_mono (M : ℕ) {W₁ W₂ : ℝ} (hW : W₁ ≤ W₂) (z : ℤ) :
    vinogradovCap M W₁ z ≤ vinogradovCap M W₂ z := by
  unfold vinogradovCap
  split_ifs with h0
  · exact hW
  · exact min_le_min_right _ hW

/-- **Vinogradov's Hyperbolic Sum Bound (`∑_{c = 1}^C vinogradovCap M (X / c) (r c)`)**:
combining `vinogradov_initial_segment_sum_le` on `1 ≤ c ≤ min (q - 1) (Q / 2)` with dyadic shells
`Nat.log 2 c = j` on the tail proves that for all `0 < M`, `1 ≤ q ≤ Q`, `q.Coprime a`,
`|((q * r : ℕ) : ℤ) - ((a * M : ℕ) : ℤ)| * (Q : ℤ) < (M : ℤ)`, and `X C : ℕ`:
`∑_{c = 1}^C vinogradovCap M (X / c) (r c) ≤
  (log₂ C + 5) * (4 X / q) + 32 X / Q + (2 C + (log₂ C + 3) * q) * (1 + log q)`. -/
theorem vinogradov_hyperbolic_sum_le {M r Q q a : ℕ} (hM : 0 < M)
    (hq1 : 1 ≤ q) (hqQ : q ≤ Q) (hcop : q.Coprime a)
    (happrox : |((q * r : ℕ) : ℤ) - ((a * M : ℕ) : ℤ)| * (Q : ℤ) < (M : ℤ))
    (X C : ℕ) :
    ∑ c ∈ Icc 1 C, vinogradovCap M ((X : ℝ) / (c : ℝ)) ((r : ℤ) * (c : ℤ)) ≤
      ((Nat.log 2 C + 5 : ℕ) : ℝ) * (4 * (X : ℝ) / (q : ℝ)) +
        32 * (X : ℝ) / (Q : ℝ) +
        (2 * (C : ℝ) + ((Nat.log 2 C + 3 : ℕ) : ℝ) * (q : ℝ)) *
          (1 + Real.log (q : ℝ)) := by
  classical
  have hqR_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have hQR_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by omega) (hq1.trans hqQ))
  have hlogq_nn : 0 ≤ 1 + Real.log (q : ℝ) := by
    have : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq1)
    linarith
  by_cases hC0 : C = 0
  · subst hC0
    simp only [Icc_eq_empty (by decide : ¬ (1 ≤ 0)), sum_empty]
    positivity
  · have hC1 : 1 ≤ C := Nat.pos_of_ne_zero hC0
    set c_cut : ℕ := min (q - 1) (Q / 2)
    have hpart_Icc : Icc 1 C = Icc 1 (min C c_cut) ∪ Ioc c_cut C := by
      ext c; simp only [mem_Icc, mem_union, mem_Ioc, le_min_iff]; omega
    have hdisj_cut : Disjoint (Icc 1 (min C c_cut)) (Ioc c_cut C) := by
      rw [disjoint_left]
      intro c h1 h2
      have a1 := (mem_Icc.mp h1).2
      have a2 := (mem_Ioc.mp h2).1
      have : c ≤ c_cut := le_trans a1 (min_le_right _ _)
      omega
    rw [hpart_Icc, sum_union hdisj_cut]
    -- Part 1 (`c ≤ min C c_cut`): `X / c ≤ X`, apply `vinogradov_initial_segment_sum_le`.
    have hpart1 :
        ∑ c ∈ Icc 1 (min C c_cut), vinogradovCap M ((X : ℝ) / (c : ℝ)) ((r : ℤ) * (c : ℤ)) ≤
          2 * (q : ℝ) * (1 + Real.log (q : ℝ)) := by
      calc
        ∑ c ∈ Icc 1 (min C c_cut), vinogradovCap M ((X : ℝ) / (c : ℝ)) ((r : ℤ) * (c : ℤ))
            ≤ ∑ c ∈ Icc 1 (min C c_cut), vinogradovCap M (X : ℝ) ((r : ℤ) * (c : ℤ)) := by
              refine sum_le_sum fun c hc => vinogradovCap_mono M ?_ _
              have hc1 : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast (mem_Icc.mp hc).1
              exact div_le_self (Nat.cast_nonneg X) hc1
        _ ≤ 2 * (q : ℝ) * (1 + Real.log (q : ℝ)) :=
              vinogradov_initial_segment_sum_le hM hq1 hqQ hcop happrox (X : ℝ) C
    -- Part 2 (`c ∈ Ioc c_cut C`): partition into dyadic shells `j = Nat.log 2 c ∈ range (Nat.log 2 C + 1)`.
    let K_log : ℕ := Nat.log 2 C
    have hmaps_j : ∀ c ∈ Ioc c_cut C, Nat.log 2 c ∈ range (K_log + 1) := by
      intro c hc
      have hc_le : c ≤ C := (mem_Ioc.mp hc).2
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right hc_le))
    rw [← sum_fiberwise_of_maps_to hmaps_j]
    set j₀ : ℕ := Nat.log 2 (c_cut + 1)
    -- Every `j` satisfies the shell bound (with indicator `j₀ ≤ j` for the `4 X / 2^j` term!).
    have hshell : ∀ j ∈ range (K_log + 1),
        ∑ c ∈ (Ioc c_cut C).filter (fun c => Nat.log 2 c = j),
          vinogradovCap M ((X : ℝ) / (c : ℝ)) ((r : ℤ) * (c : ℤ)) ≤
        4 * (X : ℝ) / (q : ℝ) +
          (if j₀ ≤ j then 4 * (X : ℝ) * ((1 / 2 : ℝ) ^ j) else 0) +
          ((2 : ℝ) ^ j + (q : ℝ)) * (1 + Real.log (q : ℝ)) := by
      intro j _
      let F_j := (Ioc c_cut C).filter (fun c => Nat.log 2 c = j)
      by_cases hne : F_j.Nonempty
      · obtain ⟨c_star, hc_star⟩ := hne
        rcases mem_filter.mp hc_star with ⟨hc_star_I, hlog_star⟩
        have hc_star_ge : c_cut + 1 ≤ c_star := (mem_Ioc.mp hc_star_I).1
        have hj₀_le : j₀ ≤ j := by
          rw [← hlog_star]
          exact Nat.log_mono_right hc_star_ge
        simp only [hj₀_le, ↓reduceIte]
        -- `F_j ⊆ Ioc (2^j - 1) (2^(j + 1) - 1)` and `X / c ≤ X / 2^j` on `F_j`.
        let A_j : ℕ := 2 ^ j - 1
        let B_j : ℕ := 2 ^ (j + 1) - 1
        have hFj_sub : F_j ⊆ Ioc A_j B_j := by
          intro c hc
          rcases mem_filter.mp hc with ⟨hcI, hlog_c⟩
          have hc_pos : c ≠ 0 := by have := (mem_Ioc.mp hcI).1; omega
          have hlo : 2 ^ j ≤ c := by rw [← hlog_c]; exact Nat.pow_log_le_self 2 hc_pos
          have hhi : c < 2 ^ (j + 1) := by
            rw [← hlog_c]; exact Nat.lt_pow_succ_log_self (by decide : 1 < 2) c
          have hpow_pos : 1 ≤ 2 ^ j := Nat.pow_pos (by decide)
          exact mem_Ioc.mpr ⟨by dsimp [A_j]; omega, by dsimp [B_j]; omega⟩
        have hlen_j : B_j - A_j = 2 ^ j := by
          dsimp [A_j, B_j]
          have hp1 : 1 ≤ 2 ^ j := Nat.pow_pos (by decide)
          have hp2 : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ]; ring
          omega
        set W_j : ℝ := (X : ℝ) * ((1 / 2 : ℝ) ^ j)
        have hWj_nn : 0 ≤ W_j := by dsimp [W_j]; positivity
        have hcap_le : ∀ c ∈ F_j,
            vinogradovCap M ((X : ℝ) / (c : ℝ)) ((r : ℤ) * (c : ℤ)) ≤
              vinogradovCap M W_j ((r : ℤ) * (c : ℤ)) := by
          intro c hc
          refine vinogradovCap_mono M ?_ _
          rcases mem_filter.mp hc with ⟨hcI, hlog_c⟩
          have hc_pos : c ≠ 0 := by have := (mem_Ioc.mp hcI).1; omega
          have hlo : (2 : ℝ) ^ j ≤ (c : ℝ) := by
            have hn : 2 ^ j ≤ c := by rw [← hlog_c]; exact Nat.pow_log_le_self 2 hc_pos
            exact_mod_cast hn
          have hpowR_pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
          have hdiv : (X : ℝ) / (c : ℝ) ≤ (X : ℝ) / ((2 : ℝ) ^ j) :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg X) hpowR_pos hlo
          have heq_W : (X : ℝ) / ((2 : ℝ) ^ j) = W_j := by
            dsimp [W_j]; rw [one_div, inv_pow, div_eq_mul_inv]
          linarith
        have hdiv_le : (((B_j - A_j) / q + 1 : ℕ) : ℝ) ≤ ((2 : ℝ) ^ j) / (q : ℝ) + 1 := by
          rw [hlen_j]
          have h1 : (((2 ^ j) / q : ℕ) : ℝ) * (q : ℝ) ≤ (2 : ℝ) ^ j := by
            have hn : ((2 ^ j) / q) * q ≤ 2 ^ j := Nat.div_mul_le_self (2 ^ j) q
            have hc : ((((2 ^ j) / q) * q : ℕ) : ℝ) ≤ ((2 ^ j : ℕ) : ℝ) := by exact_mod_cast hn
            simpa [Nat.cast_mul, Nat.cast_pow] using hc
          have h2 : (((2 ^ j) / q : ℕ) : ℝ) ≤ ((2 : ℝ) ^ j) / (q : ℝ) :=
            (le_div_iff₀ hqR_pos).mpr h1
          push_cast; linarith
        calc
          ∑ c ∈ F_j, vinogradovCap M ((X : ℝ) / (c : ℝ)) ((r : ℤ) * (c : ℤ))
              ≤ ∑ c ∈ F_j, vinogradovCap M W_j ((r : ℤ) * (c : ℤ)) :=
                sum_le_sum hcap_le
          _ ≤ ∑ c ∈ Ioc A_j B_j, vinogradovCap M W_j ((r : ℤ) * (c : ℤ)) :=
                sum_le_sum_of_subset_of_nonneg hFj_sub fun _ _ _ => vinogradovCap_nonneg hM hWj_nn _
          _ ≤ (((B_j - A_j) / q + 1 : ℕ) : ℝ) * (4 * W_j + (q : ℝ) * (1 + Real.log (q : ℝ))) :=
                vinogradov_interval_sum_le hM hq1 hqQ hcop happrox hWj_nn A_j B_j
          _ ≤ (((2 : ℝ) ^ j) / (q : ℝ) + 1) * (4 * W_j + (q : ℝ) * (1 + Real.log (q : ℝ))) :=
                mul_le_mul_of_nonneg_right hdiv_le (by positivity)
          _ = 4 * (X : ℝ) / (q : ℝ) + 4 * (X : ℝ) * ((1 / 2 : ℝ) ^ j) +
                ((2 : ℝ) ^ j + (q : ℝ)) * (1 + Real.log (q : ℝ)) := by
                dsimp [W_j]
                have hcancel : ((2 : ℝ) ^ j) * ((1 / 2 : ℝ) ^ j) = 1 := by
                  rw [← mul_pow]; norm_num
                calc
                  (((2 : ℝ) ^ j) / (q : ℝ) + 1) *
                      (4 * ((X : ℝ) * ((1 / 2 : ℝ) ^ j)) + (q : ℝ) * (1 + Real.log (q : ℝ)))
                      = (4 * (X : ℝ) / (q : ℝ)) * (((2 : ℝ) ^ j) * ((1 / 2 : ℝ) ^ j)) +
                          4 * (X : ℝ) * ((1 / 2 : ℝ) ^ j) +
                          (((2 : ℝ) ^ j) / (q : ℝ)) * (q : ℝ) * (1 + Real.log (q : ℝ)) +
                          (q : ℝ) * (1 + Real.log (q : ℝ)) := by ring
                  _ = 4 * (X : ℝ) / (q : ℝ) + 4 * (X : ℝ) * ((1 / 2 : ℝ) ^ j) +
                        ((2 : ℝ) ^ j + (q : ℝ)) * (1 + Real.log (q : ℝ)) := by
                        rw [hcancel, mul_one, div_mul_cancel₀ _ hqR_pos.ne']; ring
      · have hemp : F_j = ∅ := not_nonempty_iff_eq_empty.mp hne
        change ∑ c ∈ F_j, _ ≤ _
        rw [hemp, sum_empty]
        split_ifs <;> positivity
    -- Sum the shell bounds across `j ∈ range (K_log + 1)`.
    have hgeom_pow2 : ∑ j ∈ range (K_log + 1), ((2 : ℝ) ^ j) ≤ 2 * (C : ℝ) := by
      have hident : ∀ m : ℕ, ∑ j ∈ range m, ((2 : ℝ) ^ j) = (2 : ℝ) ^ m - 1 := by
        intro m
        induction m with
        | zero => simp
        | succ u ih => rw [sum_range_succ, ih, pow_succ]; ring
      rw [hident (K_log + 1), pow_succ]
      have hpow_le : (2 : ℝ) ^ K_log ≤ (C : ℝ) := by
        have hn : 2 ^ K_log ≤ C := Nat.pow_log_le_self 2 hC0
        exact_mod_cast hn
      linarith
    have hgeom_half :
        ∑ j ∈ range (K_log + 1), (if j₀ ≤ j then 4 * (X : ℝ) * ((1 / 2 : ℝ) ^ j) else 0) ≤
          16 * (X : ℝ) / (q : ℝ) + 32 * (X : ℝ) / (Q : ℝ) := by
      -- Bound `(1 / 2)^j₀ ≤ 2 / q + 4 / Q` using `c_cut + 1 < 2^(j₀ + 1)`.
      have hj₀_bound : ((1 / 2 : ℝ) ^ j₀) ≤ 2 / (q : ℝ) + 4 / (Q : ℝ) := by
        have hlt_pow : c_cut + 1 < 2 ^ (j₀ + 1) :=
          Nat.lt_pow_succ_log_self (by decide : 1 < 2) (c_cut + 1)
        have hle_pow : ((c_cut + 1 : ℕ) : ℝ) ≤ 2 * ((2 : ℝ) ^ j₀) := by
          have hn : c_cut + 1 ≤ 2 * 2 ^ j₀ := by rw [pow_succ] at hlt_pow; omega
          exact_mod_cast hn
        have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ j₀ := by positivity
        have hinv_eq : ((1 / 2 : ℝ) ^ j₀) = 1 / ((2 : ℝ) ^ j₀) := by
          rw [one_div, inv_pow, one_div]
        rw [hinv_eq]
        rcases le_total (q - 1) (Q / 2) with hcase | hcase
        · have hcc : c_cut + 1 = q := by dsimp [c_cut]; rw [min_eq_left hcase]; omega
          rw [hcc] at hle_pow
          have h1 : 1 / ((2 : ℝ) ^ j₀) ≤ 2 / (q : ℝ) :=
            (div_le_div_iff₀ hpow_pos hqR_pos).mpr (by linarith)
          have h2 : (0 : ℝ) ≤ 4 / (Q : ℝ) := by positivity
          linarith
        · have hcc : c_cut = Q / 2 := min_eq_right hcase
          have hQ_le : Q ≤ 2 * (c_cut + 1) := by rw [hcc]; omega
          have hQR_le : (Q : ℝ) ≤ 4 * ((2 : ℝ) ^ j₀) := by
            have hc : (Q : ℝ) ≤ 2 * ((c_cut + 1 : ℕ) : ℝ) := by exact_mod_cast hQ_le
            linarith
          have h1 : 1 / ((2 : ℝ) ^ j₀) ≤ 4 / (Q : ℝ) :=
            (div_le_div_iff₀ hpow_pos hQR_pos).mpr (by linarith)
          have h2 : (0 : ℝ) ≤ 2 / (q : ℝ) := by positivity
          linarith
      -- Reindex `j ≥ j₀` in `range (K_log + 1)` by `u = j - j₀ ∈ range (K_log + 1 - j₀)`.
      have hshift_sum :
          ∑ j ∈ range (K_log + 1), (if j₀ ≤ j then ((1 / 2 : ℝ) ^ j) else 0) ≤
            2 * ((1 / 2 : ℝ) ^ j₀) := by
        rw [← sum_filter]
        let J_ge := (range (K_log + 1)).filter (fun j => j₀ ≤ j)
        have hbij : J_ge = (range (K_log + 1 - j₀)).image (fun u => j₀ + u) := by
          ext j
          simp only [J_ge, mem_filter, mem_range, mem_image]
          constructor
          · rintro ⟨hj_lt, hj_ge⟩
            exact ⟨j - j₀, by omega, by omega⟩
          · rintro ⟨u, hu_lt, rfl⟩
            exact ⟨by omega, by omega⟩
        have hinj : Set.InjOn (fun u => j₀ + u) (range (K_log + 1 - j₀) : Set ℕ) :=
          fun _ _ _ _ h => by dsimp only at h; omega
        change ∑ j ∈ J_ge, _ ≤ _
        rw [hbij, sum_image hinj]
        have hpt : ∀ u : ℕ, ((1 / 2 : ℝ) ^ (j₀ + u)) = ((1 / 2 : ℝ) ^ j₀) * ((1 / 2 : ℝ) ^ u) :=
          fun u => pow_add _ _ _
        simp_rw [hpt, ← mul_sum]
        have h2_sum : ∑ u ∈ range (K_log + 1 - j₀), ((1 / 2 : ℝ) ^ u) ≤ 2 := by
          have hid : ∀ m : ℕ, ∑ u ∈ range m, ((1 / 2 : ℝ) ^ u) = 2 - 2 * ((1 / 2 : ℝ) ^ m) := by
            intro m
            induction m with
            | zero => simp
            | succ k ih => rw [sum_range_succ, ih]; ring
          rw [hid]
          have : (0 : ℝ) ≤ 2 * ((1 / 2 : ℝ) ^ (K_log + 1 - j₀)) := by positivity
          linarith
        have hnn : (0 : ℝ) ≤ ((1 / 2 : ℝ) ^ j₀) := by positivity
        nlinarith
      have hfactor4X :
          ∑ j ∈ range (K_log + 1), (if j₀ ≤ j then 4 * (X : ℝ) * ((1 / 2 : ℝ) ^ j) else 0) =
            4 * (X : ℝ) * ∑ j ∈ range (K_log + 1), (if j₀ ≤ j then ((1 / 2 : ℝ) ^ j) else 0) := by
        rw [mul_sum]
        refine sum_congr rfl fun j _ => ?_
        split_ifs <;> ring
      rw [hfactor4X]
      have hXR_nn : (0 : ℝ) ≤ 4 * (X : ℝ) := by positivity
      calc
        4 * (X : ℝ) * ∑ j ∈ range (K_log + 1), (if j₀ ≤ j then ((1 / 2 : ℝ) ^ j) else 0)
            ≤ 4 * (X : ℝ) * (2 * ((1 / 2 : ℝ) ^ j₀)) :=
              mul_le_mul_of_nonneg_left hshift_sum hXR_nn
        _ ≤ 4 * (X : ℝ) * (2 * (2 / (q : ℝ) + 4 / (Q : ℝ))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hj₀_bound (by norm_num)) hXR_nn
        _ = 16 * (X : ℝ) / (q : ℝ) + 32 * (X : ℝ) / (Q : ℝ) := by ring
    have hpart2 :
        ∑ j ∈ range (K_log + 1),
          ∑ c ∈ (Ioc c_cut C).filter (fun c => Nat.log 2 c = j),
            vinogradovCap M ((X : ℝ) / (c : ℝ)) ((r : ℤ) * (c : ℤ)) ≤
        ((K_log + 1 : ℕ) : ℝ) * (4 * (X : ℝ) / (q : ℝ)) +
          (16 * (X : ℝ) / (q : ℝ) + 32 * (X : ℝ) / (Q : ℝ)) +
          (2 * (C : ℝ) + ((K_log + 1 : ℕ) : ℝ) * (q : ℝ)) * (1 + Real.log (q : ℝ)) := by
      calc
        ∑ j ∈ range (K_log + 1),
            ∑ c ∈ (Ioc c_cut C).filter (fun c => Nat.log 2 c = j),
              vinogradovCap M ((X : ℝ) / (c : ℝ)) ((r : ℤ) * (c : ℤ))
            ≤ ∑ j ∈ range (K_log + 1),
                (4 * (X : ℝ) / (q : ℝ) +
                  (if j₀ ≤ j then 4 * (X : ℝ) * ((1 / 2 : ℝ) ^ j) else 0) +
                  ((2 : ℝ) ^ j + (q : ℝ)) * (1 + Real.log (q : ℝ))) :=
              sum_le_sum hshell
        _ = ((K_log + 1 : ℕ) : ℝ) * (4 * (X : ℝ) / (q : ℝ)) +
              (∑ j ∈ range (K_log + 1),
                (if j₀ ≤ j then 4 * (X : ℝ) * ((1 / 2 : ℝ) ^ j) else 0)) +
              ((∑ j ∈ range (K_log + 1), ((2 : ℝ) ^ j)) +
                ((K_log + 1 : ℕ) : ℝ) * (q : ℝ)) * (1 + Real.log (q : ℝ)) := by
              rw [sum_add_distrib, sum_add_distrib, ← sum_mul, sum_add_distrib,
                sum_const, sum_const, card_range, nsmul_eq_mul, nsmul_eq_mul]
        _ ≤ ((K_log + 1 : ℕ) : ℝ) * (4 * (X : ℝ) / (q : ℝ)) +
              (16 * (X : ℝ) / (q : ℝ) + 32 * (X : ℝ) / (Q : ℝ)) +
              (2 * (C : ℝ) + ((K_log + 1 : ℕ) : ℝ) * (q : ℝ)) * (1 + Real.log (q : ℝ)) := by
              have h3 : ((∑ j ∈ range (K_log + 1), ((2 : ℝ) ^ j)) +
                  ((K_log + 1 : ℕ) : ℝ) * (q : ℝ)) * (1 + Real.log (q : ℝ)) ≤
                (2 * (C : ℝ) + ((K_log + 1 : ℕ) : ℝ) * (q : ℝ)) * (1 + Real.log (q : ℝ)) :=
                mul_le_mul_of_nonneg_right (by linarith [hgeom_pow2]) hlogq_nn
              linarith [hgeom_half, h3]
    have halg_end :
        2 * (q : ℝ) * (1 + Real.log (q : ℝ)) +
          (((K_log + 1 : ℕ) : ℝ) * (4 * (X : ℝ) / (q : ℝ)) +
            (16 * (X : ℝ) / (q : ℝ) + 32 * (X : ℝ) / (Q : ℝ)) +
            (2 * (C : ℝ) + ((K_log + 1 : ℕ) : ℝ) * (q : ℝ)) * (1 + Real.log (q : ℝ))) =
        ((K_log + 5 : ℕ) : ℝ) * (4 * (X : ℝ) / (q : ℝ)) +
          32 * (X : ℝ) / (Q : ℝ) +
          (2 * (C : ℝ) + ((K_log + 3 : ℕ) : ℝ) * (q : ℝ)) * (1 + Real.log (q : ℝ)) := by
      push_cast; ring
    linarith [hpart1, hpart2, halg_end]

/-- **Ramanujan's Mean-Square Divisor-Count Bound (`∑_{k = 1}^L τ(k)^2 ≤ L (1 + log L)^3`)**:
expanding `τ(k)^2 = ∑_{d₁ ∣ k, d₂ ∣ k} 1` and mapping `(d₁, d₂) ↦ (gcd(d₁, d₂), d₁ / g, d₂ / g)`
injectively into `[1, L]^3` via `lcm(d₁, d₂) = g * u₁ * u₂` bounds the second moment of `τ(k)`
unconditionally by `L (1 + log L)^3` for every `L ≥ 1`. -/
theorem sum_Icc_divisors_card_sq_le {L : ℕ} (hL : 1 ≤ L) :
    ∑ k ∈ Icc 1 L, ((k.divisors.card : ℕ) : ℝ) ^ 2 ≤
      (L : ℝ) * (1 + Real.log (L : ℝ)) ^ 3 := by
  classical
  -- 1. Expand `τ(k)^2` and swap `k ∈ Icc 1 L` with `(d₁, d₂) ∈ Icc 1 L ×ˢ Icc 1 L`.
  have hexpand :
      ∑ k ∈ Icc 1 L, ((k.divisors.card : ℕ) : ℝ) ^ 2 =
        ∑ p ∈ Icc 1 L ×ˢ Icc 1 L,
          (((Icc 1 L).filter (fun k => Nat.lcm p.1 p.2 ∣ k)).card : ℝ) := by
    have hpt_k : ∀ k ∈ Icc 1 L,
        ((k.divisors.card : ℕ) : ℝ) ^ 2 =
          ∑ p ∈ Icc 1 L ×ˢ Icc 1 L,
            if Nat.lcm p.1 p.2 ∣ k then (1 : ℝ) else 0 := by
      intro k hk
      rcases mem_Icc.mp hk with ⟨hk1, hkL⟩
      have hk0 : k ≠ 0 := by omega
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      have hfilt_eq :
          (Icc 1 L ×ˢ Icc 1 L).filter (fun p => Nat.lcm p.1 p.2 ∣ k) =
            k.divisors ×ˢ k.divisors := by
        ext ⟨d₁, d₂⟩
        simp only [mem_filter, mem_product, mem_Icc, Nat.lcm_dvd_iff, Nat.mem_divisors]
        constructor
        · rintro ⟨_, hd₁, hd₂⟩
          exact ⟨⟨hd₁, hk0⟩, ⟨hd₂, hk0⟩⟩
        · rintro ⟨⟨hd₁, _⟩, ⟨hd₂, _⟩⟩
          exact ⟨⟨⟨Nat.pos_of_dvd_of_pos hd₁ hk1, (Nat.le_of_dvd hk1 hd₁).trans hkL⟩,
            ⟨Nat.pos_of_dvd_of_pos hd₂ hk1, (Nat.le_of_dvd hk1 hd₂).trans hkL⟩⟩, hd₁, hd₂⟩
      rw [hfilt_eq, card_product]
      push_cast; ring
    rw [sum_congr rfl hpt_k, sum_comm]
    refine sum_congr rfl fun p _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  rw [hexpand]
  -- 2. Bound `((Icc 1 L).filter (fun k => m ∣ k)).card ≤ L / m` for every `m ≥ 1`.
  have hmult_card : ∀ m : ℕ, 1 ≤ m →
      (((Icc 1 L).filter (fun k => m ∣ k)).card : ℝ) ≤ (L : ℝ) / (m : ℝ) := by
    intro m hm1
    have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    have hsub : (Icc 1 L).filter (fun k => m ∣ k) ⊆ (Icc 1 (L / m)).image (fun j => m * j) := by
      intro k hk
      rcases mem_filter.mp hk with ⟨hkI, j, rfl⟩
      rcases mem_Icc.mp hkI with ⟨hmj1, hmjL⟩
      have hj1 : 1 ≤ j := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hmj1; omega
      have hj_le : j ≤ L / m := (Nat.le_div_iff_mul_le hm1).mpr (by rw [mul_comm]; exact hmjL)
      exact mem_image.mpr ⟨j, mem_Icc.mpr ⟨hj1, hj_le⟩, rfl⟩
    have hc_nat : ((Icc 1 L).filter (fun k => m ∣ k)).card ≤ L / m := by
      have h1 := (card_le_card hsub).trans card_image_le
      rwa [Nat.card_Icc, Nat.add_sub_cancel] at h1
    have hdiv_le : ((L / m : ℕ) : ℝ) ≤ (L : ℝ) / (m : ℝ) := by
      rw [le_div_iff₀ hmR]
      have hn : (L / m) * m ≤ L := Nat.div_mul_le_self L m
      exact_mod_cast hn
    exact (by exact_mod_cast hc_nat : (((Icc 1 L).filter _).card : ℝ) ≤ ((L / m : ℕ) : ℝ)).trans hdiv_le
  -- 3. Map `(d₁, d₂) ∈ Icc 1 L ×ˢ Icc 1 L` injectively into `(Icc 1 L ×ˢ Icc 1 L) ×ˢ Icc 1 L`.
  let φ : ℕ × ℕ → (ℕ × ℕ) × ℕ := fun p =>
    let g := Nat.gcd p.1 p.2
    ((g, p.1 / g), p.2 / g)
  have hφ_prop : ∀ p ∈ Icc 1 L ×ˢ Icc 1 L,
      φ p ∈ (Icc 1 L ×ˢ Icc 1 L) ×ˢ Icc 1 L ∧
        1 ≤ Nat.lcm p.1 p.2 ∧
        Nat.lcm p.1 p.2 = (φ p).1.1 * (φ p).1.2 * (φ p).2 := by
    intro ⟨d₁, d₂⟩ hp
    rcases mem_product.mp hp with ⟨hd₁I, hd₂I⟩
    rcases mem_Icc.mp hd₁I with ⟨hd₁_1, hd₁_L⟩
    rcases mem_Icc.mp hd₂I with ⟨hd₂_1, hd₂_L⟩
    set g : ℕ := Nat.gcd d₁ d₂
    have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_left d₂ hd₁_1
    have hg_dvd₁ : g ∣ d₁ := Nat.gcd_dvd_left d₁ d₂
    have hg_dvd₂ : g ∣ d₂ := Nat.gcd_dvd_right d₁ d₂
    have hg_L : g ≤ L := (Nat.le_of_dvd hd₁_1 hg_dvd₁).trans hd₁_L
    have hu₁_1 : 1 ≤ d₁ / g := Nat.div_pos (Nat.le_of_dvd hd₁_1 hg_dvd₁) hg_pos
    have hu₂_1 : 1 ≤ d₂ / g := Nat.div_pos (Nat.le_of_dvd hd₂_1 hg_dvd₂) hg_pos
    have hu₁_L : d₁ / g ≤ L := (Nat.div_le_self d₁ g).trans hd₁_L
    have hu₂_L : d₂ / g ≤ L := (Nat.div_le_self d₂ g).trans hd₂_L
    have hlcm_eq : Nat.lcm d₁ d₂ = g * (d₁ / g) * (d₂ / g) := by
      have hgl : g * Nat.lcm d₁ d₂ = g * (g * (d₁ / g) * (d₂ / g)) := by
        calc
          g * Nat.lcm d₁ d₂ = d₁ * d₂ := Nat.gcd_mul_lcm d₁ d₂
          _ = (g * (d₁ / g)) * (g * (d₂ / g)) := by
                rw [Nat.mul_div_cancel' hg_dvd₁, Nat.mul_div_cancel' hg_dvd₂]
          _ = g * (g * (d₁ / g) * (d₂ / g)) := by ring
      exact Nat.eq_of_mul_eq_mul_left hg_pos hgl
    have hlcm_1 : 1 ≤ Nat.lcm d₁ d₂ := by
      rw [hlcm_eq]; exact Nat.mul_pos (Nat.mul_pos hg_pos hu₁_1) hu₂_1
    exact ⟨mem_product.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨hg_pos, hg_L⟩,
      mem_Icc.mpr ⟨hu₁_1, hu₁_L⟩⟩, mem_Icc.mpr ⟨hu₂_1, hu₂_L⟩⟩, hlcm_1, hlcm_eq⟩
  have hinj_φ : Set.InjOn φ (((Icc 1 L ×ˢ Icc 1 L : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) := by
    intro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
    have h1_pair := Prod.mk.inj heq
    have h1_fst := Prod.mk.inj h1_pair.1
    dsimp only [φ] at h1_fst h1_pair
    have ha₁ : a₁ = Nat.gcd a₁ b₁ * (a₁ / Nat.gcd a₁ b₁) :=
      (Nat.mul_div_cancel' (Nat.gcd_dvd_left a₁ b₁)).symm
    have ha₂ : a₂ = Nat.gcd a₂ b₂ * (a₂ / Nat.gcd a₂ b₂) :=
      (Nat.mul_div_cancel' (Nat.gcd_dvd_left a₂ b₂)).symm
    have hb₁ : b₁ = Nat.gcd a₁ b₁ * (b₁ / Nat.gcd a₁ b₁) :=
      (Nat.mul_div_cancel' (Nat.gcd_dvd_right a₁ b₁)).symm
    have hb₂ : b₂ = Nat.gcd a₂ b₂ * (b₂ / Nat.gcd a₂ b₂) :=
      (Nat.mul_div_cancel' (Nat.gcd_dvd_right a₂ b₂)).symm
    refine Prod.ext ?_ ?_
    · dsimp only
      rw [ha₁, ha₂, h1_fst.2, h1_fst.1]
    · dsimp only
      rw [hb₁, hb₂, h1_pair.2, h1_fst.1]
  calc
    ∑ p ∈ Icc 1 L ×ˢ Icc 1 L,
        (((Icc 1 L).filter (fun k => Nat.lcm p.1 p.2 ∣ k)).card : ℝ)
        ≤ ∑ p ∈ Icc 1 L ×ˢ Icc 1 L,
            (L : ℝ) * (((φ p).1.1 : ℝ)⁻¹ * ((φ p).1.2 : ℝ)⁻¹ * ((φ p).2 : ℝ)⁻¹) := by
          refine sum_le_sum fun p hp => ?_
          rcases hφ_prop p hp with ⟨_, hlcm1, hlcm_eq⟩
          refine (hmult_card (Nat.lcm p.1 p.2) hlcm1).trans_eq ?_
          rw [hlcm_eq]
          push_cast; ring
    _ = (L : ℝ) * ∑ t ∈ (Icc 1 L ×ˢ Icc 1 L).image φ,
          ((t.1.1 : ℝ)⁻¹ * (t.1.2 : ℝ)⁻¹ * (t.2 : ℝ)⁻¹) := by
          rw [sum_image hinj_φ, ← mul_sum]
    _ ≤ (L : ℝ) * ∑ t ∈ (Icc 1 L ×ˢ Icc 1 L) ×ˢ Icc 1 L,
          ((t.1.1 : ℝ)⁻¹ * (t.1.2 : ℝ)⁻¹ * (t.2 : ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_left
            (sum_le_sum_of_subset_of_nonneg
              (fun t ht => by rcases mem_image.mp ht with ⟨p, hp, rfl⟩; exact (hφ_prop p hp).1)
              fun _ _ _ => by positivity)
            (Nat.cast_nonneg L)
    _ = (L : ℝ) * (∑ d ∈ Icc 1 L, (d : ℝ)⁻¹) ^ 3 := by
          congr 1
          rw [sum_product]
          have hinner : ∀ x : ℕ × ℕ,
              ∑ z ∈ Icc 1 L, ((x.1 : ℝ)⁻¹ * (x.2 : ℝ)⁻¹ * (z : ℝ)⁻¹) =
                ((x.1 : ℝ)⁻¹ * (x.2 : ℝ)⁻¹) * ∑ z ∈ Icc 1 L, (z : ℝ)⁻¹ :=
            fun _ => (mul_sum _ _ _).symm
          have hmid : ∀ u : ℕ,
              ∑ v ∈ Icc 1 L, (((u : ℝ)⁻¹ * (v : ℝ)⁻¹) * ∑ z ∈ Icc 1 L, (z : ℝ)⁻¹) =
                (u : ℝ)⁻¹ * (∑ v ∈ Icc 1 L, (v : ℝ)⁻¹) * (∑ z ∈ Icc 1 L, (z : ℝ)⁻¹) := by
            intro u
            rw [← sum_mul, ← mul_sum]
          rw [sum_congr rfl (fun x _ => hinner x), sum_product,
            sum_congr rfl (fun u _ => hmid u), ← sum_mul, ← sum_mul]
          ring
    _ ≤ (L : ℝ) * (1 + Real.log (L : ℝ)) ^ 3 := by
          have hinv_nn : 0 ≤ ∑ d ∈ Icc 1 L, (d : ℝ)⁻¹ := sum_nonneg fun _ _ => by positivity
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ hinv_nn (sum_inv_le_log L hL) 3)
            (Nat.cast_nonneg L)

private lemma le_of_pow_two_le_pow_two {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  nlinarith


private lemma half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
  rw [one_div, Real.log_inv] at h
  linarith

private lemma natLog_two_le_two_mul_log {C X : ℕ} (hCX : C ≤ X) (hX : 1 ≤ X) :
    (Nat.log 2 C : ℝ) ≤ 2 * Real.log (X : ℝ) := by
  have hlog_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast hX)
  by_cases hC0 : C = 0
  · subst hC0; simp; positivity
  · have hpow : (2 : ℝ) ^ (Nat.log 2 C) ≤ (X : ℝ) := by
      have hn : 2 ^ (Nat.log 2 C) ≤ X := (Nat.pow_log_le_self 2 hC0).trans hCX
      exact_mod_cast hn
    have hlog_le : Real.log ((2 : ℝ) ^ (Nat.log 2 C)) ≤ Real.log (X : ℝ) :=
      Real.log_le_log (by positivity) hpow
    rw [Real.log_pow] at hlog_le
    have h2 := half_le_log_two
    have hnat_nn : (0 : ℝ) ≤ (Nat.log 2 C : ℝ) := Nat.cast_nonneg _
    nlinarith

/-- **Bilinear Type II Exponential-Sum Bound via Dyadic Cauchy–Schwarz**:
for `0 < M`, `2 ≤ X`, `1 ≤ U`, `1 ≤ V`, `1 ≤ q ≤ Q ≤ X`, `q.Coprime a`, and
`|((q * r : ℕ) : ℤ) - ((a * M : ℕ) : ℤ)| * (Q : ℤ) < (M : ℤ)`,
`‖∑_{m ∈ Ioc U (X - 1)} Λ(m) ∑_{k ∈ Ioc V ((X - 1) / m)} β_V(k) e_M(r m k)‖ ≤
  14 * X * (1 + log X)^4 * √(1 / q + 1 / V + 1 / U + Q / X)`. -/
theorem norm_vaughanTypeII_expSum_le {M X U V r Q q a : ℕ}
    (hM : 0 < M) (hX : 2 ≤ X) (hU : 1 ≤ U) (hV : 1 ≤ V)
    (hq1 : 1 ≤ q) (hqQ : q ≤ Q) (hQX : Q ≤ X) (hcop : q.Coprime a)
    (happrox : |((q * r : ℕ) : ℤ) - ((a * M : ℕ) : ℤ)| * (Q : ℤ) < (M : ℤ)) :
    ‖∑ m ∈ Ioc U (X - 1),
        (Λ m : ℂ) *
          ∑ k ∈ Ioc V ((X - 1) / m),
            (vaughanCoeffII V k : ℂ) * eChar M (((r * m : ℕ) : ℤ) * (k : ℤ))‖ ≤
      14 * (X : ℝ) * (1 + Real.log (X : ℝ)) ^ 4 *
        Real.sqrt (1 / (q : ℝ) + 1 / (V : ℝ) + 1 / (U : ℝ) + (Q : ℝ) / (X : ℝ)) := by
  classical
  set L : ℕ := X - 1
  have hL1 : 1 ≤ L := by omega
  have hXR_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hUR_pos : (0 : ℝ) < (U : ℝ) := by exact_mod_cast hU
  have hVR_pos : (0 : ℝ) < (V : ℝ) := by exact_mod_cast hV
  have hqR_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  set ℒ : ℝ := 1 + Real.log (X : ℝ)
  have hlogX_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
  have hℒ_ge1 : 1 ≤ ℒ := by dsimp [ℒ]; linarith
  set ρ : ℝ := 1 / (q : ℝ) + 1 / (V : ℝ) + 1 / (U : ℝ) + (Q : ℝ) / (X : ℝ)
  have hρ_nn : 0 ≤ ρ := by dsimp [ρ]; positivity
  let F : ℕ → ℂ := fun m =>
    ∑ k ∈ Ioc V (L / m), (vaughanCoeffII V k : ℂ) * eChar M (((r * m : ℕ) : ℤ) * (k : ℤ))
  -- Trim `Ioc U L` to `M_tot := Ioc U (L / (V + 1))` since `L / m ≤ V` makes `F m = 0`.
  let M_tot := Ioc U (L / (V + 1))
  have htrim :
      ∑ m ∈ Ioc U L, (Λ m : ℂ) * F m = ∑ m ∈ M_tot, (Λ m : ℂ) * F m := by
    symm
    refine sum_subset (Ioc_subset_Ioc_right (Nat.div_le_self L (V + 1))) fun m hm hnot => ?_
    rcases mem_Ioc.mp hm with ⟨hmU, _⟩
    have hm_pos : 0 < m := lt_of_le_of_lt (by omega) hmU
    have hgt : L / (V + 1) < m := by
      by_contra hle; exact hnot (mem_Ioc.mpr ⟨hmU, not_lt.mp hle⟩)
    have hLm_le_V : L / m ≤ V := by
      by_contra hgtV
      have hV1 : V + 1 ≤ L / m := by omega
      have hmul : (V + 1) * m ≤ L := (Nat.le_div_iff_mul_le hm_pos).mp hV1
      have hm_le : m ≤ L / (V + 1) :=
        (Nat.le_div_iff_mul_le (by omega : 0 < V + 1)).mpr (by rw [mul_comm]; exact hmul)
      omega
    have hemp : Ioc V (L / m) = ∅ := Ioc_eq_empty (by omega)
    dsimp [F]
    rw [hemp, sum_empty, mul_zero]
  change ‖∑ m ∈ Ioc U L, (Λ m : ℂ) * F m‖ ≤ _
  rw [htrim]
  -- Partition `M_tot` into dyadic shells `j = Nat.log 2 m ∈ range (Nat.log 2 L + 1)`.
  have hmaps_j : ∀ m ∈ M_tot, Nat.log 2 m ∈ range (Nat.log 2 L + 1) := by
    intro m hm
    have hm_le : m ≤ L := (mem_Ioc.mp hm).2.trans (Nat.div_le_self L (V + 1))
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right hm_le))
  rw [← sum_fiberwise_of_maps_to hmaps_j]
  -- Per-shell bound: `‖∑ m ∈ M_j, (Λ m : ℂ) * F m‖ ≤ 7 * X * ℒ^3 * Real.sqrt ρ`.
  have hshell : ∀ j ∈ range (Nat.log 2 L + 1),
      ‖∑ m ∈ M_tot.filter (fun m => Nat.log 2 m = j), (Λ m : ℂ) * F m‖ ≤
        7 * (X : ℝ) * ℒ ^ 3 * Real.sqrt ρ := by
    intro j _
    let M_j := M_tot.filter (fun m => Nat.log 2 m = j)
    by_cases hne : M_j.Nonempty
    · obtain ⟨m_star, hm_star⟩ := hne
      rcases mem_filter.mp hm_star with ⟨hm_star_I, hlog_star⟩
      rcases mem_Ioc.mp hm_star_I with ⟨hm_star_U, hm_star_LV⟩
      set N_j : ℕ := 2 ^ j
      have hNj_pos : 1 ≤ N_j := Nat.pow_pos (by decide)
      have hNjR_pos : (0 : ℝ) < (N_j : ℝ) := by exact_mod_cast hNj_pos
      have hm_star_pos : m_star ≠ 0 := by omega
      have hNj_le_star : N_j ≤ m_star := by
        dsimp [N_j]; rw [← hlog_star]; exact Nat.pow_log_le_self 2 hm_star_pos
      have hstar_lt_2Nj : m_star < 2 * N_j := by
        have h1 : m_star < 2 ^ (j + 1) := by
          rw [← hlog_star]; exact Nat.lt_pow_succ_log_self (by decide : 1 < 2) m_star
        dsimp [N_j]; rw [pow_succ] at h1; omega
      -- Exact contiguous interval characterization `M_j = Ioc M_lo M_hi`.
      set M_lo : ℕ := max U (N_j - 1)
      set M_hi : ℕ := min (L / (V + 1)) (2 * N_j - 1)
      have hMj_eq : M_j = Ioc M_lo M_hi := by
        ext m
        simp only [M_j, M_tot, mem_filter, mem_Ioc, M_lo, M_hi, max_lt_iff, le_min_iff]
        constructor
        · rintro ⟨⟨hmU, hmLV⟩, hlog_m⟩
          have hm0 : m ≠ 0 := by omega
          have h1 : N_j ≤ m := by dsimp [N_j]; rw [← hlog_m]; exact Nat.pow_log_le_self 2 hm0
          have h2 : m < 2 * N_j := by
            have hlt : m < 2 ^ (j + 1) := by
              rw [← hlog_m]; exact Nat.lt_pow_succ_log_self (by decide : 1 < 2) m
            dsimp [N_j]; rw [pow_succ] at hlt; omega
          exact ⟨⟨hmU, by omega⟩, ⟨hmLV, by omega⟩⟩
        · rintro ⟨⟨hmU, hmlo⟩, ⟨hmLV, hmhi⟩⟩
          refine ⟨⟨hmU, hmLV⟩, ?_⟩
          have h1 : 2 ^ j ≤ m := by dsimp [N_j] at hmlo; omega
          have h2 : m < 2 ^ (j + 1) := by
            have : 2 ^ (j + 1) = 2 * N_j := by dsimp [N_j]; rw [pow_succ]; ring
            omega
          exact Nat.eq_of_le_of_lt_succ
            ((Nat.le_log_iff_pow_le (by decide) (by omega)).mpr h1)
            ((Nat.log_lt_iff_lt_pow (by decide) (by omega)).mpr h2)
      have hlen_Mj : M_hi - M_lo ≤ N_j := by
        have h1 : M_hi ≤ 2 * N_j - 1 := min_le_right _ _
        have h2 : N_j - 1 ≤ M_lo := le_max_right _ _
        omega
      -- Scale bounds on `N_j` and `K_j := L / (M_lo + 1)`.
      have hNj_le_XV : (N_j : ℝ) ≤ (X : ℝ) / (V : ℝ) := by
        rw [le_div_iff₀ hVR_pos]
        have hnat : N_j * V ≤ X := by
          have h1 : N_j * (V + 1) ≤ L :=
            (Nat.le_div_iff_mul_le (by omega : 0 < V + 1)).mp (hNj_le_star.trans hm_star_LV)
          have h2 : N_j * V ≤ N_j * (V + 1) := Nat.mul_le_mul_left N_j (by omega)
          omega
        exact_mod_cast hnat
      set K_j : ℕ := L / (M_lo + 1)
      have hKj_ge1 : 1 ≤ K_j := by
        have hm_star_Ioc : m_star ∈ Ioc M_lo M_hi := by rwa [← hMj_eq]
        have hm_star_lo : M_lo < m_star := (mem_Ioc.mp hm_star_Ioc).1
        have hMlo1_le : M_lo + 1 ≤ m_star := by omega
        have hMlo1_pos : 0 < M_lo + 1 := by omega
        have h1 : V + 1 ≤ L / m_star := by
          have hmul : m_star * (V + 1) ≤ L :=
            (Nat.le_div_iff_mul_le (by omega : 0 < V + 1)).mp hm_star_LV
          exact (Nat.le_div_iff_mul_le (by omega : 0 < m_star)).mpr (by rw [mul_comm]; exact hmul)
        have h2 : L / m_star ≤ K_j := Nat.div_le_div_left hMlo1_le hMlo1_pos
        omega
      have hKj_le_L : K_j ≤ L := Nat.div_le_self L (M_lo + 1)
      have hKj_le_XNj : (K_j : ℝ) ≤ (X : ℝ) / (N_j : ℝ) := by
        rw [le_div_iff₀ hNjR_pos]
        have hNj_le_Mlo1 : N_j ≤ M_lo + 1 := by
          have : N_j - 1 ≤ M_lo := le_max_right _ _
          omega
        have hnat : K_j * N_j ≤ X := by
          have h1 : K_j * N_j ≤ K_j * (M_lo + 1) := Nat.mul_le_mul_left K_j hNj_le_Mlo1
          have h2 : K_j * (M_lo + 1) ≤ L := Nat.div_mul_le_self L (M_lo + 1)
          omega
        exact_mod_cast hnat
      have hKj_le_XU : (K_j : ℝ) ≤ (X : ℝ) / (U : ℝ) := by
        rw [le_div_iff₀ hUR_pos]
        have hU_le_Mlo1 : U ≤ M_lo + 1 := (le_max_left U (N_j - 1)).trans (Nat.le_succ M_lo)
        have hnat : K_j * U ≤ X := by
          have h1 : K_j * U ≤ K_j * (M_lo + 1) := Nat.mul_le_mul_left K_j hU_le_Mlo1
          have h2 : K_j * (M_lo + 1) ≤ L := Nat.div_mul_le_self L (M_lo + 1)
          omega
        exact_mod_cast hnat
      -- Factor 1: `∑ m ∈ M_j, (Λ m)^2 ≤ (15 / 4) * N_j * ℒ`.
      have hfac1 : ∑ m ∈ M_j, (Λ m) ^ 2 ≤ (15 / 4 : ℝ) * (N_j : ℝ) * ℒ := by
        have hsub2N : M_j ⊆ Icc 1 (min L (2 * N_j)) := by
          intro m hm
          have hmI := mem_Ioc.mp (hMj_eq ▸ hm)
          have h1 : m ≤ L / (V + 1) := le_trans hmI.2 (min_le_left _ _)
          have h2 : m ≤ 2 * N_j - 1 := le_trans hmI.2 (min_le_right _ _)
          have h3 : m ≤ L := h1.trans (Nat.div_le_self L (V + 1))
          exact mem_Icc.mpr ⟨by omega, le_min h3 (by omega)⟩
        calc
          ∑ m ∈ M_j, (Λ m) ^ 2
              ≤ ∑ m ∈ M_j, Λ m * ℒ := by
                refine sum_le_sum fun m hm => ?_
                have hm_le_X : m ≤ X := by
                  have h1 := (mem_Icc.mp (hsub2N hm)).2
                  have h2 : m ≤ L := le_trans h1 (min_le_left _ _)
                  omega
                have hm1 : 1 ≤ m := (mem_Icc.mp (hsub2N hm)).1
                have hlog_m : Λ m ≤ ℒ := by
                  have hl : Λ m ≤ Real.log (X : ℝ) :=
                    ArithmeticFunction.vonMangoldt_le_log.trans
                      (Real.log_le_log (by exact_mod_cast hm1) (by exact_mod_cast hm_le_X))
                  dsimp [ℒ]; linarith
                rw [sq]
                exact mul_le_mul_of_nonneg_left hlog_m ArithmeticFunction.vonMangoldt_nonneg
          _ ≤ (∑ m ∈ Icc 1 (2 * N_j), Λ m) * ℒ := by
                rw [← sum_mul]
                refine mul_le_mul_of_nonneg_right ?_ (by linarith)
                exact sum_le_sum_of_subset_of_nonneg
                  (hsub2N.trans (Icc_subset_Icc_right (min_le_right _ _)))
                  fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg
          _ ≤ ((15 / 8 : ℝ) * ((2 * N_j : ℕ) : ℝ)) * ℒ := by
                refine mul_le_mul_of_nonneg_right ?_ (by linarith)
                have hpsi_eq : ∑ m ∈ Icc 1 (2 * N_j), Λ m = Chebyshev.psi ((2 * N_j : ℕ) : ℝ) := by
                  rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast]
                  have h0 : Icc 0 (2 * N_j) = insert 0 (Icc 1 (2 * N_j)) := by
                    ext x; simp only [mem_Icc, mem_insert]; omega
                  rw [h0, sum_insert (by simp), ArithmeticFunction.map_zero, zero_add]
                rw [hpsi_eq]
                exact chebyshev_psi_nat_le_fifteen_eighths (2 * N_j)
          _ = (15 / 4 : ℝ) * (N_j : ℝ) * ℒ := by push_cast; ring
      -- Factor 2: expand `∑ m ∈ M_j, ‖F m‖^2` and decouple via `2 |b₁| |b₂| ≤ b₁^2 + b₂^2`.
      have hfac2 :
          ∑ m ∈ M_j, ‖F m‖ ^ 2 ≤
            11 * (X : ℝ) ^ 2 / (N_j : ℝ) * ℒ ^ 4 * ρ := by
        rw [hMj_eq]
        -- Express `∑ m ∈ Ioc M_lo M_hi, ‖F m‖^2` as a double sum over `k₁, k₂ ∈ Ioc V K_j`.
        have hexp_sq :
            ∑ m ∈ Ioc M_lo M_hi, ‖F m‖ ^ 2 ≤
              ∑ k₁ ∈ Ioc V K_j, ∑ k₂ ∈ Ioc V K_j,
                |vaughanCoeffII V k₁| * |vaughanCoeffII V k₂| *
                  vinogradovCap M (N_j : ℝ) ((r : ℤ) * ((k₁ : ℤ) - (k₂ : ℤ))) := by
          have hpt_m : ∀ m ∈ Ioc M_lo M_hi,
              ‖F m‖ ^ 2 =
                ∑ k₁ ∈ Ioc V K_j, ∑ k₂ ∈ Ioc V K_j,
                  if m ≤ L / k₁ ∧ m ≤ L / k₂ then
                    vaughanCoeffII V k₁ * vaughanCoeffII V k₂ *
                      (eChar M (((r : ℤ) * ((k₁ : ℤ) - (k₂ : ℤ))) * (m : ℤ))).re
                  else 0 := by
            intro m hm
            have hm_lo : M_lo + 1 ≤ m := (mem_Ioc.mp hm).1
            have hm_pos : 0 < m := by omega
            have hLm_le_Kj : L / m ≤ K_j := Nat.div_le_div_left hm_lo (by omega)
            have hnorm_re : ‖F m‖ ^ 2 = (F m * (starRingEnd ℂ) (F m)).re := by
              rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
            rw [hnorm_re]
            dsimp only [F]
            rw [map_sum, sum_mul]
            simp_rw [mul_sum]
            rw [Complex.re_sum]
            simp_rw [Complex.re_sum]
            have hfilt_k : (Ioc V K_j).filter (fun k => m ≤ L / k) = Ioc V (L / m) := by
              ext k
              simp only [mem_filter, mem_Ioc]
              constructor
              · rintro ⟨⟨hkV, _⟩, hmk⟩
                have hk_pos : 0 < k := lt_of_le_of_lt (by omega) hkV
                have hmul : m * k ≤ L := (Nat.le_div_iff_mul_le hk_pos).mp hmk
                exact ⟨hkV, (Nat.le_div_iff_mul_le hm_pos).mpr (by rw [mul_comm]; exact hmul)⟩
              · rintro ⟨hkV, hkm⟩
                have hk_pos : 0 < k := lt_of_le_of_lt (by omega) hkV
                have hmul : k * m ≤ L := (Nat.le_div_iff_mul_le hm_pos).mp hkm
                exact ⟨⟨hkV, hkm.trans hLm_le_Kj⟩,
                  (Nat.le_div_iff_mul_le hk_pos).mpr (by rw [mul_comm]; exact hmul)⟩
            symm
            calc
              ∑ k₁ ∈ Ioc V K_j, ∑ k₂ ∈ Ioc V K_j,
                  (if m ≤ L / k₁ ∧ m ≤ L / k₂ then
                    vaughanCoeffII V k₁ * vaughanCoeffII V k₂ *
                      (eChar M (((r : ℤ) * ((k₁ : ℤ) - (k₂ : ℤ))) * (m : ℤ))).re
                  else 0)
                  = ∑ k₁ ∈ (Ioc V K_j).filter (fun k => m ≤ L / k),
                      ∑ k₂ ∈ (Ioc V K_j).filter (fun k => m ≤ L / k),
                        vaughanCoeffII V k₁ * vaughanCoeffII V k₂ *
                          (eChar M (((r : ℤ) * ((k₁ : ℤ) - (k₂ : ℤ))) * (m : ℤ))).re := by
                    rw [sum_filter]
                    refine sum_congr rfl fun k₁ _ => ?_
                    by_cases h1 : m ≤ L / k₁
                    · simp only [h1, true_and, ↓reduceIte, ← sum_filter]
                    · simp [h1]
              _ = ∑ k₁ ∈ Ioc V (L / m), ∑ k₂ ∈ Ioc V (L / m),
                    (((vaughanCoeffII V k₁ : ℂ) * eChar M (((r * m : ℕ) : ℤ) * (k₁ : ℤ))) *
                      (starRingEnd ℂ) ((vaughanCoeffII V k₂ : ℂ) *
                        eChar M (((r * m : ℕ) : ℤ) * (k₂ : ℤ)))).re := by
                    rw [hfilt_k]
                    refine sum_congr rfl fun k₁ _ => sum_congr rfl fun k₂ _ => ?_
                    rw [map_mul, Complex.conj_ofReal, conj_eChar]
                    have he_prod :
                        eChar M (((r * m : ℕ) : ℤ) * (k₁ : ℤ)) *
                          eChar M (-(((r * m : ℕ) : ℤ) * (k₂ : ℤ))) =
                        eChar M (((r : ℤ) * ((k₁ : ℤ) - (k₂ : ℤ))) * (m : ℤ)) := by
                      rw [← eChar_add]
                      congr 1; push_cast; ring
                    have hmul_c :
                        ((vaughanCoeffII V k₁ : ℂ) * eChar M (((r * m : ℕ) : ℤ) * (k₁ : ℤ))) *
                          ((vaughanCoeffII V k₂ : ℂ) * eChar M (-(((r * m : ℕ) : ℤ) * (k₂ : ℤ)))) =
                        ((vaughanCoeffII V k₁ * vaughanCoeffII V k₂ : ℝ) : ℂ) *
                          (eChar M (((r * m : ℕ) : ℤ) * (k₁ : ℤ)) *
                            eChar M (-(((r * m : ℕ) : ℤ) * (k₂ : ℤ)))) := by
                      push_cast; ring
                    rw [hmul_c, he_prod, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
                      zero_mul, sub_zero]
          rw [sum_congr rfl hpt_m, sum_comm]
          refine sum_le_sum fun k₁ _ => ?_
          rw [sum_comm]
          refine sum_le_sum fun k₂ _ => ?_
          have hfilt_m :
              (Ioc M_lo M_hi).filter (fun m => m ≤ L / k₁ ∧ m ≤ L / k₂) =
                Ioc M_lo (min M_hi (min (L / k₁) (L / k₂))) := by
            ext m
            simp only [mem_filter, mem_Ioc, le_min_iff]
            tauto
          rw [← sum_filter, hfilt_m, ← mul_sum, ← Complex.re_sum]
          set M_top : ℕ := min M_hi (min (L / k₁) (L / k₂))
          have hlen_sub : ((M_top - M_lo : ℕ) : ℝ) ≤ (N_j : ℝ) := by
            have hle : M_top - M_lo ≤ N_j :=
              (Nat.sub_le_sub_right (min_le_left _ _) M_lo).trans hlen_Mj
            exact_mod_cast hle
          have hre_le :
              vaughanCoeffII V k₁ * vaughanCoeffII V k₂ *
                  (∑ m ∈ Ioc M_lo M_top,
                    eChar M (((r : ℤ) * ((k₁ : ℤ) - (k₂ : ℤ))) * (m : ℤ))).re ≤
                |vaughanCoeffII V k₁| * |vaughanCoeffII V k₂| *
                  ‖∑ m ∈ Ioc M_lo M_top,
                    eChar M (((r : ℤ) * ((k₁ : ℤ) - (k₂ : ℤ))) * (m : ℤ))‖ := by
            have h1 := le_abs_self (vaughanCoeffII V k₁ * vaughanCoeffII V k₂ *
              (∑ m ∈ Ioc M_lo M_top,
                eChar M (((r : ℤ) * ((k₁ : ℤ) - (k₂ : ℤ))) * (m : ℤ))).re)
            rw [abs_mul, abs_mul] at h1
            have h2 := Complex.abs_re_le_norm
              (∑ m ∈ Ioc M_lo M_top, eChar M (((r : ℤ) * ((k₁ : ℤ) - (k₂ : ℤ))) * (m : ℤ)))
            exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
          exact hre_le.trans (mul_le_mul_of_nonneg_left
            (norm_sum_Ioc_eChar_le_vinogradovCap hM M_lo M_top hNjR_pos.le hlen_sub _)
            (by positivity))
        -- Apply `|b₁| * |b₂| ≤ (1 / 2) * (b₁^2 + b₂^2)` and symmetry `vinogradovCap (-z) = vinogradovCap z`.
        have hsym_decouple :
            ∑ k₁ ∈ Ioc V K_j, ∑ k₂ ∈ Ioc V K_j,
              |vaughanCoeffII V k₁| * |vaughanCoeffII V k₂| *
                vinogradovCap M (N_j : ℝ) ((r : ℤ) * ((k₁ : ℤ) - (k₂ : ℤ))) ≤
            (∑ k₁ ∈ Ioc V K_j, (vaughanCoeffII V k₁) ^ 2) *
              ((N_j : ℝ) + 2 * ∑ h ∈ Ioc 0 K_j, vinogradovCap M (N_j : ℝ) ((r : ℤ) * (h : ℤ))) := by
          have hamgm :
              ∑ k₁ ∈ Ioc V K_j, ∑ k₂ ∈ Ioc V K_j,
                |vaughanCoeffII V k₁| * |vaughanCoeffII V k₂| *
                  vinogradovCap M (N_j : ℝ) ((r : ℤ) * ((k₁ : ℤ) - (k₂ : ℤ))) ≤
              ∑ k₁ ∈ Ioc V K_j, ∑ k₂ ∈ Ioc V K_j,
                ((1 / 2 : ℝ) * ((vaughanCoeffII V k₁) ^ 2 + (vaughanCoeffII V k₂) ^ 2)) *
                  vinogradovCap M (N_j : ℝ) ((r : ℤ) * ((k₁ : ℤ) - (k₂ : ℤ))) := by
            refine sum_le_sum fun k₁ _ => sum_le_sum fun k₂ _ => ?_
            refine mul_le_mul_of_nonneg_right ?_ (vinogradovCap_nonneg hM hNjR_pos.le _)
            have hsq_nn : 0 ≤ (|vaughanCoeffII V k₁| - |vaughanCoeffII V k₂|) ^ 2 := sq_nonneg _
            have hs1 : |vaughanCoeffII V k₁| ^ 2 = (vaughanCoeffII V k₁) ^ 2 := sq_abs _
            have hs2 : |vaughanCoeffII V k₂| ^ 2 = (vaughanCoeffII V k₂) ^ 2 := sq_abs _
            linarith
          have hsame_half :
              ∑ k₁ ∈ Ioc V K_j, ∑ k₂ ∈ Ioc V K_j,
                ((1 / 2 : ℝ) * ((vaughanCoeffII V k₁) ^ 2 + (vaughanCoeffII V k₂) ^ 2)) *
                  vinogradovCap M (N_j : ℝ) ((r : ℤ) * ((k₁ : ℤ) - (k₂ : ℤ))) =
              ∑ k₁ ∈ Ioc V K_j,
                (vaughanCoeffII V k₁) ^ 2 *
                  ∑ k₂ ∈ Ioc V K_j,
                    vinogradovCap M (N_j : ℝ) ((r : ℤ) * ((k₁ : ℤ) - (k₂ : ℤ))) := by
            have hsplit : ∀ k₁ k₂ : ℕ,
                ((1 / 2 : ℝ) * ((vaughanCoeffII V k₁) ^ 2 + (vaughanCoeffII V k₂) ^ 2)) *
                  vinogradovCap M (N_j : ℝ) ((r : ℤ) * ((k₁ : ℤ) - (k₂ : ℤ))) =
                (1 / 2 : ℝ) * ((vaughanCoeffII V k₁) ^ 2 *
                    vinogradovCap M (N_j : ℝ) ((r : ℤ) * ((k₁ : ℤ) - (k₂ : ℤ)))) +
                  (1 / 2 : ℝ) * ((vaughanCoeffII V k₂) ^ 2 *
                    vinogradovCap M (N_j : ℝ) ((r : ℤ) * ((k₂ : ℤ) - (k₁ : ℤ)))) := by
              intro k₁ k₂
              have hneg_cap :
                  vinogradovCap M (N_j : ℝ) ((r : ℤ) * ((k₁ : ℤ) - (k₂ : ℤ))) =
                    vinogradovCap M (N_j : ℝ) ((r : ℤ) * ((k₂ : ℤ) - (k₁ : ℤ))) := by
                have hneg_arg : (r : ℤ) * ((k₁ : ℤ) - (k₂ : ℤ)) =
                    -((r : ℤ) * ((k₂ : ℤ) - (k₁ : ℤ))) := by ring
                rw [hneg_arg, vinogradovCap_neg hM]
              rw [← hneg_cap]
              ring
            simp_rw [hsplit, sum_add_distrib, ← mul_sum]
            rw [sum_comm (s := Ioc V K_j) (t := Ioc V K_j)
              (f := fun k₁ k₂ => (vaughanCoeffII V k₂) ^ 2 *
                vinogradovCap M (N_j : ℝ) ((r : ℤ) * ((k₂ : ℤ) - (k₁ : ℤ))))]
            simp_rw [← mul_sum]
            ring
          refine hamgm.trans ?_
          rw [hsame_half]
          -- Bound the inner `k₂` sum uniformly for every `k₁ ∈ Ioc V K_j`.
          have hinner_k₂ : ∀ k₁ ∈ Ioc V K_j,
              ∑ k₂ ∈ Ioc V K_j,
                vinogradovCap M (N_j : ℝ) ((r : ℤ) * ((k₁ : ℤ) - (k₂ : ℤ))) ≤
              (N_j : ℝ) + 2 * ∑ h ∈ Ioc 0 K_j, vinogradovCap M (N_j : ℝ) ((r : ℤ) * (h : ℤ)) := by
            intro k₁ hk₁
            have hk₁_hi : k₁ ≤ K_j := (mem_Ioc.mp hk₁).2
            rw [← sum_erase_add (Ioc V K_j) _ hk₁]
            have hdiag : vinogradovCap M (N_j : ℝ) ((r : ℤ) * ((k₁ : ℤ) - (k₁ : ℤ))) ≤ (N_j : ℝ) :=
              vinogradovCap_le _ _ _
            let K_lt := ((Ioc V K_j).erase k₁).filter (· < k₁)
            let K_gt := ((Ioc V K_j).erase k₁).filter (fun k₂ => ¬ (k₂ < k₁))
            rw [← sum_filter_add_sum_filter_not ((Ioc V K_j).erase k₁) (· < k₁)]
            have hlt_le :
                ∑ k₂ ∈ K_lt, vinogradovCap M (N_j : ℝ) ((r : ℤ) * ((k₁ : ℤ) - (k₂ : ℤ))) ≤
                  ∑ h ∈ Ioc 0 K_j, vinogradovCap M (N_j : ℝ) ((r : ℤ) * (h : ℤ)) := by
              have hinj : Set.InjOn (fun k₂ => k₁ - k₂) (K_lt : Set ℕ) := by
                intro a₁ h₁ a₂ h₂ heq
                have ha₁ : a₁ < k₁ := (mem_filter.mp (mem_coe.mp h₁)).2
                have ha₂ : a₂ < k₁ := (mem_filter.mp (mem_coe.mp h₂)).2
                dsimp only at heq; omega
              have hpt : ∀ k₂ ∈ K_lt,
                  vinogradovCap M (N_j : ℝ) ((r : ℤ) * ((k₁ : ℤ) - (k₂ : ℤ))) =
                    vinogradovCap M (N_j : ℝ) ((r : ℤ) * ((k₁ - k₂ : ℕ) : ℤ)) := by
                intro k₂ hk₂
                have hlt : k₂ < k₁ := (mem_filter.mp hk₂).2
                rw [Nat.cast_sub hlt.le]
              have himg : K_lt.image (fun k₂ => k₁ - k₂) ⊆ Ioc 0 K_j := by
                intro h hh
                rcases mem_image.mp hh with ⟨k₂, hk₂, rfl⟩
                have hlt : k₂ < k₁ := (mem_filter.mp hk₂).2
                exact mem_Ioc.mpr ⟨by omega, by omega⟩
              rw [sum_congr rfl hpt,
                ← sum_image (f := fun h : ℕ => vinogradovCap M (N_j : ℝ) ((r : ℤ) * (h : ℤ))) hinj]
              exact sum_le_sum_of_subset_of_nonneg himg
                fun _ _ _ => vinogradovCap_nonneg hM hNjR_pos.le _
            have hgt_le :
                ∑ k₂ ∈ K_gt, vinogradovCap M (N_j : ℝ) ((r : ℤ) * ((k₁ : ℤ) - (k₂ : ℤ))) ≤
                  ∑ h ∈ Ioc 0 K_j, vinogradovCap M (N_j : ℝ) ((r : ℤ) * (h : ℤ)) := by
              have hinj : Set.InjOn (fun k₂ => k₂ - k₁) (K_gt : Set ℕ) := by
                intro a₁ h₁ a₂ h₂ heq
                have ha₁ : k₁ ≤ a₁ := not_lt.mp (mem_filter.mp (mem_coe.mp h₁)).2
                have ha₂ : k₁ ≤ a₂ := not_lt.mp (mem_filter.mp (mem_coe.mp h₂)).2
                dsimp only at heq; omega
              have hpt : ∀ k₂ ∈ K_gt,
                  vinogradovCap M (N_j : ℝ) ((r : ℤ) * ((k₁ : ℤ) - (k₂ : ℤ))) =
                    vinogradovCap M (N_j : ℝ) ((r : ℤ) * ((k₂ - k₁ : ℕ) : ℤ)) := by
                intro k₂ hk₂
                have hle : k₁ ≤ k₂ := not_lt.mp (mem_filter.mp hk₂).2
                have hneg : (r : ℤ) * ((k₁ : ℤ) - (k₂ : ℤ)) =
                    -((r : ℤ) * ((k₂ - k₁ : ℕ) : ℤ)) := by
                  rw [Nat.cast_sub hle]; ring
                rw [hneg, vinogradovCap_neg hM]
              have himg : K_gt.image (fun k₂ => k₂ - k₁) ⊆ Ioc 0 K_j := by
                intro h hh
                rcases mem_image.mp hh with ⟨k₂, hk₂, rfl⟩
                rcases mem_filter.mp hk₂ with ⟨hk₂_er, hnot_lt⟩
                have hne_k : k₂ ≠ k₁ := ne_of_mem_erase hk₂_er
                have hk₂_hi : k₂ ≤ K_j := (mem_Ioc.mp (mem_of_mem_erase hk₂_er)).2
                exact mem_Ioc.mpr ⟨by omega, by omega⟩
              rw [sum_congr rfl hpt,
                ← sum_image (f := fun h : ℕ => vinogradovCap M (N_j : ℝ) ((r : ℤ) * (h : ℤ))) hinj]
              exact sum_le_sum_of_subset_of_nonneg himg
                fun _ _ _ => vinogradovCap_nonneg hM hNjR_pos.le _
            change (∑ k₂ ∈ K_lt, _) + (∑ k₂ ∈ K_gt, _) + _ ≤ _
            linarith
          calc
            ∑ k₁ ∈ Ioc V K_j,
                (vaughanCoeffII V k₁) ^ 2 *
                  ∑ k₂ ∈ Ioc V K_j,
                    vinogradovCap M (N_j : ℝ) ((r : ℤ) * ((k₁ : ℤ) - (k₂ : ℤ)))
                ≤ ∑ k₁ ∈ Ioc V K_j,
                    (vaughanCoeffII V k₁) ^ 2 *
                      ((N_j : ℝ) + 2 * ∑ h ∈ Ioc 0 K_j,
                        vinogradovCap M (N_j : ℝ) ((r : ℤ) * (h : ℤ))) :=
                  sum_le_sum fun k₁ hk₁ =>
                    mul_le_mul_of_nonneg_left (hinner_k₂ k₁ hk₁) (sq_nonneg _)
            _ = (∑ k₁ ∈ Ioc V K_j, (vaughanCoeffII V k₁) ^ 2) *
                  ((N_j : ℝ) + 2 * ∑ h ∈ Ioc 0 K_j,
                    vinogradovCap M (N_j : ℝ) ((r : ℤ) * (h : ℤ))) :=
                  (sum_mul _ _ _).symm
        -- Combine `sum_Icc_divisors_card_sq_le` and `vinogradov_interval_sum_le` on `Ioc 0 K_j`.
        have hβ_sq :
            ∑ k₁ ∈ Ioc V K_j, (vaughanCoeffII V k₁) ^ 2 ≤
              ((X : ℝ) / (N_j : ℝ)) * ℒ ^ 3 := by
          have hsub_Kj : Ioc V K_j ⊆ Icc 1 K_j := fun k hk =>
            mem_Icc.mpr ⟨by have := (mem_Ioc.mp hk).1; omega, (mem_Ioc.mp hk).2⟩
          have hlogK_le : 1 + Real.log (K_j : ℝ) ≤ ℒ := by
            have hle : (K_j : ℝ) ≤ (X : ℝ) := by exact_mod_cast (hKj_le_L.trans (by omega : L ≤ X))
            have hl := Real.log_le_log (by exact_mod_cast hKj_ge1) hle
            dsimp [ℒ]; linarith
          have hlogK_nn : 0 ≤ 1 + Real.log (K_j : ℝ) := by
            have : 0 ≤ Real.log (K_j : ℝ) := Real.log_nonneg (by exact_mod_cast hKj_ge1)
            linarith
          calc
            ∑ k₁ ∈ Ioc V K_j, (vaughanCoeffII V k₁) ^ 2
                ≤ ∑ k₁ ∈ Icc 1 K_j, (vaughanCoeffII V k₁) ^ 2 :=
                  sum_le_sum_of_subset_of_nonneg hsub_Kj fun _ _ _ => sq_nonneg _
            _ ≤ ∑ k₁ ∈ Icc 1 K_j, ((k₁.divisors.card : ℕ) : ℝ) ^ 2 := by
                  refine sum_le_sum fun k₁ _ => ?_
                  rw [← sq_abs]
                  exact pow_le_pow_left₀ (abs_nonneg _) (abs_vaughanCoeffII_le_divisors_card V k₁) 2
            _ ≤ (K_j : ℝ) * (1 + Real.log (K_j : ℝ)) ^ 3 :=
                  sum_Icc_divisors_card_sq_le hKj_ge1
            _ ≤ ((X : ℝ) / (N_j : ℝ)) * ℒ ^ 3 :=
                  mul_le_mul hKj_le_XNj (pow_le_pow_left₀ hlogK_nn hlogK_le 3)
                    (pow_nonneg hlogK_nn 3) (by positivity)
        have hh_sum :
            (N_j : ℝ) + 2 * ∑ h ∈ Ioc 0 K_j, vinogradovCap M (N_j : ℝ) ((r : ℤ) * (h : ℤ)) ≤
              11 * (X : ℝ) * ρ * ℒ := by
          have hv := vinogradov_interval_sum_le hM hq1 hqQ hcop happrox hNjR_pos.le 0 K_j
          rw [Nat.sub_zero] at hv
          have hdiv_le : (((K_j / q + 1 : ℕ) : ℝ)) ≤ (K_j : ℝ) / (q : ℝ) + 1 := by
            have hn : (K_j / q) * q ≤ K_j := Nat.div_mul_le_self K_j q
            have hc : (((K_j / q) * q : ℕ) : ℝ) ≤ (K_j : ℝ) := by exact_mod_cast hn
            have hd : ((K_j / q : ℕ) : ℝ) ≤ (K_j : ℝ) / (q : ℝ) :=
              (le_div_iff₀ hqR_pos).mpr (by simpa [Nat.cast_mul] using hc)
            push_cast; linarith
          have hlogq_le : 1 + Real.log (q : ℝ) ≤ ℒ := by
            have hqX : (q : ℝ) ≤ (X : ℝ) := by exact_mod_cast (hqQ.trans hQX)
            have hl := Real.log_le_log hqR_pos hqX
            dsimp [ℒ]; linarith
          have hlogq_nn : 0 ≤ 1 + Real.log (q : ℝ) := by
            have : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq1)
            linarith
          have hKN_le : (K_j : ℝ) * (N_j : ℝ) ≤ (X : ℝ) :=
            (le_div_iff₀ hNjR_pos).mp hKj_le_XNj
          have hKNq_le : (K_j : ℝ) * (N_j : ℝ) / (q : ℝ) ≤ (X : ℝ) / (q : ℝ) :=
            div_le_div_of_nonneg_right hKN_le hqR_pos.le
          have hqQ_R : (q : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hqQ
          have hexp_v :
              (N_j : ℝ) + 2 * (((K_j : ℝ) / (q : ℝ) + 1) *
                (4 * (N_j : ℝ) + (q : ℝ) * (1 + Real.log (q : ℝ)))) =
              8 * ((K_j : ℝ) * (N_j : ℝ) / (q : ℝ)) + 9 * (N_j : ℝ) +
                2 * ((K_j : ℝ) + (q : ℝ)) * (1 + Real.log (q : ℝ)) := by
            field_simp [hqR_pos.ne']; ring
          have h1 :
              (N_j : ℝ) + 2 * ∑ h ∈ Ioc 0 K_j, vinogradovCap M (N_j : ℝ) ((r : ℤ) * (h : ℤ)) ≤
                8 * ((X : ℝ) / (q : ℝ)) + 9 * ((X : ℝ) / (V : ℝ)) +
                  2 * ((X : ℝ) / (U : ℝ) + (Q : ℝ)) * ℒ := by
            have hv' : ∑ h ∈ Ioc 0 K_j, vinogradovCap M (N_j : ℝ) ((r : ℤ) * (h : ℤ)) ≤
                ((K_j : ℝ) / (q : ℝ) + 1) * (4 * (N_j : ℝ) + (q : ℝ) * (1 + Real.log (q : ℝ))) :=
              hv.trans (mul_le_mul_of_nonneg_right hdiv_le (by positivity))
            have hm_Kq : ((K_j : ℝ) + (q : ℝ)) * (1 + Real.log (q : ℝ)) ≤
                ((X : ℝ) / (U : ℝ) + (Q : ℝ)) * ℒ :=
              mul_le_mul (add_le_add hKj_le_XU hqQ_R) hlogq_le hlogq_nn (by positivity)
            linarith [hexp_v]
          have h2 :
              8 * ((X : ℝ) / (q : ℝ)) + 9 * ((X : ℝ) / (V : ℝ)) +
                  2 * ((X : ℝ) / (U : ℝ) + (Q : ℝ)) * ℒ ≤
                11 * (X : ℝ) * ρ * ℒ := by
            have hXq_nn : 0 ≤ (X : ℝ) / (q : ℝ) := by positivity
            have hXV_nn : 0 ≤ (X : ℝ) / (V : ℝ) := by positivity
            have hXU_nn : 0 ≤ (X : ℝ) / (U : ℝ) := by positivity
            have hQR_nn : 0 ≤ (Q : ℝ) := Nat.cast_nonneg Q
            have hm_q : (8 * ((X : ℝ) / (q : ℝ))) * 1 ≤ (8 * ((X : ℝ) / (q : ℝ))) * ℒ :=
              mul_le_mul_of_nonneg_left hℒ_ge1 (by positivity)
            have hm_V : (9 * ((X : ℝ) / (V : ℝ))) * 1 ≤ (9 * ((X : ℝ) / (V : ℝ))) * ℒ :=
              mul_le_mul_of_nonneg_left hℒ_ge1 (by positivity)
            have hsum_le :
                8 * ((X : ℝ) / (q : ℝ)) + 9 * ((X : ℝ) / (V : ℝ)) +
                    2 * ((X : ℝ) / (U : ℝ) + (Q : ℝ)) ≤
                  11 * ((X : ℝ) / (q : ℝ) + (X : ℝ) / (V : ℝ) + (X : ℝ) / (U : ℝ) + (Q : ℝ)) := by
              linarith
            have hm_sum := mul_le_mul_of_nonneg_right hsum_le (by positivity : 0 ≤ ℒ)
            have hρ_expand :
                11 * ((X : ℝ) / (q : ℝ) + (X : ℝ) / (V : ℝ) + (X : ℝ) / (U : ℝ) + (Q : ℝ)) * ℒ =
                  11 * (X : ℝ) * ρ * ℒ := by
              dsimp only [ρ]
              field_simp [hXR_pos.ne', hqR_pos.ne', hVR_pos.ne', hUR_pos.ne']
            linarith
          exact h1.trans h2
        have hβ_nn : 0 ≤ ∑ k₁ ∈ Ioc V K_j, (vaughanCoeffII V k₁) ^ 2 :=
          sum_nonneg fun _ _ => sq_nonneg _
        have hh_nn : 0 ≤ (N_j : ℝ) + 2 * ∑ h ∈ Ioc 0 K_j,
            vinogradovCap M (N_j : ℝ) ((r : ℤ) * (h : ℤ)) := by
          have : 0 ≤ ∑ h ∈ Ioc 0 K_j, vinogradovCap M (N_j : ℝ) ((r : ℤ) * (h : ℤ)) :=
            sum_nonneg fun _ _ => vinogradovCap_nonneg hM hNjR_pos.le _
          linarith
        have hprod := mul_le_mul hβ_sq hh_sum hh_nn (by positivity)
        have hcancel_Nj :
            (((X : ℝ) / (N_j : ℝ)) * ℒ ^ 3) * (11 * (X : ℝ) * ρ * ℒ) =
              11 * (X : ℝ) ^ 2 / (N_j : ℝ) * ℒ ^ 4 * ρ := by ring
        exact hexp_sq.trans (hsym_decouple.trans (hprod.trans_eq hcancel_Nj))
      -- Combine `hfac1` and `hfac2` via real Cauchy–Schwarz (`Finset.sum_mul_sq_le_sq_mul_sq`).
      have hcs_sq :
          ‖∑ m ∈ M_j, (Λ m : ℂ) * F m‖ ^ 2 ≤
            (7 * (X : ℝ) * ℒ ^ 3 * Real.sqrt ρ) ^ 2 := by
        have htri : ‖∑ m ∈ M_j, (Λ m : ℂ) * F m‖ ≤ ∑ m ∈ M_j, Λ m * ‖F m‖ := by
          refine (norm_sum_le _ _).trans (sum_le_sum fun m _ => ?_)
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        have h1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
        have h2 := sum_mul_sq_le_sq_mul_sq M_j (fun m => Λ m) (fun m => ‖F m‖)
        have h3 := mul_le_mul hfac1 hfac2
          (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
        have hcancel :
            ((15 / 4 : ℝ) * (N_j : ℝ) * ℒ) * (11 * (X : ℝ) ^ 2 / (N_j : ℝ) * ℒ ^ 4 * ρ) =
              (165 / 4 : ℝ) * (X : ℝ) ^ 2 * ℒ ^ 5 * ρ := by
          field_simp [hNjR_pos.ne']
          ring
        have h49 : (7 * (X : ℝ) * ℒ ^ 3 * Real.sqrt ρ) ^ 2 =
            49 * (X : ℝ) ^ 2 * ℒ ^ 6 * ρ := by
          rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hρ_nn]
          ring
        have hℒ56 : ℒ ^ 5 ≤ ℒ ^ 6 := by
          have : ℒ ^ 5 * 1 ≤ ℒ ^ 5 * ℒ := mul_le_mul_of_nonneg_left hℒ_ge1 (by positivity)
          linarith [show ℒ ^ 5 * ℒ = ℒ ^ 6 by ring]
        have h41_49 : (165 / 4 : ℝ) * (X : ℝ) ^ 2 * ℒ ^ 5 * ρ ≤
            49 * (X : ℝ) ^ 2 * ℒ ^ 6 * ρ := by
          have hm1 : (165 / 4 : ℝ) * (X : ℝ) ^ 2 * ρ ≤ 49 * (X : ℝ) ^ 2 * ρ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg (X : ℝ))) hρ_nn
          have hm2 := mul_le_mul hm1 hℒ56 (by positivity) (by positivity)
          linarith [show ((165 / 4 : ℝ) * (X : ℝ) ^ 2 * ρ) * ℒ ^ 5 =
              (165 / 4 : ℝ) * (X : ℝ) ^ 2 * ℒ ^ 5 * ρ by ring,
            show (49 * (X : ℝ) ^ 2 * ρ) * ℒ ^ 6 = 49 * (X : ℝ) ^ 2 * ℒ ^ 6 * ρ by ring]
        linarith
      have hrhs_nn : 0 ≤ 7 * (X : ℝ) * ℒ ^ 3 * Real.sqrt ρ := by positivity
      exact le_of_pow_two_le_pow_two hrhs_nn hcs_sq
    · have hemp : M_j = ∅ := not_nonempty_iff_eq_empty.mp hne
      change ‖∑ m ∈ M_j, _‖ ≤ _
      rw [hemp, sum_empty, norm_zero]
      positivity
  -- Sum the `Nat.log 2 L + 1` shells using `Nat.log 2 L + 1 ≤ 2 * ℒ`.
  have hnum_shells : ((Nat.log 2 L + 1 : ℕ) : ℝ) ≤ 2 * ℒ := by
    have hlogL := natLog_two_le_two_mul_log (by omega : L ≤ X) (by omega : 1 ≤ X)
    dsimp [ℒ]
    push_cast; linarith
  calc
    ‖∑ j ∈ range (Nat.log 2 L + 1),
        ∑ m ∈ M_tot.filter (fun m => Nat.log 2 m = j), (Λ m : ℂ) * F m‖
        ≤ ∑ j ∈ range (Nat.log 2 L + 1),
            ‖∑ m ∈ M_tot.filter (fun m => Nat.log 2 m = j), (Λ m : ℂ) * F m‖ :=
          norm_sum_le _ _
    _ ≤ ∑ _j ∈ range (Nat.log 2 L + 1), (7 * (X : ℝ) * ℒ ^ 3 * Real.sqrt ρ) :=
          sum_le_sum hshell
    _ = ((Nat.log 2 L + 1 : ℕ) : ℝ) * (7 * (X : ℝ) * ℒ ^ 3 * Real.sqrt ρ) := by
          rw [sum_const, card_range, nsmul_eq_mul]
    _ ≤ (2 * ℒ) * (7 * (X : ℝ) * ℒ ^ 3 * Real.sqrt ρ) :=
          mul_le_mul_of_nonneg_right hnum_shells (by positivity)
    _ = 14 * (X : ℝ) * ℒ ^ 4 * Real.sqrt ρ := by ring

/-- Pure `Real.sqrt` eighth root `x^{1/8} = √(√(√x))`, avoiding `Real.rpow` dependencies. -/
def eighthRootReal (x : ℝ) : ℝ :=
  Real.sqrt (Real.sqrt (Real.sqrt x))

theorem eighthRootReal_nonneg (x : ℝ) : 0 ≤ eighthRootReal x :=
  Real.sqrt_nonneg _

theorem eighthRootReal_pow_eight {x : ℝ} (hx : 0 ≤ x) :
    (eighthRootReal x) ^ 8 = x := by
  unfold eighthRootReal
  have h1 : (Real.sqrt (Real.sqrt (Real.sqrt x))) ^ 2 = Real.sqrt (Real.sqrt x) :=
    Real.sq_sqrt (Real.sqrt_nonneg _)
  have h2 : (Real.sqrt (Real.sqrt x)) ^ 2 = Real.sqrt x :=
    Real.sq_sqrt (Real.sqrt_nonneg _)
  have h3 : (Real.sqrt x) ^ 2 = x := Real.sq_sqrt hx
  calc
    (Real.sqrt (Real.sqrt (Real.sqrt x))) ^ 8
        = (((Real.sqrt (Real.sqrt (Real.sqrt x))) ^ 2) ^ 2) ^ 2 := by ring
    _ = x := by rw [h1, h2, h3]

theorem one_le_eighthRootReal {x : ℝ} (hx : 1 ≤ x) : 1 ≤ eighthRootReal x := by
  unfold eighthRootReal
  have h1 : 1 ≤ Real.sqrt x := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hx
  have h2 : 1 ≤ Real.sqrt (Real.sqrt x) := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt h1
  rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt h2

/-- **Unconditional Vaughan–Vinogradov Exponential-Sum Bound on `oddVonMangoldt` Under a Coprime
Rational Approximation**:
whenever `0 < M`, `2 ≤ X`, `1 ≤ Q_*`, `Q_* < q ≤ Q`, `Q_* ≤ Q ≤ X / Q_*`, `q.Coprime a`, and
`|((q * r : ℕ) : ℤ) - ((a * M : ℕ) : ℤ)| * (Q : ℤ) < (M : ℤ)`, choosing
`U = V = Nat.sqrt (Nat.sqrt X)` proves unconditionally:
`‖expSum M X oddVonMangoldt r‖ ≤
  155 * X * (1 + log X)^4 * (1 / √Q_* + 1 / eighthRootReal X)`. -/
theorem norm_expSum_oddVonMangoldt_le_of_coprime_approx {M X Q_star Q r q a : ℕ}
    (hM : 0 < M) (hX : 2 ≤ X) (hQs : 1 ≤ Q_star)
    (hq_gt : Q_star < q) (hqQ : q ≤ Q) (hQs_Q : Q_star ≤ Q) (hQ_hi : Q * Q_star ≤ X)
    (hcop : q.Coprime a)
    (happrox : |((q * r : ℕ) : ℤ) - ((a * M : ℕ) : ℤ)| * (Q : ℤ) < (M : ℤ)) :
    ‖expSum M X oddVonMangoldt r‖ ≤
      155 * (X : ℝ) * (1 + Real.log (X : ℝ)) ^ 4 *
        (1 / Real.sqrt (Q_star : ℝ) + 1 / eighthRootReal (X : ℝ)) := by
  set U : ℕ := Nat.sqrt (Nat.sqrt X)
  have hW_pos : 1 ≤ Nat.sqrt X := Nat.sqrt_pos.mpr (by omega)
  have hU_pos : 1 ≤ U := Nat.sqrt_pos.mpr hW_pos
  have hq1 : 1 ≤ q := by omega
  have hQX : Q ≤ X := (Nat.le_mul_of_pos_right Q hQs).trans hQ_hi
  set ℒ : ℝ := 1 + Real.log (X : ℝ)
  have hlogX_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
  have hℒ_ge1 : 1 ≤ ℒ := by dsimp [ℒ]; linarith
  set y : ℝ := eighthRootReal (X : ℝ)
  have hy_ge1 : 1 ≤ y := one_le_eighthRootReal (by exact_mod_cast (by omega : 1 ≤ X))
  have hy_pos : 0 < y := lt_of_lt_of_le zero_lt_one hy_ge1
  have hy8 : y ^ 8 = (X : ℝ) := eighthRootReal_pow_eight (Nat.cast_nonneg X)
  have hQsR_pos : (0 : ℝ) < (Q_star : ℝ) := by exact_mod_cast hQs
  have hsqrtQs_pos : (0 : ℝ) < Real.sqrt (Q_star : ℝ) := Real.sqrt_pos.mpr hQsR_pos
  have hqR_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have hQR_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (hq1.trans hqQ)
  -- Key reciprocal & root comparisons (`1 / q ≤ 1 / Q_* ≤ 1 / √Q_*`, `U^2 ≤ y^4`, `y^2 ≤ 2 U`).
  have hinv_q_Qs : 1 / (q : ℝ) ≤ 1 / (Q_star : ℝ) :=
    one_div_le_one_div_of_le hQsR_pos (by exact_mod_cast hq_gt.le)
  have hinv_Q_Qs : 1 / (Q : ℝ) ≤ 1 / (Q_star : ℝ) :=
    one_div_le_one_div_of_le hQsR_pos (by exact_mod_cast hQs_Q)
  have hinv_Qs_sqrt : 1 / (Q_star : ℝ) ≤ 1 / Real.sqrt (Q_star : ℝ) := by
    have h1 : Real.sqrt (Q_star : ℝ) ≤ (Q_star : ℝ) := by
      have hsq : (Real.sqrt (Q_star : ℝ)) ^ 2 ≤ (Q_star : ℝ) ^ 2 := by
        rw [Real.sq_sqrt hQsR_pos.le]
        have hQs1 : (1 : ℝ) ≤ (Q_star : ℝ) := by exact_mod_cast hQs
        have hm := mul_le_mul_of_nonneg_left hQs1 hQsR_pos.le
        linarith [show (Q_star : ℝ) * (Q_star : ℝ) = (Q_star : ℝ) ^ 2 by ring]
      exact le_of_pow_two_le_pow_two hQsR_pos.le hsq
    exact one_div_le_one_div_of_le hsqrtQs_pos h1
  have hQX_inv : (Q : ℝ) / (X : ℝ) ≤ 1 / (Q_star : ℝ) := by
    have hXR_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
    rw [div_le_div_iff₀ hXR_pos hQsR_pos, one_mul]
    exact_mod_cast hQ_hi
  have hU_sq_le_y4 : ((U * U : ℕ) : ℝ) ≤ y ^ 4 := by
    have hnat1 : U * U ≤ Nat.sqrt X := Nat.sqrt_le (Nat.sqrt X)
    have hnat2 : Nat.sqrt X * Nat.sqrt X ≤ X := Nat.sqrt_le X
    have hR1 : ((U * U : ℕ) : ℝ) ≤ (Nat.sqrt X : ℝ) := by exact_mod_cast hnat1
    have hR2 : (Nat.sqrt X : ℝ) ^ 2 ≤ (y ^ 4) ^ 2 := by
      have hc : (Nat.sqrt X : ℝ) ^ 2 ≤ (X : ℝ) := by
        have h' : ((Nat.sqrt X * Nat.sqrt X : ℕ) : ℝ) ≤ (X : ℝ) := by exact_mod_cast hnat2
        simpa [sq, Nat.cast_mul] using h'
      linarith [show (y ^ 4) ^ 2 = y ^ 8 by ring, hy8]
    have hR3 : (Nat.sqrt X : ℝ) ≤ y ^ 4 :=
      le_of_pow_two_le_pow_two (by positivity) hR2
    exact hR1.trans hR3
  have hy4_le_Xy : y ^ 4 ≤ (X : ℝ) / y := by
    rw [le_div_iff₀ hy_pos, ← hy8]
    have hy3 : 1 ≤ y ^ 3 := one_le_pow₀ hy_ge1
    have hm := mul_le_mul_of_nonneg_left hy3 (by positivity : 0 ≤ y ^ 5)
    linarith [show y ^ 4 * y = y ^ 5 by ring, show y ^ 5 * y ^ 3 = y ^ 8 by ring]
  have h1_le_Xy : (1 : ℝ) ≤ (X : ℝ) / y := by
    have : (1 : ℝ) ≤ y ^ 4 := one_le_pow₀ hy_ge1
    exact this.trans hy4_le_Xy
  have hy2_le_2U : y ^ 2 ≤ 2 * (U : ℝ) := by
    have hw_lt : X < (Nat.sqrt X + 1) * (Nat.sqrt X + 1) := Nat.lt_succ_sqrt X
    have hu_lt : Nat.sqrt X < (U + 1) * (U + 1) := Nat.lt_succ_sqrt (Nat.sqrt X)
    have hw1_le : Nat.sqrt X + 1 ≤ 4 * (U * U) := by
      have h2U : U + 1 ≤ 2 * U := by omega
      have hsq_le : (U + 1) * (U + 1) ≤ (2 * U) * (2 * U) := Nat.mul_le_mul h2U h2U
      have h4 : (2 * U) * (2 * U) = 4 * (U * U) := by ring
      omega
    have hX_le_16 : X ≤ 16 * (U * U) * (U * U) := by
      have hmul := Nat.mul_le_mul hw1_le hw1_le
      have h16 : (4 * (U * U)) * (4 * (U * U)) = 16 * (U * U) * (U * U) := by ring
      omega
    have hR16 : y ^ 8 ≤ (2 * (U : ℝ)) ^ 4 := by
      rw [hy8]
      have hc : (X : ℝ) ≤ ((16 * (U * U) * (U * U) : ℕ) : ℝ) := by exact_mod_cast hX_le_16
      exact hc.trans_eq (by push_cast; ring)
    have hstep1 : y ^ 4 ≤ (2 * (U : ℝ)) ^ 2 :=
      le_of_pow_two_le_pow_two (by positivity)
        (by linarith [show (y ^ 4) ^ 2 = y ^ 8 by ring,
          show ((2 * (U : ℝ)) ^ 2) ^ 2 = (2 * (U : ℝ)) ^ 4 by ring])
    exact le_of_pow_two_le_pow_two (by positivity)
      (by linarith [show (y ^ 2) ^ 2 = y ^ 4 by ring])
  have hinv_U : 1 / (U : ℝ) ≤ 2 / y ^ 2 := by
    have hUR_pos : (0 : ℝ) < (U : ℝ) := by exact_mod_cast hU_pos
    rw [div_le_div_iff₀ hUR_pos (sq_pos_of_pos hy_pos)]
    linarith
  -- Apply `norm_expSum_oddVonMangoldt_sub_vonMangoldt_le` and `expSum_vonMangoldt_eq_vaughan_sum`.
  set L : ℕ := X - 1
  let B_unit : ℝ := (X : ℝ) * ℒ ^ 4 * (1 / Real.sqrt (Q_star : ℝ) + 1 / y)
  have hXy_le_B : (X : ℝ) / y * ℒ ^ 4 ≤ B_unit := by
    dsimp [B_unit]
    have : 0 ≤ (X : ℝ) * ℒ ^ 4 * (1 / Real.sqrt (Q_star : ℝ)) := by positivity
    linarith [show (X : ℝ) / y * ℒ ^ 4 = (X : ℝ) * ℒ ^ 4 * (1 / y) by ring]
  have hXQs_le_B : ((X : ℝ) / (Q_star : ℝ)) * ℒ ^ 4 ≤ B_unit := by
    dsimp [B_unit]
    have h1 : (X : ℝ) * ℒ ^ 4 * (1 / (Q_star : ℝ)) ≤
        (X : ℝ) * ℒ ^ 4 * (1 / Real.sqrt (Q_star : ℝ)) :=
      mul_le_mul_of_nonneg_left hinv_Qs_sqrt (by positivity)
    have h2 : 0 ≤ (X : ℝ) * ℒ ^ 4 * (1 / y) := by positivity
    linarith [show ((X : ℝ) / (Q_star : ℝ)) * ℒ ^ 4 = (X : ℝ) * ℒ ^ 4 * (1 / (Q_star : ℝ)) by ring]
  -- 1. Even-power discrepancy `≤ 1 * B_unit`.
  have heven_le : ‖expSum M X oddVonMangoldt r - expSum M X (fun n => Λ n) r‖ ≤ B_unit := by
    have h1 := norm_expSum_oddVonMangoldt_sub_vonMangoldt_le M X r
    have h2 : (Nat.log 2 (X - 1) : ℝ) * Real.log 2 ≤ ℒ := by
      by_cases hL0 : X - 1 = 0
      · rw [hL0]; simp; linarith
      · have hpow : (2 : ℝ) ^ (Nat.log 2 (X - 1)) ≤ (X : ℝ) := by
          have hn : 2 ^ (Nat.log 2 (X - 1)) ≤ X :=
            (Nat.pow_log_le_self 2 hL0).trans (Nat.sub_le X 1)
          exact_mod_cast hn
        have hl := Real.log_le_log (by positivity) hpow
        rw [Real.log_pow] at hl
        dsimp [ℒ]; linarith
    have h3 : ℒ ≤ ((X : ℝ) / y) * ℒ ^ 4 := by
      have hℒ3 : 1 ≤ ℒ ^ 3 := one_le_pow₀ hℒ_ge1
      have hmul : 1 * 1 ≤ ((X : ℝ) / y) * ℒ ^ 3 :=
        mul_le_mul h1_le_Xy hℒ3 zero_le_one (by positivity)
      have hm2 := mul_le_mul_of_nonneg_right hmul (by positivity : 0 ≤ ℒ)
      linarith [show (((X : ℝ) / y) * ℒ ^ 3) * ℒ = ((X : ℝ) / y) * ℒ ^ 4 by ring]
    exact h1.trans (h2.trans (h3.trans hXy_le_B))
  -- 2. Vaughan Term 0 `≤ 2 * B_unit`.
  have hterm0_le :
      ‖∑ n ∈ Icc 1 (min L U), (Λ n : ℂ) * eChar M ((r : ℤ) * (n : ℤ))‖ ≤ 2 * B_unit := by
    have h1 : ‖∑ n ∈ Icc 1 (min L U), (Λ n : ℂ) * eChar M ((r : ℤ) * (n : ℤ))‖ ≤
        (15 / 8 : ℝ) * (U : ℝ) := by
      calc
        ‖∑ n ∈ Icc 1 (min L U), (Λ n : ℂ) * eChar M ((r : ℤ) * (n : ℤ))‖
            ≤ ∑ n ∈ Icc 1 (min L U), ‖(Λ n : ℂ) * eChar M ((r : ℤ) * (n : ℤ))‖ :=
              norm_sum_le _ _
        _ ≤ ∑ n ∈ Icc 1 U, Λ n := by
              refine (sum_le_sum fun n _ => ?_).trans
                (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right (min_le_right _ _))
                  fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
              rw [norm_mul, norm_eChar, mul_one, Complex.norm_real, Real.norm_eq_abs,
                abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        _ = Chebyshev.psi (U : ℝ) := by
              rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast]
              have h0 : Icc 0 U = insert 0 (Icc 1 U) := by
                ext x; simp only [mem_Icc, mem_insert]; omega
              rw [h0, sum_insert (by simp), ArithmeticFunction.map_zero, zero_add]
        _ ≤ (15 / 8 : ℝ) * (U : ℝ) := chebyshev_psi_nat_le_fifteen_eighths U
    have hU_le_Xy : (U : ℝ) ≤ (X : ℝ) / y := by
      have hU_UU : (U : ℝ) ≤ ((U * U : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_mul_of_pos_right U hU_pos
      exact (hU_UU.trans hU_sq_le_y4).trans hy4_le_Xy
    have hℒ4 : 1 ≤ ℒ ^ 4 := one_le_pow₀ hℒ_ge1
    have h2 : (15 / 8 : ℝ) * (U : ℝ) ≤ 2 * (((X : ℝ) / y) * ℒ ^ 4) := by
      have hm : (U : ℝ) * 1 ≤ ((X : ℝ) / y) * ℒ ^ 4 :=
        mul_le_mul hU_le_Xy hℒ4 zero_le_one (by positivity)
      linarith
    linarith [hXy_le_B]
  -- Shared hyperbolic bound for any `C ≤ min L (U * U)`:
  -- `ℒ * ∑_{c = 1}^C vinogradovCap M (X / c) (r * c) ≤ 57 * B_unit`.
  have hhyp_common : ∀ C : ℕ, C ≤ min L (U * U) →
      ℒ * ∑ c ∈ Icc 1 C, vinogradovCap M ((X : ℝ) / (c : ℝ)) ((r : ℤ) * (c : ℤ)) ≤
        57 * B_unit := by
    intro C hC_le
    have hCX : C ≤ X := (hC_le.trans (min_le_left _ _)).trans (Nat.sub_le X 1)
    have hCUU : (C : ℝ) ≤ y ^ 4 := by
      have hc : (C : ℝ) ≤ ((U * U : ℕ) : ℝ) := by
        exact_mod_cast (hC_le.trans (min_le_right _ _))
      exact hc.trans hU_sq_le_y4
    have hC_Xy : (C : ℝ) ≤ (X : ℝ) / y := hCUU.trans hy4_le_Xy
    have hv := vinogradov_hyperbolic_sum_le hM hq1 hqQ hcop happrox X C
    have hlogC : (Nat.log 2 C : ℝ) ≤ 2 * Real.log (X : ℝ) :=
      natLog_two_le_two_mul_log hCX (by omega)
    have hlog5 : ((Nat.log 2 C + 5 : ℕ) : ℝ) ≤ 5 * ℒ := by
      dsimp [ℒ]; push_cast; linarith
    have hlog3 : ((Nat.log 2 C + 3 : ℕ) : ℝ) ≤ 3 * ℒ := by
      dsimp [ℒ]; push_cast; linarith
    have hlogq : 1 + Real.log (q : ℝ) ≤ ℒ := by
      have hqX : (q : ℝ) ≤ (X : ℝ) := by exact_mod_cast (hqQ.trans hQX)
      have hl := Real.log_le_log hqR_pos hqX
      dsimp [ℒ]; linarith
    have hlogq_nn : 0 ≤ 1 + Real.log (q : ℝ) := by
      have : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq1)
      linarith
    have hq_le_XQs : (q : ℝ) ≤ (X : ℝ) / (Q_star : ℝ) := by
      have hqQ_R : (q : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hqQ
      have hQ_XQs : (Q : ℝ) ≤ (X : ℝ) / (Q_star : ℝ) :=
        (le_div_iff₀ hQsR_pos).mpr (by exact_mod_cast hQ_hi)
      exact hqQ_R.trans hQ_XQs
    have h1 : ((Nat.log 2 C + 5 : ℕ) : ℝ) * (4 * (X : ℝ) / (q : ℝ)) ≤
        20 * ((X : ℝ) / (Q_star : ℝ)) * ℒ := by
      have hXq : 4 * (X : ℝ) / (q : ℝ) ≤ 4 * ((X : ℝ) / (Q_star : ℝ)) := by
        have hm := mul_le_mul_of_nonneg_left hinv_q_Qs (by positivity : (0 : ℝ) ≤ 4 * (X : ℝ))
        linarith [show 4 * (X : ℝ) * (1 / (q : ℝ)) = 4 * (X : ℝ) / (q : ℝ) by ring,
          show 4 * (X : ℝ) * (1 / (Q_star : ℝ)) = 4 * ((X : ℝ) / (Q_star : ℝ)) by ring]
      have hm := mul_le_mul hlog5 hXq (by positivity) (by positivity)
      linarith
    have h2 : 32 * (X : ℝ) / (Q : ℝ) ≤ 32 * ((X : ℝ) / (Q_star : ℝ)) * ℒ := by
      have hm1 := mul_le_mul_of_nonneg_left hinv_Q_Qs (by positivity : (0 : ℝ) ≤ 32 * (X : ℝ))
      have hm2 : 32 * ((X : ℝ) / (Q_star : ℝ)) * 1 ≤ 32 * ((X : ℝ) / (Q_star : ℝ)) * ℒ :=
        mul_le_mul_of_nonneg_left hℒ_ge1 (by positivity)
      linarith [show 32 * (X : ℝ) * (1 / (Q : ℝ)) = 32 * (X : ℝ) / (Q : ℝ) by ring,
        show 32 * (X : ℝ) * (1 / (Q_star : ℝ)) = 32 * ((X : ℝ) / (Q_star : ℝ)) by ring]
    have h3 : (2 * (C : ℝ) + ((Nat.log 2 C + 3 : ℕ) : ℝ) * (q : ℝ)) * (1 + Real.log (q : ℝ)) ≤
        2 * ((X : ℝ) / y) * ℒ + 3 * ((X : ℝ) / (Q_star : ℝ)) * ℒ ^ 2 := by
      have ha : ((Nat.log 2 C + 3 : ℕ) : ℝ) * (q : ℝ) ≤ (3 * ℒ) * ((X : ℝ) / (Q_star : ℝ)) :=
        mul_le_mul hlog3 hq_le_XQs (Nat.cast_nonneg q) (by positivity)
      have hb : 2 * (C : ℝ) + ((Nat.log 2 C + 3 : ℕ) : ℝ) * (q : ℝ) ≤
          2 * ((X : ℝ) / y) + 3 * ((X : ℝ) / (Q_star : ℝ)) * ℒ := by linarith
      have hc := mul_le_mul hb hlogq hlogq_nn (by positivity)
      exact hc.trans_eq (by ring)
    have hv_tot :
        ∑ c ∈ Icc 1 C, vinogradovCap M ((X : ℝ) / (c : ℝ)) ((r : ℤ) * (c : ℤ)) ≤
          55 * ((X : ℝ) / (Q_star : ℝ)) * ℒ ^ 2 + 2 * ((X : ℝ) / y) * ℒ := by
      have hℒ_sq : ℒ ≤ ℒ ^ 2 := by
        have hm := mul_le_mul_of_nonneg_left hℒ_ge1 (by positivity : 0 ≤ ℒ)
        linarith [show ℒ * ℒ = ℒ ^ 2 by ring]
      have hm52 : 52 * ((X : ℝ) / (Q_star : ℝ)) * ℒ ≤ 52 * ((X : ℝ) / (Q_star : ℝ)) * ℒ ^ 2 :=
        mul_le_mul_of_nonneg_left hℒ_sq (by positivity)
      linarith [hv, h1, h2, h3, hm52]
    have hmul_ℒ := mul_le_mul_of_nonneg_left hv_tot (by positivity : 0 ≤ ℒ)
    have hℒ34 : ℒ ^ 3 ≤ ℒ ^ 4 := by
      have : ℒ ^ 3 * 1 ≤ ℒ ^ 3 * ℒ := mul_le_mul_of_nonneg_left hℒ_ge1 (by positivity)
      linarith [show ℒ ^ 3 * ℒ = ℒ ^ 4 by ring]
    have hℒ24 : ℒ ^ 2 ≤ ℒ ^ 4 := by
      have : ℒ ^ 2 * 1 ≤ ℒ ^ 2 * ℒ := mul_le_mul_of_nonneg_left hℒ_ge1 (by positivity)
      linarith [show ℒ ^ 2 * ℒ = ℒ ^ 3 by ring, hℒ34]
    have hstep :
        ℒ * (55 * ((X : ℝ) / (Q_star : ℝ)) * ℒ ^ 2 + 2 * ((X : ℝ) / y) * ℒ) ≤
          55 * (((X : ℝ) / (Q_star : ℝ)) * ℒ ^ 4) + 2 * (((X : ℝ) / y) * ℒ ^ 4) := by
      have ha : 55 * ((X : ℝ) / (Q_star : ℝ)) * ℒ ^ 3 ≤ 55 * ((X : ℝ) / (Q_star : ℝ)) * ℒ ^ 4 :=
        mul_le_mul_of_nonneg_left hℒ34 (by positivity)
      have hb : 2 * ((X : ℝ) / y) * ℒ ^ 2 ≤ 2 * ((X : ℝ) / y) * ℒ ^ 4 :=
        mul_le_mul_of_nonneg_left hℒ24 (by positivity)
      linarith [show ℒ * (55 * ((X : ℝ) / (Q_star : ℝ)) * ℒ ^ 2 + 2 * ((X : ℝ) / y) * ℒ) =
          55 * ((X : ℝ) / (Q_star : ℝ)) * ℒ ^ 3 + 2 * ((X : ℝ) / y) * ℒ ^ 2 by ring]
    linarith [hmul_ℒ, hstep, hXQs_le_B, hXy_le_B]
  -- 3. Vaughan Type I_B `≤ 57 * B_unit`.
  have hIB_le :
      ‖∑ d ∈ Icc 1 (min L U),
          ((μ d : ℝ) : ℂ) *
            ∑ k ∈ Icc 1 (L / d),
              (Real.log (k : ℝ) : ℂ) * eChar M (((r * d : ℕ) : ℤ) * (k : ℤ))‖ ≤
        57 * B_unit := by
    have hC_sub : min L U ≤ min L (U * U) :=
      min_le_min_left L (Nat.le_mul_of_pos_right U hU_pos)
    calc
      ‖∑ d ∈ Icc 1 (min L U),
          ((μ d : ℝ) : ℂ) *
            ∑ k ∈ Icc 1 (L / d),
              (Real.log (k : ℝ) : ℂ) * eChar M (((r * d : ℕ) : ℤ) * (k : ℤ))‖
          ≤ ∑ d ∈ Icc 1 (min L U),
              ‖((μ d : ℝ) : ℂ) *
                ∑ k ∈ Icc 1 (L / d),
                  (Real.log (k : ℝ) : ℂ) * eChar M (((r * d : ℕ) : ℤ) * (k : ℤ))‖ :=
            norm_sum_le _ _
      _ ≤ ∑ d ∈ Icc 1 (min L U),
            ℒ * vinogradovCap M ((X : ℝ) / (d : ℝ)) ((r : ℤ) * (d : ℤ)) := by
            refine sum_le_sum fun d hd => ?_
            rcases mem_Icc.mp hd with ⟨hd1, _⟩
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            have hm1 : |(μ d : ℝ)| ≤ 1 := by
              exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
            have h1 := mul_le_of_le_one_left
              (norm_nonneg (∑ k ∈ Icc 1 (L / d),
                (Real.log (k : ℝ) : ℂ) * eChar M (((r * d : ℕ) : ℤ) * (k : ℤ)))) hm1
            have hab := norm_sum_Icc_log_mul_eChar_le hM (L / d) ((r * d : ℕ) : ℤ)
            have hcast_rd : ((r * d : ℕ) : ℤ) = (r : ℤ) * (d : ℤ) := Nat.cast_mul r d
            rw [hcast_rd] at hab
            have hLd_le_Xd : ((L / d : ℕ) : ℝ) ≤ (X : ℝ) / (d : ℝ) := by
              have hdR_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
              rw [le_div_iff₀ hdR_pos]
              have hn : (L / d) * d ≤ X := (Nat.div_mul_le_self L d).trans (Nat.sub_le X 1)
              exact_mod_cast hn
            have hlog_Ld : Real.log ((L / d : ℕ) : ℝ) ≤ ℒ := by
              by_cases h0 : L / d = 0
              · rw [h0, Nat.cast_zero, Real.log_zero]; linarith
              · have hleX : ((L / d : ℕ) : ℝ) ≤ (X : ℝ) := by
                  exact_mod_cast ((Nat.div_le_self L d).trans (Nat.sub_le X 1))
                have hl := Real.log_le_log (by exact_mod_cast (Nat.pos_of_ne_zero h0)) hleX
                dsimp [ℒ]; linarith
            by_cases h0 : L / d = 0
            · have hzero :
                  ‖∑ k ∈ Icc 1 (L / d),
                    (Real.log (k : ℝ) : ℂ) * eChar M (((r * d : ℕ) : ℤ) * (k : ℤ))‖ = 0 := by
                rw [h0, Icc_eq_empty (by decide : ¬ (1 ≤ 0)), sum_empty, norm_zero]
              rw [hzero, mul_zero]
              exact mul_nonneg (by linarith) (vinogradovCap_nonneg hM (by positivity) _)
            · have hlog_nn : 0 ≤ Real.log ((L / d : ℕ) : ℝ) :=
                Real.log_nonneg (by exact_mod_cast (Nat.pos_of_ne_zero h0))
              have hcap_mono := vinogradovCap_mono M hLd_le_Xd ((r : ℤ) * (d : ℤ))
              have hm2 := mul_le_mul hlog_Ld hcap_mono
                (vinogradovCap_nonneg hM (Nat.cast_nonneg _) _) (by linarith)
              exact h1.trans (hab.trans hm2)
      _ = ℒ * ∑ d ∈ Icc 1 (min L U),
            vinogradovCap M ((X : ℝ) / (d : ℝ)) ((r : ℤ) * (d : ℤ)) :=
            (mul_sum _ _ _).symm
      _ ≤ 57 * B_unit := hhyp_common (min L U) hC_sub
  -- 4. Vaughan Type I_A `≤ 57 * B_unit`.
  have hIA_le :
      ‖∑ c ∈ Icc 1 (min L (U * U)),
          (vaughanCoeffIA U U c : ℂ) * flatExpSum M (L / c + 1) ((r * c : ℕ) : ℤ)‖ ≤
        57 * B_unit := by
    calc
      ‖∑ c ∈ Icc 1 (min L (U * U)),
          (vaughanCoeffIA U U c : ℂ) * flatExpSum M (L / c + 1) ((r * c : ℕ) : ℤ)‖
          ≤ ∑ c ∈ Icc 1 (min L (U * U)),
              ‖(vaughanCoeffIA U U c : ℂ) * flatExpSum M (L / c + 1) ((r * c : ℕ) : ℤ)‖ :=
            norm_sum_le _ _
      _ ≤ ∑ c ∈ Icc 1 (min L (U * U)),
            ℒ * vinogradovCap M ((X : ℝ) / (c : ℝ)) ((r : ℤ) * (c : ℤ)) := by
            refine sum_le_sum fun c hc => ?_
            rcases mem_Icc.mp hc with ⟨hc1, hc_hi⟩
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            have hc_le_X : (c : ℝ) ≤ (X : ℝ) := by
              exact_mod_cast ((hc_hi.trans (min_le_left _ _)).trans (Nat.sub_le X 1))
            have hcoeff : |vaughanCoeffIA U U c| ≤ ℒ := by
              have h1 := (abs_vaughanCoeffIA_le_log U U hc1).trans
                (Real.log_le_log (by exact_mod_cast hc1) hc_le_X)
              dsimp [ℒ]; linarith
            have hLc_Xd : ((L / c + 1 - 1 : ℕ) : ℝ) ≤ (X : ℝ) / (c : ℝ) := by
              rw [Nat.add_sub_cancel]
              have hcR_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc1
              rw [le_div_iff₀ hcR_pos]
              have hn : (L / c) * c ≤ X := (Nat.div_mul_le_self L c).trans (Nat.sub_le X 1)
              exact_mod_cast hn
            have hflat := norm_flatExpSum_le_vinogradovCap hM (L / c + 1) hLc_Xd ((r * c : ℕ) : ℤ)
            rw [Nat.cast_mul] at hflat
            exact mul_le_mul hcoeff hflat (norm_nonneg _) (by linarith)
      _ = ℒ * ∑ c ∈ Icc 1 (min L (U * U)),
            vinogradovCap M ((X : ℝ) / (c : ℝ)) ((r : ℤ) * (c : ℤ)) :=
            (mul_sum _ _ _).symm
      _ ≤ 57 * B_unit := hhyp_common (min L (U * U)) le_rfl
  -- 5. Vaughan Type II `≤ 38 * B_unit` (`14 * 2 * 1.35 < 38`; in fact `Real.sqrt ρ ≤ 2 / √Q_* + 2 / y`, so `14 * 2 = 28 ≤ 38`!).
  have hII_le :
      ‖∑ m ∈ Ioc U L,
          (Λ m : ℂ) *
            ∑ k ∈ Ioc U (L / m),
              (vaughanCoeffII U k : ℂ) * eChar M (((r * m : ℕ) : ℤ) * (k : ℤ))‖ ≤
        28 * B_unit := by
    have hvII := norm_vaughanTypeII_expSum_le (U := U) (V := U) hM hX hU_pos hU_pos
      hq1 hqQ hQX hcop happrox
    have hsqrt_le :
        Real.sqrt (1 / (q : ℝ) + 1 / (U : ℝ) + 1 / (U : ℝ) + (Q : ℝ) / (X : ℝ)) ≤
          2 * (1 / Real.sqrt (Q_star : ℝ) + 1 / y) := by
      have hrhs_nn : 0 ≤ 2 * (1 / Real.sqrt (Q_star : ℝ) + 1 / y) := by positivity
      rw [Real.sqrt_le_left hrhs_nn]
      have hsq1 : (1 / Real.sqrt (Q_star : ℝ)) ^ 2 = 1 / (Q_star : ℝ) := by
        rw [div_pow, one_pow, Real.sq_sqrt hQsR_pos.le]
      have hsq2 : (1 / y) ^ 2 = 1 / y ^ 2 := by rw [div_pow, one_pow]
      have hcross_nn : 0 ≤ (1 / Real.sqrt (Q_star : ℝ)) * (1 / y) := by positivity
      have hexp_sq :
          (2 * (1 / Real.sqrt (Q_star : ℝ) + 1 / y)) ^ 2 =
            4 * (1 / (Q_star : ℝ)) + 8 * ((1 / Real.sqrt (Q_star : ℝ)) * (1 / y)) +
              2 * (2 / y ^ 2) := by
        calc
          (2 * (1 / Real.sqrt (Q_star : ℝ) + 1 / y)) ^ 2
              = 4 * (1 / Real.sqrt (Q_star : ℝ)) ^ 2 +
                  8 * ((1 / Real.sqrt (Q_star : ℝ)) * (1 / y)) +
                  4 * (1 / y) ^ 2 := by ring
          _ = 4 * (1 / (Q_star : ℝ)) + 8 * ((1 / Real.sqrt (Q_star : ℝ)) * (1 / y)) +
                2 * (2 / y ^ 2) := by rw [hsq1, hsq2]; ring
      have h1_Qs_nn : 0 ≤ 1 / (Q_star : ℝ) := by positivity
      linarith [hinv_q_Qs, hQX_inv, hinv_U, hcross_nn, h1_Qs_nn, hexp_sq]
    calc
      ‖∑ m ∈ Ioc U L,
          (Λ m : ℂ) *
            ∑ k ∈ Ioc U (L / m),
              (vaughanCoeffII U k : ℂ) * eChar M (((r * m : ℕ) : ℤ) * (k : ℤ))‖
          ≤ 14 * (X : ℝ) * ℒ ^ 4 *
              Real.sqrt (1 / (q : ℝ) + 1 / (U : ℝ) + 1 / (U : ℝ) + (Q : ℝ) / (X : ℝ)) := hvII
      _ ≤ 14 * (X : ℝ) * ℒ ^ 4 * (2 * (1 / Real.sqrt (Q_star : ℝ) + 1 / y)) :=
            mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
      _ = 28 * B_unit := by dsimp [B_unit]; ring
  -- Assemble all 5 pieces: `1 + 2 + 57 + 57 + 28 = 145 ≤ 155`!
  have hsplit_odd :
      expSum M X oddVonMangoldt r =
        (expSum M X oddVonMangoldt r - expSum M X (fun n => Λ n) r) +
          expSum M X (fun n => Λ n) r := by ring
  rw [hsplit_odd]
  nth_rw 2 [expSum_vonMangoldt_eq_vaughan_sum M X U U r]
  set S₀ := ∑ n ∈ Icc 1 (min L U), (Λ n : ℂ) * eChar M ((r : ℤ) * (n : ℤ))
  set S_IB := ∑ d ∈ Icc 1 (min L U),
    ((μ d : ℝ) : ℂ) * ∑ k ∈ Icc 1 (L / d),
      (Real.log (k : ℝ) : ℂ) * eChar M (((r * d : ℕ) : ℤ) * (k : ℤ))
  set S_IA := ∑ c ∈ Icc 1 (min L (U * U)),
    (vaughanCoeffIA U U c : ℂ) * flatExpSum M (L / c + 1) ((r * c : ℕ) : ℤ)
  set S_II := ∑ m ∈ Ioc U L,
    (Λ m : ℂ) * ∑ k ∈ Ioc U (L / m),
      (vaughanCoeffII U k : ℂ) * eChar M (((r * m : ℕ) : ℤ) * (k : ℤ))
  have htri_all :
      ‖(expSum M X oddVonMangoldt r - expSum M X (fun n => Λ n) r) +
          (S₀ + S_IB - S_IA + S_II)‖ ≤
        ‖expSum M X oddVonMangoldt r - expSum M X (fun n => Λ n) r‖ +
          ‖S₀‖ + ‖S_IB‖ + ‖S_IA‖ + ‖S_II‖ := by
    have t1 := norm_add_le (expSum M X oddVonMangoldt r - expSum M X (fun n => Λ n) r)
      (S₀ + S_IB - S_IA + S_II)
    have t2 := norm_add_le (S₀ + S_IB - S_IA) S_II
    have t3 := norm_sub_le (S₀ + S_IB) S_IA
    have t4 := norm_add_le S₀ S_IB
    linarith
  have hB_nn : 0 ≤ B_unit := by dsimp [B_unit]; positivity
  have h155 : 155 * (X : ℝ) * ℒ ^ 4 * (1 / Real.sqrt (Q_star : ℝ) + 1 / y) = 155 * B_unit := by
    dsimp [B_unit]; ring
  rw [h155]
  linarith [htri_all, heven_le, hterm0_le, hIB_le, hIA_le, hII_le, hB_nn]

/-- **Unconditional Minor-Arc Sup-Norm Theorem on Complete Farey Minor Arcs**:
whenever `0 < M`, `2 ≤ X`, `1 ≤ Q_*`, `Q_* ^ 2 ≤ X`, `M ≤ (H + 1) * (X / Q_*)`, and every
`q ∈ Icc 1 Q_*` divides `M`, **every** minor-arc frequency
`r ∈ range M \ fareyMajorArcs M Q_* H` satisfies
`‖expSum M X oddVonMangoldt r‖ ≤
  155 * X * (1 + log X)^4 * (1 / √Q_* + 1 / eighthRootReal X)`. -/
theorem norm_expSum_oddVonMangoldt_le_on_fareyMinorArcs {M X Q_star H r : ℕ}
    (hM : 0 < M) (hX : 2 ≤ X) (hQs : 1 ≤ Q_star) (hQs_sq : Q_star ^ 2 ≤ X)
    (hcover : M ≤ (H + 1) * (X / Q_star))
    (hdvdM : ∀ q ∈ Icc 1 Q_star, q ∣ M)
    (hr : r ∈ range M \ fareyMajorArcs M Q_star H) :
    ‖expSum M X oddVonMangoldt r‖ ≤
      155 * (X : ℝ) * (1 + Real.log (X : ℝ)) ^ 4 *
        (1 / Real.sqrt (Q_star : ℝ) + 1 / eighthRootReal (X : ℝ)) := by
  set Q : ℕ := X / Q_star
  have hQs_Q : Q_star ≤ Q :=
    (Nat.le_div_iff_mul_le hQs).mpr (by rwa [← sq])
  have hQ_pos : 0 < Q := lt_of_lt_of_le hQs hQs_Q
  have hQ_hi : Q * Q_star ≤ X := Nat.div_mul_le_self X Q_star
  obtain ⟨q, a, hq_gt, hqQ, hcop, happrox⟩ :=
    exists_coprime_approx_of_not_mem_fareyMajorArcs hM hQ_pos hcover hdvdM hr
  exact norm_expSum_oddVonMangoldt_le_of_coprime_approx hM hX hQs hq_gt hqQ hQs_Q hQ_hi hcop happrox


/-! ## 4. Quantitative Dyadic Exceptional-Set Bound & Siegel–Walfisz Zero-Density Theorem -/

/-- Upper bound on the aggregated Farey major-arc harmonic error across `1 ≤ q ≤ Q_*` on the
canonical factorial grid `M = 2 * (Q_*!) * X`, `H = 4 * Q_* * (Q_*!)`: the phantom factorial
factor `(Q_*!)` cancels out of `(2 * H + 1) / M`, `B_q * H`, and `M / (2 * H)`, while
`H ≤ X ^ (Q_* + 1)` bounds `1 + log H ≤ 2 * Q_* * (1 + log X)`. -/
theorem sum_Icc_majorArcModulusHarmonicError_factorial_le {X Q_star : ℕ}
    (hX : 10 ≤ X) (hQs : 2 ≤ Q_star) (hQs_cube : 5 * Q_star ^ 3 ≤ X)
    {E_unif : ℝ} (hE_nn : 0 ≤ E_unif) :
    let Q₀ : ℕ := Nat.factorial Q_star
    let M : ℕ := 2 * Q₀ * X
    let H : ℕ := 4 * Q_star * Q₀
    let ℒ : ℝ := 1 + Real.log (X : ℝ)
    ∑ q ∈ Icc 1 Q_star, majorArcModulusHarmonicError M X H (fun _ => E_unif) q ≤
      1500 * ((Q_star : ℝ) ^ 7) * (ℒ + E_unif) ^ 2 / (X : ℝ) +
        38 * ((Q_star : ℝ) ^ 3) * ℒ * (ℒ + E_unif) := by
  set Q₀ : ℕ := Nat.factorial Q_star
  set M : ℕ := 2 * Q₀ * X
  set H : ℕ := 4 * Q_star * Q₀
  set ℒ : ℝ := 1 + Real.log (X : ℝ)
  have hQ₀_pos : 1 ≤ Q₀ := Nat.factorial_pos Q_star
  have hQ₀R_pos : (0 : ℝ) < (Q₀ : ℝ) := by exact_mod_cast hQ₀_pos
  have hXR_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hQsR_pos : (0 : ℝ) < (Q_star : ℝ) := by exact_mod_cast (by omega : 0 < Q_star)
  have hM_pos : 0 < M := Nat.mul_pos (Nat.mul_pos (by decide) hQ₀_pos) (by omega)
  have hMR_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
  have hlogX_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
  have hℒ_ge1 : 1 ≤ ℒ := by dsimp [ℒ]; linarith
  -- Bound `1 + Real.log (H : ℝ) ≤ 2 * (Q_star : ℝ) * ℒ` via `H ≤ X ^ (Q_star + 1)`.
  have hlogH_le : 1 + Real.log (H : ℝ) ≤ 2 * (Q_star : ℝ) * ℒ := by
    have h4Qs_le_X : 4 * Q_star ≤ X := by
      have h1 : 4 * Q_star ≤ 5 * Q_star ^ 3 := by
        have hsq : 1 ≤ Q_star ^ 2 := Nat.pow_pos (by omega)
        have hmul : 4 * Q_star * 1 ≤ 4 * Q_star * Q_star ^ 2 :=
          Nat.mul_le_mul_left (4 * Q_star) hsq
        have hcube : 4 * Q_star * Q_star ^ 2 = 4 * (Q_star ^ 3) := by ring
        rw [mul_one, hcube] at hmul
        omega
      exact h1.trans hQs_cube
    have hQs_le_X : Q_star ≤ X := by omega
    have hH_le_pow : H ≤ X ^ (Q_star + 1) := by
      dsimp [H, Q₀]
      calc
        4 * Q_star * Nat.factorial Q_star
            ≤ X * (Q_star ^ Q_star) :=
              Nat.mul_le_mul h4Qs_le_X (Nat.factorial_le_pow Q_star)
        _ ≤ X * (X ^ Q_star) :=
              Nat.mul_le_mul_left X (Nat.pow_le_pow_left hQs_le_X Q_star)
        _ = X ^ (Q_star + 1) := by rw [pow_succ, mul_comm]
    have hH_pos : 1 ≤ H := by
      dsimp [H]; exact Nat.mul_pos (by omega) hQ₀_pos
    have hlogH : Real.log (H : ℝ) ≤ ((Q_star + 1 : ℕ) : ℝ) * Real.log (X : ℝ) := by
      have hl := Real.log_le_log (by exact_mod_cast hH_pos)
        (by exact_mod_cast hH_le_pow : (H : ℝ) ≤ ((X ^ (Q_star + 1) : ℕ) : ℝ))
      rwa [Nat.cast_pow, Real.log_pow] at hl
    have hQs2 : (2 : ℝ) ≤ (Q_star : ℝ) := by exact_mod_cast hQs
    have hm1 : ((Q_star + 1 : ℕ) : ℝ) * Real.log (X : ℝ) ≤ (2 * (Q_star : ℝ)) * Real.log (X : ℝ) := by
      refine mul_le_mul_of_nonneg_right ?_ hlogX_nn
      push_cast; linarith
    dsimp [ℒ]
    linarith
  -- Per-modulus bound on `majorArcModulusHarmonicError M X H (fun _ => E_unif) q`.
  have hpt_q : ∀ q ∈ Icc 1 Q_star,
      majorArcModulusHarmonicError M X H (fun _ => E_unif) q ≤
        1500 * ((Q_star : ℝ) ^ 6) * (ℒ + E_unif) ^ 2 / (X : ℝ) +
          38 * ((Q_star : ℝ) ^ 2) * ℒ * (ℒ + E_unif) := by
    intro q hq
    rcases mem_Icc.mp hq with ⟨hq1, hq_le⟩
    unfold majorArcModulusHarmonicError
    dsimp only
    set A_q : ℝ := ((q.primeFactors.erase 2).card : ℝ) * Real.log ((X - 1 : ℕ) : ℝ) +
      (q.totient : ℝ) * E_unif
    set B_q : ℝ := 2 * Real.pi * (q.totient : ℝ) * E_unif * ((X - 1 : ℕ) : ℝ) / (M : ℝ)
    have htot_le_Qs : (q.totient : ℝ) ≤ (Q_star : ℝ) := by
      exact_mod_cast (Nat.totient_le q).trans hq_le
    have hpf_le_Qs : ((q.primeFactors.erase 2).card : ℝ) ≤ (Q_star : ℝ) := by
      have hsub : q.primeFactors.erase 2 ⊆ Icc 1 Q_star := by
        intro p hp
        have hp_mem := mem_of_mem_erase hp
        have hp_pr := Nat.prime_of_mem_primeFactors hp_mem
        have hp_dvd := Nat.dvd_of_mem_primeFactors hp_mem
        exact mem_Icc.mpr ⟨hp_pr.one_le, (Nat.le_of_dvd hq1 hp_dvd).trans hq_le⟩
      have hc := card_le_card hsub
      rw [Nat.card_Icc, Nat.add_sub_cancel] at hc
      exact_mod_cast hc
    have hlogX1_le : Real.log ((X - 1 : ℕ) : ℝ) ≤ ℒ := by
      have hl := Real.log_le_log (by exact_mod_cast (by omega : 1 ≤ X - 1))
        (by exact_mod_cast (Nat.sub_le X 1) : ((X - 1 : ℕ) : ℝ) ≤ (X : ℝ))
      dsimp [ℒ]; linarith
    have hlogX1_nn : 0 ≤ Real.log ((X - 1 : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X - 1))
    have hA_nn : 0 ≤ A_q := by dsimp [A_q]; positivity
    have hB_nn : 0 ≤ B_q := by dsimp [B_q]; positivity
    have hAq_le : A_q ≤ (Q_star : ℝ) * (ℒ + E_unif) := by
      dsimp [A_q]
      have h1 : ((q.primeFactors.erase 2).card : ℝ) * Real.log ((X - 1 : ℕ) : ℝ) ≤
          (Q_star : ℝ) * ℒ :=
        mul_le_mul hpf_le_Qs hlogX1_le hlogX1_nn hQsR_pos.le
      have h2 : (q.totient : ℝ) * E_unif ≤ (Q_star : ℝ) * E_unif :=
        mul_le_mul_of_nonneg_right htot_le_Qs hE_nn
      linarith
    have hBqH_le : B_q * (H : ℝ) ≤ 16 * ((Q_star : ℝ) ^ 2) * E_unif := by
      dsimp [B_q, M, H]
      have hpi4 : Real.pi ≤ 4 := Real.pi_le_four
      have hX1_le : ((X - 1 : ℕ) : ℝ) ≤ (X : ℝ) := by exact_mod_cast Nat.sub_le X 1
      have hratio : (((X - 1 : ℕ) : ℝ) / ((2 * Q₀ * X : ℕ) : ℝ)) * ((4 * Q_star * Q₀ : ℕ) : ℝ) ≤
          2 * (Q_star : ℝ) := by
        have h1 : (((X - 1 : ℕ) : ℝ) / ((2 * Q₀ * X : ℕ) : ℝ)) * ((4 * Q_star * Q₀ : ℕ) : ℝ) ≤
            ((X : ℝ) / ((2 * Q₀ * X : ℕ) : ℝ)) * ((4 * Q_star * Q₀ : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hX1_le (by positivity))
            (by positivity)
        have h2 : ((X : ℝ) / ((2 * Q₀ * X : ℕ) : ℝ)) * ((4 * Q_star * Q₀ : ℕ) : ℝ) =
            2 * (Q_star : ℝ) := by
          push_cast
          field_simp [hXR_pos.ne', hQ₀R_pos.ne']
          ring
        linarith
      have h2pi_tot : 2 * Real.pi * (q.totient : ℝ) * E_unif ≤ 8 * (Q_star : ℝ) * E_unif := by
        have hm1 : 2 * Real.pi * (q.totient : ℝ) ≤ 8 * (Q_star : ℝ) :=
          mul_le_mul (by linarith) htot_le_Qs (Nat.cast_nonneg _) (by norm_num)
        exact mul_le_mul_of_nonneg_right hm1 hE_nn
      have hrew :
          (2 * Real.pi * (q.totient : ℝ) * E_unif * ((X - 1 : ℕ) : ℝ) / ((2 * Q₀ * X : ℕ) : ℝ)) *
              ((4 * Q_star * Q₀ : ℕ) : ℝ) =
            (2 * Real.pi * (q.totient : ℝ) * E_unif) *
              ((((X - 1 : ℕ) : ℝ) / ((2 * Q₀ * X : ℕ) : ℝ)) * ((4 * Q_star * Q₀ : ℕ) : ℝ)) := by
        ring
      rw [hrew]
      have hprod := mul_le_mul h2pi_tot hratio (by positivity) (by positivity)
      exact hprod.trans_eq (by ring)
    -- Bound `(A_q + B_q * H) ≤ 17 * Q_star^2 * (ℒ + E_unif)`.
    have hQs1 : (1 : ℝ) ≤ (Q_star : ℝ) := by exact_mod_cast (by omega : 1 ≤ Q_star)
    have hQs_sq : (Q_star : ℝ) ≤ (Q_star : ℝ) ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left hQs1 hQsR_pos.le
      linarith [show (Q_star : ℝ) * (Q_star : ℝ) = (Q_star : ℝ) ^ 2 by ring]
    have hAB_le : A_q + B_q * (H : ℝ) ≤ 17 * ((Q_star : ℝ) ^ 2) * (ℒ + E_unif) := by
      have h1 : (Q_star : ℝ) * (ℒ + E_unif) ≤ ((Q_star : ℝ) ^ 2) * (ℒ + E_unif) :=
        mul_le_mul_of_nonneg_right hQs_sq (by positivity)
      have h2 : 16 * ((Q_star : ℝ) ^ 2) * E_unif ≤ 16 * ((Q_star : ℝ) ^ 2) * (ℒ + E_unif) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    -- Bound prefactor `φ(q) * (2 * H + 1) / M ≤ 5 * Q_star^2 / X`.
    have hpref_le : (q.totient : ℝ) * ((2 * H + 1 : ℕ) : ℝ) / (M : ℝ) ≤
        5 * ((Q_star : ℝ) ^ 2) / (X : ℝ) := by
      have h2H1 : ((2 * H + 1 : ℕ) : ℝ) ≤ 10 * (Q_star : ℝ) * (Q₀ : ℝ) := by
        have hnat : 2 * H + 1 ≤ 10 * Q_star * Q₀ := by
          dsimp [H]
          have : 1 ≤ 2 * Q_star * Q₀ := Nat.mul_pos (by omega) hQ₀_pos
          linarith
        exact_mod_cast hnat
      have hnum : (q.totient : ℝ) * ((2 * H + 1 : ℕ) : ℝ) ≤
          10 * ((Q_star : ℝ) ^ 2) * (Q₀ : ℝ) := by
        have hm := mul_le_mul htot_le_Qs h2H1 (Nat.cast_nonneg _) hQsR_pos.le
        exact hm.trans_eq (by ring)
      have hdiv := div_le_div_of_nonneg_right hnum hMR_pos.le
      have hcancel : 10 * ((Q_star : ℝ) ^ 2) * (Q₀ : ℝ) / (M : ℝ) =
          5 * ((Q_star : ℝ) ^ 2) / (X : ℝ) := by
        dsimp [M]; push_cast; field_simp [hXR_pos.ne', hQ₀R_pos.ne']; ring
      exact hdiv.trans_eq hcancel
    -- Combine the 3 terms of `majorArcModulusHarmonicError`.
    have hterm1 :
        ((q.totient : ℝ) * ((2 * H + 1 : ℕ) : ℝ) / (M : ℝ)) * (A_q + B_q * (H : ℝ)) ^ 2 ≤
          1500 * ((Q_star : ℝ) ^ 6) * (ℒ + E_unif) ^ 2 / (X : ℝ) := by
      have hsq_AB : (A_q + B_q * (H : ℝ)) ^ 2 ≤ (17 * ((Q_star : ℝ) ^ 2) * (ℒ + E_unif)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hAB_le 2
      have hm := mul_le_mul hpref_le hsq_AB (sq_nonneg _) (by positivity)
      have hrew : (5 * ((Q_star : ℝ) ^ 2) / (X : ℝ)) *
          (17 * ((Q_star : ℝ) ^ 2) * (ℒ + E_unif)) ^ 2 =
          1445 * ((Q_star : ℝ) ^ 6) * (ℒ + E_unif) ^ 2 / (X : ℝ) := by ring
      have h1445 : 1445 * ((Q_star : ℝ) ^ 6) * (ℒ + E_unif) ^ 2 / (X : ℝ) ≤
          1500 * ((Q_star : ℝ) ^ 6) * (ℒ + E_unif) ^ 2 / (X : ℝ) := by
        refine div_le_div_of_nonneg_right ?_ hXR_pos.le
        have : 0 ≤ ((Q_star : ℝ) ^ 6) * (ℒ + E_unif) ^ 2 := by positivity
        linarith
      exact (hm.trans_eq hrew).trans h1445
    have hterm2 :
        2 * A_q * (((X - 1 : ℕ) : ℝ) / (M : ℝ) + 1 + Real.log (H : ℝ)) ≤
          6 * ((Q_star : ℝ) ^ 2) * ℒ * (ℒ + E_unif) := by
      have hXM_le1 : ((X - 1 : ℕ) : ℝ) / (M : ℝ) ≤ 1 := by
        rw [div_le_one hMR_pos]
        have hnat : X - 1 ≤ M := by
          dsimp [M]
          have : 1 * X ≤ (2 * Q₀) * X := Nat.mul_le_mul_right X (by omega)
          omega
        exact_mod_cast hnat
      have hbrack : ((X - 1 : ℕ) : ℝ) / (M : ℝ) + 1 + Real.log (H : ℝ) ≤
          3 * (Q_star : ℝ) * ℒ := by
        have h1_Qsℒ : (1 : ℝ) ≤ (Q_star : ℝ) * ℒ :=
          one_le_mul_of_one_le_of_one_le hQs1 hℒ_ge1
        linarith
      have hm := mul_le_mul (mul_le_mul_of_nonneg_left hAq_le (by norm_num : (0 : ℝ) ≤ 2))
        hbrack (by positivity) (by positivity)
      exact hm.trans_eq (by ring)
    have hterm3 :
        2 * B_q * (H : ℝ) ≤ 32 * ((Q_star : ℝ) ^ 2) * ℒ * (ℒ + E_unif) := by
      have h1 : 2 * B_q * (H : ℝ) ≤ 32 * ((Q_star : ℝ) ^ 2) * E_unif := by
        linarith [hBqH_le]
      have h2 : 32 * ((Q_star : ℝ) ^ 2) * E_unif ≤
          32 * ((Q_star : ℝ) ^ 2) * (ℒ + E_unif) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have h3 : (32 * ((Q_star : ℝ) ^ 2) * (ℒ + E_unif)) * 1 ≤
          (32 * ((Q_star : ℝ) ^ 2) * (ℒ + E_unif)) * ℒ :=
        mul_le_mul_of_nonneg_left hℒ_ge1 (by positivity)
      linarith [show (32 * ((Q_star : ℝ) ^ 2) * (ℒ + E_unif)) * ℒ =
        32 * ((Q_star : ℝ) ^ 2) * ℒ * (ℒ + E_unif) by ring]
    linarith
  calc
    ∑ q ∈ Icc 1 Q_star, majorArcModulusHarmonicError M X H (fun _ => E_unif) q
        ≤ ∑ _q ∈ Icc 1 Q_star,
            (1500 * ((Q_star : ℝ) ^ 6) * (ℒ + E_unif) ^ 2 / (X : ℝ) +
              38 * ((Q_star : ℝ) ^ 2) * ℒ * (ℒ + E_unif)) :=
          sum_le_sum hpt_q
    _ = 1500 * ((Q_star : ℝ) ^ 7) * (ℒ + E_unif) ^ 2 / (X : ℝ) +
          38 * ((Q_star : ℝ) ^ 3) * ℒ * (ℒ + E_unif) := by
          rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
          ring

/-- **Unconditional Quantitative Dyadic Exceptional-Set Theorem (`card_dyadicGoldbachFailures_le_of_fareyAP`)**:
for any `X ≥ 2048` and `Q_* ≥ 2` with `5 * Q_* ^ 3 ≤ X`, if `|oddPrimeCountAP t q b - t / φ(q)| ≤ E_unif`
(`0 ≤ E_unif`) across `1 ≤ q ≤ Q_*`, `b ∈ (range q).filter q.Coprime`, `1 ≤ t ≤ X - 1`, and the
prime-power + major-arc error budget satisfies
`8 * √X * (1 + log X)^2 + 1500 * Q_*^7 * (1 + log X + E_unif)^2 / X +
  38 * Q_*^3 * (1 + log X) * (1 + log X + E_unif) ≤ X / 8`,
then
`(dyadicGoldbachFailures X).card / X ≤
  6200000 * (1 + log X)^9 * (1 / Q_* + 1 / (eighthRootReal X)^2)`. -/
theorem card_dyadicGoldbachFailures_le_of_fareyAP {X Q_star : ℕ}
    (hX : 2048 ≤ X) (hQs : 2 ≤ Q_star) (hQs_cube : 5 * Q_star ^ 3 ≤ X)
    {E_unif : ℝ} (hE_nn : 0 ≤ E_unif)
    (hSW : ∀ q ∈ Icc 1 Q_star, ∀ b ∈ (range q).filter q.Coprime,
      ∀ t ∈ Icc 1 (X - 1), |oddPrimeCountAP t q b - (t : ℝ) / (q.totient : ℝ)| ≤ E_unif)
    (hbudget :
      let ℒ : ℝ := 1 + Real.log (X : ℝ)
      8 * Real.sqrt (X : ℝ) * ℒ ^ 2 +
        (1500 * ((Q_star : ℝ) ^ 7) * (ℒ + E_unif) ^ 2 / (X : ℝ) +
          38 * ((Q_star : ℝ) ^ 3) * ℒ * (ℒ + E_unif)) ≤
      (X : ℝ) / 8) :
    ((dyadicGoldbachFailures X).card : ℝ) / (X : ℝ) ≤
      6200000 * (1 + Real.log (X : ℝ)) ^ 9 *
        (1 / (Q_star : ℝ) + 1 / (eighthRootReal (X : ℝ)) ^ 2) := by
  set Q₀ : ℕ := Nat.factorial Q_star
  set M : ℕ := 2 * Q₀ * X
  set H : ℕ := 4 * Q_star * Q₀
  set ℒ : ℝ := 1 + Real.log (X : ℝ)
  have hQ₀_pos : 1 ≤ Q₀ := Nat.factorial_pos Q_star
  have hQ₀R_pos : (0 : ℝ) < (Q₀ : ℝ) := by exact_mod_cast hQ₀_pos
  have hXR_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hQsR_pos : (0 : ℝ) < (Q_star : ℝ) := by exact_mod_cast (by omega : 0 < Q_star)
  have hM_pos : 0 < M := Nat.mul_pos (Nat.mul_pos (by decide) hQ₀_pos) (by omega)
  have h2X_le_M : 2 * X ≤ M := by
    dsimp [M]
    have : 2 * 1 ≤ 2 * Q₀ := Nat.mul_le_mul_left 2 hQ₀_pos
    exact Nat.mul_le_mul_right X (by omega)
  have hH_pos : 1 ≤ H := by dsimp [H]; exact Nat.mul_pos (by omega) hQ₀_pos
  have hdvdM : ∀ q ∈ Icc 1 Q_star, q ∣ M := by
    intro q hq
    rcases mem_Icc.mp hq with ⟨hq1, hqQs⟩
    have hq_Q₀ : q ∣ Q₀ := Nat.dvd_factorial hq1 hqQs
    exact dvd_trans hq_Q₀ ⟨2 * X, by dsimp [M]; ring⟩
  have hsep : Q_star ^ 2 * (2 * H + 1) ≤ M := by
    dsimp [H, M]
    have h1 : Q_star ^ 2 ≤ Q_star ^ 3 * Q₀ := by
      have ha : Q_star ^ 2 * 1 ≤ Q_star ^ 2 * Q_star :=
        Nat.mul_le_mul_left (Q_star ^ 2) (by omega)
      have hb : Q_star ^ 3 * 1 ≤ Q_star ^ 3 * Q₀ :=
        Nat.mul_le_mul_left (Q_star ^ 3) hQ₀_pos
      have hc : Q_star ^ 2 * Q_star = Q_star ^ 3 := by ring
      omega
    have h2 : Q_star ^ 2 * (2 * (4 * Q_star * Q₀) + 1) =
        8 * (Q_star ^ 3 * Q₀) + Q_star ^ 2 := by ring
    have h3 : 9 * (Q_star ^ 3 * Q₀) ≤ 2 * Q₀ * (5 * Q_star ^ 3) := by
      have : 9 * (Q_star ^ 3 * Q₀) ≤ 10 * (Q_star ^ 3 * Q₀) :=
        Nat.mul_le_mul_right _ (by decide)
      linarith [show 2 * Q₀ * (5 * Q_star ^ 3) = 10 * (Q_star ^ 3 * Q₀) by ring]
    have h4 : 2 * Q₀ * (5 * Q_star ^ 3) ≤ 2 * Q₀ * X :=
      Nat.mul_le_mul_left (2 * Q₀) hQs_cube
    omega
  have hQs_sq : Q_star ^ 2 ≤ X := by
    have : Q_star ^ 2 ≤ 5 * Q_star ^ 3 := by
      have h1 : Q_star ^ 2 * 1 ≤ Q_star ^ 2 * Q_star :=
        Nat.mul_le_mul_left (Q_star ^ 2) (by omega)
      have h2 : Q_star ^ 2 * Q_star = Q_star ^ 3 := by ring
      omega
    exact this.trans hQs_cube
  have hcover : M ≤ (H + 1) * (X / Q_star) := by
    set Q : ℕ := X / Q_star
    have hQs_le_X : Q_star ≤ X :=
      (Nat.le_mul_of_pos_right Q_star (by omega : 0 < Q_star)).trans (by simpa [sq] using hQs_sq)
    have hQ1 : 1 ≤ Q := (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa using hQs_le_X)
    have hX_lt : X < Q_star * (Q + 1) := by
      have hdiv := Nat.div_add_mod X Q_star
      have hmod := Nat.mod_lt X (by omega : 0 < Q_star)
      change Q_star * Q + X % Q_star = X at hdiv
      nlinarith
    have hX_le : X ≤ 2 * Q_star * Q := by
      have h2Q : Q + 1 ≤ 2 * Q := by omega
      have hm : Q_star * (Q + 1) ≤ Q_star * (2 * Q) := Nat.mul_le_mul_left Q_star h2Q
      have hr : Q_star * (2 * Q) = 2 * Q_star * Q := by ring
      omega
    calc
      M = 2 * Q₀ * X := rfl
      _ ≤ 2 * Q₀ * (2 * Q_star * Q) := Nat.mul_le_mul_left (2 * Q₀) hX_le
      _ = H * Q := by dsimp [H]; ring
      _ ≤ (H + 1) * Q := Nat.mul_le_mul_right Q (Nat.le_succ H)
  -- Establish `hmaj` on `Ioc (X / 2) X` with margin `μ = (X : ℝ) / 8`.
  have hmaj : ∀ N ∈ Ioc (X / 2) X, 6 ≤ N → Even N →
      (X : ℝ) / 8 + 2 * oddProperPrimePowSum N * Real.log ((N - 9 : ℕ) : ℝ) ≤
        arcMainTerm M X oddVonMangoldt (fareyMajorArcs M Q_star H) N := by
    intro N hNI _ hEven
    rcases mem_Ioc.mp hNI with ⟨hgt_half, hleX⟩
    rcases hEven with ⟨m, hm_add⟩
    have hN2m : N = 2 * m := by omega
    have hmI : 2 * m ∈ Icc 1 X := mem_Icc.mpr ⟨by omega, by omega⟩
    have h2H1_le_M : 2 * H + 1 ≤ M := by
      have : 1 * (2 * H + 1) ≤ Q_star ^ 2 * (2 * H + 1) :=
        Nat.mul_le_mul_right _ (Nat.pow_pos (by omega))
      omega
    have harch := archimedeanKernelIntegral_ge (by omega : 1 ≤ X) h2X_le_M hH_pos h2H1_le_M hmI
    have hMH_eq : (M : ℝ) / (2 * (H : ℝ)) = (X : ℝ) / (4 * (Q_star : ℝ)) := by
      dsimp [M, H]; push_cast
      field_simp [hQsR_pos.ne', hQ₀R_pos.ne']
    have hMH_le : (M : ℝ) / (2 * (H : ℝ)) ≤ (X : ℝ) / 8 := by
      rw [hMH_eq]
      refine div_le_div_of_nonneg_left hXR_pos.le (by norm_num) ?_
      have : (2 : ℝ) ≤ (Q_star : ℝ) := by exact_mod_cast hQs
      linarith
    have h2m1_ge : (X : ℝ) / 2 - 1 ≤ ((2 * m - 1 : ℕ) : ℝ) := by
      have hnat : X ≤ 2 * (2 * m - 1) + 2 := by omega
      have hc : (X : ℝ) ≤ ((2 * (2 * m - 1) + 2 : ℕ) : ℝ) := by exact_mod_cast hnat
      push_cast at hc; linarith
    have harch_ge : (X : ℝ) / 4 ≤ archimedeanKernelIntegral M X H (2 * m) := by
      have hX2048 : (2048 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
      linarith
    have hss := one_le_cutoffSingularSeries_two_mul hQs m
    have hmodel_ge : (X : ℝ) / 4 ≤
        cutoffSingularSeries Q_star (2 * m) * archimedeanKernelIntegral M X H (2 * m) := by
      have hm := mul_le_mul hss harch_ge (by positivity) (by linarith)
      linarith
    have herr_abs :=
      abs_arcMainTerm_fareyMajorArcs_sub_cutoffSingularSeries_mul_archimedean_le_harmonic
        (N := 2 * m) (E := fun _ => E_unif) (by omega : 1 ≤ Q_star) hdvdM hH_pos hsep
        (fun _ _ => hE_nn) hSW
    have herr_sum := sum_Icc_majorArcModulusHarmonicError_factorial_le
      (by omega : 10 ≤ X) hQs hQs_cube hE_nn
    have herr_lo := (abs_le.mp herr_abs).1
    -- Bound `2 * oddProperPrimePowSum N * log(N - 9) ≤ 8 * √X * ℒ^2`.
    have hpp_le : 2 * oddProperPrimePowSum N * Real.log ((N - 9 : ℕ) : ℝ) ≤
        8 * Real.sqrt (X : ℝ) * ℒ ^ 2 := by
      have h1 := oddProperPrimePowSum_le_natLog_three_mul_psi_sqrt N
      have hlog3 : (Nat.log 3 (N - 1) : ℝ) ≤ 2 * ℒ := by
        have hl2 : Nat.log 3 (N - 1) ≤ Nat.log 2 X := by
          by_cases hN1 : N - 1 = 0
          · rw [hN1]; simp
          · refine (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega)).mpr ?_
            calc
              2 ^ Nat.log 3 (N - 1) ≤ 3 ^ Nat.log 3 (N - 1) :=
                Nat.pow_le_pow_left (by decide) _
              _ ≤ N - 1 := Nat.pow_log_le_self 3 hN1
              _ ≤ X := by omega
        have h2 := natLog_two_le_two_mul_log le_rfl (by omega : 1 ≤ X)
        have hc : (Nat.log 3 (N - 1) : ℝ) ≤ (Nat.log 2 X : ℝ) := by exact_mod_cast hl2
        dsimp [ℒ]; linarith
      have hpsi_sqrt : Chebyshev.psi ((Nat.sqrt (N - 1) : ℕ) : ℝ) ≤ (15 / 8 : ℝ) * Real.sqrt (X : ℝ) := by
        have hs_le : (Nat.sqrt (N - 1) : ℝ) ≤ Real.sqrt (X : ℝ) := by
          have hn : Nat.sqrt (N - 1) * Nat.sqrt (N - 1) ≤ X :=
            (Nat.sqrt_le (N - 1)).trans (by omega)
          have hc : (Nat.sqrt (N - 1) : ℝ) ^ 2 ≤ (Real.sqrt (X : ℝ)) ^ 2 := by
            rw [Real.sq_sqrt hXR_pos.le]
            have h' : ((Nat.sqrt (N - 1) * Nat.sqrt (N - 1) : ℕ) : ℝ) ≤ (X : ℝ) := by
              exact_mod_cast hn
            simpa [sq, Nat.cast_mul] using h'
          exact le_of_pow_two_le_pow_two (Real.sqrt_nonneg _) hc
        exact (chebyshev_psi_nat_le_fifteen_eighths _).trans
          (mul_le_mul_of_nonneg_left hs_le (by positivity))
      have hlogN9 : Real.log ((N - 9 : ℕ) : ℝ) ≤ ℒ := by
        by_cases hN9 : N - 9 = 0
        · rw [hN9]; simp; dsimp [ℒ]; linarith [Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X) : (1 : ℝ) ≤ (X : ℝ))]
        · have hl := Real.log_le_log (by exact_mod_cast (Nat.pos_of_ne_zero hN9))
            (by exact_mod_cast (by omega : N - 9 ≤ X) : ((N - 9 : ℕ) : ℝ) ≤ (X : ℝ))
          dsimp [ℒ]; linarith
      have hpp_nn : 0 ≤ oddProperPrimePowSum N :=
        sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
      have hpsi_nn : 0 ≤ Chebyshev.psi ((Nat.sqrt (N - 1) : ℕ) : ℝ) := by
        rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast]
        exact sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
      have hℒ_nn : 0 ≤ ℒ := by dsimp [ℒ]; linarith [Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X) : (1 : ℝ) ≤ (X : ℝ))]
      have hpp_prod : oddProperPrimePowSum N ≤ (15 / 4 : ℝ) * Real.sqrt (X : ℝ) * ℒ := by
        have hm := mul_le_mul hlog3 hpsi_sqrt hpsi_nn (by positivity)
        exact h1.trans (hm.trans_eq (by ring))
      have h2 : oddProperPrimePowSum N * Real.log ((N - 9 : ℕ) : ℝ) ≤
          ((15 / 4 : ℝ) * Real.sqrt (X : ℝ) * ℒ) * ℒ := by
        by_cases hlog_nn : 0 ≤ Real.log ((N - 9 : ℕ) : ℝ)
        · exact mul_le_mul hpp_prod hlogN9 hlog_nn (by positivity)
        · have hneg : oddProperPrimePowSum N * Real.log ((N - 9 : ℕ) : ℝ) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos hpp_nn (le_of_not_ge hlog_nn)
          exact hneg.trans (by positivity)
      have h3 : 2 * (((15 / 4 : ℝ) * Real.sqrt (X : ℝ) * ℒ) * ℒ) ≤
          8 * Real.sqrt (X : ℝ) * ℒ ^ 2 := by
        have : 0 ≤ Real.sqrt (X : ℝ) * ℒ ^ 2 := by positivity
        linarith [show 2 * (((15 / 4 : ℝ) * Real.sqrt (X : ℝ) * ℒ) * ℒ) =
          (15 / 2 : ℝ) * (Real.sqrt (X : ℝ) * ℒ ^ 2) by ring]
      linarith
    rw [hN2m] at hpp_le ⊢
    change _ ≤ _ at herr_sum hbudget
    linarith [hmodel_ge, herr_lo, herr_sum, hpp_le, hbudget]
  -- Combine `hmaj`, `norm_expSum_oddVonMangoldt_le_on_fareyMinorArcs`, and `minorArc_l4_le_sup_mul_sum_sq`.
  set B : ℝ := 155 * (X : ℝ) * ℒ ^ 4 *
    (1 / Real.sqrt (Q_star : ℝ) + 1 / eighthRootReal (X : ℝ))
  have hB_nn : 0 ≤ B := by
    dsimp [B]
    have : 0 ≤ ℒ := by dsimp [ℒ]; linarith [Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X) : (1 : ℝ) ≤ (X : ℝ))]
    have : 0 < eighthRootReal (X : ℝ) :=
      lt_of_lt_of_le zero_lt_one (one_le_eighthRootReal (by exact_mod_cast (by omega : 1 ≤ X)))
    positivity
  have hfail := card_dyadicGoldbachFailures_mul_sq_le_minorArc_l4
    (by omega : 1 ≤ X) h2X_le_M (fareyMajorArcs_subset_range hM_pos)
    (by positivity : (0 : ℝ) ≤ (X : ℝ) / 8) hmaj
  have hsup_sq : ∀ r ∈ range M \ fareyMajorArcs M Q_star H,
      ‖expSum M X oddVonMangoldt r‖ ^ 2 ≤ B ^ 2 := by
    intro r hr
    have hle := norm_expSum_oddVonMangoldt_le_on_fareyMinorArcs hM_pos (by omega : 2 ≤ X)
      (by omega : 1 ≤ Q_star) hQs_sq hcover hdvdM hr
    exact pow_le_pow_left₀ (norm_nonneg _) hle 2
  have hl4 := minorArc_l4_le_sup_mul_sum_sq hM_pos (by omega : X ≤ M)
    oddVonMangoldt (fareyMajorArcs M Q_star H) (sq_nonneg B) hsup_sq
  have hl2 := sum_Icc_oddVonMangoldt_sq_le X
  have hlog_le_ℒ : Real.log (X : ℝ) ≤ ℒ := by dsimp [ℒ]; linarith
  have hℒ_ge1 : 1 ≤ ℒ := by
    dsimp [ℒ]; linarith [Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X) : (1 : ℝ) ≤ (X : ℝ))]
  have hcomb1 : ((dyadicGoldbachFailures X).card : ℝ) * ((X : ℝ) / 8) ^ 2 ≤
      (15 / 8 : ℝ) * B ^ 2 * (X : ℝ) * ℒ := by
    have hm1 : (15 / 8 : ℝ) * (X : ℝ) * Real.log (X : ℝ) ≤ (15 / 8 : ℝ) * (X : ℝ) * ℒ :=
      mul_le_mul_of_nonneg_left hlog_le_ℒ (by positivity)
    have hm2 := mul_le_mul_of_nonneg_left (hl2.trans hm1) (sq_nonneg B)
    linarith
  -- Bound `(1 / √Q_* + 1 / y)^2 ≤ 2 * (1 / Q_* + 1 / y^2)` via `(a - b)^2 ≥ 0`.
  set y : ℝ := eighthRootReal (X : ℝ)
  have hy_pos : 0 < y :=
    lt_of_lt_of_le zero_lt_one (one_le_eighthRootReal (by exact_mod_cast (by omega : 1 ≤ X)))
  have hB_sq_le :
      B ^ 2 ≤ 48050 * (X : ℝ) ^ 2 * ℒ ^ 8 * (1 / (Q_star : ℝ) + 1 / y ^ 2) := by
    have hcs2 : (1 / Real.sqrt (Q_star : ℝ) + 1 / y) ^ 2 ≤
        2 * (1 / (Q_star : ℝ) + 1 / y ^ 2) := by
      have hdiff_sq : 0 ≤ (1 / Real.sqrt (Q_star : ℝ) - 1 / y) ^ 2 := sq_nonneg _
      have hsq1 : (1 / Real.sqrt (Q_star : ℝ)) ^ 2 = 1 / (Q_star : ℝ) := by
        rw [div_pow, one_pow, Real.sq_sqrt hQsR_pos.le]
      have hsq2 : (1 / y) ^ 2 = 1 / y ^ 2 := by rw [div_pow, one_pow]
      linarith [show (1 / Real.sqrt (Q_star : ℝ) + 1 / y) ^ 2 +
          (1 / Real.sqrt (Q_star : ℝ) - 1 / y) ^ 2 =
        2 * ((1 / Real.sqrt (Q_star : ℝ)) ^ 2 + (1 / y) ^ 2) by ring]
    have hB_expand : B ^ 2 = (155 ^ 2 : ℝ) * (X : ℝ) ^ 2 * ℒ ^ 8 *
        (1 / Real.sqrt (Q_star : ℝ) + 1 / y) ^ 2 := by
      dsimp [B]; ring
    rw [hB_expand]
    have hm := mul_le_mul_of_nonneg_left hcs2
      (by positivity : (0 : ℝ) ≤ (155 ^ 2 : ℝ) * (X : ℝ) ^ 2 * ℒ ^ 8)
    exact hm.trans_eq (by ring)
  rw [div_le_iff₀ hXR_pos]
  have hX_cubed_pos : (0 : ℝ) < (X : ℝ) ^ 2 := sq_pos_of_pos hXR_pos
  have hmul_B := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hB_sq_le (by positivity : (0 : ℝ) ≤ 15 / 8))
    (by positivity : (0 : ℝ) ≤ (X : ℝ) * ℒ)
  have hrhs_scale :
      ((15 / 8 : ℝ) * (48050 * (X : ℝ) ^ 2 * ℒ ^ 8 * (1 / (Q_star : ℝ) + 1 / y ^ 2))) *
          ((X : ℝ) * ℒ) ≤
        (6200000 * ℒ ^ 9 * (1 / (Q_star : ℝ) + 1 / y ^ 2) * (X : ℝ)) * ((X : ℝ) / 8) ^ 2 := by
    have hcoef : (15 / 8 : ℝ) * 48050 ≤ 6200000 / 64 := by norm_num
    have hcommon_nn : 0 ≤ (X : ℝ) ^ 3 * ℒ ^ 9 * (1 / (Q_star : ℝ) + 1 / y ^ 2) := by positivity
    have hm := mul_le_mul_of_nonneg_right hcoef hcommon_nn
    linarith [show ((15 / 8 : ℝ) * (48050 * (X : ℝ) ^ 2 * ℒ ^ 8 *
        (1 / (Q_star : ℝ) + 1 / y ^ 2))) * ((X : ℝ) * ℒ) =
        ((15 / 8 : ℝ) * 48050) * ((X : ℝ) ^ 3 * ℒ ^ 9 * (1 / (Q_star : ℝ) + 1 / y ^ 2)) by ring,
      show (6200000 * ℒ ^ 9 * (1 / (Q_star : ℝ) + 1 / y ^ 2) * (X : ℝ)) * ((X : ℝ) / 8) ^ 2 =
        (6200000 / 64) * ((X : ℝ) ^ 3 * ℒ ^ 9 * (1 / (Q_star : ℝ) + 1 / y ^ 2)) by ring]
  have hfinal_mul :
      ((dyadicGoldbachFailures X).card : ℝ) * ((X : ℝ) / 8) ^ 2 ≤
        (6200000 * ℒ ^ 9 * (1 / (Q_star : ℝ) + 1 / y ^ 2) * (X : ℝ)) * ((X : ℝ) / 8) ^ 2 := by
    have hcomb1' : ((dyadicGoldbachFailures X).card : ℝ) * ((X : ℝ) / 8) ^ 2 ≤
        ((15 / 8 : ℝ) * B ^ 2) * ((X : ℝ) * ℒ) := by linarith
    exact hcomb1'.trans (hmul_B.trans hrhs_scale)
  exact le_of_mul_le_mul_right hfinal_mul (by positivity : (0 : ℝ) < ((X : ℝ) / 8) ^ 2)

/-- **Siegel–Walfisz Uniform Prime-Number Theorem in Arithmetic Progressions for `oddVonMangoldt`**:
for every polylogarithmic exponent `A : ℕ`, there exists `C_SW > 0` such that across all `X ≥ 2`,
moduli `1 ≤ q ≤ (1 + log X)^A`, reduced residues `0 ≤ b < q` (`q.Coprime b`), and `1 ≤ t ≤ X - 1`,
`|oddPrimeCountAP t q b - t / φ(q)| ≤ C_SW * X / (1 + log X)^A`. -/
def SiegelWalfiszOddAP : Prop :=
  ∀ A : ℕ, ∃ C_SW : ℝ, 0 < C_SW ∧ ∀ X : ℕ, 2 ≤ X →
    ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ (1 + Real.log (X : ℝ)) ^ A →
      ∀ b ∈ (range q).filter q.Coprime, ∀ t ∈ Icc 1 (X - 1),
        |oddPrimeCountAP t q b - (t : ℝ) / (q.totient : ℝ)| ≤
          C_SW * (X : ℝ) / (1 + Real.log (X : ℝ)) ^ A

private lemma coeff_mul_pow_le_pow {C w : ℝ} (hw1 : 1 ≤ w) (hwC : C ≤ w)
    {k N : ℕ} (hkN : k + 1 ≤ N) :
    C * w ^ k ≤ w ^ N := by
  have hw_nn : 0 ≤ w := le_trans zero_le_one hw1
  calc
    C * w ^ k ≤ w * w ^ k := mul_le_mul_of_nonneg_right hwC (pow_nonneg hw_nn k)
    _ = w ^ (k + 1) := by rw [pow_succ']
    _ ≤ w ^ N := pow_le_pow_right₀ hw1 hkN

private lemma pow_mul_div_pow_le_div {L A : ℝ} (hL1 : 1 ≤ L) (hA : 0 ≤ A)
    {m n : ℕ} (hmn : m + 1 ≤ n) :
    L ^ m * (A / L ^ n) ≤ A / L := by
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  have hLn_pos : 0 < L ^ n := pow_pos hL_pos n
  rw [show L ^ m * (A / L ^ n) = (A * L ^ m) / L ^ n by ring,
    div_le_div_iff₀ hLn_pos hL_pos]
  calc
    (A * L ^ m) * L = A * L ^ (m + 1) := by rw [mul_assoc, ← pow_succ]
    _ ≤ A * L ^ n := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL1 hmn) hA

/-- Algebraic budget helper for `tendsto_goldbachFailuresUpTo_div_self_zero_of_siegelWalfisz`,
taking `ℒ`, `w`, `c513`, `C_SW` as atomic real parameters so no nested `Real.sqrt` or
`(1 + log X)` binomial powers are ever unfolded during `ring` or kernel `whnf`. -/
private lemma siegelWalfisz_dyadic_budget_le
    {X Q_star : ℕ} {ℒ w c513 C_SW : ℝ}
    (hX1 : 1 ≤ X) (hw_ge1 : 1 ≤ w) (hX_w512 : (X : ℝ) = w ^ 512)
    (hℒ_ge1 : 1 ≤ ℒ) (hℒ_le_w : ℒ ≤ c513 * w)
    (hCSW_pos : 0 < C_SW)
    (hQs_le_ℒ10 : (Q_star : ℝ) ≤ ℒ ^ 10)
    (hW2 : 384 * c513 ^ 2 ≤ w)
    (hW3 : 1824 * c513 ^ 32 ≤ w)
    (hW4 : 144000 * c513 ^ 72 ≤ w)
    (hL1 : 7200 * C_SW ≤ ℒ)
    (hL2 : 150000 * C_SW ^ 2 ≤ ℒ) :
    let E_unif : ℝ := C_SW * (X : ℝ) / ℒ ^ 40
    8 * Real.sqrt (X : ℝ) * ℒ ^ 2 +
      (1500 * ((Q_star : ℝ) ^ 7) * (ℒ + E_unif) ^ 2 / (X : ℝ) +
        38 * ((Q_star : ℝ) ^ 3) * ℒ * (ℒ + E_unif)) ≤
    (X : ℝ) / 8 := by
  intro E_unif
  have hXR_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hX1)
  have hℒ_pos : 0 < ℒ := lt_of_lt_of_le zero_lt_one hℒ_ge1
  have hw_pos : 0 < w := lt_of_lt_of_le zero_lt_one hw_ge1
  have hE_nn : 0 ≤ E_unif := div_nonneg (mul_nonneg hCSW_pos.le hXR_pos.le) (pow_nonneg hℒ_pos.le 40)
  have hsqrtX_eq : Real.sqrt (X : ℝ) = w ^ 256 := by
    have hsq : (w ^ 256) ^ 2 = (X : ℝ) := by rw [hX_w512, ← pow_mul]
    rw [← hsq, Real.sqrt_sq (pow_nonneg hw_pos.le 256)]
  have hpA : 8 * Real.sqrt (X : ℝ) * ℒ ^ 2 ≤ (X : ℝ) / 48 := by
    have hℒ2 : ℒ ^ 2 ≤ c513 ^ 2 * w ^ 2 := by
      have hp := pow_le_pow_left₀ hℒ_pos.le hℒ_le_w 2
      rwa [mul_pow] at hp
    have hpow512 := coeff_mul_pow_le_pow hw_ge1 hW2 (k := 258) (N := 512) (by decide)
    have hrew : 48 * (8 * w ^ 256 * (c513 ^ 2 * w ^ 2)) = (384 * c513 ^ 2) * w ^ 258 := by
      have hw_add : w ^ 256 * w ^ 2 = w ^ 258 := (pow_add w 256 2).symm
      calc
        48 * (8 * w ^ 256 * (c513 ^ 2 * w ^ 2))
            = (384 * c513 ^ 2) * (w ^ 256 * w ^ 2) := by ring
        _ = (384 * c513 ^ 2) * w ^ 258 := by rw [hw_add]
    rw [hsqrtX_eq, hX_w512]
    have hm := mul_le_mul_of_nonneg_left hℒ2
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) (pow_nonneg hw_pos.le 256))
    linarith only [hm, hrew, hpow512]
  have hQ3 : (Q_star : ℝ) ^ 3 ≤ ℒ ^ 30 := by
    have hp := pow_le_pow_left₀ (Nat.cast_nonneg Q_star) hQs_le_ℒ10 3
    rwa [← pow_mul] at hp
  have hpB : 38 * ((Q_star : ℝ) ^ 3) * ℒ ^ 2 ≤ (X : ℝ) / 48 := by
    have h1 : 38 * ((Q_star : ℝ) ^ 3) * ℒ ^ 2 ≤ 38 * ℒ ^ 32 :=
      calc
        38 * ((Q_star : ℝ) ^ 3) * ℒ ^ 2
            ≤ 38 * ℒ ^ 30 * ℒ ^ 2 :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hQ3 (by norm_num : (0 : ℝ) ≤ 38)) (sq_nonneg ℒ)
        _ = 38 * (ℒ ^ 30 * ℒ ^ 2) := mul_assoc _ _ _
        _ = 38 * ℒ ^ 32 := by rw [← pow_add]
    have h2 : ℒ ^ 32 ≤ c513 ^ 32 * w ^ 32 := by
      have hp := pow_le_pow_left₀ hℒ_pos.le hℒ_le_w 32
      rwa [mul_pow] at hp
    have hpow512 := coeff_mul_pow_le_pow hw_ge1 hW3 (k := 32) (N := 512) (by decide)
    have h2' := mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 38)
    rw [hX_w512]
    have hrew : 48 * (38 * (c513 ^ 32 * w ^ 32)) = (1824 * c513 ^ 32) * w ^ 32 := by ring
    linarith only [h1, h2', hrew, hpow512]
  have hpC : 38 * ((Q_star : ℝ) ^ 3) * ℒ * E_unif ≤ (X : ℝ) / 48 := by
    have h1 : 38 * ((Q_star : ℝ) ^ 3) * ℒ * E_unif ≤ 38 * (ℒ ^ 31 * E_unif) := by
      have hm := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hQ3 (by norm_num : (0 : ℝ) ≤ 38)) hℒ_pos.le) hE_nn
      have hr : 38 * ℒ ^ 30 * ℒ * E_unif = 38 * (ℒ ^ (30 + 1) * E_unif) := by
        rw [pow_succ]; ring
      exact hm.trans_eq hr
    have h2 : ℒ ^ 31 * E_unif ≤ (C_SW * (X : ℝ)) / ℒ :=
      pow_mul_div_pow_le_div hℒ_ge1 (mul_nonneg hCSW_pos.le hXR_pos.le) (m := 31) (n := 40) (by decide)
    have h3 : 38 * ((C_SW * (X : ℝ)) / ℒ) ≤ (X : ℝ) / 48 := by
      rw [show 38 * ((C_SW * (X : ℝ)) / ℒ) = (38 * C_SW / ℒ) * (X : ℝ) by ring]
      have hd : 38 * C_SW / ℒ ≤ 1 / 48 := by
        rw [div_le_div_iff₀ hℒ_pos (by norm_num)]
        linarith only [hL1, hCSW_pos]
      exact (mul_le_mul_of_nonneg_right hd hXR_pos.le).trans_eq (by ring)
    have h2' := mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 38)
    linarith only [h1, h2', h3]
  have hQ7 : (Q_star : ℝ) ^ 7 ≤ ℒ ^ 70 := by
    have hp := pow_le_pow_left₀ (Nat.cast_nonneg Q_star) hQs_le_ℒ10 7
    rwa [← pow_mul] at hp
  have hpD : 3000 * ((Q_star : ℝ) ^ 7) * ℒ ^ 2 / (X : ℝ) ≤ (X : ℝ) / 48 := by
    have h1 : 3000 * ((Q_star : ℝ) ^ 7) * ℒ ^ 2 ≤ 3000 * ℒ ^ 72 :=
      calc
        3000 * ((Q_star : ℝ) ^ 7) * ℒ ^ 2
            ≤ 3000 * ℒ ^ 70 * ℒ ^ 2 :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hQ7 (by norm_num : (0 : ℝ) ≤ 3000)) (sq_nonneg ℒ)
        _ = 3000 * (ℒ ^ 70 * ℒ ^ 2) := mul_assoc _ _ _
        _ = 3000 * ℒ ^ 72 := by rw [← pow_add]
    have h2 : ℒ ^ 72 ≤ c513 ^ 72 * w ^ 72 := by
      have hp := pow_le_pow_left₀ hℒ_pos.le hℒ_le_w 72
      rwa [mul_pow] at hp
    have hpow512 := coeff_mul_pow_le_pow hw_ge1 hW4 (k := 72) (N := 512) (by decide)
    have h2' := mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 3000)
    have hrew : 48 * (3000 * (c513 ^ 72 * w ^ 72)) = (144000 * c513 ^ 72) * w ^ 72 := by ring
    have hnum_le : 3000 * ((Q_star : ℝ) ^ 7) * ℒ ^ 2 ≤ (X : ℝ) / 48 := by
      rw [hX_w512]; linarith only [h1, h2', hrew, hpow512]
    have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := Nat.one_le_cast.mpr hX1
    exact (div_le_self (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (Nat.cast_nonneg _) 7)) (sq_nonneg ℒ)) hX_ge1).trans hnum_le
  have hpE : 3000 * ((Q_star : ℝ) ^ 7) * E_unif ^ 2 / (X : ℝ) ≤ (X : ℝ) / 48 := by
    have h1 : 3000 * ((Q_star : ℝ) ^ 7) * E_unif ^ 2 / (X : ℝ) ≤
        3000 * (ℒ ^ 70 * (E_unif ^ 2 / (X : ℝ))) := by
      have hm := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hQ7 (by norm_num : (0 : ℝ) ≤ 3000)) (sq_nonneg E_unif)
      exact (div_le_div_of_nonneg_right hm hXR_pos.le).trans_eq (by ring)
    have hE2_eq : E_unif ^ 2 / (X : ℝ) = (C_SW ^ 2 * (X : ℝ)) / ℒ ^ 80 := by
      dsimp [E_unif]
      rw [div_pow, mul_pow, ← pow_mul]
      field_simp [hXR_pos.ne']
    have h2 : ℒ ^ 70 * (E_unif ^ 2 / (X : ℝ)) ≤ (C_SW ^ 2 * (X : ℝ)) / ℒ := by
      rw [hE2_eq]
      exact pow_mul_div_pow_le_div hℒ_ge1 (mul_nonneg (sq_nonneg C_SW) hXR_pos.le) (m := 70) (n := 80) (by decide)
    have h3 : 3000 * ((C_SW ^ 2 * (X : ℝ)) / ℒ) ≤ (X : ℝ) / 48 := by
      rw [show 3000 * ((C_SW ^ 2 * (X : ℝ)) / ℒ) = (3000 * C_SW ^ 2 / ℒ) * (X : ℝ) by ring]
      have hd : 3000 * C_SW ^ 2 / ℒ ≤ 1 / 48 := by
        rw [div_le_div_iff₀ hℒ_pos (by norm_num)]
        have hcsq : 0 ≤ C_SW ^ 2 := sq_nonneg C_SW
        linarith only [hL2, hcsq]
      exact (mul_le_mul_of_nonneg_right hd hXR_pos.le).trans_eq (by ring)
    have h2' := mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 3000)
    linarith only [h1, h2', h3]
  have hsq_split :
      1500 * ((Q_star : ℝ) ^ 7) * (ℒ + E_unif) ^ 2 / (X : ℝ) ≤
        3000 * ((Q_star : ℝ) ^ 7) * ℒ ^ 2 / (X : ℝ) +
          3000 * ((Q_star : ℝ) ^ 7) * E_unif ^ 2 / (X : ℝ) := by
    have hcs : (ℒ + E_unif) ^ 2 ≤ 2 * (ℒ ^ 2 + E_unif ^ 2) := by
      have hsq_nn : 0 ≤ (ℒ - E_unif) ^ 2 := sq_nonneg _
      linarith only [hsq_nn]
    have hm := mul_le_mul_of_nonneg_left hcs
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1500) (pow_nonneg (Nat.cast_nonneg Q_star) 7))
    exact (div_le_div_of_nonneg_right hm hXR_pos.le).trans_eq (by ring)
  have hlin_split :
      38 * ((Q_star : ℝ) ^ 3) * ℒ * (ℒ + E_unif) =
        38 * ((Q_star : ℝ) ^ 3) * ℒ ^ 2 + 38 * ((Q_star : ℝ) ^ 3) * ℒ * E_unif := by
    ring
  linarith only [hpA, hpB, hpC, hpD, hpE, hsq_split, hlin_split, hXR_pos]

/-- **Hardy–Littlewood–Vinogradov–Montgomery–Vaughan Zero-Density Theorem for Binary Goldbach
Exceptions Under `SiegelWalfiszOddAP`**:
combining the complete Farey major-arc harmonic approximation, uniform cutoff singular-series
positivity (`1 ≤ cutoffSingularSeries Q_* (2 * m)`), our unconditional Vaughan–Vinogradov minor-arc
sup-norm bound (`norm_expSum_oddVonMangoldt_le_on_fareyMinorArcs`),
`card_dyadicGoldbachFailures_le_of_fareyAP` at `Q_* = ⌊(1 + log X)^{10}⌋` and `A = 40`, and
`tendsto_goldbachFailuresUpTo_div_self_zero_of_dyadic` proves that almost all even integers are
sums of two odd primes:
`Tendsto (fun X : ℕ => (goldbachFailuresUpTo X).card / X) atTop (nhds 0)`. -/
theorem tendsto_goldbachFailuresUpTo_div_self_zero_of_siegelWalfisz
    (hSW_all : SiegelWalfiszOddAP) :
    Filter.Tendsto
      (fun X : ℕ => ((goldbachFailuresUpTo X).card : ℝ) / (X : ℝ))
      Filter.atTop (nhds 0) := by
  refine tendsto_goldbachFailuresUpTo_div_self_zero_of_dyadic ?_
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨C_SW, hCSW_pos, hSW40⟩ := hSW_all 40
  obtain ⟨c513, hc513_eq⟩ : ∃ c : ℝ, c = 513 := ⟨513, rfl⟩
  have hc513_pos : 0 < c513 := by rw [hc513_eq]; norm_num
  obtain ⟨L_need, hL_ge4, hL1_need, hL2_need, hLeps_need⟩ :
      ∃ L : ℝ, 4 ≤ L ∧ 7200 * C_SW ≤ L ∧ 150000 * C_SW ^ 2 ≤ L ∧ 30000000 / ε ≤ L :=
    ⟨max 4 (max (7200 * C_SW) (max (150000 * C_SW ^ 2) (30000000 / ε))),
      le_max_left _ _,
      le_trans (le_max_left _ _) (le_max_right _ _),
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)),
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))⟩
  obtain ⟨W_need, _, hW1_need, hW2_need, hW3_need, hW4_need, hWeps_need⟩ :
      ∃ W : ℝ, 4 ≤ W ∧ 5 * c513 ^ 30 ≤ W ∧ 384 * c513 ^ 2 ≤ W ∧
        1824 * c513 ^ 32 ≤ W ∧ 144000 * c513 ^ 72 ≤ W ∧ 13000000 * c513 ^ 9 / ε ≤ W :=
    ⟨max 4 (max (5 * c513 ^ 30) (max (384 * c513 ^ 2)
      (max (1824 * c513 ^ 32) (max (144000 * c513 ^ 72) (13000000 * c513 ^ 9 / ε))))),
      le_max_left _ _,
      le_trans (le_max_left _ _) (le_max_right _ _),
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)),
      le_trans (le_max_left _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))),
      le_trans (le_max_left _ _)
        (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))),
      le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))⟩
  obtain ⟨K_log_thresh, hK_eq⟩ : ∃ K : ℕ, K = Nat.ceil (2 * L_need) + 2 := ⟨_, rfl⟩
  obtain ⟨X_thresh, hXt_2048, hXt_pow2, hXt_W512⟩ :
      ∃ Xt : ℕ, 2048 ≤ Xt ∧ 2 ^ K_log_thresh ≤ Xt ∧ Nat.ceil (W_need ^ 512) + 1 ≤ Xt :=
    ⟨max 2048 (max (2 ^ K_log_thresh) (Nat.ceil (W_need ^ 512) + 1)),
      le_max_left _ _,
      le_trans (le_max_left _ _) (le_max_right _ _),
      le_trans (le_max_right _ _) (le_max_right _ _)⟩
  refine ⟨X_thresh, fun X hX_ge => ?_⟩
  have hX2048 : 2048 ≤ X := hXt_2048.trans hX_ge
  have hX1 : 1 ≤ X := le_trans (by decide : 1 ≤ 2048) hX2048
  have hX2 : 2 ≤ X := le_trans (by decide : 2 ≤ 2048) hX2048
  have hX_pow2 : 2 ^ K_log_thresh ≤ X := hXt_pow2.trans hX_ge
  have hX_W512 : Nat.ceil (W_need ^ 512) + 1 ≤ X := hXt_W512.trans hX_ge
  have hXR_pos : (0 : ℝ) < (X : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2048) hX2048)
  obtain ⟨ℒ, hℒ_eq⟩ : ∃ L : ℝ, L = 1 + Real.log (X : ℝ) := ⟨_, rfl⟩
  obtain ⟨y, hy_def⟩ : ∃ y₀ : ℝ, y₀ = eighthRootReal (X : ℝ) := ⟨_, rfl⟩
  obtain ⟨z, hz_def⟩ : ∃ z₀ : ℝ, z₀ = eighthRootReal y := ⟨_, rfl⟩
  obtain ⟨w, hw_def⟩ : ∃ w₀ : ℝ, w₀ = eighthRootReal z := ⟨_, rfl⟩
  have hy_nn : 0 ≤ y := hy_def ▸ eighthRootReal_nonneg (X : ℝ)
  have hz_nn : 0 ≤ z := hz_def ▸ eighthRootReal_nonneg y
  have hw_ge1 : 1 ≤ w := by
    rw [hw_def, hz_def, hy_def]
    exact one_le_eighthRootReal (one_le_eighthRootReal
      (one_le_eighthRootReal (Nat.one_le_cast.mpr hX1)))
  have hw_pos : 0 < w := lt_of_lt_of_le zero_lt_one hw_ge1
  have hz_eq : w ^ 8 = z := by rw [hw_def]; exact eighthRootReal_pow_eight hz_nn
  have hy_eq : z ^ 8 = y := by rw [hz_def]; exact eighthRootReal_pow_eight hy_nn
  have hX_eq_y8 : y ^ 8 = (X : ℝ) := by rw [hy_def]; exact eighthRootReal_pow_eight (Nat.cast_nonneg X)
  have hy_w64 : y = w ^ 64 := by rw [← hy_eq, ← hz_eq, ← pow_mul]
  have hX_w512 : (X : ℝ) = w ^ 512 := by rw [← hX_eq_y8, hy_w64, ← pow_mul]
  -- 1. Lower bound `W_need ≤ w`.
  have hw_ge_W : W_need ≤ w := by
    have hW512 : W_need ^ 512 ≤ w ^ 512 := by
      rw [← hX_w512]
      have h1 : W_need ^ 512 ≤ (Nat.ceil (W_need ^ 512) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (W_need ^ 512) : ℝ) ≤ (X : ℝ) :=
        Nat.cast_le.mpr (le_trans (Nat.le_succ _) hX_W512)
      exact h1.trans h2
    by_contra hlt
    push Not at hlt
    have hpow_lt : w ^ 512 < W_need ^ 512 :=
      pow_lt_pow_left₀ hlt hw_pos.le (by decide : 512 ≠ 0)
    linarith only [hW512, hpow_lt]
  -- 2. Lower bound `L_need ≤ ℒ`.
  have hℒ_ge_L : L_need ≤ ℒ := by
    have hpowR : (2 : ℝ) ^ K_log_thresh ≤ (X : ℝ) := by exact_mod_cast hX_pow2
    have hl := Real.log_le_log (pow_pos (by norm_num : (0 : ℝ) < 2) K_log_thresh) hpowR
    rw [Real.log_pow] at hl
    have hlog2 := half_le_log_two
    have hK_ge : 2 * L_need ≤ (K_log_thresh : ℝ) := by
      have h1 : 2 * L_need ≤ (Nat.ceil (2 * L_need) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (2 * L_need) : ℝ) ≤ (K_log_thresh : ℝ) := by
        rw [hK_eq]; push_cast; linarith only []
      exact h1.trans h2
    have hK_nn : (0 : ℝ) ≤ (K_log_thresh : ℝ) := Nat.cast_nonneg _
    have hm := mul_le_mul hK_ge hlog2 (by norm_num) hK_nn
    rw [hℒ_eq]
    linarith only [hl, hm]
  have hℒ_ge4 : 4 ≤ ℒ := hL_ge4.trans hℒ_ge_L
  have hℒ_ge1 : 1 ≤ ℒ := by linarith only [hℒ_ge4]
  have hℒ_pos : 0 < ℒ := by linarith only [hℒ_ge4]
  -- 3. Upper bound `ℒ ≤ c513 * w` via `Real.log w ≤ w - 1` and `X = w ^ 512`.
  have hℒ_le_w : ℒ ≤ c513 * w := by
    have hlogw : Real.log w ≤ w - 1 := Real.log_le_sub_one_of_pos hw_pos
    have hlogX : Real.log (X : ℝ) = 512 * Real.log w := by
      rw [hX_w512, Real.log_pow]; norm_num
    rw [hc513_eq, hℒ_eq]
    linarith only [hlogw, hlogX, hw_ge1]
  -- 4. Define `Q_star := Nat.floor (ℒ ^ 10)`.
  obtain ⟨Q_star, hQs_def⟩ : ∃ Q : ℕ, Q = Nat.floor (ℒ ^ 10) := ⟨_, rfl⟩
  have hℒ10_ge4 : (4 : ℝ) ≤ ℒ ^ 10 := by
    have h2 : ℒ ^ 1 ≤ ℒ ^ 10 := pow_le_pow_right₀ hℒ_ge1 (by decide)
    rw [pow_one] at h2
    linarith only [hℒ_ge4, h2]
  have hQs_ge2 : 2 ≤ Q_star := by
    rw [hQs_def]
    refine Nat.le_floor ?_
    have h24 : ((2 : ℕ) : ℝ) ≤ 4 := by norm_num
    exact h24.trans hℒ10_ge4
  have hQs_le_ℒ10 : (Q_star : ℝ) ≤ ℒ ^ 10 := by
    rw [hQs_def]; exact Nat.floor_le (pow_nonneg hℒ_pos.le 10)
  have hℒ10_half_le_Qs : (1 / 2 : ℝ) * ℒ ^ 10 ≤ (Q_star : ℝ) := by
    have hlt : ℒ ^ 10 - 1 < (Q_star : ℝ) := by
      rw [hQs_def]; exact Nat.sub_one_lt_floor (ℒ ^ 10)
    linarith only [hlt, hℒ10_ge4]
  have hQs_cube : 5 * Q_star ^ 3 ≤ X := by
    have hR : ((5 * Q_star ^ 3 : ℕ) : ℝ) ≤ (X : ℝ) := by
      push_cast
      have h1 : (Q_star : ℝ) ^ 3 ≤ ℒ ^ 30 := by
        have hp := pow_le_pow_left₀ (Nat.cast_nonneg Q_star) hQs_le_ℒ10 3
        rwa [← pow_mul] at hp
      have h2 : ℒ ^ 30 ≤ c513 ^ 30 * w ^ 30 := by
        have hp := pow_le_pow_left₀ hℒ_pos.le hℒ_le_w 30
        rwa [mul_pow] at hp
      have hW1 : 5 * c513 ^ 30 ≤ w := hW1_need.trans hw_ge_W
      have h3 : (5 * c513 ^ 30) * w ^ 30 ≤ w ^ 512 :=
        coeff_mul_pow_le_pow hw_ge1 hW1 (by decide)
      rw [hX_w512]
      calc
        5 * (Q_star : ℝ) ^ 3 ≤ 5 * ℒ ^ 30 := mul_le_mul_of_nonneg_left h1 (by norm_num)
        _ ≤ 5 * (c513 ^ 30 * w ^ 30) := mul_le_mul_of_nonneg_left h2 (by norm_num)
        _ = (5 * c513 ^ 30) * w ^ 30 := (mul_assoc _ _ _).symm
        _ ≤ w ^ 512 := h3
    exact Nat.cast_le.mp hR
  -- 5. Verify `SiegelWalfiszOddAP` at `A = 40`.
  let E_unif : ℝ := C_SW * (X : ℝ) / ℒ ^ 40
  have hE_nn : 0 ≤ E_unif :=
    div_nonneg (mul_nonneg hCSW_pos.le hXR_pos.le) (pow_nonneg hℒ_pos.le 40)
  have hSW_Qs : ∀ q ∈ Icc 1 Q_star, ∀ b ∈ (range q).filter q.Coprime,
      ∀ t ∈ Icc 1 (X - 1), |oddPrimeCountAP t q b - (t : ℝ) / (q.totient : ℝ)| ≤ E_unif := by
    intro q hq b hb t ht
    rcases mem_Icc.mp hq with ⟨hq1, hq_Qs⟩
    have hq_le40 : (q : ℝ) ≤ (1 + Real.log (X : ℝ)) ^ 40 := by
      rw [← hℒ_eq]
      have h1 : (q : ℝ) ≤ (Q_star : ℝ) := Nat.cast_le.mpr hq_Qs
      have h2 : ℒ ^ 10 ≤ ℒ ^ 40 := pow_le_pow_right₀ hℒ_ge1 (by decide)
      exact (h1.trans hQs_le_ℒ10).trans h2
    simpa only [E_unif, ← hℒ_eq] using hSW40 X hX2 q hq1 hq_le40 b hb t ht
  -- 6. Verify the major-arc + prime-power budget `≤ X / 8`.
  have hbudget :
      8 * Real.sqrt (X : ℝ) * (1 + Real.log (X : ℝ)) ^ 2 +
        (1500 * ((Q_star : ℝ) ^ 7) * ((1 + Real.log (X : ℝ)) + E_unif) ^ 2 / (X : ℝ) +
          38 * ((Q_star : ℝ) ^ 3) * (1 + Real.log (X : ℝ)) * ((1 + Real.log (X : ℝ)) + E_unif)) ≤
      (X : ℝ) / 8 := by
    rw [← hℒ_eq]
    exact siegelWalfisz_dyadic_budget_le hX1 hw_ge1 hX_w512 hℒ_ge1 hℒ_le_w hCSW_pos hQs_le_ℒ10
      (hW2_need.trans hw_ge_W) (hW3_need.trans hw_ge_W) (hW4_need.trans hw_ge_W)
      (hL1_need.trans hℒ_ge_L) (hL2_need.trans hℒ_ge_L)
  -- 7. Apply `card_dyadicGoldbachFailures_le_of_fareyAP` and conclude `< ε`.
  have hdyad_raw := card_dyadicGoldbachFailures_le_of_fareyAP hX2048 hQs_ge2 hQs_cube
    hE_nn hSW_Qs hbudget
  have hdyad : ((dyadicGoldbachFailures X).card : ℝ) / (X : ℝ) ≤
      6200000 * ℒ ^ 9 * (1 / (Q_star : ℝ) + 1 / y ^ 2) := by
    simpa only [← hℒ_eq, ← hy_def] using hdyad_raw
  have hQsR_pos : (0 : ℝ) < (Q_star : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) hQs_ge2)
  have hterm_Qs : 6200000 * ℒ ^ 9 * (1 / (Q_star : ℝ)) < ε / 2 := by
    have h1 : 1 / (Q_star : ℝ) ≤ 2 / ℒ ^ 10 := by
      rw [div_le_div_iff₀ hQsR_pos (pow_pos hℒ_pos 10)]
      linarith only [hℒ10_half_le_Qs]
    have hm := mul_le_mul_of_nonneg_left h1
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 6200000) (pow_nonneg hℒ_pos.le 9))
    have hsimp : (6200000 * ℒ ^ 9) * (2 / ℒ ^ 10) ≤ 12400000 / ℒ := by
      rw [show (6200000 * ℒ ^ 9) * (2 / ℒ ^ 10) = ℒ ^ 9 * (12400000 / ℒ ^ 10) by ring]
      exact pow_mul_div_pow_le_div hℒ_ge1 (by norm_num) (m := 9) (n := 10) (by decide)
    have hL_eps : 30000000 / ε ≤ ℒ := hLeps_need.trans hℒ_ge_L
    have h2 : 12400000 / ℒ < ε / 2 := by
      rw [div_lt_div_iff₀ hℒ_pos (by norm_num)]
      have hm_eps := (div_le_iff₀ hε).mp hL_eps
      linarith only [hm_eps]
    linarith only [hm, hsimp, h2]
  have hterm_y : 6200000 * ℒ ^ 9 * (1 / y ^ 2) < ε / 2 := by
    have hℒ9 : ℒ ^ 9 ≤ c513 ^ 9 * w ^ 9 := by
      have hp := pow_le_pow_left₀ hℒ_pos.le hℒ_le_w 9
      rwa [mul_pow] at hp
    have hy2_w128 : y ^ 2 = w ^ 128 := by rw [hy_w64, ← pow_mul]
    have hm := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hℒ9 (by norm_num : (0 : ℝ) ≤ 6200000))
      (div_nonneg zero_le_one (sq_nonneg y))
    have h1 : (6200000 * (c513 ^ 9 * w ^ 9)) * (1 / y ^ 2) ≤ (6200000 * c513 ^ 9) / w := by
      rw [hy2_w128,
        show (6200000 * (c513 ^ 9 * w ^ 9)) * (1 / w ^ 128) =
          w ^ 9 * ((6200000 * c513 ^ 9) / w ^ 128) by ring]
      exact pow_mul_div_pow_le_div hw_ge1
        (mul_nonneg (by norm_num) (pow_nonneg hc513_pos.le 9)) (m := 9) (n := 128) (by decide)
    have hW_eps : 13000000 * c513 ^ 9 / ε ≤ w := hWeps_need.trans hw_ge_W
    have h2 : (6200000 * c513 ^ 9) / w < ε / 2 := by
      rw [div_lt_div_iff₀ hw_pos (by norm_num)]
      have hm_eps := (div_le_iff₀ hε).mp hW_eps
      have hc9_pos : 0 < c513 ^ 9 := pow_pos hc513_pos 9
      linarith only [hm_eps, hc9_pos]
    linarith only [hm, h1, h2]
  have hexp_dyad :
      6200000 * ℒ ^ 9 * (1 / (Q_star : ℝ) + 1 / y ^ 2) =
        6200000 * ℒ ^ 9 * (1 / (Q_star : ℝ)) + 6200000 * ℒ ^ 9 * (1 / y ^ 2) := by
    ring
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hXR_pos.le)]
  linarith only [hdyad, hterm_Qs, hterm_y, hexp_dyad]

end TruthMines.GoldbachConjecture
