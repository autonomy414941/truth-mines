import TruthMines.UnconditionalPrimeGaps.DyadicHyperbolicLargeSieve

/-!
# Unconditional Large-Moduli Bombieri–Vinogradov Theorem

Combines Vaughan's identity (`vaughan_identity`), elementary non-principal character periodicity
(`norm_sum_Icc_dirichletChar_le`, `norm_sum_Icc_monotone_mul_dirichletChar_le`), and the
contour-free dyadic hyperbolic bilinear large sieve (`dyadic_hyperbolic_bilinear_bound`) to prove
an explicit, completely unconditional bound on
`∑_{q ∈ [Q₁, Q₂]} (1 / φ(q)) ∑*_{χ mod q} ‖∑_{n ≤ X} Λ(n) χ(n)‖`.

Setting `U = V = ⌊X^(1/4)⌋`, `K = ⌈(log X)^(A + 70)⌉`, and `D₀ = ⌈(log X)^(4 A + 300)⌉` yields
an unconditional saving of `X / (log X)^A` for all moduli
`(log X)^(B₁) ≤ q ≤ X^(1/2) / (log X)^(B₂)` with zero unproved hypotheses and only the
standard 3 Lean axioms.
-/

set_option autoImplicit false

open scoped BigOperators
open ArithmeticFunction DirichletCharacter Classical

namespace TruthMines.UnconditionalPrimeGaps

/-! ### 1. Primitive characters of modulus `q ≥ 2` are non-principal -/

lemma ne_one_of_isPrimitive {q : ℕ} (hq : 2 ≤ q) {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) : χ ≠ 1 := by
  intro h1
  subst h1
  have : NeZero q := ⟨by omega⟩
  have hcond : (1 : DirichletCharacter ℂ q).conductor = 1 :=
    DirichletCharacter.conductor_one
  have hprim : (1 : DirichletCharacter ℂ q).conductor = q := hχ
  omega

/-- Pointwise bound `|Λ n| ≤ Real.log X` for `1 ≤ n ≤ X`. -/
lemma abs_vonMangoldt_le_log {n X : ℕ} (hn : n ≤ X) (hX : 1 ≤ X) :
    ‖(Λ n : ℂ)‖ ≤ Real.log (X : ℝ) := by
  rw [Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  by_cases hn0 : n = 0
  · subst hn0
    simp only [ArithmeticFunction.map_zero]
    exact Real.log_nonneg (by exact_mod_cast hX)
  · calc Λ n ≤ Real.log (n : ℝ) := ArithmeticFunction.vonMangoldt_le_log
      _ ≤ Real.log (X : ℝ) := Real.log_le_log (by exact_mod_cast (by omega : 0 < n))
            (by exact_mod_cast hn)

/-- Pointwise bound `|μ(d)| ≤ 1`. -/
lemma norm_moebius_le_one (d : ℕ) : ‖(((ArithmeticFunction.moebius d : ℤ) : ℝ) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs]
  have h1 : |(ArithmeticFunction.moebius d : ℤ)| ≤ 1 := by
    by_cases h : Squarefree d
    · rw [ArithmeticFunction.moebius_apply_of_squarefree h, abs_pow, abs_neg, abs_one, one_pow]
    · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree h, abs_zero]; exact zero_le_one
  exact_mod_cast h1

/-- Pointwise bound `|truncatedMoebiusSum U m| ≤ τ(m)`. -/
lemma norm_truncatedMoebiusSum_le_divisors (U m : ℕ) :
    ‖(truncatedMoebiusSum U m : ℂ)‖ ≤ ((Nat.divisors m).card : ℝ) := by
  rw [Complex.norm_real]
  unfold truncatedMoebiusSum
  calc ‖∑ d ∈ m.divisors.filter (· ≤ U), ((ArithmeticFunction.moebius d : ℤ) : ℝ)‖
      ≤ ∑ d ∈ m.divisors.filter (· ≤ U), ‖((ArithmeticFunction.moebius d : ℤ) : ℝ)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _d ∈ m.divisors.filter (· ≤ U), (1 : ℝ) := by
        refine Finset.sum_le_sum fun d _ => ?_
        simpa [Complex.norm_real] using norm_moebius_le_one d
    _ = ((m.divisors.filter (· ≤ U)).card : ℝ) := by simp
    _ ≤ ((Nat.divisors m).card : ℝ) := by exact_mod_cast Finset.card_filter_le _ _

/-! ### 2. Vaughan character-sum decomposition on `[1, X]` -/

/-- The Type I₂ coefficient `a₂(r) = ∑_{d ∣ r, d ≤ U, r/d ≤ V} μ(d) Λ(r/d)`. -/
noncomputable def vaughanCoeff2 (U V r : ℕ) : ℝ :=
  ∑ d ∈ r.divisors.filter (fun d => d ≤ U ∧ r / d ≤ V),
    ((ArithmeticFunction.moebius d : ℤ) : ℝ) * Λ (r / d)

lemma norm_vaughanCoeff2_le_log {U V r X : ℕ} (hr : r ≤ X) (hX : 1 ≤ X) :
    ‖(vaughanCoeff2 U V r : ℂ)‖ ≤ Real.log (X : ℝ) := by
  rw [Complex.norm_real]
  unfold vaughanCoeff2
  by_cases hr0 : r = 0
  · subst hr0; simp; exact Real.log_nonneg (by exact_mod_cast hX)
  · calc ‖∑ d ∈ r.divisors.filter (fun d => d ≤ U ∧ r / d ≤ V),
            ((ArithmeticFunction.moebius d : ℤ) : ℝ) * Λ (r / d)‖
        ≤ ∑ d ∈ r.divisors.filter (fun d => d ≤ U ∧ r / d ≤ V),
            ‖((ArithmeticFunction.moebius d : ℤ) : ℝ) * Λ (r / d)‖ := norm_sum_le _ _
      _ ≤ ∑ d ∈ r.divisors.filter (fun d => d ≤ U ∧ r / d ≤ V), Λ (r / d) := by
          refine Finset.sum_le_sum fun d _ => ?_
          rw [norm_mul, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
          have hmu : ‖((ArithmeticFunction.moebius d : ℤ) : ℝ)‖ ≤ 1 := by
            simpa [Complex.norm_real] using norm_moebius_le_one d
          nlinarith [ArithmeticFunction.vonMangoldt_nonneg (n := r / d)]
      _ ≤ ∑ d ∈ r.divisors, Λ (r / d) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
      _ = ∑ k ∈ r.divisors, Λ k := by
          rw [← Nat.sum_divisorsAntidiagonal (f := fun _ k => Λ k),
              Nat.sum_divisorsAntidiagonal' (f := fun _ k => Λ k)]
      _ = Real.log (r : ℝ) := ArithmeticFunction.vonMangoldt_sum
      _ ≤ Real.log (X : ℝ) := Real.log_le_log (by exact_mod_cast (by omega : 0 < r))
            (by exact_mod_cast hr)

/-- Exact bilinear rewriting of a divisor-sum `∑_{n=1}^X (∑_{d|n, d ∈ S} f(d, n/d)) χ(n)`. -/
lemma sum_Icc_divisor_mul_char (X M_lo M_hi q : ℕ) (_hM : M_hi ≤ X)
    (a b : ℕ → ℂ) (χ : DirichletCharacter ℂ q) :
    (∑ n ∈ Finset.Icc 1 X,
      (∑ d ∈ n.divisors.filter (fun d => M_lo < d ∧ d ≤ M_hi), a d * b (n / d)) *
        χ (n : ZMod q)) =
    ∑ d ∈ Finset.Icc (M_lo + 1) M_hi,
      ∑ m ∈ (Finset.Icc 1 X).filter (fun m => d * m ≤ X),
        a d * b m * χ ((d * m : ℕ) : ZMod q) := by
  simp_rw [Finset.sum_mul]
  have h1 : (∑ n ∈ Finset.Icc 1 X,
      ∑ d ∈ n.divisors.filter (fun d => M_lo < d ∧ d ≤ M_hi),
        a d * b (n / d) * χ (n : ZMod q)) =
      ∑ n ∈ Finset.Icc 1 X,
        ∑ d ∈ Finset.Icc (M_lo + 1) M_hi,
          if d ∣ n then a d * b (n / d) * χ (n : ZMod q) else 0 := by
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [Finset.mem_Icc] at hn
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hd, _⟩, h1, h2⟩; exact ⟨⟨by omega, h2⟩, hd⟩
    · rintro ⟨⟨h1, h2⟩, hd⟩; exact ⟨⟨hd, by omega⟩, by omega, h2⟩
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [Finset.mem_Icc] at hd
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun n _ => n / d) ?_ ?_ ?_ ?_
  · intro n hn
    rw [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
    have hmul : d * (n / d) = n := Nat.mul_div_cancel' hn.2
    have hpos : 1 ≤ n / d := Nat.div_pos (Nat.le_of_dvd (by omega) hn.2) (by omega)
    exact ⟨⟨hpos, (Nat.div_le_self n d).trans hn.1.2⟩, by rw [hmul]; exact hn.1.2⟩
  · intro n₁ hn₁ n₂ hn₂ heq
    rw [Finset.mem_filter] at hn₁ hn₂
    calc n₁ = d * (n₁ / d) := (Nat.mul_div_cancel' hn₁.2).symm
      _ = d * (n₂ / d) := by rw [heq]
      _ = n₂ := Nat.mul_div_cancel' hn₂.2
  · intro m hm
    rw [Finset.mem_filter, Finset.mem_Icc] at hm
    refine ⟨d * m, ?_, Nat.mul_div_cancel_left m (by omega)⟩
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨by nlinarith, hm.2⟩, dvd_mul_right d m⟩
  · intro n hn
    rw [Finset.mem_filter] at hn
    rw [Nat.mul_div_cancel' hn.2]

/-- Exact Vaughan decomposition of `∑_{n=1}^X Λ(n) χ(n)` into the initial segment `n ≤ V`
plus the three full-range hyperbolic bilinear sums (`Type I₁`, `Type I₂`, `Type II`). -/
lemma sum_vonMangoldt_char_vaughan (X U V q : ℕ) (hU : 1 ≤ U) (hV : 1 ≤ V)
    (hUX : U ≤ X) (hVX : V ≤ X) (hUVX : U * V ≤ X) (χ : DirichletCharacter ℂ q) :
    (∑ n ∈ Finset.Icc 1 X, (Λ n : ℂ) * χ (n : ZMod q)) =
    (∑ n ∈ Finset.Icc 1 V, (Λ n : ℂ) * χ (n : ZMod q)) +
    (∑ d ∈ Finset.Icc 1 U,
      ∑ m ∈ (Finset.Icc 1 X).filter (fun m => d * m ≤ X),
        (((ArithmeticFunction.moebius d : ℤ) : ℝ) : ℂ) * (Real.log (m : ℝ) : ℂ) *
          χ ((d * m : ℕ) : ZMod q)) -
    (∑ r ∈ Finset.Icc 1 (U * V),
      ∑ m ∈ (Finset.Icc 1 X).filter (fun m => r * m ≤ X),
        (vaughanCoeff2 U V r : ℂ) * (1 : ℂ) * χ ((r * m : ℕ) : ZMod q)) -
    (∑ m ∈ Finset.Icc (U + 1) (X / V),
      ∑ k ∈ (Finset.Icc 1 X).filter (fun k => m * k ≤ X),
        (truncatedMoebiusSum U m : ℂ) * (if V < k then (Λ k : ℂ) else 0) *
          χ ((m * k : ℕ) : ZMod q)) := by
  -- Step 1: Pointwise identity for all n ∈ [1, X].
  let F1 : ℕ → ℝ := fun n =>
    ∑ d ∈ n.divisors.filter (fun d => 0 < d ∧ d ≤ U),
      ((ArithmeticFunction.moebius d : ℤ) : ℝ) * Real.log ((n / d : ℕ) : ℝ)
  let F2 : ℕ → ℝ := fun n =>
    ∑ r ∈ n.divisors.filter (fun r => 0 < r ∧ r ≤ U * V), vaughanCoeff2 U V r
  let F3 : ℕ → ℝ := fun n =>
    ∑ m ∈ n.divisors.filter (fun m => U < m ∧ m ≤ X / V),
      truncatedMoebiusSum U m * (if V < n / m then Λ (n / m) else 0)
  have hF2_eq : ∀ n ∈ Finset.Icc 1 X,
      F2 n = ∑ d ∈ n.divisors.filter (· ≤ U),
        ((ArithmeticFunction.moebius d : ℤ) : ℝ) *
          ∑ k ∈ (n / d).divisors.filter (· ≤ V), Λ k := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    dsimp [F2]; unfold vaughanCoeff2
    have hL : (∑ d ∈ n.divisors.filter (· ≤ U),
        ((ArithmeticFunction.moebius d : ℤ) : ℝ) *
          ∑ k ∈ (n / d).divisors.filter (· ≤ V), Λ k) =
        ∑ d ∈ n.divisors.filter (· ≤ U),
          ∑ r ∈ n.divisors.filter (fun r => 0 < r ∧ r ≤ U * V),
            if d ∣ r ∧ r / d ≤ V then ((ArithmeticFunction.moebius d : ℤ) : ℝ) * Λ (r / d) else 0 := by
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [Finset.mem_filter, Nat.mem_divisors] at hd
      rw [Finset.mul_sum, ← Finset.sum_filter]
      refine Finset.sum_bij (fun k _ => d * k) ?_ ?_ ?_ ?_
      · intro k hk
        rw [Finset.mem_filter, Nat.mem_divisors] at hk
        rw [Finset.mem_filter, Finset.mem_filter, Nat.mem_divisors]
        have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd.1.1 (by omega)
        have hk_pos : 0 < k := Nat.pos_of_dvd_of_pos hk.1.1 (Nat.div_pos (Nat.le_of_dvd (by omega) hd.1.1) hd_pos)
        have hdk_dvd : d * k ∣ n := by
          rcases hk.1.1 with ⟨t, ht⟩
          refine ⟨t, ?_⟩
          calc n = d * (n / d) := (Nat.mul_div_cancel' hd.1.1).symm
            _ = d * (k * t) := by rw [ht]
            _ = d * k * t := by ring
        refine ⟨⟨⟨hdk_dvd, by omega⟩, by positivity, Nat.mul_le_mul hd.2 hk.2⟩,
          dvd_mul_right d k, by rw [Nat.mul_div_cancel_left k hd_pos]; exact hk.2⟩
      · intro k₁ _ k₂ _ heq
        have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd.1.1 (by omega)
        exact Nat.eq_of_mul_eq_mul_left hd_pos heq
      · intro r hr
        rw [Finset.mem_filter, Finset.mem_filter, Nat.mem_divisors] at hr
        have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd.1.1 (by omega)
        refine ⟨r / d, ?_, Nat.mul_div_cancel' hr.2.1⟩
        rw [Finset.mem_filter, Nat.mem_divisors]
        refine ⟨⟨?_, Nat.div_ne_zero_iff.mpr ⟨hd_pos.ne', Nat.le_of_dvd (by omega) hd.1.1⟩⟩, hr.2.2⟩
        rcases hr.1.1.1 with ⟨t, ht⟩
        refine ⟨t, ?_⟩
        calc n / d = (r * t) / d := by rw [ht]
          _ = (d * (r / d) * t) / d := by rw [Nat.mul_div_cancel' hr.2.1]
          _ = (d * ((r / d) * t)) / d := by ring_nf
          _ = (r / d) * t := Nat.mul_div_cancel_left _ hd_pos
      · intro k _
        have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd.1.1 (by omega)
        rw [Nat.mul_div_cancel_left k hd_pos]
    rw [hL, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [Finset.mem_filter, Nat.mem_divisors] at hr
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hd_dvd, _⟩, hdU, hrdV⟩
      exact ⟨⟨⟨dvd_trans hd_dvd hr.1.1, by omega⟩, hdU⟩, hd_dvd, hrdV⟩
    · rintro ⟨⟨⟨_, _⟩, hdU⟩, hd_dvd, hrdV⟩
      exact ⟨⟨hd_dvd, by omega⟩, hdU, hrdV⟩
  have hF3_eq : ∀ n ∈ Finset.Icc 1 X,
      F3 n = ∑ k ∈ n.divisors.filter (fun k => V < k ∧ U < n / k),
        truncatedMoebiusSum U (n / k) * Λ k := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    dsimp [F3]
    simp_rw [mul_ite, mul_zero]
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun m _ => n / m) ?_ ?_ ?_ ?_
    · intro m hm
      rw [Finset.mem_filter, Finset.mem_filter, Nat.mem_divisors] at hm
      rw [Finset.mem_filter, Nat.mem_divisors]
      have hm_pos : 0 < m := Nat.pos_of_dvd_of_pos hm.1.1.1 (by omega)
      have hdiv_dvd : n / m ∣ n := Nat.div_dvd_of_dvd hm.1.1.1
      have hdiv_div : n / (n / m) = m := Nat.div_div_self hm.1.1.1 (by omega)
      exact ⟨⟨hdiv_dvd, by omega⟩, hm.2, by rw [hdiv_div]; exact hm.1.2.1⟩
    · intro m₁ hm₁ m₂ hm₂ heq
      rw [Finset.mem_filter, Finset.mem_filter, Nat.mem_divisors] at hm₁ hm₂
      have h1 := Nat.div_div_self hm₁.1.1.1 (by omega)
      have h2 := Nat.div_div_self hm₂.1.1.1 (by omega)
      rw [← h1, ← h2, heq]
    · intro k hk
      rw [Finset.mem_filter, Nat.mem_divisors] at hk
      have hk_pos : 0 < k := Nat.pos_of_dvd_of_pos hk.1.1 (by omega)
      have hdiv_div : n / (n / k) = k := Nat.div_div_self hk.1.1 (by omega)
      have hnk_le : n / k ≤ X / V := by
        have h1 : V * (n / k) ≤ k * (n / k) := Nat.mul_le_mul_right _ (by omega)
        have h2 : k * (n / k) = n := Nat.mul_div_cancel' hk.1.1
        exact (Nat.le_div_iff_mul_le (by omega : 0 < V)).mpr (by rw [mul_comm]; omega)
      refine ⟨n / k, ?_, hdiv_div⟩
      rw [Finset.mem_filter, Finset.mem_filter, Nat.mem_divisors]
      exact ⟨⟨⟨Nat.div_dvd_of_dvd hk.1.1, by omega⟩, hk.2.2, hnk_le⟩, by rw [hdiv_div]; exact hk.2.1⟩
    · intro m hm
      rw [Finset.mem_filter, Finset.mem_filter, Nat.mem_divisors] at hm
      rw [Nat.div_div_self hm.1.1.1 (by omega)]
  have hpt : ∀ n ∈ Finset.Icc 1 X,
      (Λ n : ℂ) = (if n ≤ V then (Λ n : ℂ) else 0) + (F1 n : ℂ) - (F2 n : ℂ) - (F3 n : ℂ) := by
    intro n hn
    have hn_mem := hn
    rw [Finset.mem_Icc] at hn
    have hF1_eq : F1 n = ∑ d ∈ n.divisors.filter (· ≤ U),
        ((ArithmeticFunction.moebius d : ℤ) : ℝ) * Real.log ((n / d : ℕ) : ℝ) := by
      dsimp [F1]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext d; simp only [Finset.mem_filter, Nat.mem_divisors]
      constructor
      · rintro ⟨hd, _, h2⟩; exact ⟨hd, h2⟩
      · rintro ⟨hd, h2⟩; exact ⟨hd, Nat.pos_of_dvd_of_pos hd.1 (by omega), h2⟩
    by_cases hle : n ≤ V
    · rw [ite_eq_left_iff.mpr (fun h => absurd hle h)]
      have hF3_zero : F3 n = 0 := by
        rw [hF3_eq n hn_mem]
        refine Finset.sum_eq_zero fun k hk => ?_
        rw [Finset.mem_filter, Nat.mem_divisors] at hk
        have : k ≤ n := Nat.le_of_dvd (by omega) hk.1.1
        omega
      have hF12_zero : F1 n - F2 n = 0 := by
        rw [hF1_eq, hF2_eq n hn_mem, ← Finset.sum_sub_distrib]
        refine Finset.sum_eq_zero fun d hd => ?_
        rw [Finset.mem_filter, Nat.mem_divisors] at hd
        have hnd_le : n / d ≤ V := (Nat.div_le_self n d).trans hle
        have hfilt : (n / d).divisors.filter (· ≤ V) = (n / d).divisors := by
          rw [Finset.filter_eq_self]
          intro k hk
          exact (Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd (by omega) hd.1.1)
            (Nat.pos_of_dvd_of_pos hd.1.1 (by omega))) (Nat.dvd_of_mem_divisors hk)).trans hnd_le
        rw [hfilt, ArithmeticFunction.vonMangoldt_sum]
        ring
      have hC : (F1 n : ℂ) - (F2 n : ℂ) = 0 := by exact_mod_cast hF12_zero
      rw [hF3_zero]; simp only [Complex.ofReal_zero, sub_zero]
      linear_combination -hC
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hle), zero_add]
      have hv := vaughan_identity U V n hU (by omega)
      rw [← hF1_eq, ← hF2_eq n hn_mem, ← hF3_eq n hn_mem] at hv
      exact_mod_cast hv
  -- Step 2: Sum hpt over n ∈ [1, X] and apply sum_Icc_divisor_mul_char to F1, F2, F3.
  have hsum_pt : (∑ n ∈ Finset.Icc 1 X, (Λ n : ℂ) * χ (n : ZMod q)) =
      (∑ n ∈ Finset.Icc 1 V, (Λ n : ℂ) * χ (n : ZMod q)) +
      (∑ n ∈ Finset.Icc 1 X, (F1 n : ℂ) * χ (n : ZMod q)) -
      (∑ n ∈ Finset.Icc 1 X, (F2 n : ℂ) * χ (n : ZMod q)) -
      (∑ n ∈ Finset.Icc 1 X, (F3 n : ℂ) * χ (n : ZMod q)) := by
    have hrew : (∑ n ∈ Finset.Icc 1 X, (Λ n : ℂ) * χ (n : ZMod q)) =
        ∑ n ∈ Finset.Icc 1 X,
          ((if n ≤ V then (Λ n : ℂ) * χ (n : ZMod q) else 0) +
           (F1 n : ℂ) * χ (n : ZMod q) -
           (F2 n : ℂ) * χ (n : ZMod q) -
           (F3 n : ℂ) * χ (n : ZMod q)) := by
      refine Finset.sum_congr rfl fun n hn => ?_
      conv_lhs => rw [hpt n hn]
      split_ifs <;> ring
    rw [hrew, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    congr 3
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext n; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
  rw [hsum_pt]
  have hS1 : (∑ n ∈ Finset.Icc 1 X, (F1 n : ℂ) * χ (n : ZMod q)) =
      ∑ d ∈ Finset.Icc 1 U,
        ∑ m ∈ (Finset.Icc 1 X).filter (fun m => d * m ≤ X),
          (((ArithmeticFunction.moebius d : ℤ) : ℝ) : ℂ) * (Real.log (m : ℝ) : ℂ) *
            χ ((d * m : ℕ) : ZMod q) := by
    have := sum_Icc_divisor_mul_char X 0 U q hUX
      (fun d => (((ArithmeticFunction.moebius d : ℤ) : ℝ) : ℂ))
      (fun m => (Real.log (m : ℝ) : ℂ)) χ
    simpa [F1] using this
  have hS2 : (∑ n ∈ Finset.Icc 1 X, (F2 n : ℂ) * χ (n : ZMod q)) =
      ∑ r ∈ Finset.Icc 1 (U * V),
        ∑ m ∈ (Finset.Icc 1 X).filter (fun m => r * m ≤ X),
          (vaughanCoeff2 U V r : ℂ) * (1 : ℂ) * χ ((r * m : ℕ) : ZMod q) := by
    have := sum_Icc_divisor_mul_char X 0 (U * V) q hUVX
      (fun r => (vaughanCoeff2 U V r : ℂ)) (fun _ => (1 : ℂ)) χ
    simpa [F2] using this
  have hS3 : (∑ n ∈ Finset.Icc 1 X, (F3 n : ℂ) * χ (n : ZMod q)) =
      ∑ m ∈ Finset.Icc (U + 1) (X / V),
        ∑ k ∈ (Finset.Icc 1 X).filter (fun k => m * k ≤ X),
          (truncatedMoebiusSum U m : ℂ) * (if V < k then (Λ k : ℂ) else 0) *
            χ ((m * k : ℕ) : ZMod q) := by
    have := sum_Icc_divisor_mul_char X U (X / V) q (Nat.div_le_self X V)
      (fun m => (truncatedMoebiusSum U m : ℂ))
      (fun k => if V < k then (Λ k : ℂ) else 0) χ
    have hcast : ∀ n, (F3 n : ℂ) =
        ∑ m ∈ n.divisors.filter (fun m => U < m ∧ m ≤ X / V),
          (truncatedMoebiusSum U m : ℂ) * (if V < n / m then (Λ (n / m) : ℂ) else 0) := by
      intro n; dsimp [F3]; push_cast
      refine Finset.sum_congr rfl fun m _ => ?_
      split_ifs <;> simp
    simp_rw [hcast]
    exact this
  rw [hS1, hS2, hS3]

/-! ### 3. Unconditional Explicit Large-Moduli Bombieri–Vinogradov Theorem -/

/-- **Unconditional Explicit Large-Moduli Bombieri–Vinogradov Inequality**:
For any `X ≥ 16`, `2 ≤ Q₁ ≤ Q₂` (`Q₂^2 ≤ X`), `1 ≤ D₀ < U`, `1 ≤ V`, `U * V ≤ X`,
`U < X / V`, and `K ≥ 1`,
`∑_{q ∈ [Q₁, Q₂]} (1/φ(q)) ∑*_{χ mod q} ‖∑_{n=1}^X Λ(n) χ(n)‖`
is bounded explicitly by the small-`d` periodicity terms plus 3 applications of
`dyadic_hyperbolic_bilinear_bound`. -/
theorem large_moduli_bombieri_vinogradov_explicit
    (X Q₁ Q₂ D₀ U V K : ℕ)
    (hX : 16 ≤ X) (hQ₁ : 2 ≤ Q₁) (hQ₁₂ : Q₁ ≤ Q₂) (hQ₂X : Q₂ ^ 2 ≤ X)
    (hD₀ : 1 ≤ D₀) (hD₀U : D₀ < U) (hV : 1 ≤ V)
    (hUX : U ≤ X) (hVX : V ≤ X) (hUVX : U * V ≤ X) (hUXV : U < X / V) (hK : 1 ≤ K) :
    (∑ q ∈ Finset.Icc Q₁ Q₂, ((1 : ℝ) / (Nat.totient q : ℝ)) *
      (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
        ‖∑ n ∈ Finset.Icc 1 X, (Λ n : ℂ) * χ (n : ZMod q)‖)) ≤
    (Q₂ : ℝ) * (V : ℝ) * Real.log (X : ℝ) +
    3 * (D₀ : ℝ) * Real.log (X : ℝ) * (Q₂ : ℝ) ^ 2 +
    3 * ((Nat.log 2 Q₂ + 1 : ℕ) : ℝ) * ((Nat.log 2 X + 1 : ℕ) : ℝ) *
      (40 * Real.log (X : ℝ) * (harmonicSum X) ^ 64 *
        ((K : ℝ) ^ 2 * (Q₂ : ℝ) * Real.sqrt (X : ℝ) +
         (K : ℝ) ^ 2 * (X : ℝ) / Real.sqrt (D₀ : ℝ) +
         Real.sqrt (((max (U * V) (X / V) : ℕ) : ℝ) * (X : ℝ)) +
         (X : ℝ) / (Q₁ : ℝ) +
         (X : ℝ) / (K : ℝ) +
         (X : ℝ) / Real.sqrt (Real.sqrt (D₀ : ℝ)) +
         Real.sqrt (X : ℝ) * Real.sqrt (Real.sqrt (((max (U * V) (X / V) : ℕ) : ℝ) * (X : ℝ))))) := by
  have hlog_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
  have hcard_prim : ∀ q ∈ Finset.Icc Q₁ Q₂,
      ((1 : ℝ) / (Nat.totient q : ℝ)) *
        ((Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive)).card : ℝ) ≤ 1 := by
    intro q hq
    have hq_pos : 0 < q := by have := (Finset.mem_Icc.mp hq).1; omega
    have : NeZero q := ⟨hq_pos.ne'⟩
    have hphi_pos : (0 : ℝ) < (Nat.totient q : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq_pos
    have hle : (Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive)).card ≤
        Nat.totient q := by
      calc (Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive)).card
          ≤ Fintype.card (DirichletCharacter ℂ q) := Finset.card_filter_le _ _
        _ = Nat.totient q := Nat.card_eq_fintype_card.symm.trans
              (DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q)
    have hleR : ((Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive)).card : ℝ) ≤
        (Nat.totient q : ℝ) := by exact_mod_cast hle
    rw [one_div_mul_eq_div, div_le_one hphi_pos]
    exact hleR
  -- Split each character sum via sum_vonMangoldt_char_vaughan and triangle inequality.
  have hsplit_Icc : ∀ (N : ℕ), D₀ < N →
      Finset.Icc 1 N = Finset.Icc 1 D₀ ∪ Finset.Icc (D₀ + 1) N := by
    intro N hN; ext d; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj_Icc : ∀ (N : ℕ), Disjoint (Finset.Icc 1 D₀) (Finset.Icc (D₀ + 1) N) := by
    intro N; rw [Finset.disjoint_left]; intro d h1 h2
    rw [Finset.mem_Icc] at h1 h2; omega
  have hD₀UV : D₀ < U * V := by nlinarith
  have htri_all :
      (∑ q ∈ Finset.Icc Q₁ Q₂, ((1 : ℝ) / (Nat.totient q : ℝ)) *
        (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
          ‖∑ n ∈ Finset.Icc 1 X, (Λ n : ℂ) * χ (n : ZMod q)‖)) ≤
      (∑ q ∈ Finset.Icc Q₁ Q₂, ((1 : ℝ) / (Nat.totient q : ℝ)) *
        (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
          (‖∑ n ∈ Finset.Icc 1 V, (Λ n : ℂ) * χ (n : ZMod q)‖ +
           ‖∑ d ∈ Finset.Icc 1 D₀, ∑ m ∈ (Finset.Icc 1 X).filter (fun m => d * m ≤ X),
              (((ArithmeticFunction.moebius d : ℤ) : ℝ) : ℂ) * (Real.log (m : ℝ) : ℂ) *
                χ ((d * m : ℕ) : ZMod q)‖ +
           ‖∑ r ∈ Finset.Icc 1 D₀, ∑ m ∈ (Finset.Icc 1 X).filter (fun m => r * m ≤ X),
              (vaughanCoeff2 U V r : ℂ) * (1 : ℂ) * χ ((r * m : ℕ) : ZMod q)‖))) +
      (∑ q ∈ Finset.Icc Q₁ Q₂, ((1 : ℝ) / (Nat.totient q : ℝ)) *
        (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
          ‖∑ d ∈ Finset.Icc (D₀ + 1) U, ∑ m ∈ (Finset.Icc 1 X).filter (fun m => d * m ≤ X),
              (((ArithmeticFunction.moebius d : ℤ) : ℝ) : ℂ) * (Real.log (m : ℝ) : ℂ) *
                χ ((d * m : ℕ) : ZMod q)‖)) +
      (∑ q ∈ Finset.Icc Q₁ Q₂, ((1 : ℝ) / (Nat.totient q : ℝ)) *
        (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
          ‖∑ r ∈ Finset.Icc (D₀ + 1) (U * V), ∑ m ∈ (Finset.Icc 1 X).filter (fun m => r * m ≤ X),
              (vaughanCoeff2 U V r : ℂ) * (1 : ℂ) * χ ((r * m : ℕ) : ZMod q)‖)) +
      (∑ q ∈ Finset.Icc Q₁ Q₂, ((1 : ℝ) / (Nat.totient q : ℝ)) *
        (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
          ‖∑ m ∈ Finset.Icc (U + 1) (X / V), ∑ k ∈ (Finset.Icc 1 X).filter (fun k => m * k ≤ X),
              (truncatedMoebiusSum U m : ℂ) * (if V < k then (Λ k : ℂ) else 0) *
                χ ((m * k : ℕ) : ZMod q)‖)) := by
    simp_rw [← Finset.sum_add_distrib, ← mul_add]
    refine Finset.sum_le_sum fun q _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun χ _ => ?_
    rw [sum_vonMangoldt_char_vaughan X U V q (by omega) hV hUX hVX hUVX χ]
    rw [hsplit_Icc U hD₀U, Finset.sum_union (hdisj_Icc U),
        hsplit_Icc (U * V) hD₀UV, Finset.sum_union (hdisj_Icc (U * V))]
    have h1 := norm_sub_le
      ((∑ n ∈ Finset.Icc 1 V, (Λ n : ℂ) * χ (n : ZMod q)) +
        ((∑ d ∈ Finset.Icc 1 D₀, ∑ m ∈ (Finset.Icc 1 X).filter (fun m => d * m ≤ X),
            (((ArithmeticFunction.moebius d : ℤ) : ℝ) : ℂ) * (Real.log (m : ℝ) : ℂ) *
              χ ((d * m : ℕ) : ZMod q)) +
         (∑ d ∈ Finset.Icc (D₀ + 1) U, ∑ m ∈ (Finset.Icc 1 X).filter (fun m => d * m ≤ X),
            (((ArithmeticFunction.moebius d : ℤ) : ℝ) : ℂ) * (Real.log (m : ℝ) : ℂ) *
              χ ((d * m : ℕ) : ZMod q))) -
        ((∑ r ∈ Finset.Icc 1 D₀, ∑ m ∈ (Finset.Icc 1 X).filter (fun m => r * m ≤ X),
            (vaughanCoeff2 U V r : ℂ) * (1 : ℂ) * χ ((r * m : ℕ) : ZMod q)) +
         (∑ r ∈ Finset.Icc (D₀ + 1) (U * V), ∑ m ∈ (Finset.Icc 1 X).filter (fun m => r * m ≤ X),
            (vaughanCoeff2 U V r : ℂ) * (1 : ℂ) * χ ((r * m : ℕ) : ZMod q))))
      (∑ m ∈ Finset.Icc (U + 1) (X / V), ∑ k ∈ (Finset.Icc 1 X).filter (fun k => m * k ≤ X),
        (truncatedMoebiusSum U m : ℂ) * (if V < k then (Λ k : ℂ) else 0) *
          χ ((m * k : ℕ) : ZMod q))
    have h2 := norm_sub_le
      ((∑ n ∈ Finset.Icc 1 V, (Λ n : ℂ) * χ (n : ZMod q)) +
        ((∑ d ∈ Finset.Icc 1 D₀, ∑ m ∈ (Finset.Icc 1 X).filter (fun m => d * m ≤ X),
            (((ArithmeticFunction.moebius d : ℤ) : ℝ) : ℂ) * (Real.log (m : ℝ) : ℂ) *
              χ ((d * m : ℕ) : ZMod q)) +
         (∑ d ∈ Finset.Icc (D₀ + 1) U, ∑ m ∈ (Finset.Icc 1 X).filter (fun m => d * m ≤ X),
            (((ArithmeticFunction.moebius d : ℤ) : ℝ) : ℂ) * (Real.log (m : ℝ) : ℂ) *
              χ ((d * m : ℕ) : ZMod q))))
      ((∑ r ∈ Finset.Icc 1 D₀, ∑ m ∈ (Finset.Icc 1 X).filter (fun m => r * m ≤ X),
          (vaughanCoeff2 U V r : ℂ) * (1 : ℂ) * χ ((r * m : ℕ) : ZMod q)) +
       (∑ r ∈ Finset.Icc (D₀ + 1) (U * V), ∑ m ∈ (Finset.Icc 1 X).filter (fun m => r * m ≤ X),
          (vaughanCoeff2 U V r : ℂ) * (1 : ℂ) * χ ((r * m : ℕ) : ZMod q)))
    have h3 := norm_add_le
      (∑ n ∈ Finset.Icc 1 V, (Λ n : ℂ) * χ (n : ZMod q))
      ((∑ d ∈ Finset.Icc 1 D₀, ∑ m ∈ (Finset.Icc 1 X).filter (fun m => d * m ≤ X),
          (((ArithmeticFunction.moebius d : ℤ) : ℝ) : ℂ) * (Real.log (m : ℝ) : ℂ) *
            χ ((d * m : ℕ) : ZMod q)) +
       (∑ d ∈ Finset.Icc (D₀ + 1) U, ∑ m ∈ (Finset.Icc 1 X).filter (fun m => d * m ≤ X),
          (((ArithmeticFunction.moebius d : ℤ) : ℝ) : ℂ) * (Real.log (m : ℝ) : ℂ) *
            χ ((d * m : ℕ) : ZMod q)))
    have h4 := norm_add_le
      (∑ d ∈ Finset.Icc 1 D₀, ∑ m ∈ (Finset.Icc 1 X).filter (fun m => d * m ≤ X),
        (((ArithmeticFunction.moebius d : ℤ) : ℝ) : ℂ) * (Real.log (m : ℝ) : ℂ) *
          χ ((d * m : ℕ) : ZMod q))
      (∑ d ∈ Finset.Icc (D₀ + 1) U, ∑ m ∈ (Finset.Icc 1 X).filter (fun m => d * m ≤ X),
        (((ArithmeticFunction.moebius d : ℤ) : ℝ) : ℂ) * (Real.log (m : ℝ) : ℂ) *
          χ ((d * m : ℕ) : ZMod q))
    have h5 := norm_add_le
      (∑ r ∈ Finset.Icc 1 D₀, ∑ m ∈ (Finset.Icc 1 X).filter (fun m => r * m ≤ X),
        (vaughanCoeff2 U V r : ℂ) * (1 : ℂ) * χ ((r * m : ℕ) : ZMod q))
      (∑ r ∈ Finset.Icc (D₀ + 1) (U * V), ∑ m ∈ (Finset.Icc 1 X).filter (fun m => r * m ≤ X),
        (vaughanCoeff2 U V r : ℂ) * (1 : ℂ) * χ ((r * m : ℕ) : ZMod q))
    linarith
  -- Bound Part 0: initial segment + small d ≤ D₀ + small r ≤ D₀.
  have hsmall_bound :
      (∑ q ∈ Finset.Icc Q₁ Q₂, ((1 : ℝ) / (Nat.totient q : ℝ)) *
        (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
          (‖∑ n ∈ Finset.Icc 1 V, (Λ n : ℂ) * χ (n : ZMod q)‖ +
           ‖∑ d ∈ Finset.Icc 1 D₀, ∑ m ∈ (Finset.Icc 1 X).filter (fun m => d * m ≤ X),
              (((ArithmeticFunction.moebius d : ℤ) : ℝ) : ℂ) * (Real.log (m : ℝ) : ℂ) *
                χ ((d * m : ℕ) : ZMod q)‖ +
           ‖∑ r ∈ Finset.Icc 1 D₀, ∑ m ∈ (Finset.Icc 1 X).filter (fun m => r * m ≤ X),
              (vaughanCoeff2 U V r : ℂ) * (1 : ℂ) * χ ((r * m : ℕ) : ZMod q)‖))) ≤
      (Q₂ : ℝ) * (V : ℝ) * Real.log (X : ℝ) +
      3 * (D₀ : ℝ) * Real.log (X : ℝ) * (Q₂ : ℝ) ^ 2 := by
    have hq_pt : ∀ q ∈ Finset.Icc Q₁ Q₂,
        ((1 : ℝ) / (Nat.totient q : ℝ)) *
          (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
            (‖∑ n ∈ Finset.Icc 1 V, (Λ n : ℂ) * χ (n : ZMod q)‖ +
             ‖∑ d ∈ Finset.Icc 1 D₀, ∑ m ∈ (Finset.Icc 1 X).filter (fun m => d * m ≤ X),
                (((ArithmeticFunction.moebius d : ℤ) : ℝ) : ℂ) * (Real.log (m : ℝ) : ℂ) *
                  χ ((d * m : ℕ) : ZMod q)‖ +
             ‖∑ r ∈ Finset.Icc 1 D₀, ∑ m ∈ (Finset.Icc 1 X).filter (fun m => r * m ≤ X),
                (vaughanCoeff2 U V r : ℂ) * (1 : ℂ) * χ ((r * m : ℕ) : ZMod q)‖)) ≤
        (V : ℝ) * Real.log (X : ℝ) + 3 * (D₀ : ℝ) * Real.log (X : ℝ) * (Q₂ : ℝ) := by
      intro q hq
      have hq_ge2 : 2 ≤ q := by have := (Finset.mem_Icc.mp hq).1; omega
      have hq_le : (q : ℝ) ≤ (Q₂ : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hq).2
      have hχ_pt : ∀ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
          ‖∑ n ∈ Finset.Icc 1 V, (Λ n : ℂ) * χ (n : ZMod q)‖ +
          ‖∑ d ∈ Finset.Icc 1 D₀, ∑ m ∈ (Finset.Icc 1 X).filter (fun m => d * m ≤ X),
             (((ArithmeticFunction.moebius d : ℤ) : ℝ) : ℂ) * (Real.log (m : ℝ) : ℂ) *
               χ ((d * m : ℕ) : ZMod q)‖ +
          ‖∑ r ∈ Finset.Icc 1 D₀, ∑ m ∈ (Finset.Icc 1 X).filter (fun m => r * m ≤ X),
             (vaughanCoeff2 U V r : ℂ) * (1 : ℂ) * χ ((r * m : ℕ) : ZMod q)‖ ≤
          (V : ℝ) * Real.log (X : ℝ) + 3 * (D₀ : ℝ) * Real.log (X : ℝ) * (Q₂ : ℝ) := by
        intro χ hχ
        have hχ_ne1 : χ ≠ 1 := ne_one_of_isPrimitive hq_ge2 (Finset.mem_filter.mp hχ).2
        have hV_term : ‖∑ n ∈ Finset.Icc 1 V, (Λ n : ℂ) * χ (n : ZMod q)‖ ≤ (V : ℝ) * Real.log (X : ℝ) := by
          calc ‖∑ n ∈ Finset.Icc 1 V, (Λ n : ℂ) * χ (n : ZMod q)‖
              ≤ ∑ n ∈ Finset.Icc 1 V, ‖(Λ n : ℂ) * χ (n : ZMod q)‖ := norm_sum_le _ _
            _ ≤ ∑ _n ∈ Finset.Icc 1 V, Real.log (X : ℝ) := by
                refine Finset.sum_le_sum fun n hn => ?_
                rw [norm_mul]
                have h1 := abs_vonMangoldt_le_log ((Finset.mem_Icc.mp hn).2.trans hVX) (by omega)
                have h2 := norm_dirichletChar_le_one (by omega) χ (n : ZMod q)
                nlinarith [norm_nonneg (Λ n : ℂ), norm_nonneg (χ (n : ZMod q))]
            _ = (V : ℝ) * Real.log (X : ℝ) := by
                rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]; simp
        have hD1_term : ‖∑ d ∈ Finset.Icc 1 D₀, ∑ m ∈ (Finset.Icc 1 X).filter (fun m => d * m ≤ X),
              (((ArithmeticFunction.moebius d : ℤ) : ℝ) : ℂ) * (Real.log (m : ℝ) : ℂ) *
                χ ((d * m : ℕ) : ZMod q)‖ ≤ 2 * (D₀ : ℝ) * Real.log (X : ℝ) * (Q₂ : ℝ) := by
          refine (norm_sum_le _ _).trans ?_
          calc (∑ d ∈ Finset.Icc 1 D₀, ‖∑ m ∈ (Finset.Icc 1 X).filter (fun m => d * m ≤ X),
                  (((ArithmeticFunction.moebius d : ℤ) : ℝ) : ℂ) * (Real.log (m : ℝ) : ℂ) *
                    χ ((d * m : ℕ) : ZMod q)‖)
              ≤ ∑ _d ∈ Finset.Icc 1 D₀, (2 * Real.log (X : ℝ) * (Q₂ : ℝ)) := by
                refine Finset.sum_le_sum fun d hd => ?_
                have hd_pos : 0 < d := (Finset.mem_Icc.mp hd).1
                have hfilt : (Finset.Icc 1 X).filter (fun m => d * m ≤ X) = Finset.Icc 1 (X / d) := by
                  ext m; simp only [Finset.mem_filter, Finset.mem_Icc]
                  constructor
                  · rintro ⟨⟨hm1, _⟩, hdm⟩
                    exact ⟨hm1, (Nat.le_div_iff_mul_le hd_pos).mpr (by rw [mul_comm]; exact hdm)⟩
                  · rintro ⟨hm1, hmd⟩
                    exact ⟨⟨hm1, hmd.trans (Nat.div_le_self X d)⟩,
                      by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hd_pos).mp hmd⟩
                rw [hfilt]
                have hpull : (∑ m ∈ Finset.Icc 1 (X / d),
                    (((ArithmeticFunction.moebius d : ℤ) : ℝ) : ℂ) * (Real.log (m : ℝ) : ℂ) *
                      χ ((d * m : ℕ) : ZMod q)) =
                    ((((ArithmeticFunction.moebius d : ℤ) : ℝ) : ℂ) * χ (d : ZMod q)) *
                      (∑ m ∈ Finset.Icc 1 (X / d), (Real.log (m : ℝ) : ℂ) * χ (m : ZMod q)) := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun m _ => ?_
                  rw [Nat.cast_mul, map_mul]; ring
                rw [hpull, norm_mul, norm_mul]
                have hf_nn : ∀ n : ℕ, 0 ≤ Real.log (n : ℝ) := fun n => by
                  rcases Nat.eq_zero_or_pos n with rfl | hpos
                  · simp
                  · exact Real.log_nonneg (by exact_mod_cast hpos)
                have hf_mono : Monotone (fun n : ℕ => Real.log (n : ℝ)) := by
                  intro a b hab
                  rcases Nat.eq_zero_or_pos a with rfl | ha
                  · simp [hf_nn b]
                  · exact Real.log_le_log (by exact_mod_cast ha) (by exact_mod_cast hab)
                have habel := norm_sum_Icc_monotone_mul_dirichletChar_le (by omega) χ hχ_ne1
                  (fun n : ℕ => Real.log (n : ℝ)) hf_nn hf_mono (X / d)
                have hlog_le : Real.log ((X / d : ℕ) : ℝ) ≤ Real.log (X : ℝ) :=
                  hf_mono (Nat.div_le_self X d)
                have hmu := norm_moebius_le_one d
                have hchi := norm_dirichletChar_le_one (by omega) χ (d : ZMod q)
                have hpref : ‖(((ArithmeticFunction.moebius d : ℤ) : ℝ) : ℂ)‖ * ‖χ (d : ZMod q)‖ ≤ 1 := by
                  nlinarith [norm_nonneg ((((ArithmeticFunction.moebius d : ℤ) : ℝ) : ℂ)), norm_nonneg (χ (d : ZMod q))]
                calc ‖(((ArithmeticFunction.moebius d : ℤ) : ℝ) : ℂ)‖ * ‖χ (d : ZMod q)‖ *
                      ‖∑ m ∈ Finset.Icc 1 (X / d), (Real.log (m : ℝ) : ℂ) * χ (m : ZMod q)‖
                    ≤ 1 * (2 * Real.log ((X / d : ℕ) : ℝ) * (q : ℝ)) :=
                      mul_le_mul hpref habel (norm_nonneg _) zero_le_one
                  _ ≤ 2 * Real.log (X : ℝ) * (Q₂ : ℝ) := by
                      rw [one_mul]
                      exact mul_le_mul (by linarith) hq_le (Nat.cast_nonneg q) (by positivity)
            _ = 2 * (D₀ : ℝ) * Real.log (X : ℝ) * (Q₂ : ℝ) := by
                rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]; simp; ring
        have hD2_term : ‖∑ r ∈ Finset.Icc 1 D₀, ∑ m ∈ (Finset.Icc 1 X).filter (fun m => r * m ≤ X),
              (vaughanCoeff2 U V r : ℂ) * (1 : ℂ) * χ ((r * m : ℕ) : ZMod q)‖ ≤
              (D₀ : ℝ) * Real.log (X : ℝ) * (Q₂ : ℝ) := by
          refine (norm_sum_le _ _).trans ?_
          calc (∑ r ∈ Finset.Icc 1 D₀, ‖∑ m ∈ (Finset.Icc 1 X).filter (fun m => r * m ≤ X),
                  (vaughanCoeff2 U V r : ℂ) * (1 : ℂ) * χ ((r * m : ℕ) : ZMod q)‖)
              ≤ ∑ _r ∈ Finset.Icc 1 D₀, (Real.log (X : ℝ) * (Q₂ : ℝ)) := by
                refine Finset.sum_le_sum fun r hr => ?_
                have hr_pos : 0 < r := (Finset.mem_Icc.mp hr).1
                have hr_leX : r ≤ X := (Finset.mem_Icc.mp hr).2.trans (by omega)
                have hfilt : (Finset.Icc 1 X).filter (fun m => r * m ≤ X) = Finset.Icc 1 (X / r) := by
                  ext m; simp only [Finset.mem_filter, Finset.mem_Icc]
                  constructor
                  · rintro ⟨⟨hm1, _⟩, hrm⟩
                    exact ⟨hm1, (Nat.le_div_iff_mul_le hr_pos).mpr (by rw [mul_comm]; exact hrm)⟩
                  · rintro ⟨hm1, hmr⟩
                    exact ⟨⟨hm1, hmr.trans (Nat.div_le_self X r)⟩,
                      by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hr_pos).mp hmr⟩
                rw [hfilt]
                have hpull : (∑ m ∈ Finset.Icc 1 (X / r),
                    (vaughanCoeff2 U V r : ℂ) * (1 : ℂ) * χ ((r * m : ℕ) : ZMod q)) =
                    ((vaughanCoeff2 U V r : ℂ) * χ (r : ZMod q)) *
                      (∑ m ∈ Finset.Icc 1 (X / r), χ (m : ZMod q)) := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun m _ => ?_
                  rw [Nat.cast_mul, map_mul]; ring
                rw [hpull, norm_mul, norm_mul]
                have hper := norm_sum_Icc_dirichletChar_le (by omega) χ hχ_ne1 (X / r)
                have hcoeff := norm_vaughanCoeff2_le_log (U := U) (V := V) hr_leX (by omega)
                have hchi := norm_dirichletChar_le_one (by omega) χ (r : ZMod q)
                have hpref : ‖(vaughanCoeff2 U V r : ℂ)‖ * ‖χ (r : ZMod q)‖ ≤ Real.log (X : ℝ) := by
                  nlinarith [norm_nonneg (vaughanCoeff2 U V r : ℂ), norm_nonneg (χ (r : ZMod q))]
                calc ‖(vaughanCoeff2 U V r : ℂ)‖ * ‖χ (r : ZMod q)‖ *
                      ‖∑ m ∈ Finset.Icc 1 (X / r), χ (m : ZMod q)‖
                    ≤ Real.log (X : ℝ) * (q : ℝ) :=
                      mul_le_mul hpref hper (norm_nonneg _) hlog_nn
                  _ ≤ Real.log (X : ℝ) * (Q₂ : ℝ) :=
                      mul_le_mul_of_nonneg_left hq_le hlog_nn
            _ = (D₀ : ℝ) * Real.log (X : ℝ) * (Q₂ : ℝ) := by
                rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]; simp; ring
        linarith
      calc ((1 : ℝ) / (Nat.totient q : ℝ)) * (∑ χ ∈ _, _)
          ≤ ((1 : ℝ) / (Nat.totient q : ℝ)) *
              ∑ _χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
                ((V : ℝ) * Real.log (X : ℝ) + 3 * (D₀ : ℝ) * Real.log (X : ℝ) * (Q₂ : ℝ)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hχ_pt) (by positivity)
        _ = (((1 : ℝ) / (Nat.totient q : ℝ)) *
              ((Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive)).card : ℝ)) *
              ((V : ℝ) * Real.log (X : ℝ) + 3 * (D₀ : ℝ) * Real.log (X : ℝ) * (Q₂ : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ 1 * ((V : ℝ) * Real.log (X : ℝ) + 3 * (D₀ : ℝ) * Real.log (X : ℝ) * (Q₂ : ℝ)) :=
            mul_le_mul_of_nonneg_right (hcard_prim q hq) (by positivity)
        _ = _ := one_mul _
    calc (∑ q ∈ Finset.Icc Q₁ Q₂, _)
        ≤ ∑ _q ∈ Finset.Icc Q₁ Q₂,
            ((V : ℝ) * Real.log (X : ℝ) + 3 * (D₀ : ℝ) * Real.log (X : ℝ) * (Q₂ : ℝ)) :=
          Finset.sum_le_sum hq_pt
      _ = ((Finset.Icc Q₁ Q₂).card : ℝ) *
            ((V : ℝ) * Real.log (X : ℝ) + 3 * (D₀ : ℝ) * Real.log (X : ℝ) * (Q₂ : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Q₂ : ℝ) * ((V : ℝ) * Real.log (X : ℝ) + 3 * (D₀ : ℝ) * Real.log (X : ℝ) * (Q₂ : ℝ)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [Nat.card_Icc]; exact_mod_cast (by omega : Q₂ + 1 - Q₁ ≤ Q₂)
      _ = (Q₂ : ℝ) * (V : ℝ) * Real.log (X : ℝ) + 3 * (D₀ : ℝ) * Real.log (X : ℝ) * (Q₂ : ℝ) ^ 2 := by
          ring
  -- Helper: bound each of the 3 dyadic bilinear terms uniformly by the common RHS block.
  set M_top := max (U * V) (X / V)
  set commonBlock : ℝ :=
    ((Nat.log 2 Q₂ + 1 : ℕ) : ℝ) * ((Nat.log 2 X + 1 : ℕ) : ℝ) *
      (40 * Real.log (X : ℝ) * (harmonicSum X) ^ 64 *
        ((K : ℝ) ^ 2 * (Q₂ : ℝ) * Real.sqrt (X : ℝ) +
         (K : ℝ) ^ 2 * (X : ℝ) / Real.sqrt (D₀ : ℝ) +
         Real.sqrt ((M_top : ℝ) * (X : ℝ)) +
         (X : ℝ) / (Q₁ : ℝ) +
         (X : ℝ) / (K : ℝ) +
         (X : ℝ) / Real.sqrt (Real.sqrt (D₀ : ℝ)) +
         Real.sqrt (X : ℝ) * Real.sqrt (Real.sqrt ((M_top : ℝ) * (X : ℝ)))))
  have hmono_block : ∀ (M_lo M_hi : ℕ), D₀ ≤ M_lo → M_hi ≤ M_top → M_hi ≤ X →
      ((Nat.log 2 Q₂ + 1 : ℕ) : ℝ) * ((Nat.log 2 M_hi + 1 : ℕ) : ℝ) *
        (40 * Real.log (X : ℝ) * (harmonicSum X) ^ 64 *
          ((K : ℝ) ^ 2 * (Q₂ : ℝ) * Real.sqrt (X : ℝ) +
           (K : ℝ) ^ 2 * (X : ℝ) / Real.sqrt (M_lo : ℝ) +
           Real.sqrt ((M_hi : ℝ) * (X : ℝ)) +
           (X : ℝ) / (Q₁ : ℝ) +
           (X : ℝ) / (K : ℝ) +
           (X : ℝ) / Real.sqrt (Real.sqrt (M_lo : ℝ)) +
           Real.sqrt (X : ℝ) * Real.sqrt (Real.sqrt ((M_hi : ℝ) * (X : ℝ))))) ≤ commonBlock := by
    intro M_lo M_hi hlo hhi hhiX
    dsimp [commonBlock]
    have hlog_le : ((Nat.log 2 M_hi + 1 : ℕ) : ℝ) ≤ ((Nat.log 2 X + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.add_le_add_right (Nat.log_mono_right hhiX) 1
    have hD₀_pos : (0 : ℝ) < (D₀ : ℝ) := by exact_mod_cast (by omega : 0 < D₀)
    have hsqD₀_pos : (0 : ℝ) < Real.sqrt (D₀ : ℝ) := Real.sqrt_pos.mpr hD₀_pos
    have hsq4D₀_pos : (0 : ℝ) < Real.sqrt (Real.sqrt (D₀ : ℝ)) := Real.sqrt_pos.mpr hsqD₀_pos
    have hD₀_le : (D₀ : ℝ) ≤ (M_lo : ℝ) := by exact_mod_cast hlo
    have hMhi_le : (M_hi : ℝ) ≤ (M_top : ℝ) := by exact_mod_cast hhi
    have ht2 : (K : ℝ) ^ 2 * (X : ℝ) / Real.sqrt (M_lo : ℝ) ≤
        (K : ℝ) ^ 2 * (X : ℝ) / Real.sqrt (D₀ : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) hsqD₀_pos (Real.sqrt_le_sqrt hD₀_le)
    have ht3 : Real.sqrt ((M_hi : ℝ) * (X : ℝ)) ≤ Real.sqrt ((M_top : ℝ) * (X : ℝ)) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hMhi_le (Nat.cast_nonneg X))
    have ht6 : (X : ℝ) / Real.sqrt (Real.sqrt (M_lo : ℝ)) ≤
        (X : ℝ) / Real.sqrt (Real.sqrt (D₀ : ℝ)) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg X) hsq4D₀_pos
        (Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hD₀_le))
    have ht7 : Real.sqrt (X : ℝ) * Real.sqrt (Real.sqrt ((M_hi : ℝ) * (X : ℝ))) ≤
        Real.sqrt (X : ℝ) * Real.sqrt (Real.sqrt ((M_top : ℝ) * (X : ℝ))) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ht3) (Real.sqrt_nonneg _)
    have hH_nn : 0 ≤ harmonicSum X := harmonicSum_nonneg X
    refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
    · exact mul_le_mul_of_nonneg_left hlog_le (Nat.cast_nonneg _)
    · exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  -- Apply dyadic_hyperbolic_bilinear_bound to S₁_large, S₂_large, S₃.
  have hS1_large :
      (∑ q ∈ Finset.Icc Q₁ Q₂, ((1 : ℝ) / (Nat.totient q : ℝ)) *
        (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
          ‖∑ d ∈ Finset.Icc (D₀ + 1) U, ∑ m ∈ (Finset.Icc 1 X).filter (fun m => d * m ≤ X),
              (((ArithmeticFunction.moebius d : ℤ) : ℝ) : ℂ) * (Real.log (m : ℝ) : ℂ) *
                χ ((d * m : ℕ) : ZMod q)‖)) ≤ commonBlock := by
    have hb := dyadic_hyperbolic_bilinear_bound Q₁ Q₂ D₀ U X K
      (by omega) hQ₁₂ hQ₂X hD₀ hD₀U hUX hK
      (fun d => (((ArithmeticFunction.moebius d : ℤ) : ℝ) : ℂ))
      (fun m => (Real.log (m : ℝ) : ℂ)) 1 (Real.log (X : ℝ)) zero_le_one hlog_nn
      (fun d hd => by
        rw [one_mul]
        have hd_pos : 0 < d := by have := (Finset.mem_Icc.mp hd).1; omega
        have htau : (1 : ℝ) ≤ ((Nat.divisors d).card : ℝ) := by
          exact_mod_cast (Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hd_pos.ne'⟩)
        exact (norm_moebius_le_one d).trans htau)
      (fun m hm => by
        rw [Finset.mem_Icc] at hm
        rw [Complex.norm_real, Real.norm_of_nonneg (Real.log_nonneg (by exact_mod_cast hm.1))]
        exact Real.log_le_log (by exact_mod_cast (by omega : 0 < m)) (by exact_mod_cast hm.2))
    rw [mul_one] at hb
    exact hb.trans (hmono_block D₀ U le_rfl (le_trans (Nat.le_mul_of_pos_right U (by omega)) (le_max_left _ _)) hUX)
  have hS2_large :
      (∑ q ∈ Finset.Icc Q₁ Q₂, ((1 : ℝ) / (Nat.totient q : ℝ)) *
        (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
          ‖∑ r ∈ Finset.Icc (D₀ + 1) (U * V), ∑ m ∈ (Finset.Icc 1 X).filter (fun m => r * m ≤ X),
              (vaughanCoeff2 U V r : ℂ) * (1 : ℂ) * χ ((r * m : ℕ) : ZMod q)‖)) ≤ commonBlock := by
    have hb := dyadic_hyperbolic_bilinear_bound Q₁ Q₂ D₀ (U * V) X K
      (by omega) hQ₁₂ hQ₂X hD₀ hD₀UV hUVX hK
      (fun r => (vaughanCoeff2 U V r : ℂ)) (fun _ => (1 : ℂ)) (Real.log (X : ℝ)) 1 hlog_nn zero_le_one
      (fun r hr => by
        have hr_pos : 0 < r := by have := (Finset.mem_Icc.mp hr).1; omega
        have hr_leX : r ≤ X := (Finset.mem_Icc.mp hr).2.trans hUVX
        have htau : (1 : ℝ) ≤ ((Nat.divisors r).card : ℝ) := by
          exact_mod_cast (Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hr_pos.ne'⟩)
        exact (norm_vaughanCoeff2_le_log hr_leX (by omega)).trans (by nlinarith))
      (fun _ _ => by simp)
    rw [mul_one] at hb
    exact hb.trans (hmono_block D₀ (U * V) le_rfl (le_max_left _ _) hUVX)
  have hS3 :
      (∑ q ∈ Finset.Icc Q₁ Q₂, ((1 : ℝ) / (Nat.totient q : ℝ)) *
        (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
          ‖∑ m ∈ Finset.Icc (U + 1) (X / V), ∑ k ∈ (Finset.Icc 1 X).filter (fun k => m * k ≤ X),
              (truncatedMoebiusSum U m : ℂ) * (if V < k then (Λ k : ℂ) else 0) *
                χ ((m * k : ℕ) : ZMod q)‖)) ≤ commonBlock := by
    have hb := dyadic_hyperbolic_bilinear_bound Q₁ Q₂ U (X / V) X K
      (by omega) hQ₁₂ hQ₂X (by omega) hUXV (Nat.div_le_self X V) hK
      (fun m => (truncatedMoebiusSum U m : ℂ))
      (fun k => if V < k then (Λ k : ℂ) else 0) 1 (Real.log (X : ℝ)) zero_le_one hlog_nn
      (fun m _ => by rw [one_mul]; exact norm_truncatedMoebiusSum_le_divisors U m)
      (fun k hk => by
        split_ifs
        · exact abs_vonMangoldt_le_log (Finset.mem_Icc.mp hk).2 (by omega)
        · simpa using hlog_nn)
    rw [mul_one] at hb
    exact hb.trans (hmono_block U (X / V) hD₀U.le (le_max_right _ _) (Nat.div_le_self X V))
  have h3c : 3 * commonBlock =
      3 * ((Nat.log 2 Q₂ + 1 : ℕ) : ℝ) * ((Nat.log 2 X + 1 : ℕ) : ℝ) *
        (40 * Real.log (X : ℝ) * (harmonicSum X) ^ 64 *
          ((K : ℝ) ^ 2 * (Q₂ : ℝ) * Real.sqrt (X : ℝ) +
           (K : ℝ) ^ 2 * (X : ℝ) / Real.sqrt (D₀ : ℝ) +
           Real.sqrt (((max (U * V) (X / V) : ℕ) : ℝ) * (X : ℝ)) +
           (X : ℝ) / (Q₁ : ℝ) +
           (X : ℝ) / (K : ℝ) +
           (X : ℝ) / Real.sqrt (Real.sqrt (D₀ : ℝ)) +
           Real.sqrt (X : ℝ) * Real.sqrt (Real.sqrt (((max (U * V) (X / V) : ℕ) : ℝ) * (X : ℝ))))) := by
    dsimp [commonBlock, M_top]; ring
  linarith

end TruthMines.UnconditionalPrimeGaps
