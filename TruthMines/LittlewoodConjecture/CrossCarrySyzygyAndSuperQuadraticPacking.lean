import TruthMines.LittlewoodConjecture.NegationAutomatonAndDisjointPrimeZeroRunPacking

/-!
# Cross-Carry Homogeneous Decomposition, Super-Quadratic `2 L / 3` Coprime Defect Cancellation, Positive-Stream Multiplicative Dichotomy, and Full-Horizon `λ^L` Wronskian Syzygies

Building directly on `NegationAutomatonAndDisjointPrimeZeroRunPacking.lean` (Phase 28), this module
pushes the inhomogeneous Ostrowski carry-operator framework past the `λ^{L / 2}` pointwise
phase-locking horizon up to **`λ^{2 L / 3}`** for coprime pairs and **`λ^L`** for multiplier
triples, while completing the `Bad(ℝ)`-free negation equivalence and single-stream `+p β` / `+p √3`
multiplicative dichotomy:

1. **Universal `Bad(ℝ)`-Free Maximal-Alternating Wave ↔ Negation Zero-Run Equivalence &
   Single-Stream `+p β` / `+p √3` Multiplicative Dichotomy**:
   - proves the universal `Bad(ℝ)`-free lower bound `1 / (2 Q_{n + 1}) < D_n` and telescoping sum
     `∑_{i < W} b_{u + i} D_{u + i} < 2 / Q_u`, showing that for **every** `b : ℕ → ℕ`
     (`∀ n, 1 ≤ b n`, zero `Bad(ℝ)` hypothesis), any `R`-period maximal-alternating wave
     `(b_{A + 2t}, 0)` of `+γ` (`A ≥ 1`, `R ≥ 4`) forces `-γ` to have `2 R - 6` consecutive zero
     digits on `[A + 1, A + 2 R - 6]` (`universal_maxAlt_wave_forces_negation_zero_run`), and
     hence forces `LittlewoodPair α β` for **every** `α ∈ ℝ \ ℚ`, `β ∈ ℝ`, and rational linear
     form `r₀ + r₁ α + r₂ β` (`r₂ ≠ 0`) (`littlewoodPair_universal_of_rat_linear_maxAlt_waves`);
   - combines Phase 28's negation dichotomy with Phase 23's multiplicative Dirichlet existence to
     eliminate `-p β` globally whenever `2 ≤ b_n ≤ B`: for every `L ≥ 1`, there exists
     `1 ≤ p ≤ 16 (B + 1)^{2 L + 8}` (`1 ≤ p ≤ 16 · 9^{L + 4}` on `(√2, √3)`) such that the
     **positive multiple `+p β` (`+p √3`) alone** exhibits infinitely many length-`2 L` zero runs
     or infinitely many `L`-period maximal-alternating waves
     (`single_stream_positive_mul_infinite_zero_or_maxAlt_dichotomy`,
     `sqrt2_sqrt3_positive_mul_single_stream_dichotomy`).
2. **Exact Cross-Carry 2-Mode Decomposition & `Bad(ℝ)`-Free Coprime Defect Carry Cancellation**:
   proves that across any shared zero window `[A, B]` of `±p₁ β` and `±p₂ β`, the cross-carry
   defect `δ_k = p₂ γ₁(k) - p₁ γ₂(k) ∈ ℤ` satisfies `(Δ_b^+ δ)_k = 0`, admits an exact 2-mode
   decomposition `(δ_j : ℝ) = C_past D_j + (-1)^j C_fut Q_j` (`|C_past| < (p₁ + p₂) Q_A`,
   `|C_fut| < (p₁ + p₂) / Q_{B + 1}`), and obeys the `W`-free telescoping shifted-Ostrowski bound
   `|Ψ(r)| < (p₁ + p₂) (2 Q_A / Q_u + Q_{u + W} / Q_{B + 1})` — yielding simultaneous modulo-`p₁`
   and modulo-`p₂` interior carry cancellation `Q_u ≤ q < Q_{u + W}` whenever `Nat.Coprime p₁ p₂`
   and `2 (p₁ + p₂) (2 Q_A / Q_u + Q_{u + W} / Q_{B + 1}) + 1 < Q'(W)`
   (`crossCarry_defect_exact_homogeneous_and_telescoping_bound`,
   `universal_coprime_defect_carry_cancellation_zero_run_bound`).
3. **Super-Quadratic `2 L / 3` Metallic & `(√2, √3)` Ceilings, Prime Packing & `(Δ + 1)`-Amplified
   Shift-Overlap Exclusion**:
   breaks Phase 27's `λ^{L / 2}` coprime coincidence barrier up to **`λ^{2 L / 3}`**
   (`η₀ λ_c^{2 L} < 13498368 (c + 1)^4 (p₁ + p₂)^3` whenever `1 ≤ η₀ max(p₁, p₂)²`), derives the
   unconditional sub-`2/3` coprime and `(2 + √3)^r` consecutive Pell-unit criteria
   (`(p₁ + p₂)³ < δ λ_c^{2 L} ⟹ LittlewoodPair α β`,
   `(2 + √3)^{3(r + 1)} < δ (1 + √2)^{2 L} ⟹ LittlewoodPair √2 √3`), extends disjoint prime Cesàro
   packing on `(√2, √3)` up to `8746942464 p³ ≤ η₀ (1 + √2)^{2 L}`, and proves `(Δ + 1)`-amplified
   left-maximal shift-overlap packing `(Δ + 1) ∑_{p ∈ P_set} |M_pos(p)| ≤ M + Δ - N₀`
   (`metallic_two_thirds_coprime_zero_run_ceiling_of_lower_bound`,
   `littlewoodPair_metallic_of_sub_two_thirds_coprime_zero_runs`,
   `sqrt2_sqrt3_pell3_two_thirds_consecutive_zero_run_criterion`,
   `sqrt2_sqrt3_superquadratic_two_thirds_prime_cesaro_packing`,
   `amplified_leftMaximal_shift_overlap_cesaro_packing`).
4. **Three-Multiplier Full-Horizon (`P ≪ λ^L`) Wronskian Carry & Convergent Syzygy Theorem**:
   reaches the full linear-exponent horizon `432 max(p₁, p₂, p₃) T_M T_{M + 1} ≤ 1`
   (`6912 (c + 1) max(p₁, p₂, p₃) ≤ λ_c^L` on metallic irrationals), forcing an explicit bounded
   nonzero integer syzygy `u = (u₁, u₂, u₃) ∈ ℤ³ \ {0}` (`u · p = 0`) that annihilates both the
   carry streams across `[A - 1, B + 1]` and the boundary prefix convergents & remainders
   (`three_multiplier_full_horizon_wronskian_syzygy`,
   `metallic_three_multiplier_full_horizon_syzygy`).
-/

namespace TruthMines.LittlewoodConjecture

open scoped BigOperators Classical

/-! ## Section 1: Universal `Bad(ℝ)`-Free Maximal-Alternating Wave ↔ Negation Zero-Run Equivalence & Positive-Stream Multiplicative Dichotomy -/

private lemma cfDen_pos_cs {b : ℕ → ℕ} (hb : ∀ n, 1 ≤ b n) :
    ∀ n : ℕ, 1 ≤ cfDen b n ∧ (0 : ℝ) < (cfDen b n : ℝ)
  | 0 => ⟨le_rfl, by norm_num [cfDen]⟩
  | 1 => ⟨hb 0, by exact_mod_cast (hb 0)⟩
  | n + 2 => by
      have ih1 := (cfDen_pos_cs hb (n + 1)).1
      have ih0 := (cfDen_pos_cs hb n).1
      have hge : 1 ≤ cfDen b (n + 2) := by
        change 1 ≤ b (n + 1) * cfDen b (n + 1) + cfDen b n
        omega
      exact ⟨hge, by exact_mod_cast hge⟩

private lemma cfDen_mono_cs {b : ℕ → ℕ} (hb : ∀ n, 1 ≤ b n) :
    ∀ {m n : ℕ}, m ≤ n → cfDen b m ≤ cfDen b n := by
  have hstep : ∀ k : ℕ, cfDen b k ≤ cfDen b (k + 1) := by
    intro k
    rcases k with _ | m
    · exact (cfDen_pos_cs hb 1).1
    · have hrec : cfDen b (m + 2) = b (m + 1) * cfDen b (m + 1) + cfDen b m := rfl
      have hmul : cfDen b (m + 1) ≤ b (m + 1) * cfDen b (m + 1) :=
        Nat.le_mul_of_pos_left _ (hb (m + 1))
      rw [hrec]; omega
  intro m n hmn
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  clear hmn
  induction d with
  | zero => exact le_rfl
  | succ t ih => exact le_trans ih (hstep (m + t))

private lemma cfDen_ge_index_cs {b : ℕ → ℕ} (hb : ∀ n, 1 ≤ b n) (n : ℕ) :
    n ≤ cfDen b n := by
  suffices hpair : ∀ k : ℕ, k ≤ cfDen b k ∧ k + 1 ≤ cfDen b (k + 1) from (hpair n).1
  intro k
  induction k with
  | zero => exact ⟨Nat.zero_le _, hb 0⟩
  | succ m ih =>
      refine ⟨ih.2, ?_⟩
      have hrec : cfDen b (m + 2) = b (m + 1) * cfDen b (m + 1) + cfDen b m := rfl
      have hp0 : 1 ≤ cfDen b m := (cfDen_pos_cs hb m).1
      have hm1 : m + 1 ≤ b (m + 1) * cfDen b (m + 1) :=
        le_trans ih.2 (Nat.le_mul_of_pos_left _ (hb (m + 1)))
      rw [hrec]; omega

private lemma cfDen_double_step_cs {b : ℕ → ℕ} (hb : ∀ n, 1 ≤ b n) (k : ℕ) :
    2 * cfDen b k ≤ cfDen b (k + 2) := by
  have hrec : cfDen b (k + 2) = b (k + 1) * cfDen b (k + 1) + cfDen b k := rfl
  have hmono : cfDen b k ≤ cfDen b (k + 1) := cfDen_mono_cs hb (Nat.le_succ k)
  have hmul : cfDen b (k + 1) ≤ b (k + 1) * cfDen b (k + 1) :=
    Nat.le_mul_of_pos_left _ (hb (k + 1))
  omega

private lemma cfAbsErr_pos_and_lt_inv_cs {b : ℕ → ℕ} (hb : ∀ n, 1 ≤ b n) (n : ℕ) :
    0 < cfAbsErr b n ∧ cfAbsErr b n < 1 / (cfDen b (n + 1) : ℝ) := by
  have hspec := (inhomOstrowskiDigit_spec hb 0).2.2.2.2 (n + 1) (by omega)
  have hlt : cfAbsErr b n < 1 / (cfDen b (n + 1) : ℝ) := hspec.2
  have hdet := cfDen_cfAbsErr_fundamental_det b n
  have hD_nn : 0 ≤ cfAbsErr b n := le_trans (abs_nonneg _) hspec.1
  rcases eq_or_lt_of_le hD_nn with hz | hpos
  · exfalso
    rw [← hz, mul_zero, zero_add] at hdet
    have hlt1 := ((inhomOstrowskiDigit_spec hb 0).2.2.2.2 (n + 2) (by omega)).2
    have hQn2_pos : (0 : ℝ) < (cfDen b (n + 2) : ℝ) := (cfDen_pos_cs hb (n + 2)).2
    have hle : (cfDen b n : ℝ) < (cfDen b (n + 2) : ℝ) := by
      have h2 := cfDen_double_step_cs hb n
      have hp := (cfDen_pos_cs hb n).1
      exact_mod_cast (by omega : cfDen b n < cfDen b (n + 2))
    have h1 := (lt_div_iff₀ hQn2_pos).mp hlt1
    rw [show n + 2 - 1 = n + 1 by omega] at h1
    have hD1_nn : 0 ≤ cfAbsErr b (n + 1) :=
      le_trans (abs_nonneg _) ((inhomOstrowskiDigit_spec hb 0).2.2.2.2 (n + 2) (by omega)).1
    have hmul_lt : (cfDen b n : ℝ) * cfAbsErr b (n + 1) < 1 := by
      rcases eq_or_lt_of_le hD1_nn with hz1 | hp1
      · rw [← hz1, mul_zero]; norm_num
      · nlinarith
    linarith
  · exact ⟨hpos, hlt⟩

private lemma cfAbsErr_rec_lower_and_telescoping_cs {b : ℕ → ℕ} (hb : ∀ n, 1 ≤ b n) :
    (∀ n : ℕ, cfAbsErr b n = (b (n + 1) : ℝ) * cfAbsErr b (n + 1) + cfAbsErr b (n + 2)) ∧
      (∀ n : ℕ, cfAbsErr b (n + 1) < cfAbsErr b n) ∧
      (∀ n : ℕ, 1 / (2 * (cfDen b (n + 1) : ℝ)) < cfAbsErr b n) ∧
      (∀ u W : ℕ, 1 ≤ u →
        (∑ i ∈ Finset.range W, (b (u + i) : ℝ) * cfAbsErr b (u + i)) <
          2 / (cfDen b u : ℝ)) := by
  have hrec : ∀ n : ℕ,
      cfAbsErr b n = (b (n + 1) : ℝ) * cfAbsErr b (n + 1) + cfAbsErr b (n + 2) := by
    intro n
    have hQ : (cfDen b (n + 2) : ℝ) =
        (b (n + 1) : ℝ) * (cfDen b (n + 1) : ℝ) + (cfDen b n : ℝ) := by
      exact_mod_cast (rfl : cfDen b (n + 2) = b (n + 1) * cfDen b (n + 1) + cfDen b n)
    have hP : (cfNum b (n + 2) : ℝ) =
        (b (n + 1) : ℝ) * (cfNum b (n + 1) : ℝ) + (cfNum b n : ℝ) := by
      exact_mod_cast (rfl : cfNum b (n + 2) = b (n + 1) * cfNum b (n + 1) + cfNum b n)
    dsimp [cfAbsErr, cfSignedErr]
    rw [hQ, hP, pow_succ (-1 : ℝ) (n + 1), pow_succ (-1 : ℝ) n]
    ring
  have hstrict : ∀ n : ℕ, cfAbsErr b (n + 1) < cfAbsErr b n := by
    intro n
    have hb1 : (1 : ℝ) ≤ (b (n + 1) : ℝ) := by exact_mod_cast hb (n + 1)
    have hD1 := (cfAbsErr_pos_and_lt_inv_cs hb (n + 1)).1
    have hD2 := (cfAbsErr_pos_and_lt_inv_cs hb (n + 2)).1
    have hmul : cfAbsErr b (n + 1) ≤ (b (n + 1) : ℝ) * cfAbsErr b (n + 1) := by
      nlinarith
    linarith [hrec n]
  have hlow : ∀ n : ℕ, 1 / (2 * (cfDen b (n + 1) : ℝ)) < cfAbsErr b n := by
    intro n
    have hdet := cfDen_cfAbsErr_fundamental_det b n
    have hQ_le : (cfDen b n : ℝ) ≤ (cfDen b (n + 1) : ℝ) := by
      exact_mod_cast cfDen_mono_cs hb (Nat.le_succ n)
    have hQn1_pos : (0 : ℝ) < (cfDen b (n + 1) : ℝ) := (cfDen_pos_cs hb (n + 1)).2
    have hQn_nn : (0 : ℝ) ≤ (cfDen b n : ℝ) := Nat.cast_nonneg _
    have hD_lt : cfAbsErr b (n + 1) < cfAbsErr b n := hstrict n
    have hD_pos : 0 < cfAbsErr b n := (cfAbsErr_pos_and_lt_inv_cs hb n).1
    have hD1_pos : 0 < cfAbsErr b (n + 1) := (cfAbsErr_pos_and_lt_inv_cs hb (n + 1)).1
    have h1_lt : 1 < 2 * (cfDen b (n + 1) : ℝ) * cfAbsErr b n := by
      calc (1 : ℝ)
          = (cfDen b (n + 1) : ℝ) * cfAbsErr b n + (cfDen b n : ℝ) * cfAbsErr b (n + 1) :=
            hdet.symm
        _ ≤ (cfDen b (n + 1) : ℝ) * cfAbsErr b n + (cfDen b (n + 1) : ℝ) * cfAbsErr b (n + 1) := by
            nlinarith
        _ < (cfDen b (n + 1) : ℝ) * cfAbsErr b n + (cfDen b (n + 1) : ℝ) * cfAbsErr b n := by
            nlinarith
        _ = 2 * (cfDen b (n + 1) : ℝ) * cfAbsErr b n := by ring
    exact (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (cfDen b (n + 1) : ℝ))).mpr
      (by linarith)
  refine ⟨hrec, hstrict, hlow, ?_⟩
  intro u W hu
  have hQu_pos : (0 : ℝ) < (cfDen b u : ℝ) := (cfDen_pos_cs hb u).2
  rcases W with _ | m
  · simp only [Finset.range_zero, Finset.sum_empty]
    positivity
  · have htele :
        ∀ k : ℕ,
          (∑ i ∈ Finset.range (k + 1), (b (u + i) : ℝ) * cfAbsErr b (u + i)) =
            cfAbsErr b (u - 1) + cfAbsErr b u -
              cfAbsErr b (u + k) - cfAbsErr b (u + k + 1) := by
      intro k
      induction k with
      | zero =>
          rw [Nat.zero_add, Finset.range_one, Finset.sum_singleton, Nat.add_zero]
          have hr0 := hrec (u - 1)
          rw [show u - 1 + 1 = u by omega, show u - 1 + 2 = u + 1 by omega] at hr0
          linarith
      | succ t ih =>
          rw [Finset.sum_range_succ, ih]
          have hrt := hrec (u + t)
          rw [show u + t + 1 = u + (t + 1) by omega,
            show u + t + 2 = u + (t + 1) + 1 by omega] at hrt
          rw [show u + t + 1 = u + (t + 1) by omega]
          linarith
    rw [htele m]
    have hpos1 := (cfAbsErr_pos_and_lt_inv_cs hb (u + m)).1
    have hpos2 := (cfAbsErr_pos_and_lt_inv_cs hb (u + m + 1)).1
    have hlt_um1 : cfAbsErr b (u - 1) < 1 / (cfDen b u : ℝ) := by
      have h := (cfAbsErr_pos_and_lt_inv_cs hb (u - 1)).2
      rwa [show u - 1 + 1 = u by omega] at h
    have hlt_u : cfAbsErr b u < 1 / (cfDen b u : ℝ) := by
      have h := hstrict (u - 1)
      rw [show u - 1 + 1 = u by omega] at h
      exact lt_trans h hlt_um1
    have htwo : 1 / (cfDen b u : ℝ) + 1 / (cfDen b u : ℝ) = 2 / (cfDen b u : ℝ) := by ring
    linarith

private lemma sqrt2_irrational_cs : ∀ q : ℚ, (q : ℝ) ≠ Real.sqrt 2 := by
  intro q hq
  have hsq : (q : ℝ) ^ 2 = 2 := by rw [hq]; exact Real.sq_sqrt (by norm_num)
  have hden_pos : (0 : ℝ) < (q.den : ℝ) := by exact_mod_cast q.pos
  rw [Rat.cast_def q, div_pow] at hsq
  have hmul : (q.num : ℝ) ^ 2 = 2 * (q.den : ℝ) ^ 2 :=
    (div_eq_iff (pow_ne_zero 2 (ne_of_gt hden_pos))).mp hsq
  have hnat : q.num.natAbs ^ 2 = 2 * q.den ^ 2 := by
    have hz : q.num ^ 2 = 2 * (q.den : ℤ) ^ 2 := by exact_mod_cast hmul
    have h1 : ((q.num.natAbs ^ 2 : ℕ) : ℤ) = q.num ^ 2 := by push_cast; exact sq_abs q.num
    have h2 : ((2 * q.den ^ 2 : ℕ) : ℤ) = 2 * (q.den : ℤ) ^ 2 := by push_cast; rfl
    omega
  have hv := congrArg (Nat.factorization · 2) hnat
  have ha_ne : q.num.natAbs ≠ 0 := by
    intro h0; rw [h0] at hnat; norm_num at hnat
  rw [Nat.factorization_pow,
    Nat.factorization_mul (by norm_num) (pow_ne_zero 2 (Nat.pos_iff_ne_zero.mp q.pos)),
    Nat.factorization_pow] at hv
  simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hv
  have hf2 : (Nat.factorization 2) 2 = 1 := Nat.Prime.factorization_self Nat.prime_two
  rw [hf2] at hv
  omega

/-- **Universal `Bad(ℝ)`-Free Maximal-Alternating Wave → Negation Zero-Run Theorem**:
for **every** partial-quotient sequence `b : ℕ → ℕ` (`∀ n, 1 ≤ b n`, **zero `Bad(ℝ)` hypothesis**),
every `γ ∈ ℝ`, every start index `A ≥ 1`, and every period count `R ≥ 4`, if `+γ` exhibits an
`R`-period maximal-alternating wave `d_{A + 2t}(γ) = b(A + 2t), d_{A + 2t + 1}(γ) = 0` (`t < R`),
then `q^* = Q_{A - 1} - q_A(γ) ∈ [1, Q_{A + 1})` matches the Ostrowski prefix of `-γ` through
index `A` and forces `-γ` to have **`2 R - 6` consecutive zero digits** across
`(A, A + 2 R - 6] = [A + 1, A + 2 R - 6]`. -/
theorem universal_maxAlt_wave_forces_negation_zero_run {b : ℕ → ℕ} (hb : ∀ n, 1 ≤ b n)
    (γ : ℝ) {A R : ℕ} (hA : 1 ≤ A) (hR : 4 ≤ R)
    (hwave : ∀ t < R,
      inhomOstrowskiDigit b γ (A + 2 * t) = b (A + 2 * t) ∧
        inhomOstrowskiDigit b γ (A + 2 * t + 1) = 0) :
    let q_star : ℕ := cfDen b (A - 1) - inhomOstrowskiConv b γ A
    1 ≤ q_star ∧ q_star < cfDen b (A + 1) ∧
      (∀ m ≤ A, inhomOstrowskiDigit b (-γ) m = ostrowskiDigit b q_star m) ∧
      (∀ m, A < m → m ≤ A + 2 * R - 6 → inhomOstrowskiDigit b (-γ) m = 0) := by
  intro q_star
  have hR1 : 1 ≤ R := le_trans (by norm_num) hR
  obtain ⟨_, hwave_app⟩ := maximal_alternating_wave_exact_invariant_and_approx hb γ hA hwave
  obtain ⟨hq1, hq_le, happ_neg⟩ := hwave_app hR1
  have hq_lt_QA1 : q_star < cfDen b (A + 1) := by
    have h2 := cfDen_double_step_cs hb (A - 1)
    rw [show A - 1 + 2 = A + 1 by omega] at h2
    have hp := (cfDen_pos_cs hb (A - 1)).1
    omega
  have happ : nearestIntDist ((q_star : ℝ) * cfReal b - (-γ)) <
      cfAbsErr b (A + (2 * R - 6) + 1) := by
    have hsym : (q_star : ℝ) * cfReal b - (-γ) = -(-(q_star : ℝ) * cfReal b - γ) := by ring
    rw [hsym, nearestIntDist_neg, show A + (2 * R - 6) + 1 = A + 2 * R - 5 by omega]
    have hlow := (cfAbsErr_rec_lower_and_telescoping_cs hb).2.2.1 (A + 2 * R - 5)
    rw [show A + 2 * R - 5 + 1 = A + 2 * R - 4 by omega] at hlow
    have hd1 := cfDen_double_step_cs hb (A + 2 * R - 4)
    have hd2 := cfDen_double_step_cs hb (A + 2 * R - 2)
    rw [show A + 2 * R - 4 + 2 = A + 2 * R - 2 by omega] at hd1
    rw [show A + 2 * R - 2 + 2 = A + 2 * R by omega] at hd2
    have h4 : 4 * (cfDen b (A + 2 * R - 4) : ℝ) ≤ (cfDen b (A + 2 * R) : ℝ) := by
      exact_mod_cast (by omega : 4 * cfDen b (A + 2 * R - 4) ≤ cfDen b (A + 2 * R))
    have hpos4 : (0 : ℝ) < (cfDen b (A + 2 * R - 4) : ℝ) :=
      (cfDen_pos_cs hb (A + 2 * R - 4)).2
    have hposR : (0 : ℝ) < (cfDen b (A + 2 * R) : ℝ) :=
      (cfDen_pos_cs hb (A + 2 * R)).2
    have hdiv_le :
        2 / (cfDen b (A + 2 * R) : ℝ) ≤ 1 / (2 * (cfDen b (A + 2 * R - 4) : ℝ)) := by
      rw [div_le_div_iff₀ hposR (by positivity)]
      linarith
    exact lt_trans happ_neg (lt_of_le_of_lt hdiv_le hlow)
  have hmatch := inhomOstrowskiDigit_match_and_zero_run_of_approx hb (-γ) hq_lt_QA1
    (L := 2 * R - 6) (by omega) happ
  exact ⟨hq1, hq_lt_QA1, hmatch.1, fun m hm1 hm2 =>
    hmatch.2 m hm1 (by omega : m ≤ A + (2 * R - 6))⟩

/-- **Universal `Bad(ℝ)`-Free Rational-Linear Maximal-Alternating Wave Littlewood Criterion**:
for **every** irrational `α ∈ ℝ \ ℚ` (**zero `Bad(ℝ)` hypothesis**), every `β ∈ ℝ`, and every
rational triple `r₀, r₁, r₂ ∈ ℚ` with `r₂ ≠ 0`, if `+(r₀ + r₁ α + r₂ β)` exhibits arbitrarily
long maximal-alternating waves `(b_k, 0, b_{k + 2}, 0, ...)` in base `α`, then
`LittlewoodPair α β` holds unconditionally. -/
theorem littlewoodPair_universal_of_rat_linear_maxAlt_waves
    {α : ℝ} (hirr : ∀ r : ℚ, (r : ℝ) ≠ α) (β : ℝ)
    (r₀ r₁ : ℚ) {r₂ : ℚ} (hr₂ : r₂ ≠ 0)
    (hwaves : HasArbitrarilyLongOstrowskiMaxAltRuns α
      ((r₀ : ℝ) + (r₁ : ℝ) * α + (r₂ : ℝ) * β)) :
    LittlewoodPair α β := by
  have hfirr : ∀ r : ℚ, (r : ℝ) ≠ Int.fract α := by
    intro r hr; apply hirr (r + (⌊α⌋ : ℚ)); push_cast; linarith [Int.fract_add_floor α]
  have hf0 : 0 < Int.fract α :=
    lt_of_le_of_ne (Int.fract_nonneg α) (by simpa using hfirr 0)
  have hf1 : Int.fract α < 1 := Int.fract_lt_one α
  let b : ℕ → ℕ := gaussPQ (Int.fract α)
  have hb : ∀ n, 1 ≤ b n := gaussPQ_ge_one hfirr hf0 hf1
  let γ : ℝ := (r₀ : ℝ) + (r₁ : ℝ) * α + (r₂ : ℝ) * β
  have hneg_runs : HasArbitrarilyLongInhomOstrowskiZeroRuns α
      (((-r₀ : ℚ) : ℝ) + ((-r₁ : ℚ) : ℝ) * α + ((-r₂ : ℚ) : ℝ) * β) := by
    intro L
    obtain ⟨A, hA_ge, hwave⟩ := hwaves (L + 4) 1
    have hA1 : 1 ≤ A := le_trans (le_max_left 1 1) hA_ge
    have hneg := (universal_maxAlt_wave_forces_negation_zero_run hb γ hA1
      (by omega : 4 ≤ L + 4) hwave).2.2.2
    refine ⟨A + 1, fun j hj => ?_⟩
    have hgamma_neg :
        (((-r₀ : ℚ) : ℝ) + ((-r₁ : ℚ) : ℝ) * α + ((-r₂ : ℚ) : ℝ) * β) = -γ := by
      dsimp [γ]; push_cast; ring
    rw [hgamma_neg]
    exact hneg (A + 1 + j) (by omega) (by omega)
  exact littlewoodPair_universal_of_rat_linear_ostrowski_zero_runs hirr β (-r₀) (-r₁)
    (neg_ne_zero.mpr hr₂) hneg_runs

/-- **Unconditional Single-Stream Positive-Multiple (`+p β`) Dichotomy (`-p β` Eliminated!)**:
for every partial-quotient sequence `b : ℕ → ℕ` satisfying `2 ≤ b_n ≤ B`, every `β ∈ ℝ`, and every
half-length `L ≥ 1`, there exists a positive integer multiplier `1 ≤ p ≤ 16 (B + 1)^{2 L + 8}`
such that the **single positive stream `+p β`** (with no `-p β` branch!) exhibits either:
1. infinitely many length-`2 L` consecutive zero runs `(0, 0, ..., 0)`, **or**
2. infinitely many `L`-period maximal-alternating waves `(b_k, 0, b_{k + 2}, 0, ...)`. -/
theorem single_stream_positive_mul_infinite_zero_or_maxAlt_dichotomy
    {b : ℕ → ℕ} {B : ℕ} (hb2 : ∀ n, 2 ≤ b n) (hB : ∀ n, b n ≤ B)
    (β : ℝ) {L : ℕ} (hL : 1 ≤ L) :
    ∃ p : ℕ, 1 ≤ p ∧ p ≤ 16 * (B + 1) ^ (2 * L + 8) ∧
      ((∀ N₀ : ℕ, ∃ m ≥ N₀, ∀ j < 2 * L,
          inhomOstrowskiDigit b ((p : ℝ) * β) (m + j) = 0) ∨
        (∀ N₀ : ℕ, ∃ m ≥ max 1 N₀, ∀ t < L,
          inhomOstrowskiDigit b ((p : ℝ) * β) (m + 2 * t) = b (m + 2 * t) ∧
            inhomOstrowskiDigit b ((p : ℝ) * β) (m + 2 * t + 1) = 0)) := by
  have hb1 : ∀ n, 1 ≤ b n := fun n => le_trans (by norm_num) (hb2 n)
  obtain ⟨p, hp1, hp_le, hruns⟩ :=
    bad_multiplicative_pigeonhole_infinite_twoSided_zero_runs hb1 hB β (L := L + 3) (by omega)
  rw [show 2 * (L + 3) + 2 = 2 * L + 8 by omega] at hp_le
  refine ⟨p, hp1, hp_le, ?_⟩
  rcases hruns with hpos | hneg
  · refine Or.inl (fun N₀ => ?_)
    obtain ⟨N, hN_ge, hNL, hz⟩ := hpos (N₀ + L + 3)
    refine ⟨N - L, by omega, fun j hj => hz (N - L + j) (by omega) (by omega)⟩
  · have hpointwise :
        ∀ N₀ : ℕ,
          (∃ m ≥ N₀, ∀ j < 2 * L,
              inhomOstrowskiDigit b ((p : ℝ) * β) (m + j) = 0) ∨
            (∃ m ≥ max 1 N₀, ∀ t < L,
              inhomOstrowskiDigit b ((p : ℝ) * β) (m + 2 * t) = b (m + 2 * t) ∧
                inhomOstrowskiDigit b ((p : ℝ) * β) (m + 2 * t + 1) = 0) := by
      intro N₀
      obtain ⟨N, hN_ge, hNL, hz⟩ := hneg (max (N₀ + L + 4) (L + 4))
      let A : ℕ := N - (L + 3)
      let B_end : ℕ := N + L + 2
      have hA1 : 1 ≤ A := by dsimp [A]; omega
      have hAB4 : A + 4 ≤ B_end := by dsimp [A, B_end]; omega
      have hz_Icc : ∀ k ∈ Finset.Icc A B_end,
          inhomOstrowskiDigit b (-((p : ℝ) * β)) k = 0 := by
        intro k hk
        rw [Finset.mem_Icc] at hk
        exact hz k (by dsimp [A] at hk; omega) (by dsimp [B_end] at hk; omega)
      have hdich := (negation_zero_run_exact_single_stream_dichotomy hb2
        ((p : ℝ) * β) hA1 hAB4 hz_Icc).2
      rcases hdich with hall0 | hwave_ev | hwave_od
      · refine Or.inl ⟨A + 2, by dsimp [A]; omega, fun j hj => ?_⟩
        exact hall0 (A + 2 + j) (Finset.mem_Icc.mpr ⟨by omega, by dsimp [A, B_end]; omega⟩)
      · refine Or.inr ⟨A + 2, by dsimp [A]; omega, fun t ht => ?_⟩
        have hm0 := hwave_ev (A + 2 + 2 * t)
          (Finset.mem_Icc.mpr ⟨by omega, by dsimp [A, B_end]; omega⟩)
        have hm1 := hwave_ev (A + 2 + 2 * t + 1)
          (Finset.mem_Icc.mpr ⟨by omega, by dsimp [A, B_end]; omega⟩)
        rw [show (A + 2 + 2 * t - (A + 2)) % 2 = 0 by omega] at hm0
        rw [show (A + 2 + 2 * t + 1 - (A + 2)) % 2 = 1 by omega] at hm1
        simp only [↓reduceIte, Nat.one_ne_zero] at hm0 hm1
        exact ⟨hm0, hm1⟩
      · refine Or.inr ⟨A + 3, by dsimp [A]; omega, fun t ht => ?_⟩
        have hm0 := hwave_od (A + 3 + 2 * t)
          (Finset.mem_Icc.mpr ⟨by omega, by dsimp [A, B_end]; omega⟩)
        have hm1 := hwave_od (A + 3 + 2 * t + 1)
          (Finset.mem_Icc.mpr ⟨by omega, by dsimp [A, B_end]; omega⟩)
        rw [show (A + 3 + 2 * t - (A + 2)) % 2 = 1 by omega] at hm0
        rw [show (A + 3 + 2 * t + 1 - (A + 2)) % 2 = 0 by omega] at hm1
        simp only [↓reduceIte, Nat.one_ne_zero] at hm0 hm1
        exact ⟨hm0, hm1⟩
    by_cases hleft : ∀ N₀ : ℕ, ∃ m ≥ N₀, ∀ j < 2 * L,
        inhomOstrowskiDigit b ((p : ℝ) * β) (m + j) = 0
    · exact Or.inl hleft
    · refine Or.inr (fun N₀ => ?_)
      push Not at hleft
      obtain ⟨N₁, hno₁⟩ := hleft
      rcases hpointwise (max N₀ N₁) with ⟨m, hm_ge, hz_m⟩ | ⟨m, hm_ge, hw_m⟩
      · exfalso
        obtain ⟨j, hj, hne⟩ := hno₁ m (le_trans (le_max_right N₀ N₁) hm_ge)
        exact hne (hz_m j hj)
      · exact ⟨m, le_trans (max_le_max_left 1 (le_max_left N₀ N₁)) hm_ge, hw_m⟩

/-- **Single-Stream Positive-Multiple `(+p √3)` Dichotomy & Counterexample Obstruction for `(√2, √3)`**:
1. **Unconditional Positive-Multiple Existence**: for every `L ≥ 1`, there exists
   `1 ≤ p ≤ 16 · 9^{L + 4}` such that the **positive multiple `+p √3` alone** exhibits infinitely
   many length-`2 L` consecutive zero runs `(0, 0, ..., 0)` **or** infinitely many `L`-period
   maximal-alternating `(2, 0, 2, 0, ...)` waves in base `√2`.
2. **Complete Positive-Stream Counterexample Ceiling**: if `¬ LittlewoodPair (Real.sqrt 2) (Real.sqrt 3)`,
   then for **every** positive integer `p ≥ 1`, `+p √3` has an explicit finite ceiling `R_max`
   simultaneously bounding **both** its consecutive zero runs and its `(2, 0, 2, 0, ...)`
   maximal-alternating waves! -/
theorem sqrt2_sqrt3_positive_mul_single_stream_dichotomy :
    (∀ L : ℕ, 1 ≤ L →
      ∃ p : ℕ, 1 ≤ p ∧ p ≤ 16 * 9 ^ (L + 4) ∧
        ((∀ N₀ : ℕ, ∃ m ≥ N₀, ∀ j < 2 * L,
            inhomOstrowskiDigitReal (Real.sqrt 2) ((p : ℝ) * Real.sqrt 3) (m + j) = 0) ∨
          (∀ N₀ : ℕ, ∃ m ≥ max 1 N₀, ∀ t < L,
            inhomOstrowskiDigitReal (Real.sqrt 2) ((p : ℝ) * Real.sqrt 3) (m + 2 * t) = 2 ∧
              inhomOstrowskiDigitReal (Real.sqrt 2) ((p : ℝ) * Real.sqrt 3) (m + 2 * t + 1) = 0))) ∧
    (¬ LittlewoodPair (Real.sqrt 2) (Real.sqrt 3) →
      ∀ p : ℕ, 1 ≤ p →
        (∃ L_max : ℕ, ∀ m : ℕ, ∃ j < L_max,
          inhomOstrowskiDigitReal (Real.sqrt 2) ((p : ℝ) * Real.sqrt 3) (m + j) ≠ 0) ∧
        (∃ R_max : ℕ, ∀ m ≥ 1, ∃ t < R_max,
          ¬ (inhomOstrowskiDigitReal (Real.sqrt 2) ((p : ℝ) * Real.sqrt 3) (m + 2 * t) = 2 ∧
              inhomOstrowskiDigitReal (Real.sqrt 2) ((p : ℝ) * Real.sqrt 3) (m + 2 * t + 1) = 0))) := by
  let b₂ : ℕ → ℕ := gaussPQ (Int.fract (Real.sqrt 2))
  have hb₂_eq : b₂ = fun _ => 2 := by
    funext n
    have h1 := gaussPQ_fract_sqrt_sq_add_one (a := 1) le_rfl n
    norm_num at h1; exact h1
  have hb₂_ge2 : ∀ n, 2 ≤ b₂ n := by rw [hb₂_eq]; intro _; norm_num
  have hb₂_le2 : ∀ n, b₂ n ≤ 2 := by rw [hb₂_eq]; intro _; norm_num
  have hb₂_at : ∀ n : ℕ, b₂ n = 2 := fun n => congrFun hb₂_eq n
  refine ⟨?_, ?_⟩
  · intro L hL
    obtain ⟨p, hp1, hp_le, hdich⟩ :=
      single_stream_positive_mul_infinite_zero_or_maxAlt_dichotomy hb₂_ge2 hb₂_le2
        (Real.sqrt 3) hL
    have hpow : 16 * (2 + 1) ^ (2 * L + 8) = 16 * 9 ^ (L + 4) := by
      rw [show 2 * L + 8 = 2 * (L + 4) by omega, pow_mul]
      norm_num
    rw [hpow] at hp_le
    refine ⟨p, hp1, hp_le, ?_⟩
    rcases hdich with hz | hw
    · exact Or.inl hz
    · refine Or.inr (fun N₀ => ?_)
      obtain ⟨m, hm, hwm⟩ := hw N₀
      refine ⟨m, hm, fun t ht => ?_⟩
      obtain ⟨h0, h1⟩ := hwm t ht
      rw [hb₂_at (m + 2 * t)] at h0
      exact ⟨h0, h1⟩
  · intro hnot p hp
    have hp_q_ne : (p : ℚ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
    have hsynd := (universal_syndetic_ostrowski_digits_of_not_littlewoodPair hnot 0 0 hp_q_ne).1
    obtain ⟨L_max, hL_max⟩ := hsynd
    have hlin_eq : ((0 : ℚ) : ℝ) + ((0 : ℚ) : ℝ) * Real.sqrt 2 + ((p : ℚ) : ℝ) * Real.sqrt 3 =
        (p : ℝ) * Real.sqrt 3 := by push_cast; ring
    refine ⟨⟨L_max, fun m => by simpa [hlin_eq] using hL_max m⟩, ?_⟩
    -- Bound maximal-alternating waves of `+p √3` via `-p √3` syndeticity
    have hneg_q_ne : (-(p : ℚ)) ≠ 0 := neg_ne_zero.mpr hp_q_ne
    obtain ⟨L_neg, hL_neg⟩ :=
      (universal_syndetic_ostrowski_digits_of_not_littlewoodPair hnot 0 0 hneg_q_ne).1
    have hneg_eq :
        ((0 : ℚ) : ℝ) + ((0 : ℚ) : ℝ) * Real.sqrt 2 + ((-(p : ℚ) : ℚ) : ℝ) * Real.sqrt 3 =
          -((p : ℝ) * Real.sqrt 3) := by push_cast; ring
    refine ⟨L_neg + 4, fun m hm1 => ?_⟩
    by_contra hwave_all
    push Not at hwave_all
    have hb₂_ge1 : ∀ n, 1 ≤ b₂ n := fun n => le_trans (by norm_num) (hb₂_ge2 n)
    have hwave_b :
        ∀ t < L_neg + 4,
          inhomOstrowskiDigit b₂ ((p : ℝ) * Real.sqrt 3) (m + 2 * t) = b₂ (m + 2 * t) ∧
            inhomOstrowskiDigit b₂ ((p : ℝ) * Real.sqrt 3) (m + 2 * t + 1) = 0 := by
      intro t ht
      obtain ⟨h0, h1⟩ := hwave_all t ht
      exact ⟨h0.trans (hb₂_at (m + 2 * t)).symm, h1⟩
    have hneg_zero := (universal_maxAlt_wave_forces_negation_zero_run hb₂_ge1
      ((p : ℝ) * Real.sqrt 3) hm1 (by omega : 4 ≤ L_neg + 4) hwave_b).2.2.2
    obtain ⟨j, hj_lt, hj_ne⟩ := hL_neg (m + 1)
    rw [hneg_eq] at hj_ne
    exact hj_ne (hneg_zero (m + 1 + j) (by omega) (by omega))

/-! ## Section 2: Exact Cross-Carry 2-Mode Decomposition & `Bad(ℝ)`-Free Coprime Defect Carry Cancellation -/

private lemma twoSidedErr_exact_two_mode_of_zero_window {b : ℕ → ℕ} (hb : ∀ n, 1 ≤ b n)
    (γ : ℝ) {A B : ℕ} (hAB : A ≤ B)
    (hzero : ∀ k ∈ Finset.Icc A B, inhomOstrowskiDigit b γ k = 0) :
    ∀ j ∈ Finset.Icc A B,
      inhomOstrowskiTwoSidedErr b γ j =
        (inhomOstrowskiConv b γ A : ℝ) * cfAbsErr b j -
          (-1 : ℝ) ^ j * (-1 : ℝ) ^ B * (cfDen b j : ℝ) * inhomOstrowskiRem b γ (B + 1) := by
  intro j hj
  have hpot := (ostrowskiGreensPotential_closed_form_and_laplacian hb γ hAB).1 j hj
  have hpot_zero : ostrowskiGreensPotential b γ A B j = 0 := by
    dsimp [ostrowskiGreensPotential]
    apply Finset.sum_eq_zero
    intro k hk
    rw [hzero k hk, Nat.cast_zero, zero_mul]
  rw [hpot_zero] at hpot
  have hev : ((-1 : ℝ) ^ j) * ((-1 : ℝ) ^ j) = 1 := by
    rw [← pow_add, show j + j = 2 * j by omega, pow_mul]; norm_num
  have hmul := congrArg ((-1 : ℝ) ^ j * ·) hpot
  rw [mul_zero] at hmul
  calc inhomOstrowskiTwoSidedErr b γ j
      = ((-1 : ℝ) ^ j * (-1 : ℝ) ^ j) * inhomOstrowskiTwoSidedErr b γ j -
          ((-1 : ℝ) ^ j * (-1 : ℝ) ^ j - 1) * (inhomOstrowskiConv b γ A : ℝ) * cfAbsErr b j := by
        rw [hev]; ring
    _ = (inhomOstrowskiConv b γ A : ℝ) * cfAbsErr b j -
          (-1 : ℝ) ^ j * (-1 : ℝ) ^ B * (cfDen b j : ℝ) * inhomOstrowskiRem b γ (B + 1) := by
        linarith

private lemma active_mulCarry_stream_of_zero_window {b : ℕ → ℕ} (hb : ∀ n, 1 ≤ b n)
    (β : ℝ) {p A B : ℕ} (hA : 1 ≤ A) (_hAB : A ≤ B)
    (hzero :
      (∀ k ∈ Finset.Icc A B, inhomOstrowskiDigit b ((p : ℝ) * β) k = 0) ∨
        (∀ k ∈ Finset.Icc A B, inhomOstrowskiDigit b (-((p : ℝ) * β)) k = 0)) :
    ∃ (γ : ℕ → ℤ) (s : ℤ) (γ' : ℝ),
      |s| = 1 ∧
      (∀ k : ℕ, |γ k| ≤ (p : ℤ)) ∧
      (∀ k ∈ Finset.Icc A B,
        (p : ℤ) * (inhomOstrowskiDigit b β k : ℤ) =
          γ (k + 1) + (b k : ℤ) * γ k - γ (k - 1)) ∧
      (∀ k : ℕ,
        (γ k : ℝ) = (p : ℝ) * inhomOstrowskiTwoSidedErr b β k +
          (s : ℝ) * inhomOstrowskiTwoSidedErr b γ' k) ∧
      (∀ k ∈ Finset.Icc A B, inhomOstrowskiDigit b γ' k = 0) := by
  rcases hzero with hz_pos | hz_neg
  · refine ⟨ostrowskiMulCarry b p β, -1, (p : ℝ) * β, by norm_num,
      fun k => ((ostrowskiMulCarry_exact_automaton hb p β).1 k).2, ?_, ?_, hz_pos⟩
    · intro k hk
      have hk1 : 1 ≤ k := le_trans hA (Finset.mem_Icc.mp hk).1
      have hlaw := (ostrowskiMulCarry_exact_automaton hb p β).2.2.2.2 k hk1
      rw [hz_pos k hk] at hlaw
      simpa using hlaw
    · intro k
      have h := ((ostrowskiMulCarry_exact_automaton hb p β).1 k).1
      push_cast; linarith
  · refine ⟨ostrowskiNegMulCarry b p β, 1, -((p : ℝ) * β), by norm_num,
      fun k => ((ostrowskiNegMulCarry_exact_automaton hb p β).1 k).2, ?_, ?_, hz_neg⟩
    · intro k hk
      have hk1 : 1 ≤ k := le_trans hA (Finset.mem_Icc.mp hk).1
      have hlaw := (ostrowskiNegMulCarry_exact_automaton hb p β).2.2 k hk1
      rw [hz_neg k hk] at hlaw
      simpa using hlaw
    · intro k
      have h := ((ostrowskiNegMulCarry_exact_automaton hb p β).1 k).1
      push_cast; linarith

private lemma shiftedOstrowskiLift_lt_cfDen_cs {b : ℕ → ℕ} (hb : ∀ n, 1 ≤ b n)
    {u : ℕ} (hu : 1 ≤ u) (r W : ℕ) :
    shiftedOstrowskiLift b u W r + cfDen b u ≤ cfDen b (u + W) := by
  let b' : ℕ → ℕ := cfShift b u
  have hb' : ∀ n, 1 ≤ b' n := fun n => hb (u + n)
  have hspec := ostrowskiDigit_spec hb' r
  have hd0 : ostrowskiDigit b' r 0 < b u := hspec.2.2.1
  have hdm : ∀ i : ℕ, 1 ≤ i → ostrowskiDigit b' r i ≤ b (u + i) :=
    fun i hi => hspec.2.2.2.1 i hi
  have hmarkov : ∀ i : ℕ,
      ostrowskiDigit b' r (i + 1) = b (u + (i + 1)) → ostrowskiDigit b' r i = 0 :=
    fun i => hspec.2.2.2.2 i
  suffices hpair :
      ∀ k : ℕ,
        (shiftedOstrowskiLift b u k r + cfDen b u ≤ cfDen b (u + k)) ∧
          (shiftedOstrowskiLift b u (k + 1) r + cfDen b u ≤ cfDen b (u + (k + 1))) from
    (hpair W).1
  intro k
  induction k with
  | zero =>
      refine ⟨by dsimp [shiftedOstrowskiLift]; simp, ?_⟩
      dsimp [shiftedOstrowskiLift]
      rw [Finset.sum_singleton, Nat.add_zero]
      have h1 : (ostrowskiDigit (cfShift b u) r 0 + 1) * cfDen b u ≤ b u * cfDen b u :=
        Nat.mul_le_mul_right _ hd0
      rw [add_mul, one_mul] at h1
      let u0 : ℕ := u - 1
      have hu0 : u = u0 + 1 := by omega
      have hrec : cfDen b (u + 1) = b u * cfDen b u + cfDen b u0 := by rw [hu0]; rfl
      have hpos0 : 1 ≤ cfDen b u0 := (cfDen_pos_cs hb u0).1
      rw [hrec]; omega
  | succ m ih =>
      refine ⟨ih.2, ?_⟩
      have hrec : cfDen b (u + (m + 1 + 1)) =
          b (u + (m + 1)) * cfDen b (u + (m + 1)) + cfDen b (u + m) := by
        rw [show u + (m + 1 + 1) = (u + m) + 2 by omega,
          show u + (m + 1) = (u + m) + 1 by omega]
        rfl
      by_cases htop : ostrowskiDigit b' r (m + 1) = b (u + (m + 1))
      · have hz : ostrowskiDigit b' r m = 0 := hmarkov m htop
        dsimp [shiftedOstrowskiLift] at ih ⊢
        rw [Finset.sum_range_succ, Finset.sum_range_succ, htop, hz, zero_mul, add_zero, hrec]
        have := ih.1; omega
      · have hle_m1 : ostrowskiDigit b' r (m + 1) ≤ b (u + (m + 1)) := hdm (m + 1) (by omega)
        have hlt_m1 : ostrowskiDigit b' r (m + 1) + 1 ≤ b (u + (m + 1)) := by omega
        have hmul :
            (ostrowskiDigit b' r (m + 1) + 1) * cfDen b (u + (m + 1)) ≤
              b (u + (m + 1)) * cfDen b (u + (m + 1)) :=
          Nat.mul_le_mul_right _ hlt_m1
        dsimp [shiftedOstrowskiLift] at ih ⊢
        rw [Finset.sum_range_succ, hrec]
        have := ih.2; nlinarith

private lemma ostrowskiDigit_prefix_sum_eq_cs {b' : ℕ → ℕ} (hb' : ∀ n, 1 ≤ b' n)
    {W r : ℕ} (hr : r < cfDen b' W) :
    (∑ i ∈ Finset.range W, ostrowskiDigit b' r i * cfDen b' i) = r := by
  have hspec := ostrowskiDigit_spec hb' r
  have habove : ∀ m : ℕ, r + 1 < m → ostrowskiDigit b' r m = 0 := hspec.1
  have hsum : (∑ m ∈ Finset.range (r + 2), ostrowskiDigit b' r m * cfDen b' m) = r := hspec.2.1
  have hhigh : ∀ m : ℕ, W ≤ m → ostrowskiDigit b' r m = 0 := by
    intro m hm
    by_cases hgt : r + 1 < m
    · exact habove m hgt
    · by_contra hne
      have hd1 : 1 ≤ ostrowskiDigit b' r m := Nat.one_le_iff_ne_zero.mpr hne
      have hm_mem : m ∈ Finset.range (r + 2) := Finset.mem_range.mpr (by omega)
      have hle_s := Finset.single_le_sum
        (f := fun k => ostrowskiDigit b' r k * cfDen b' k)
        (fun _ _ => Nat.zero_le _) hm_mem
      rw [hsum] at hle_s
      have hmono : cfDen b' W ≤ cfDen b' m := cfDen_mono_cs hb' hm
      have hmul : cfDen b' m ≤ ostrowskiDigit b' r m * cfDen b' m :=
        Nat.le_mul_of_pos_left _ hd1
      omega
  let M : ℕ := max W (r + 2)
  have h1 :
      (∑ i ∈ Finset.range W, ostrowskiDigit b' r i * cfDen b' i) =
        ∑ i ∈ Finset.range M, ostrowskiDigit b' r i * cfDen b' i := by
    apply Finset.sum_subset (Finset.range_mono (le_max_left _ _))
    intro x _ hx_not; rw [Finset.mem_range] at hx_not; rw [hhigh x (by omega), zero_mul]
  have h2 :
      (∑ i ∈ Finset.range (r + 2), ostrowskiDigit b' r i * cfDen b' i) =
        ∑ i ∈ Finset.range M, ostrowskiDigit b' r i * cfDen b' i := by
    apply Finset.sum_subset (Finset.range_mono (le_max_right _ _))
    intro x _ hx_not; rw [Finset.mem_range] at hx_not; rw [habove x (by omega), zero_mul]
  rw [h1, ← h2, hsum]

private lemma shiftedOstrowskiLift_gap_of_ne_cs {b : ℕ → ℕ} (hb : ∀ n, 1 ≤ b n)
    {u W r₁ r₂ : ℕ} (hu : 1 ≤ u) (hr₁ : r₁ < cfDen (cfShift b u) W)
    (hr₂ : r₂ < cfDen (cfShift b u) W) (hne : r₁ ≠ r₂) :
    (shiftedOstrowskiLift b u W r₁ + cfDen b u ≤ shiftedOstrowskiLift b u W r₂ ∧
        shiftedOstrowskiLift b u W r₂ < cfDen b (u + W)) ∨
      (shiftedOstrowskiLift b u W r₂ + cfDen b u ≤ shiftedOstrowskiLift b u W r₁ ∧
        shiftedOstrowskiLift b u W r₁ < cfDen b (u + W)) := by
  let b' : ℕ → ℕ := cfShift b u
  have hb' : ∀ n, 1 ≤ b' n := fun n => hb (u + n)
  have hQu_pos : 1 ≤ cfDen b u := (cfDen_pos_cs hb u).1
  have htop₁ : shiftedOstrowskiLift b u W r₁ < cfDen b (u + W) := by
    have h := shiftedOstrowskiLift_lt_cfDen_cs hb hu r₁ W; omega
  have htop₂ : shiftedOstrowskiLift b u W r₂ < cfDen b (u + W) := by
    have h := shiftedOstrowskiLift_lt_cfDen_cs hb hu r₂ W; omega
  let S : Finset ℕ := (Finset.range W).filter
    (fun i => ostrowskiDigit b' r₁ i ≠ ostrowskiDigit b' r₂ i)
  have hS_ne : S.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have heq_all : ∀ i ∈ Finset.range W, ostrowskiDigit b' r₁ i = ostrowskiDigit b' r₂ i := by
      intro i hi
      by_contra hdiff
      have hmem : i ∈ S := Finset.mem_filter.mpr ⟨hi, hdiff⟩
      rw [hempty] at hmem
      exact Finset.notMem_empty i hmem
    have hs1 := ostrowskiDigit_prefix_sum_eq_cs hb' hr₁
    have hs2 := ostrowskiDigit_prefix_sum_eq_cs hb' hr₂
    have hs_eq :
        (∑ i ∈ Finset.range W, ostrowskiDigit b' r₁ i * cfDen b' i) =
          ∑ i ∈ Finset.range W, ostrowskiDigit b' r₂ i * cfDen b' i :=
      Finset.sum_congr rfl (fun i hi => by rw [heq_all i hi])
    omega
  let J : ℕ := S.max' hS_ne
  have hJ_mem : J ∈ S := Finset.max'_mem S hS_ne
  have hJ_lt : J < W := Finset.mem_range.mp (Finset.mem_filter.mp hJ_mem).1
  have hJ_diff : ostrowskiDigit b' r₁ J ≠ ostrowskiDigit b' r₂ J :=
    (Finset.mem_filter.mp hJ_mem).2
  have hJ_high : ∀ i : ℕ, J < i → i < W → ostrowskiDigit b' r₁ i = ostrowskiDigit b' r₂ i := by
    intro i hJi hiW
    by_contra hne_i
    have himem : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hiW, hne_i⟩
    have hle := Finset.le_max' S i himem
    omega
  have hgap :
      ∀ a c : ℕ,
        ostrowskiDigit b' a J < ostrowskiDigit b' c J →
        (∀ i : ℕ, J < i → i < W → ostrowskiDigit b' a i = ostrowskiDigit b' c i) →
        shiftedOstrowskiLift b u W a + cfDen b u ≤ shiftedOstrowskiLift b u W c := by
    intro a c hlt_J hhigh_ac
    have hW_split : W = (J + 1) + (W - (J + 1)) := by omega
    have hlift_split :
        ∀ r : ℕ,
          shiftedOstrowskiLift b u W r =
            shiftedOstrowskiLift b u J r +
              ostrowskiDigit b' r J * cfDen b (u + J) +
              ∑ t ∈ Finset.range (W - (J + 1)),
                ostrowskiDigit b' r (J + 1 + t) * cfDen b (u + (J + 1 + t)) := by
      intro r
      dsimp [shiftedOstrowskiLift]
      conv_lhs => rw [hW_split]
      rw [Finset.sum_range_add, Finset.sum_range_succ]
    rw [hlift_split a, hlift_split c]
    have htail_eq :
        (∑ t ∈ Finset.range (W - (J + 1)),
            ostrowskiDigit b' a (J + 1 + t) * cfDen b (u + (J + 1 + t))) =
          ∑ t ∈ Finset.range (W - (J + 1)),
            ostrowskiDigit b' c (J + 1 + t) * cfDen b (u + (J + 1 + t)) := by
      apply Finset.sum_congr rfl
      intro t ht; rw [Finset.mem_range] at ht
      rw [hhigh_ac (J + 1 + t) (by omega) (by omega)]
    rw [htail_eq]
    have hpref_a := shiftedOstrowskiLift_lt_cfDen_cs hb hu a J
    have hmul_J :
        (ostrowskiDigit b' a J + 1) * cfDen b (u + J) ≤
          ostrowskiDigit b' c J * cfDen b (u + J) :=
      Nat.mul_le_mul_right _ hlt_J
    rw [add_mul, one_mul] at hmul_J
    omega
  rcases lt_or_gt_of_ne hJ_diff with hlt | hgt
  · exact Or.inl ⟨hgap r₁ r₂ hlt hJ_high, htop₂⟩
  · exact Or.inr ⟨hgap r₂ r₁ hgt (fun i hJi hiW => (hJ_high i hJi hiW).symm), htop₁⟩

/-- **Exact Cross-Carry 2-Mode Decomposition & `W`-Free Telescoping Defect Bound**:
for **every** partial-quotient sequence `b : ℕ → ℕ` (`∀ n, 1 ≤ b n`, **zero `Bad(ℝ)` hypothesis**),
every `β ∈ ℝ`, every pair of multipliers `p₁, p₂ ≥ 1`, and every window `[A, B]` (`1 ≤ A ≤ B`) on
which `±p₁ β` and `±p₂ β` both have zero base-`b` inhomogeneous Ostrowski digits, there exist
active integer carry streams `γ₁, γ₂ : ℕ → ℤ` (`|γ_i k| ≤ p_i`) such that the cross-carry defect
`δ_k = p₂ γ₁(k) - p₁ γ₂(k) ∈ ℤ` satisfies:
1. **Homogeneous Carry Annihilation**:
   `∀ k ∈ [A, B], δ(k + 1) + b_k δ(k) - δ(k - 1) = 0`,
2. **Exact 2-Mode Decomposition**: there exist `C_past ∈ ℤ` and `C_fut ∈ ℝ` with
   `|C_past| < (p₁ + p₂) Q_A` and `|C_fut| < (p₁ + p₂) / Q_{B + 1}` such that
   `∀ j ∈ [A, B], (δ_j : ℝ) = C_past · D_j + (-1)^j · C_fut · Q_j`,
3. **`W`-Free Telescoping Shifted-Ostrowski Bound**: for every sub-window `[u, u + W - 1] ⊆ [A, B]`
   (`A ≤ u`, `1 ≤ W`, `u + W - 1 ≤ B`) and every `r : ℕ`,
   `|∑_{i < W} (-1)^{u + i} d'_i(r) δ(u + i)| < (p₁ + p₂) (2 Q_A / Q_u + Q_{u + W} / Q_{B + 1})`. -/
theorem crossCarry_defect_exact_homogeneous_and_telescoping_bound {b : ℕ → ℕ} (hb : ∀ n, 1 ≤ b n)
    (β : ℝ) {p₁ p₂ A B : ℕ} (hp₁ : 1 ≤ p₁) (hp₂ : 1 ≤ p₂) (hA : 1 ≤ A) (hAB : A ≤ B)
    (hzero₁ :
      (∀ k ∈ Finset.Icc A B, inhomOstrowskiDigit b ((p₁ : ℝ) * β) k = 0) ∨
        (∀ k ∈ Finset.Icc A B, inhomOstrowskiDigit b (-((p₁ : ℝ) * β)) k = 0))
    (hzero₂ :
      (∀ k ∈ Finset.Icc A B, inhomOstrowskiDigit b ((p₂ : ℝ) * β) k = 0) ∨
        (∀ k ∈ Finset.Icc A B, inhomOstrowskiDigit b (-((p₂ : ℝ) * β)) k = 0)) :
    ∃ (γ₁ γ₂ : ℕ → ℤ),
      (∀ k : ℕ, |γ₁ k| ≤ (p₁ : ℤ) ∧ |γ₂ k| ≤ (p₂ : ℤ)) ∧
      (∀ k ∈ Finset.Icc A B,
        (p₁ : ℤ) * (inhomOstrowskiDigit b β k : ℤ) =
            γ₁ (k + 1) + (b k : ℤ) * γ₁ k - γ₁ (k - 1) ∧
          (p₂ : ℤ) * (inhomOstrowskiDigit b β k : ℤ) =
            γ₂ (k + 1) + (b k : ℤ) * γ₂ k - γ₂ (k - 1)) ∧
      (let δ : ℕ → ℤ := fun k => (p₂ : ℤ) * γ₁ k - (p₁ : ℤ) * γ₂ k;
        (∀ k ∈ Finset.Icc A B, δ (k + 1) + (b k : ℤ) * δ k - δ (k - 1) = 0) ∧
        (∃ (C_past : ℤ) (C_fut : ℝ),
          |C_past| < ((p₁ : ℤ) + (p₂ : ℤ)) * (cfDen b A : ℤ) ∧
            |C_fut| < ((p₁ : ℝ) + (p₂ : ℝ)) / (cfDen b (B + 1) : ℝ) ∧
            ∀ j ∈ Finset.Icc A B,
              (δ j : ℝ) = (C_past : ℝ) * cfAbsErr b j + (-1 : ℝ) ^ j * C_fut * (cfDen b j : ℝ)) ∧
        (∀ {u W : ℕ}, A ≤ u → 1 ≤ W → u + W - 1 ≤ B → ∀ r : ℕ,
          let Ψ : ℤ := ∑ i ∈ Finset.range W,
            (-1 : ℤ) ^ (u + i) * (ostrowskiDigit (cfShift b u) r i : ℤ) * δ (u + i);
          |(Ψ : ℝ)| <
            ((p₁ : ℝ) + (p₂ : ℝ)) *
              (2 * (cfDen b A : ℝ) / (cfDen b u : ℝ) +
                (cfDen b (u + W) : ℝ) / (cfDen b (B + 1) : ℝ)))) := by
  obtain ⟨γ₁, s₁, γ'₁, hs₁, hbd₁, hcar₁, hreal₁, hz'₁⟩ :=
    active_mulCarry_stream_of_zero_window hb β hA hAB hzero₁
  obtain ⟨γ₂, s₂, γ'₂, hs₂, hbd₂, hcar₂, hreal₂, hz'₂⟩ :=
    active_mulCarry_stream_of_zero_window hb β hA hAB hzero₂
  refine ⟨γ₁, γ₂, fun k => ⟨hbd₁ k, hbd₂ k⟩, fun k hk => ⟨hcar₁ k hk, hcar₂ k hk⟩, ?_⟩
  let δ : ℕ → ℤ := fun k => (p₂ : ℤ) * γ₁ k - (p₁ : ℤ) * γ₂ k
  have hhom : ∀ k ∈ Finset.Icc A B, δ (k + 1) + (b k : ℤ) * δ k - δ (k - 1) = 0 := by
    intro k hk
    have c1 := hcar₁ k hk
    have c2 := hcar₂ k hk
    dsimp [δ]
    linear_combination (p₂ : ℤ) * c1.symm - (p₁ : ℤ) * c2.symm
  let C_past : ℤ :=
    (p₂ : ℤ) * s₁ * (inhomOstrowskiConv b γ'₁ A : ℤ) -
      (p₁ : ℤ) * s₂ * (inhomOstrowskiConv b γ'₂ A : ℤ)
  let C_fut : ℝ :=
    -(-1 : ℝ) ^ B *
      ((p₂ : ℝ) * (s₁ : ℝ) * inhomOstrowskiRem b γ'₁ (B + 1) -
        (p₁ : ℝ) * (s₂ : ℝ) * inhomOstrowskiRem b γ'₂ (B + 1))
  have hC_past_lt : |C_past| < ((p₁ : ℤ) + (p₂ : ℤ)) * (cfDen b A : ℤ) := by
    have hq1_lt : inhomOstrowskiConv b γ'₁ A < cfDen b A :=
      (inhomOstrowskiConv_ostrowskiDigit_eq hb γ'₁ A).1
    have hq2_lt : inhomOstrowskiConv b γ'₂ A < cfDen b A :=
      (inhomOstrowskiConv_ostrowskiDigit_eq hb γ'₂ A).1
    have htri := abs_sub ((p₂ : ℤ) * s₁ * (inhomOstrowskiConv b γ'₁ A : ℤ))
      ((p₁ : ℤ) * s₂ * (inhomOstrowskiConv b γ'₂ A : ℤ))
    rw [abs_mul, abs_mul, hs₁, mul_one,
      abs_of_nonneg (Nat.cast_nonneg (α := ℤ) p₂),
      abs_of_nonneg (Nat.cast_nonneg (α := ℤ) (inhomOstrowskiConv b γ'₁ A)),
      abs_mul, abs_mul, hs₂, mul_one,
      abs_of_nonneg (Nat.cast_nonneg (α := ℤ) p₁),
      abs_of_nonneg (Nat.cast_nonneg (α := ℤ) (inhomOstrowskiConv b γ'₂ A))] at htri
    have hp1z : (1 : ℤ) ≤ (p₁ : ℤ) := by exact_mod_cast hp₁
    have hp2z : (1 : ℤ) ≤ (p₂ : ℤ) := by exact_mod_cast hp₂
    have hq1z : (inhomOstrowskiConv b γ'₁ A : ℤ) + 1 ≤ (cfDen b A : ℤ) := by exact_mod_cast hq1_lt
    have hq2z : (inhomOstrowskiConv b γ'₂ A : ℤ) + 1 ≤ (cfDen b A : ℤ) := by exact_mod_cast hq2_lt
    dsimp [C_past]
    nlinarith
  have hC_fut_lt : |C_fut| < ((p₁ : ℝ) + (p₂ : ℝ)) / (cfDen b (B + 1) : ℝ) := by
    have hz1 := (inhomOstrowskiDigit_spec hb γ'₁).2.2.2.2 (B + 1) (by omega)
    have hz2 := (inhomOstrowskiDigit_spec hb γ'₂).2.2.2.2 (B + 1) (by omega)
    have hz1_lt : |inhomOstrowskiRem b γ'₁ (B + 1)| < 1 / (cfDen b (B + 1) : ℝ) :=
      lt_of_le_of_lt hz1.1 hz1.2
    have hz2_lt : |inhomOstrowskiRem b γ'₂ (B + 1)| < 1 / (cfDen b (B + 1) : ℝ) :=
      lt_of_le_of_lt hz2.1 hz2.2
    have hs1_r : |(s₁ : ℝ)| = 1 := by exact_mod_cast hs₁
    have hs2_r : |(s₂ : ℝ)| = 1 := by exact_mod_cast hs₂
    have hp1_pos : (0 : ℝ) < (p₁ : ℝ) := by exact_mod_cast hp₁
    have hp2_pos : (0 : ℝ) < (p₂ : ℝ) := by exact_mod_cast hp₂
    dsimp [C_fut]
    rw [abs_mul, abs_neg, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    have htri := abs_sub ((p₂ : ℝ) * (s₁ : ℝ) * inhomOstrowskiRem b γ'₁ (B + 1))
      ((p₁ : ℝ) * (s₂ : ℝ) * inhomOstrowskiRem b γ'₂ (B + 1))
    rw [abs_mul, abs_mul, hs1_r, mul_one, abs_of_pos hp2_pos,
      abs_mul, abs_mul, hs2_r, mul_one, abs_of_pos hp1_pos] at htri
    calc |(p₂ : ℝ) * (s₁ : ℝ) * inhomOstrowskiRem b γ'₁ (B + 1) -
            (p₁ : ℝ) * (s₂ : ℝ) * inhomOstrowskiRem b γ'₂ (B + 1)|
        ≤ (p₂ : ℝ) * |inhomOstrowskiRem b γ'₁ (B + 1)| +
            (p₁ : ℝ) * |inhomOstrowskiRem b γ'₂ (B + 1)| := htri
      _ < (p₂ : ℝ) * (1 / (cfDen b (B + 1) : ℝ)) +
            (p₁ : ℝ) * (1 / (cfDen b (B + 1) : ℝ)) :=
          add_lt_add (mul_lt_mul_of_pos_left hz1_lt hp2_pos)
            (mul_lt_mul_of_pos_left hz2_lt hp1_pos)
      _ = ((p₁ : ℝ) + (p₂ : ℝ)) / (cfDen b (B + 1) : ℝ) := by ring
  have hmode :
      ∀ j ∈ Finset.Icc A B,
        (δ j : ℝ) = (C_past : ℝ) * cfAbsErr b j + (-1 : ℝ) ^ j * C_fut * (cfDen b j : ℝ) := by
    intro j hj
    have he1 := twoSidedErr_exact_two_mode_of_zero_window hb γ'₁ hAB hz'₁ j hj
    have he2 := twoSidedErr_exact_two_mode_of_zero_window hb γ'₂ hAB hz'₂ j hj
    have hr1 := hreal₁ j
    have hr2 := hreal₂ j
    dsimp [δ, C_past, C_fut]
    push_cast
    rw [hr1, hr2, he1, he2]
    ring
  refine ⟨hhom, ⟨C_past, C_fut, hC_past_lt, hC_fut_lt, hmode⟩, ?_⟩
  intro u W hAu hW hUB r
  have hu1 : 1 ≤ u := le_trans hA hAu
  let b' : ℕ → ℕ := cfShift b u
  have hb' : ∀ n, 1 ≤ b' n := fun n => hb (u + n)
  let Ψ : ℤ := ∑ i ∈ Finset.range W,
    (-1 : ℤ) ^ (u + i) * (ostrowskiDigit b' r i : ℤ) * δ (u + i)
  have hΨ_eq :
      (Ψ : ℝ) =
        (C_past : ℝ) *
            (∑ i ∈ Finset.range W,
              (-1 : ℝ) ^ (u + i) * (ostrowskiDigit b' r i : ℝ) * cfAbsErr b (u + i)) +
          C_fut * (shiftedOstrowskiLift b u W r : ℝ) := by
    dsimp [Ψ, shiftedOstrowskiLift]
    push_cast
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    have hmem : u + i ∈ Finset.Icc A B := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    rw [hmode (u + i) hmem]
    have hev : ((-1 : ℝ) ^ (u + i)) * ((-1 : ℝ) ^ (u + i)) = 1 := by
      rw [← pow_add, show (u + i) + (u + i) = 2 * (u + i) by omega, pow_mul]; norm_num
    calc (-1 : ℝ) ^ (u + i) * (ostrowskiDigit b' r i : ℝ) *
            ((C_past : ℝ) * cfAbsErr b (u + i) +
              (-1 : ℝ) ^ (u + i) * C_fut * (cfDen b (u + i) : ℝ))
        = (C_past : ℝ) * ((-1 : ℝ) ^ (u + i) * (ostrowskiDigit b' r i : ℝ) * cfAbsErr b (u + i)) +
            ((-1 : ℝ) ^ (u + i) * (-1 : ℝ) ^ (u + i)) *
              (C_fut * ((ostrowskiDigit b' r i : ℝ) * (cfDen b (u + i) : ℝ))) := by ring
      _ = (C_past : ℝ) * ((-1 : ℝ) ^ (u + i) * (ostrowskiDigit b' r i : ℝ) * cfAbsErr b (u + i)) +
            C_fut * ((ostrowskiDigit b' r i : ℝ) * (cfDen b (u + i) : ℝ)) := by
          rw [hev, one_mul]
  -- Bound the two pieces via `cfAbsErr_rec_lower_and_telescoping_cs` and `shiftedOstrowskiLift_lt_cfDen_cs`
  have hsum_D_lt :
      |∑ i ∈ Finset.range W,
          (-1 : ℝ) ^ (u + i) * (ostrowskiDigit b' r i : ℝ) * cfAbsErr b (u + i)| <
        2 / (cfDen b u : ℝ) := by
    have hle1 := Finset.abs_sum_le_sum_abs
      (fun i => (-1 : ℝ) ^ (u + i) * (ostrowskiDigit b' r i : ℝ) * cfAbsErr b (u + i))
      (Finset.range W)
    have hle2 :
        (∑ i ∈ Finset.range W,
            |(-1 : ℝ) ^ (u + i) * (ostrowskiDigit b' r i : ℝ) * cfAbsErr b (u + i)|) ≤
          ∑ i ∈ Finset.range W, (b (u + i) : ℝ) * cfAbsErr b (u + i) := by
      apply Finset.sum_le_sum
      intro i _
      have hD_pos := (cfAbsErr_pos_and_lt_inv_cs hb (u + i)).1
      rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos hD_pos]
      have hd_le : ostrowskiDigit b' r i ≤ b (u + i) := by
        rcases eq_zero_or_pos i with rfl | hip
        · exact le_of_lt (ostrowskiDigit_spec hb' r).2.2.1
        · exact (ostrowskiDigit_spec hb' r).2.2.2.1 i hip
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hd_le) (le_of_lt hD_pos)
    exact lt_of_le_of_lt (le_trans hle1 hle2)
      ((cfAbsErr_rec_lower_and_telescoping_cs hb).2.2.2 u W hu1)
  have hC_past_r : |(C_past : ℝ)| < ((p₁ : ℝ) + (p₂ : ℝ)) * (cfDen b A : ℝ) := by
    exact_mod_cast hC_past_lt
  have hS_pos : (0 : ℝ) < (p₁ : ℝ) + (p₂ : ℝ) := by
    have : (1 : ℝ) ≤ (p₁ : ℝ) := by exact_mod_cast hp₁
    have : (1 : ℝ) ≤ (p₂ : ℝ) := by exact_mod_cast hp₂
    linarith
  have hQA_pos : (0 : ℝ) < (cfDen b A : ℝ) := (cfDen_pos_cs hb A).2
  have hQu_pos : (0 : ℝ) < (cfDen b u : ℝ) := (cfDen_pos_cs hb u).2
  have hterm1 :
      |(C_past : ℝ) *
          (∑ i ∈ Finset.range W,
            (-1 : ℝ) ^ (u + i) * (ostrowskiDigit b' r i : ℝ) * cfAbsErr b (u + i))| <
        ((p₁ : ℝ) + (p₂ : ℝ)) * (2 * (cfDen b A : ℝ) / (cfDen b u : ℝ)) := by
    rw [abs_mul]
    calc |(C_past : ℝ)| *
            |∑ i ∈ Finset.range W,
              (-1 : ℝ) ^ (u + i) * (ostrowskiDigit b' r i : ℝ) * cfAbsErr b (u + i)|
        ≤ (((p₁ : ℝ) + (p₂ : ℝ)) * (cfDen b A : ℝ)) *
            |∑ i ∈ Finset.range W,
              (-1 : ℝ) ^ (u + i) * (ostrowskiDigit b' r i : ℝ) * cfAbsErr b (u + i)| :=
          mul_le_mul_of_nonneg_right (le_of_lt hC_past_r) (abs_nonneg _)
      _ < (((p₁ : ℝ) + (p₂ : ℝ)) * (cfDen b A : ℝ)) * (2 / (cfDen b u : ℝ)) :=
          mul_lt_mul_of_pos_left hsum_D_lt (mul_pos hS_pos hQA_pos)
      _ = ((p₁ : ℝ) + (p₂ : ℝ)) * (2 * (cfDen b A : ℝ) / (cfDen b u : ℝ)) := by ring
  have hlift_lt : (shiftedOstrowskiLift b u W r : ℝ) < (cfDen b (u + W) : ℝ) := by
    have h := shiftedOstrowskiLift_lt_cfDen_cs hb hu1 r W
    have hq : 1 ≤ cfDen b u := (cfDen_pos_cs hb u).1
    exact_mod_cast (by omega : shiftedOstrowskiLift b u W r < cfDen b (u + W))
  have hQuW_pos : (0 : ℝ) < (cfDen b (u + W) : ℝ) := (cfDen_pos_cs hb (u + W)).2
  have hterm2 :
      |C_fut * (shiftedOstrowskiLift b u W r : ℝ)| <
        ((p₁ : ℝ) + (p₂ : ℝ)) * ((cfDen b (u + W) : ℝ) / (cfDen b (B + 1) : ℝ)) := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (shiftedOstrowskiLift b u W r))]
    calc |C_fut| * (shiftedOstrowskiLift b u W r : ℝ)
        ≤ |C_fut| * (cfDen b (u + W) : ℝ) :=
          mul_le_mul_of_nonneg_left (le_of_lt hlift_lt) (abs_nonneg _)
      _ < (((p₁ : ℝ) + (p₂ : ℝ)) / (cfDen b (B + 1) : ℝ)) * (cfDen b (u + W) : ℝ) :=
          mul_lt_mul_of_pos_right hC_fut_lt hQuW_pos
      _ = ((p₁ : ℝ) + (p₂ : ℝ)) * ((cfDen b (u + W) : ℝ) / (cfDen b (B + 1) : ℝ)) := by ring
  change |(Ψ : ℝ)| < _
  rw [hΨ_eq]
  have htri := abs_add_le
    ((C_past : ℝ) * ∑ i ∈ Finset.range W,
      (-1 : ℝ) ^ (u + i) * (ostrowskiDigit b' r i : ℝ) * cfAbsErr b (u + i))
    (C_fut * (shiftedOstrowskiLift b u W r : ℝ))
  linarith

/-- **Universal `Bad(ℝ)`-Free Coprime Defect Carry-Cancellation Zero-Run Theorem**:
for **every** irrational `α ∈ ℝ \ ℚ` (`b = gaussPQ (fract α)`, **zero `Bad(ℝ)` hypothesis**),
every `β ∈ ℝ`, every pair of coprime multipliers `p₁, p₂ ≥ 1` (`Nat.Coprime p₁ p₂`), and every
window `1 ≤ A ≤ u`, `1 ≤ W`, `u + W - 1 ≤ B` on which `±p₁ β` and `±p₂ β` both have zero base-`α`
inhomogeneous Ostrowski digits, **whenever**
`2 (p₁ + p₂) (2 Q_A(α) / Q_u(α) + Q_{u + W}(α) / Q_{B + 1}(α)) + 1 < cfDen (cfShift b u) W`,
pigeonhole collision of the cross-carry defect functional `Ψ(r) ∈ ℤ` produces an integer
`Q_u(α) ≤ q < Q_{u + W}(α)` simultaneously cancelling both modulo-`p₁` and modulo-`p₂` interior
carries (`p₁ ∣ S₁(c)` and `p₂ ∣ S₂(c)`) and satisfying
`q · ‖q α‖ · ‖q β‖ < (12 Q_{u + W}(α) / Q_u(α)) · (Q_A(α) / Q_u(α) + Q_{u + W}(α) / Q_{B + 1}(α))`! -/
theorem universal_coprime_defect_carry_cancellation_zero_run_bound
    {α : ℝ} (hirr : ∀ r : ℚ, (r : ℝ) ≠ α) (β : ℝ)
    {p₁ p₂ A u W B : ℕ} (hp₁ : 1 ≤ p₁) (hp₂ : 1 ≤ p₂) (hcop : Nat.Coprime p₁ p₂)
    (hA : 1 ≤ A) (hAu : A ≤ u) (hW : 1 ≤ W) (hUB : u + W - 1 ≤ B)
    (hpig :
      2 * ((p₁ : ℝ) + (p₂ : ℝ)) *
        (2 * (cfDen (gaussPQ (Int.fract α)) A : ℝ) / (cfDen (gaussPQ (Int.fract α)) u : ℝ) +
          (cfDen (gaussPQ (Int.fract α)) (u + W) : ℝ) /
            (cfDen (gaussPQ (Int.fract α)) (B + 1) : ℝ)) + 1 <
        (cfDen (cfShift (gaussPQ (Int.fract α)) u) W : ℝ))
    (hzero₁ :
      (∀ k ∈ Finset.Icc A B, inhomOstrowskiDigitReal α ((p₁ : ℝ) * β) k = 0) ∨
        (∀ k ∈ Finset.Icc A B, inhomOstrowskiDigitReal α (-((p₁ : ℝ) * β)) k = 0))
    (hzero₂ :
      (∀ k ∈ Finset.Icc A B, inhomOstrowskiDigitReal α ((p₂ : ℝ) * β) k = 0) ∨
        (∀ k ∈ Finset.Icc A B, inhomOstrowskiDigitReal α (-((p₂ : ℝ) * β)) k = 0)) :
    let b := gaussPQ (Int.fract α)
    ∃ q : ℕ,
      cfDen b u ≤ q ∧ q < cfDen b (u + W) ∧
        nearestIntDist ((q : ℝ) * α) < 2 / (cfDen b u : ℝ) ∧
        nearestIntDist ((q : ℝ) * β) <
          6 * ((cfDen b A : ℝ) / (cfDen b u : ℝ) +
            (cfDen b (u + W) : ℝ) / (cfDen b (B + 1) : ℝ)) ∧
        (q : ℝ) * nearestIntDist ((q : ℝ) * α) * nearestIntDist ((q : ℝ) * β) <
          (12 * (cfDen b (u + W) : ℝ) / (cfDen b u : ℝ)) *
            ((cfDen b A : ℝ) / (cfDen b u : ℝ) +
              (cfDen b (u + W) : ℝ) / (cfDen b (B + 1) : ℝ)) := by
  intro b
  have hfirr : ∀ r : ℚ, (r : ℝ) ≠ Int.fract α := by
    intro r hr; apply hirr (r + (⌊α⌋ : ℚ)); push_cast; linarith [Int.fract_add_floor α]
  have hf0 : 0 < Int.fract α :=
    lt_of_le_of_ne (Int.fract_nonneg α) (by simpa using hfirr 0)
  have hf1 : Int.fract α < 1 := Int.fract_lt_one α
  have hb : ∀ n, 1 ≤ b n := gaussPQ_ge_one hfirr hf0 hf1
  have hcf : cfReal b = Int.fract α := cfReal_gaussPQ_eq hfirr hf0 hf1
  have hu1 : 1 ≤ u := le_trans hA hAu
  have hAB : A ≤ B := by omega
  let U : ℕ := u + W - 1
  have huU : u ≤ U := by omega
  have hU1 : U + 1 = u + W := by omega
  obtain ⟨γ₁, γ₂, hγ_bd, hcarry_both, _, _, hΨ_lt⟩ :=
    crossCarry_defect_exact_homogeneous_and_telescoping_bound hb β hp₁ hp₂ hA hAB hzero₁ hzero₂
  let δ : ℕ → ℤ := fun k => (p₂ : ℤ) * γ₁ k - (p₁ : ℤ) * γ₂ k
  let b' : ℕ → ℕ := cfShift b u
  have hb' : ∀ n, 1 ≤ b' n := fun n => hb (u + n)
  let N_cand : ℕ := cfDen b' W
  let Ψ : ℕ → ℤ := fun r =>
    ∑ i ∈ Finset.range W, (-1 : ℤ) ^ (u + i) * (ostrowskiDigit b' r i : ℤ) * δ (u + i)
  let X : ℝ := ((p₁ : ℝ) + (p₂ : ℝ)) *
    (2 * (cfDen b A : ℝ) / (cfDen b u : ℝ) +
      (cfDen b (u + W) : ℝ) / (cfDen b (B + 1) : ℝ))
  have hX_pos : 0 < X := by
    have hp1_r : (1 : ℝ) ≤ (p₁ : ℝ) := by exact_mod_cast hp₁
    have hp2_r : (1 : ℝ) ≤ (p₂ : ℝ) := by exact_mod_cast hp₂
    have hQA : (0 : ℝ) < (cfDen b A : ℝ) := (cfDen_pos_cs hb A).2
    have hQu : (0 : ℝ) < (cfDen b u : ℝ) := (cfDen_pos_cs hb u).2
    have hQuW : (0 : ℝ) < (cfDen b (u + W) : ℝ) := (cfDen_pos_cs hb (u + W)).2
    have hQB1 : (0 : ℝ) < (cfDen b (B + 1) : ℝ) := (cfDen_pos_cs hb (B + 1)).2
    dsimp [X]; positivity
  let M_Ψ : ℕ := Nat.floor X
  have hΨ_le_M : ∀ r : ℕ, |Ψ r| ≤ (M_Ψ : ℤ) := by
    intro r
    have hlt_X : |(Ψ r : ℝ)| < X := hΨ_lt hAu hW hUB r
    have hX_lt_M1 : X < (M_Ψ : ℝ) + 1 := Nat.lt_floor_add_one X
    by_contra hgt
    have hge_z : (M_Ψ : ℤ) + 1 ≤ |Ψ r| := by omega
    have hge_r : (M_Ψ : ℝ) + 1 ≤ |(Ψ r : ℝ)| := by exact_mod_cast hge_z
    linarith
  let binMap : Fin N_cand → Fin (2 * M_Ψ + 1) := fun r =>
    ⟨(Ψ r.val + (M_Ψ : ℤ)).toNat, by
      have habs := abs_le.mp (hΨ_le_M r.val)
      omega⟩
  have hcard_lt : Fintype.card (Fin (2 * M_Ψ + 1)) < Fintype.card (Fin N_cand) := by
    simp only [Fintype.card_fin]
    have hM_le_X : (M_Ψ : ℝ) ≤ X := Nat.floor_le (le_of_lt hX_pos)
    have hcast_lt : ((2 * M_Ψ + 1 : ℕ) : ℝ) < (N_cand : ℝ) := by
      push_cast; dsimp [N_cand, b']; linarith [hpig]
    exact_mod_cast hcast_lt
  obtain ⟨idx₁, idx₂, hidx_ne, hbin_eq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt binMap hcard_lt
  have hr_ne : idx₁.val ≠ idx₂.val := fun h => hidx_ne (Fin.ext h)
  have hΨ_eq_pair : Ψ idx₁.val = Ψ idx₂.val := by
    have hv : (binMap idx₁).val = (binMap idx₂).val := congrArg Fin.val hbin_eq
    dsimp [binMap] at hv
    have h1 := abs_le.mp (hΨ_le_M idx₁.val)
    have h2 := abs_le.mp (hΨ_le_M idx₂.val)
    omega
  obtain ⟨r_lo, r_hi, hlo_lt, hhi_lt, hgap_lo_hi, htop_hi, hΨ_lh⟩ :
      ∃ r_lo r_hi : ℕ,
        r_lo < N_cand ∧ r_hi < N_cand ∧
          shiftedOstrowskiLift b u W r_lo + cfDen b u ≤ shiftedOstrowskiLift b u W r_hi ∧
          shiftedOstrowskiLift b u W r_hi < cfDen b (u + W) ∧
          Ψ r_hi = Ψ r_lo := by
    rcases shiftedOstrowskiLift_gap_of_ne_cs hb hu1 idx₁.isLt idx₂.isLt hr_ne with h12 | h21
    · exact ⟨idx₁.val, idx₂.val, idx₁.isLt, idx₂.isLt, h12.1, h12.2, hΨ_eq_pair.symm⟩
    · exact ⟨idx₂.val, idx₁.val, idx₂.isLt, idx₁.isLt, h21.1, h21.2, hΨ_eq_pair⟩
  let c : ℕ → ℤ := fun j =>
    if u ≤ j ∧ j < u + W then
      (ostrowskiDigit b' r_hi (j - u) : ℤ) - (ostrowskiDigit b' r_lo (j - u) : ℤ)
    else 0
  have hsum_reindex :
      ∀ (F : ℕ → ℤ),
        (∑ j ∈ Finset.Icc u U, F j) = ∑ i ∈ Finset.range W, F (u + i) := by
    intro F; symm
    refine Finset.sum_bij (fun i _ => u + i) ?_ ?_ ?_ ?_
    · intro i hi; rw [Finset.mem_range] at hi; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro i₁ _ i₂ _ h; omega
    · intro j hj; rw [Finset.mem_Icc] at hj
      exact ⟨j - u, Finset.mem_range.mpr (by omega), by omega⟩
    · intro i _; rfl
  have hc_at : ∀ i < W,
      c (u + i) = (ostrowskiDigit b' r_hi i : ℤ) - (ostrowskiDigit b' r_lo i : ℤ) := by
    intro i hi; dsimp [c]
    have hcond : u ≤ u + i ∧ u + i < u + W := ⟨by omega, by omega⟩
    simp only [hcond, and_self, ↓reduceIte, Nat.add_sub_cancel_left]
  have hc_bd : ∀ j ∈ Finset.Icc u U, |c j| ≤ (b j : ℤ) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    let i : ℕ := j - u
    have hij : j = u + i := by omega
    have hiW : i < W := by omega
    rw [hij, hc_at i hiW]
    have hd_hi : ostrowskiDigit b' r_hi i ≤ b (u + i) := by
      rcases eq_zero_or_pos i with hi0 | hip
      · rw [hi0]; exact le_of_lt (ostrowskiDigit_spec hb' r_hi).2.2.1
      · exact (ostrowskiDigit_spec hb' r_hi).2.2.2.1 i hip
    have hd_lo : ostrowskiDigit b' r_lo i ≤ b (u + i) := by
      rcases eq_zero_or_pos i with hi0 | hip
      · rw [hi0]; exact le_of_lt (ostrowskiDigit_spec hb' r_lo).2.2.1
      · exact (ostrowskiDigit_spec hb' r_lo).2.2.2.1 i hip
    rw [abs_le]; omega
  have hqz_eq :
      (∑ j ∈ Finset.Icc u U, c j * (cfDen b j : ℤ)) =
        (shiftedOstrowskiLift b u W r_hi : ℤ) - (shiftedOstrowskiLift b u W r_lo : ℤ) := by
    rw [hsum_reindex (fun j => c j * (cfDen b j : ℤ))]
    dsimp [shiftedOstrowskiLift]; push_cast
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi; rw [Finset.mem_range] at hi; rw [hc_at i hi]; ring
  have hQu_ge1 : 1 ≤ cfDen b u := (cfDen_pos_cs hb u).1
  have hq_ge_Qu : (cfDen b u : ℤ) ≤ ∑ j ∈ Finset.Icc u U, c j * (cfDen b j : ℤ) := by
    rw [hqz_eq]; omega
  have hq_pos : 0 < ∑ j ∈ Finset.Icc u U, c j * (cfDen b j : ℤ) := by omega
  have hq_lt : (∑ j ∈ Finset.Icc u U, c j * (cfDen b j : ℤ)) < (cfDen b (U + 1) : ℤ) := by
    rw [hqz_eq, hU1]; omega
  have hδ_sum_zero : (∑ j ∈ Finset.Icc u U, (-1 : ℤ) ^ j * c j * δ j) = 0 := by
    rw [hsum_reindex (fun j => (-1 : ℤ) ^ j * c j * δ j)]
    have heq_diff :
        (∑ i ∈ Finset.range W, (-1 : ℤ) ^ (u + i) * c (u + i) * δ (u + i)) =
          Ψ r_hi - Ψ r_lo := by
      dsimp [Ψ]
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i hi; rw [Finset.mem_range] at hi; rw [hc_at i hi]; ring
    rw [heq_diff, hΨ_lh, sub_self]
  have hdiv₂ : (p₂ : ℤ) ∣ ∑ j ∈ Finset.Icc u U, (-1 : ℤ) ^ j * c j * γ₂ j := by
    have hrel :
        (p₂ : ℤ) * (∑ j ∈ Finset.Icc u U, (-1 : ℤ) ^ j * c j * γ₁ j) -
            (p₁ : ℤ) * (∑ j ∈ Finset.Icc u U, (-1 : ℤ) ^ j * c j * γ₂ j) =
          ∑ j ∈ Finset.Icc u U, (-1 : ℤ) ^ j * c j * δ j := by
      dsimp [δ]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _; ring
    rw [hδ_sum_zero] at hrel
    have hdvd_prod :
        (p₂ : ℤ) ∣ (p₁ : ℤ) * (∑ j ∈ Finset.Icc u U, (-1 : ℤ) ^ j * c j * γ₂ j) :=
      ⟨∑ j ∈ Finset.Icc u U, (-1 : ℤ) ^ j * c j * γ₁ j, by linarith⟩
    exact hcop.symm.isCoprime.dvd_of_dvd_mul_left hdvd_prod
  have hmain := ostrowskiSignedWord_mod_p_carry_cancellation_bound hb β hp₂ hA hAu huU hUB
    γ₂ (fun k => (hγ_bd k).2) (fun k hk => (hcarry_both k hk).2) c hc_bd hq_pos hq_lt hdiv₂
  dsimp only at hmain
  let q_c : ℕ := (∑ j ∈ Finset.Icc u U, c j * (cfDen b j : ℤ)).toNat
  have hqc_cast : (q_c : ℤ) = ∑ j ∈ Finset.Icc u U, c j * (cfDen b j : ℤ) :=
    Int.toNat_of_nonneg (le_of_lt hq_pos)
  have hqc_ge_Qu : cfDen b u ≤ q_c := by
    have hz : (cfDen b u : ℤ) ≤ (q_c : ℤ) := by rw [hqc_cast]; exact hq_ge_Qu
    exact_mod_cast hz
  have hqc_lt_QuW : q_c < cfDen b (u + W) := by rw [← hU1]; exact hmain.2.1
  have hα_shift : nearestIntDist ((q_c : ℝ) * α) = nearestIntDist ((q_c : ℝ) * cfReal b) := by
    have hid : (q_c : ℝ) * α = (q_c : ℝ) * cfReal b + (((q_c : ℤ) * ⌊α⌋ : ℤ) : ℝ) := by
      have h1 := Int.fract_add_floor α
      rw [← hcf] at h1
      push_cast
      linarith [congrArg ((q_c : ℝ) * ·) h1]
    rw [hid, nearestIntDist_add_int]
  refine ⟨q_c, hqc_ge_Qu, hqc_lt_QuW, ?_, ?_, ?_⟩
  · rw [hα_shift]; exact hmain.2.2.1
  · rw [← hU1]; exact hmain.2.2.2.1
  · rw [hα_shift, ← hU1]; exact hmain.2.2.2.2

/-! ## Section 3: Super-Quadratic `2 L / 3` Metallic & `(√2, √3)` Ceilings, Prime Cesàro Packing, and `(Δ + 1)`-Amplified Shift-Overlap Exclusion -/

private lemma metallicRoot_bounds_cs {c : ℕ} (hc : 1 ≤ c) :
    1 < metallicRoot c ∧ metallicRoot c < (c : ℝ) + 1 := by
  have hc_r : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
  have hsq_gt_c : (c : ℝ) < Real.sqrt ((c : ℝ) ^ 2 + 4) := by
    conv_lhs => rw [show (c : ℝ) = Real.sqrt ((c : ℝ) ^ 2) by rw [Real.sqrt_sq (by linarith)]]
    exact Real.sqrt_lt_sqrt (by positivity) (by linarith)
  have hsq_lt_c2 : Real.sqrt ((c : ℝ) ^ 2 + 4) < (c : ℝ) + 2 := by
    rw [show (c : ℝ) + 2 = Real.sqrt (((c : ℝ) + 2) ^ 2) by rw [Real.sqrt_sq (by linarith)]]
    exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
  dsimp [metallicRoot]
  exact ⟨by linarith, by linarith⟩

private lemma exists_pow_gt_of_one_lt_cs {lam : ℝ} (hlam : 1 < lam) (X : ℝ) :
    ∃ k : ℕ, 1 ≤ k ∧ X < lam ^ k := by
  let d : ℝ := lam - 1
  have hd_pos : 0 < d := by dsimp [d]; linarith
  have hbern : ∀ n : ℕ, 1 + (n : ℝ) * d ≤ lam ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
        rw [pow_succ]
        have hlam_eq : lam = 1 + d := by dsimp [d]; ring
        have hm_nn : (0 : ℝ) ≤ (m : ℝ) * d ^ 2 := by positivity
        calc 1 + ((m + 1 : ℕ) : ℝ) * d
            ≤ 1 + ((m : ℝ) + 1) * d + (m : ℝ) * d ^ 2 := by push_cast; linarith
          _ = (1 + (m : ℝ) * d) * (1 + d) := by ring
          _ ≤ lam ^ m * (1 + d) := mul_le_mul_of_nonneg_right ih (by linarith)
          _ = lam ^ m * lam := by rw [← hlam_eq]
  let k : ℕ := max 1 (Nat.floor (max 0 X / d) + 1)
  refine ⟨k, le_max_left _ _, ?_⟩
  have hk_ge : (Nat.floor (max 0 X / d) + 1 : ℝ) ≤ (k : ℝ) := by
    exact_mod_cast le_max_right 1 (Nat.floor (max 0 X / d) + 1)
  have hgt_div : max 0 X / d < (k : ℝ) :=
    lt_of_lt_of_le (Nat.lt_floor_add_one _) hk_ge
  have hgt_max : max 0 X < (k : ℝ) * d := (div_lt_iff₀ hd_pos).mp hgt_div
  have hX_le : X ≤ max 0 X := le_max_right 0 X
  linarith [hbern k]

private lemma convergent_eta_lt_one_cs {α β η₀ : ℝ} {N₀ : ℕ}
    (hirr : ∀ r : ℚ, (r : ℝ) ≠ α)
    (hlb : ∀ q : ℕ, N₀ ≤ q → 1 ≤ q →
      η₀ ≤ (q : ℝ) * nearestIntDist ((q : ℝ) * α) * nearestIntDist ((q : ℝ) * β)) :
    η₀ < 1 := by
  have hfirr : ∀ r : ℚ, (r : ℝ) ≠ Int.fract α := by
    intro r hr; apply hirr (r + (⌊α⌋ : ℚ)); push_cast; linarith [Int.fract_add_floor α]
  have hf0 : 0 < Int.fract α :=
    lt_of_le_of_ne (Int.fract_nonneg α) (by simpa using hfirr 0)
  have hf1 : Int.fract α < 1 := Int.fract_lt_one α
  let b : ℕ → ℕ := gaussPQ (Int.fract α)
  have hb : ∀ n, 1 ≤ b n := gaussPQ_ge_one hfirr hf0 hf1
  have hcf : cfReal b = Int.fract α := cfReal_gaussPQ_eq hfirr hf0 hf1
  let j : ℕ := max 1 N₀
  let Q_j : ℕ := gaussConvDen α j
  have hQ_ge_j : j ≤ Q_j := cfDen_ge_index_cs hb j
  have hQ_ge_N0 : N₀ ≤ Q_j := le_trans (le_max_right 1 N₀) hQ_ge_j
  have hQ_ge1 : 1 ≤ Q_j := (cfDen_pos_cs hb j).1
  have hprod_α : (Q_j : ℝ) * nearestIntDist ((Q_j : ℝ) * α) < 1 := by
    let P_j : ℤ := ⌊α⌋ * (Q_j : ℤ) + (cfNum b j : ℤ)
    have herr : |(Q_j : ℝ) * α - (P_j : ℝ)| = cfAbsErr b j := by
      have hid : (Q_j : ℝ) * α - (P_j : ℝ) = (cfDen b j : ℝ) * cfReal b - (cfNum b j : ℝ) := by
        have h1 := Int.fract_add_floor α
        rw [← hcf] at h1
        dsimp [P_j, Q_j, gaussConvDen, b]; push_cast
        linarith [congrArg ((cfDen b j : ℝ) * ·) h1]
      rw [hid]
      have hs : cfAbsErr b j =
          (-1 : ℝ) ^ j * ((cfDen b j : ℝ) * cfReal b - (cfNum b j : ℝ)) := rfl
      have hev : ((-1 : ℝ) ^ j) * ((-1 : ℝ) ^ j) = 1 := by
        rw [← pow_add, show j + j = 2 * j by omega, pow_mul]; norm_num
      have hmul : (-1 : ℝ) ^ j * cfAbsErr b j =
          (cfDen b j : ℝ) * cfReal b - (cfNum b j : ℝ) := by
        rw [hs, ← mul_assoc, hev, one_mul]
      have hDj_pos := (cfAbsErr_pos_and_lt_inv_cs hb j).1
      rw [← hmul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos hDj_pos]
    have hle1 := nearestIntDist_le_abs_sub_int ((Q_j : ℝ) * α) P_j
    rw [herr] at hle1
    have hDj_lt := (cfAbsErr_pos_and_lt_inv_cs hb j).2
    have hQj_le : (cfDen b j : ℝ) ≤ (cfDen b (j + 1) : ℝ) := by
      exact_mod_cast cfDen_mono_cs hb (Nat.le_succ j)
    have hQj_pos : (0 : ℝ) < (cfDen b j : ℝ) := (cfDen_pos_cs hb j).2
    have hQj1_pos : (0 : ℝ) < (cfDen b (j + 1) : ℝ) := (cfDen_pos_cs hb (j + 1)).2
    calc (Q_j : ℝ) * nearestIntDist ((Q_j : ℝ) * α)
        ≤ (cfDen b j : ℝ) * cfAbsErr b j :=
          mul_le_mul_of_nonneg_left hle1 (Nat.cast_nonneg _)
      _ < (cfDen b j : ℝ) * (1 / (cfDen b (j + 1) : ℝ)) :=
          mul_lt_mul_of_pos_left hDj_lt hQj_pos
      _ ≤ (cfDen b (j + 1) : ℝ) * (1 / (cfDen b (j + 1) : ℝ)) :=
          mul_le_mul_of_nonneg_right hQj_le (by positivity)
      _ = 1 := mul_one_div_cancel (ne_of_gt hQj1_pos)
  have hβ_half : nearestIntDist ((Q_j : ℝ) * β) ≤ 1 / 2 := nearestIntDist_le_half _
  have hβ_nn : 0 ≤ nearestIntDist ((Q_j : ℝ) * β) := nearestIntDist_nonneg _
  have hlb_j := hlb Q_j hQ_ge_N0 hQ_ge1
  nlinarith

/-- **Super-Quadratic `2 L / 3` Metallic Coprime Zero-Run Ceiling Theorem**:
for **every** metallic irrational `α ∈ ℝ \ ℚ` (`gaussPQ (fract α) = fun _ => c`, `c ≥ 1`,
`λ_c = metallicRoot c`) and `β ∈ ℝ`, under any uniform lower bound
`∀ q ≥ N₀, 1 ≤ q → η₀ ≤ q ‖q α‖ ‖q β‖` (`η₀ > 0`), whenever two coprime multipliers `p₁, p₂ ≥ 1`
satisfy `1 ≤ η₀ max(p₁, p₂)²` and both `±p₁ β` and `±p₂ β` have length-`L` base-`α` inhomogeneous
Ostrowski zero runs starting at `A ≥ max 1 N₀` (`L ≥ 2`),
`η₀ · λ_c^{2 L} < 13498368 · (c + 1)^4 · (p₁ + p₂)^3`! -/
theorem metallic_two_thirds_coprime_zero_run_ceiling_of_lower_bound
    {α β η₀ : ℝ} {c N₀ : ℕ} (hirr : ∀ r : ℚ, (r : ℝ) ≠ α) (hc : 1 ≤ c)
    (hconst : gaussPQ (Int.fract α) = fun _ => c) (hη₀ : 0 < η₀)
    (hlb : ∀ q : ℕ, N₀ ≤ q → 1 ≤ q →
      η₀ ≤ (q : ℝ) * nearestIntDist ((q : ℝ) * α) * nearestIntDist ((q : ℝ) * β))
    {p₁ p₂ A L : ℕ} (hp₁ : 1 ≤ p₁) (hp₂ : 1 ≤ p₂) (hcop : Nat.Coprime p₁ p₂)
    (hA1 : 1 ≤ A) (hAN₀ : N₀ ≤ A) (hL2 : 2 ≤ L)
    (hfloor : 1 ≤ η₀ * (max p₁ p₂ : ℝ) ^ 2)
    (hzero₁ :
      (∀ j < L, inhomOstrowskiDigitReal α ((p₁ : ℝ) * β) (A + j) = 0) ∨
        (∀ j < L, inhomOstrowskiDigitReal α (-((p₁ : ℝ) * β)) (A + j) = 0))
    (hzero₂ :
      (∀ j < L, inhomOstrowskiDigitReal α ((p₂ : ℝ) * β) (A + j) = 0) ∨
        (∀ j < L, inhomOstrowskiDigitReal α (-((p₂ : ℝ) * β)) (A + j) = 0)) :
    η₀ * metallicRoot c ^ (2 * L) <
      13498368 * ((c : ℝ) + 1) ^ 4 * ((p₁ : ℝ) + (p₂ : ℝ)) ^ 3 := by
  let lam := metallicRoot c
  obtain ⟨hlam_gt1, hlam_lt_c1⟩ := metallicRoot_bounds_cs hc
  have hlam_pos : 0 < lam := lt_trans zero_lt_one hlam_gt1
  have hc1_ge2 : (2 : ℝ) ≤ (c : ℝ) + 1 := by
    have : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
    linarith
  let b := gaussPQ (Int.fract α)
  have hb : ∀ n, 1 ≤ b n := by dsimp [b]; rw [hconst]; intro _; exact hc
  let S : ℝ := (p₁ : ℝ) + (p₂ : ℝ)
  have hp1_r : (1 : ℝ) ≤ (p₁ : ℝ) := by exact_mod_cast hp₁
  have hp2_r : (1 : ℝ) ≤ (p₂ : ℝ) := by exact_mod_cast hp₂
  have hS_ge2 : 2 ≤ S := by dsimp [S]; linarith
  have hη_lt1 : η₀ < 1 := convergent_eta_lt_one_cs hirr hlb
  let B : ℕ := A + L - 1
  have hB1 : B + 1 = A + L := by omega
  have hz₁_Icc :
      (∀ k ∈ Finset.Icc A B, inhomOstrowskiDigitReal α ((p₁ : ℝ) * β) k = 0) ∨
        (∀ k ∈ Finset.Icc A B, inhomOstrowskiDigitReal α (-((p₁ : ℝ) * β)) k = 0) := by
    rcases hzero₁ with h1 | h2
    · refine Or.inl (fun k hk => ?_)
      rw [Finset.mem_Icc] at hk; rw [show k = A + (k - A) by omega]; exact h1 (k - A) (by omega)
    · refine Or.inr (fun k hk => ?_)
      rw [Finset.mem_Icc] at hk; rw [show k = A + (k - A) by omega]; exact h2 (k - A) (by omega)
  have hz₂_Icc :
      (∀ k ∈ Finset.Icc A B, inhomOstrowskiDigitReal α ((p₂ : ℝ) * β) k = 0) ∨
        (∀ k ∈ Finset.Icc A B, inhomOstrowskiDigitReal α (-((p₂ : ℝ) * β)) k = 0) := by
    rcases hzero₂ with h1 | h2
    · refine Or.inl (fun k hk => ?_)
      rw [Finset.mem_Icc] at hk; rw [show k = A + (k - A) by omega]; exact h1 (k - A) (by omega)
    · refine Or.inr (fun k hk => ?_)
      rw [Finset.mem_Icc] at hk; rw [show k = A + (k - A) by omega]; exact h2 (k - A) (by omega)
  -- Ratio bounds for constant-`c` continuants
  have hrat_down :
      ∀ a d : ℕ, a ≤ d → (cfDen b a : ℝ) / (cfDen b d : ℝ) ≤ 2 / lam ^ (d - a) := by
    intro a d had
    have hQd_pos : (0 : ℝ) < (cfDen b d : ℝ) := (cfDen_pos_cs hb d).2
    have hpow_pos : (0 : ℝ) < lam ^ (d - a) := by positivity
    rw [div_le_div_iff₀ hQd_pos hpow_pos]
    have hsa : (cfDen b a : ℝ) ≤ lam ^ a := by
      dsimp [b]; rw [hconst]; exact (cfDen_const_metallic_geometric_sandwich hc a).2
    have hsd : lam ^ d / 2 ≤ (cfDen b d : ℝ) := by
      dsimp [b]; rw [hconst]; exact (cfDen_const_metallic_geometric_sandwich hc d).1
    have hpow_eq : lam ^ a * lam ^ (d - a) = lam ^ d := by
      rw [← pow_add, Nat.add_sub_of_le had]
    calc (cfDen b a : ℝ) * lam ^ (d - a)
        ≤ lam ^ a * lam ^ (d - a) := mul_le_mul_of_nonneg_right hsa (by positivity)
      _ = 2 * (lam ^ d / 2) := by rw [hpow_eq]; ring
      _ ≤ 2 * (cfDen b d : ℝ) := mul_le_mul_of_nonneg_left hsd two_pos.le
  have hrat_up :
      ∀ a d : ℕ, a ≤ d → (cfDen b d : ℝ) / (cfDen b a : ℝ) ≤ 2 * lam ^ (d - a) := by
    intro a d had
    have hQa_pos : (0 : ℝ) < (cfDen b a : ℝ) := (cfDen_pos_cs hb a).2
    rw [div_le_iff₀ hQa_pos]
    have hsa : lam ^ a / 2 ≤ (cfDen b a : ℝ) := by
      dsimp [b]; rw [hconst]; exact (cfDen_const_metallic_geometric_sandwich hc a).1
    have hsd : (cfDen b d : ℝ) ≤ lam ^ d := by
      dsimp [b]; rw [hconst]; exact (cfDen_const_metallic_geometric_sandwich hc d).2
    have hpow_eq : lam ^ (d - a) * lam ^ a = lam ^ d := by
      rw [← pow_add, Nat.sub_add_cancel had]
    calc (cfDen b d : ℝ)
        ≤ lam ^ d := hsd
      _ = 2 * lam ^ (d - a) * (lam ^ a / 2) := by rw [← hpow_eq]; ring
      _ ≤ 2 * lam ^ (d - a) * (cfDen b a : ℝ) :=
          mul_le_mul_of_nonneg_left hsa (by positivity)
  -- Step 1: Rule out the sub-horizon `4 * S ≤ lam ^ (L / 2)` using `1 ≤ η₀ * max(p₁, p₂)^2`
  have hsuper : lam ^ (L / 2) < 4 * S := by
    by_contra hnot_lt
    push Not at hnot_lt
    let j : ℕ := A + L / 2
    have hAj : A ≤ j := Nat.le_add_right A (L / 2)
    have hjB : j ≤ B := by dsimp [j, B]; omega
    have hr1 := hrat_down A (j + 1) (by omega)
    have hr2 := hrat_down j (B + 1) (by omega)
    have hpow1 : lam ^ (L / 2) ≤ lam ^ (j + 1 - A) :=
      pow_le_pow_right₀ (le_of_lt hlam_gt1) (by dsimp [j]; omega)
    have hpow2 : lam ^ (L / 2) ≤ lam ^ (B + 1 - j) :=
      pow_le_pow_right₀ (le_of_lt hlam_gt1) (by dsimp [j, B]; omega)
    have hd1 : 2 / lam ^ (j + 1 - A) ≤ 2 / lam ^ (L / 2) :=
      div_le_div_of_nonneg_left two_pos.le (by positivity) hpow1
    have hd2 : 2 / lam ^ (B + 1 - j) ≤ 2 / lam ^ (L / 2) :=
      div_le_div_of_nonneg_left two_pos.le (by positivity) hpow2
    have hTj :
        (gaussConvDen α A : ℝ) / (gaussConvDen α (j + 1) : ℝ) +
          (gaussConvDen α j : ℝ) / (gaussConvDen α (B + 1) : ℝ) ≤
        4 / lam ^ (L / 2) := by
      change (cfDen b A : ℝ) / (cfDen b (j + 1) : ℝ) +
        (cfDen b j : ℝ) / (cfDen b (B + 1) : ℝ) ≤ 4 / lam ^ (L / 2)
      linarith [show 2 / lam ^ (L / 2) + 2 / lam ^ (L / 2) = 4 / lam ^ (L / 2) by ring]
    have hthr :
        S * ((gaussConvDen α A : ℝ) / (gaussConvDen α (j + 1) : ℝ) +
            (gaussConvDen α j : ℝ) / (gaussConvDen α (B + 1) : ℝ)) ≤ 1 := by
      have hpow_pos : 0 < lam ^ (L / 2) := by positivity
      calc S * ((gaussConvDen α A : ℝ) / (gaussConvDen α (j + 1) : ℝ) +
              (gaussConvDen α j : ℝ) / (gaussConvDen α (B + 1) : ℝ))
          ≤ S * (4 / lam ^ (L / 2)) := mul_le_mul_of_nonneg_left hTj (by positivity)
        _ = (4 * S) / lam ^ (L / 2) := by ring
        _ ≤ lam ^ (L / 2) / lam ^ (L / 2) :=
            div_le_div_of_nonneg_right hnot_lt (le_of_lt hpow_pos)
        _ = 1 := div_self (ne_of_gt hpow_pos)
    have hpl := coprime_zero_run_carry_phase_locking_and_hyperbolic_collapse
      hirr β hp₁ hp₂ hcop hAj hjB hthr hz₁_Icc hz₂_Icc
    dsimp only at hpl
    have hQj_ge_N0 : N₀ ≤ gaussConvDen α j :=
      le_trans (le_trans hAN₀ hAj) (cfDen_ge_index_cs hb j)
    have hη_le := hlb (gaussConvDen α j) hQj_ge_N0 (cfDen_pos_cs hb j).1
    have hη_lt_inv : η₀ < 1 / ((max p₁ p₂ : ℝ) * S) :=
      lt_of_le_of_lt hη_le (lt_of_lt_of_le hpl.2.2.2 hpl.2.2.1)
    have hmax_pos : (0 : ℝ) < (max p₁ p₂ : ℝ) := by
      exact_mod_cast le_trans hp₁ (le_max_left p₁ p₂)
    have hlt1 := (lt_div_iff₀ (mul_pos hmax_pos (by linarith : 0 < S))).mp hη_lt_inv
    have hmax_le_S : (max p₁ p₂ : ℝ) ≤ S := by
      dsimp [S]
      have h1 : (p₁ : ℝ) ≤ (p₁ : ℝ) + (p₂ : ℝ) := by linarith
      have h2 : (p₂ : ℝ) ≤ (p₁ : ℝ) + (p₂ : ℝ) := by linarith
      exact max_le h1 h2
    have hsq_le : (max p₁ p₂ : ℝ) ^ 2 ≤ (max p₁ p₂ : ℝ) * S := by
      calc (max p₁ p₂ : ℝ) ^ 2 = (max p₁ p₂ : ℝ) * (max p₁ p₂ : ℝ) := sq _
        _ ≤ (max p₁ p₂ : ℝ) * S := mul_le_mul_of_nonneg_left hmax_le_S (by positivity)
    have hge1 : 1 ≤ η₀ * ((max p₁ p₂ : ℝ) * S) :=
      le_trans hfloor (mul_le_mul_of_nonneg_left hsq_le (le_of_lt hη₀))
    linarith
  -- Step 2: Deduce `lam ^ L < 16 * (c + 1) * S ^ 2`
  have hlamL_lt : lam ^ L < 16 * ((c : ℝ) + 1) * S ^ 2 := by
    have hsq_lt : (lam ^ (L / 2)) ^ 2 < (4 * S) ^ 2 :=
      pow_lt_pow_left₀ hsuper (by positivity) (by norm_num)
    have h2div : L ≤ 2 * (L / 2) + 1 := by omega
    calc lam ^ L
        ≤ lam ^ (2 * (L / 2) + 1) := pow_le_pow_right₀ (le_of_lt hlam_gt1) h2div
      _ = lam * (lam ^ (L / 2)) ^ 2 := by rw [pow_succ, mul_comm, pow_mul']
      _ < ((c : ℝ) + 1) * (4 * S) ^ 2 := by
          have h1 : lam * (lam ^ (L / 2)) ^ 2 < lam * (4 * S) ^ 2 :=
            mul_lt_mul_of_pos_left hsq_lt hlam_pos
          have h2 : lam * (4 * S) ^ 2 < ((c : ℝ) + 1) * (4 * S) ^ 2 :=
            mul_lt_mul_of_pos_right hlam_lt_c1 (by positivity)
          exact lt_trans h1 h2
      _ = 16 * ((c : ℝ) + 1) * S ^ 2 := by ring
  -- Step 3: Split on `2704 * (c + 1)^2 * S^2 ≤ lam^(2 * L)`
  by_cases hregime : 2704 * ((c : ℝ) + 1) ^ 2 * S ^ 2 ≤ lam ^ (2 * L)
  · let X_t : ℝ := 2704 * ((c : ℝ) + 1) * S ^ 2 / lam ^ L
    have hlamL_pos : 0 < lam ^ L := by positivity
    have hXt_gt169 : 169 < X_t := by
      dsimp [X_t]
      rw [lt_div_iff₀ hlamL_pos]
      calc 169 * lam ^ L < 169 * (16 * ((c : ℝ) + 1) * S ^ 2) :=
            mul_lt_mul_of_pos_left hlamL_lt (by norm_num)
        _ = 2704 * ((c : ℝ) + 1) * S ^ 2 := by ring
    have hXt_lt_Lm1 : X_t < lam ^ (L - 1) := by
      dsimp [X_t]
      rw [div_lt_iff₀ hlamL_pos]
      have hpow_split : lam ^ (2 * L) = lam ^ (L - 1) * lam * lam ^ L := by
        rw [← pow_succ, show L - 1 + 1 = L by omega, ← pow_add, show L + L = 2 * L by omega]
      have h1 : ((c : ℝ) + 1) * (2704 * ((c : ℝ) + 1) * S ^ 2) ≤
          lam * (lam ^ (L - 1) * lam ^ L) := by
        calc ((c : ℝ) + 1) * (2704 * ((c : ℝ) + 1) * S ^ 2)
            = 2704 * ((c : ℝ) + 1) ^ 2 * S ^ 2 := by ring
          _ ≤ lam ^ (2 * L) := hregime
          _ = lam * (lam ^ (L - 1) * lam ^ L) := by rw [hpow_split]; ring
      have h2 : lam * (lam ^ (L - 1) * lam ^ L) <
          ((c : ℝ) + 1) * (lam ^ (L - 1) * lam ^ L) :=
        mul_lt_mul_of_pos_right hlam_lt_c1 (by positivity)
      exact lt_of_mul_lt_mul_left (lt_of_le_of_lt h1 h2)
        (by positivity : (0 : ℝ) ≤ (c : ℝ) + 1)
    have hex_w : ∃ w : ℕ, 1 ≤ w ∧ X_t < lam ^ w := ⟨L - 1, by omega, hXt_lt_Lm1⟩
    let W : ℕ := Nat.find hex_w
    have hW_spec : 1 ≤ W ∧ X_t < lam ^ W := Nat.find_spec hex_w
    have hW_le_Lm1 : W ≤ L - 1 := Nat.find_min' hex_w ⟨by omega, hXt_lt_Lm1⟩
    have hlamW_gt169 : 169 < lam ^ W := lt_trans hXt_gt169 hW_spec.2
    have hlamW_le : lam ^ W ≤ 2704 * ((c : ℝ) + 1) ^ 2 * S ^ 2 / lam ^ L := by
      have heq_rhs : 2704 * ((c : ℝ) + 1) ^ 2 * S ^ 2 / lam ^ L = ((c : ℝ) + 1) * X_t := by
        dsimp [X_t]; ring
      rw [heq_rhs]
      by_cases hW1 : W = 1
      · rw [hW1, pow_one]
        calc lam ≤ (c : ℝ) + 1 := le_of_lt hlam_lt_c1
          _ = ((c : ℝ) + 1) * 1 := by ring
          _ ≤ ((c : ℝ) + 1) * X_t :=
              mul_le_mul_of_nonneg_left (by linarith [hXt_gt169]) (by positivity)
      · have hWm1_pos : 1 ≤ W - 1 := by omega
        have hWm1_lt : W - 1 < W := by omega
        have hnot_min := Nat.find_min hex_w hWm1_lt
        have hle_Xt : lam ^ (W - 1) ≤ X_t := by
          by_contra hgt
          push Not at hgt
          exact hnot_min ⟨hWm1_pos, hgt⟩
        calc lam ^ W = lam * lam ^ (W - 1) := by
              conv_lhs => rw [show W = (W - 1) + 1 by omega]
              rw [pow_succ, mul_comm]
          _ ≤ ((c : ℝ) + 1) * X_t :=
              mul_le_mul (le_of_lt hlam_lt_c1) hle_Xt (by positivity) (by positivity)
    -- Center sub-window `[u, u + W - 1] ⊆ [A, B]`
    let u : ℕ := A + (L - W) / 2
    have hAu : A ≤ u := Nat.le_add_right A _
    have hUB : u + W - 1 ≤ B := by dsimp [u, B]; omega
    have huA_le : u - A ≤ (B + 1) - (u + W) := by dsimp [u, B]; omega
    have hQu_rat : (cfDen b A : ℝ) / (cfDen b u : ℝ) ≤ 2 / lam ^ (u - A) :=
      hrat_down A u hAu
    have hQB_rat : (cfDen b (u + W) : ℝ) / (cfDen b (B + 1) : ℝ) ≤ 2 / lam ^ (u - A) := by
      have h1 := hrat_down (u + W) (B + 1) (by omega)
      have h2 : lam ^ (u - A) ≤ lam ^ ((B + 1) - (u + W)) :=
        pow_le_pow_right₀ (le_of_lt hlam_gt1) huA_le
      exact le_trans h1 (div_le_div_of_nonneg_left two_pos.le (by positivity) h2)
    have hQuW_rat : (cfDen b (u + W) : ℝ) / (cfDen b u : ℝ) ≤ 2 * lam ^ W := by
      have h1 := hrat_up u (u + W) (by omega)
      rwa [Nat.add_sub_cancel_left] at h1
    -- Lower bound `(c + 1) * (lam ^ (u - A))^2 ≥ lam ^ (L - W)`
    have huA_sq : lam ^ (L - W) ≤ ((c : ℝ) + 1) * (lam ^ (u - A)) ^ 2 := by
      have h2div : L - W ≤ 2 * (u - A) + 1 := by dsimp [u]; omega
      calc lam ^ (L - W)
          ≤ lam ^ (2 * (u - A) + 1) := pow_le_pow_right₀ (le_of_lt hlam_gt1) h2div
        _ = lam * (lam ^ (u - A)) ^ 2 := by rw [pow_succ, mul_comm, pow_mul']
        _ ≤ ((c : ℝ) + 1) * (lam ^ (u - A)) ^ 2 :=
            mul_le_mul_of_nonneg_right (le_of_lt hlam_lt_c1) (by positivity)
    -- Verify pigeonhole threshold `2 * S * (2 Q_A / Q_u + Q_{u+W} / Q_{B+1}) + 1 < Q'(W)`
    have hpig :
        2 * S * (2 * (cfDen b A : ℝ) / (cfDen b u : ℝ) +
            (cfDen b (u + W) : ℝ) / (cfDen b (B + 1) : ℝ)) + 1 <
          (cfDen (cfShift b u) W : ℝ) := by
      have hshift_eq : cfShift b u = fun _ => c := by
        funext n; dsimp [cfShift, b]; rw [hconst]
      have hQW_ge : lam ^ W / 2 ≤ (cfDen (cfShift b u) W : ℝ) := by
        rw [hshift_eq]; exact (cfDen_const_metallic_geometric_sandwich hc W).1
      have hsum_le :
          2 * (cfDen b A : ℝ) / (cfDen b u : ℝ) +
              (cfDen b (u + W) : ℝ) / (cfDen b (B + 1) : ℝ) ≤
            6 / lam ^ (u - A) := by
        have h2Qu : 2 * (cfDen b A : ℝ) / (cfDen b u : ℝ) ≤ 4 / lam ^ (u - A) := by
          have := mul_le_mul_of_nonneg_left hQu_rat two_pos.le
          linarith [show 2 * ((cfDen b A : ℝ) / (cfDen b u : ℝ)) =
              2 * (cfDen b A : ℝ) / (cfDen b u : ℝ) by ring,
            show 2 * (2 / lam ^ (u - A)) = 4 / lam ^ (u - A) by ring]
        linarith [show 4 / lam ^ (u - A) + 2 / lam ^ (u - A) =
          6 / lam ^ (u - A) by ring]
      have h48_lt : 48 * S < lam ^ W * lam ^ (u - A) := by
        have hXt_mul : 2704 * ((c : ℝ) + 1) * S ^ 2 < lam ^ W * lam ^ L :=
          (div_lt_iff₀ hlamL_pos).mp hW_spec.2
        have hL_split : lam ^ L = lam ^ W * lam ^ (L - W) := by
          rw [← pow_add, show W + (L - W) = L by omega]
        have h2304_lt : ((c : ℝ) + 1) * (48 * S) ^ 2 < 2704 * ((c : ℝ) + 1) * S ^ 2 := by
          have h400 : 0 < 400 * ((c : ℝ) + 1) * S ^ 2 := by positivity
          linarith [show 2704 * ((c : ℝ) + 1) * S ^ 2 - ((c : ℝ) + 1) * (48 * S) ^ 2 =
            400 * ((c : ℝ) + 1) * S ^ 2 by ring]
        have hsq_prod :
            ((c : ℝ) + 1) * (48 * S) ^ 2 <
              ((c : ℝ) + 1) * (lam ^ W * lam ^ (u - A)) ^ 2 := by
          calc ((c : ℝ) + 1) * (48 * S) ^ 2
              < 2704 * ((c : ℝ) + 1) * S ^ 2 := h2304_lt
            _ < lam ^ W * lam ^ L := hXt_mul
            _ = (lam ^ W) ^ 2 * lam ^ (L - W) := by rw [hL_split]; ring
            _ ≤ (lam ^ W) ^ 2 * (((c : ℝ) + 1) * (lam ^ (u - A)) ^ 2) :=
                mul_le_mul_of_nonneg_left huA_sq (by positivity)
            _ = ((c : ℝ) + 1) * (lam ^ W * lam ^ (u - A)) ^ 2 := by ring
        have hsq_lt : (48 * S) ^ 2 < (lam ^ W * lam ^ (u - A)) ^ 2 :=
          lt_of_mul_lt_mul_left hsq_prod (by positivity : (0 : ℝ) ≤ (c : ℝ) + 1)
        have hpos_rhs : 0 ≤ lam ^ W * lam ^ (u - A) := by positivity
        by_contra hge
        push Not at hge
        have hrev : (lam ^ W * lam ^ (u - A)) ^ 2 ≤ (48 * S) ^ 2 :=
          pow_le_pow_left₀ hpos_rhs hge 2
        linarith
      have hpos_uA : 0 < lam ^ (u - A) := by positivity
      have h12_lt : 2 * S * (6 / lam ^ (u - A)) < lam ^ W / 4 := by
        rw [show 2 * S * (6 / lam ^ (u - A)) = 12 * S / lam ^ (u - A) by ring,
          div_lt_div_iff₀ hpos_uA (by norm_num : (0 : ℝ) < 4)]
        linarith
      have hterm_lt :
          2 * S * (2 * (cfDen b A : ℝ) / (cfDen b u : ℝ) +
              (cfDen b (u + W) : ℝ) / (cfDen b (B + 1) : ℝ)) <
            lam ^ W / 4 :=
        lt_of_le_of_lt (mul_le_mul_of_nonneg_left hsum_le (by positivity)) h12_lt
      linarith
    -- Apply `universal_coprime_defect_carry_cancellation_zero_run_bound`
    obtain ⟨q, hq_ge_Qu, _, _, _, hprod_q⟩ :=
      universal_coprime_defect_carry_cancellation_zero_run_bound
        hirr β hp₁ hp₂ hcop hA1 hAu hW_spec.1 hUB hpig hz₁_Icc hz₂_Icc
    have hq_ge_A : A ≤ q := le_trans (le_trans hAu (cfDen_ge_index_cs hb u)) hq_ge_Qu
    have hq_ge1 : 1 ≤ q := le_trans hA1 hq_ge_A
    have hη_le := hlb q (le_trans hAN₀ hq_ge_A) hq_ge1
    have hη_lt96 : η₀ < 96 * lam ^ W / lam ^ (u - A) := by
      have h1 : 12 * (cfDen b (u + W) : ℝ) / (cfDen b u : ℝ) ≤ 24 * lam ^ W := by
        have := mul_le_mul_of_nonneg_left hQuW_rat (by norm_num : (0 : ℝ) ≤ 12)
        linarith [show 12 * ((cfDen b (u + W) : ℝ) / (cfDen b u : ℝ)) =
          12 * (cfDen b (u + W) : ℝ) / (cfDen b u : ℝ) by ring]
      have h2 : (cfDen b A : ℝ) / (cfDen b u : ℝ) +
          (cfDen b (u + W) : ℝ) / (cfDen b (B + 1) : ℝ) ≤ 4 / lam ^ (u - A) := by
        linarith [show 2 / lam ^ (u - A) + 2 / lam ^ (u - A) = 4 / lam ^ (u - A) by ring]
      have hmul_le :
          (12 * (cfDen b (u + W) : ℝ) / (cfDen b u : ℝ)) *
              ((cfDen b A : ℝ) / (cfDen b u : ℝ) +
                (cfDen b (u + W) : ℝ) / (cfDen b (B + 1) : ℝ)) ≤
            (24 * lam ^ W) * (4 / lam ^ (u - A)) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
      calc η₀ < (12 * (cfDen b (u + W) : ℝ) / (cfDen b u : ℝ)) *
              ((cfDen b A : ℝ) / (cfDen b u : ℝ) +
                (cfDen b (u + W) : ℝ) / (cfDen b (B + 1) : ℝ)) :=
            lt_of_le_of_lt hη_le hprod_q
        _ ≤ (24 * lam ^ W) * (4 / lam ^ (u - A)) := hmul_le
        _ = 96 * lam ^ W / lam ^ (u - A) := by ring
    -- Bound `(96 * lam ^ W / lam ^ (u - A))^2 ≤ (13498368 * (c + 1)^4 * S^3 / lam^(2 * L))^2`
    have h96_le :
        96 * lam ^ W / lam ^ (u - A) ≤
          13498368 * ((c : ℝ) + 1) ^ 4 * S ^ 3 / lam ^ (2 * L) := by
      have hpos_uA : 0 < lam ^ (u - A) := by positivity
      have hpos_2L : 0 < lam ^ (2 * L) := by positivity
      have hL_split : lam ^ L = lam ^ W * lam ^ (L - W) := by
        rw [← pow_add, show W + (L - W) = L by omega]
      have h2L_eq : (lam ^ (2 * L)) ^ 2 = (lam ^ L) ^ 3 * lam ^ L := by
        rw [← pow_mul, show 2 * L * 2 = 3 * L + L by omega, pow_add, pow_mul']
      have hden_ge : lam ^ L ≤ ((c : ℝ) + 1) * (lam ^ W * (lam ^ (u - A)) ^ 2) := by
        calc lam ^ L = lam ^ W * lam ^ (L - W) := hL_split
          _ ≤ lam ^ W * (((c : ℝ) + 1) * (lam ^ (u - A)) ^ 2) :=
              mul_le_mul_of_nonneg_left huA_sq (by positivity)
          _ = ((c : ℝ) + 1) * (lam ^ W * (lam ^ (u - A)) ^ 2) := by ring
      have hW3_le :
          (lam ^ W) ^ 3 * (lam ^ L) ^ 3 ≤
            (2704 * ((c : ℝ) + 1) ^ 2 * S ^ 2) ^ 3 := by
        have hw1 : lam ^ W * lam ^ L ≤ 2704 * ((c : ℝ) + 1) ^ 2 * S ^ 2 :=
          (le_div_iff₀ hlamL_pos).mp hlamW_le
        calc (lam ^ W) ^ 3 * (lam ^ L) ^ 3
            = (lam ^ W * lam ^ L) ^ 3 := by ring
          _ ≤ (2704 * ((c : ℝ) + 1) ^ 2 * S ^ 2) ^ 3 :=
              pow_le_pow_left₀ (by positivity) hw1 3
      have hsq_cross :
          (96 * lam ^ W * lam ^ (2 * L)) ^ 2 ≤
            (13498368 * ((c : ℝ) + 1) ^ 4 * S ^ 3 * lam ^ (u - A)) ^ 2 := by
        have hc7_le_c8 : ((c : ℝ) + 1) ^ 7 ≤ ((c : ℝ) + 1) ^ 8 := by
          have : (1 : ℝ) ≤ (c : ℝ) + 1 := by linarith
          calc ((c : ℝ) + 1) ^ 7 = ((c : ℝ) + 1) ^ 7 * 1 := by ring
            _ ≤ ((c : ℝ) + 1) ^ 7 * ((c : ℝ) + 1) :=
                mul_le_mul_of_nonneg_left this (by positivity)
            _ = ((c : ℝ) + 1) ^ 8 := by ring
        calc (96 * lam ^ W * lam ^ (2 * L)) ^ 2
            = 9216 * ((lam ^ W) ^ 2 * ((lam ^ L) ^ 3 * lam ^ L)) := by
                rw [mul_pow, h2L_eq]; ring
          _ ≤ 9216 * ((lam ^ W) ^ 2 * ((lam ^ L) ^ 3 * (((c : ℝ) + 1) * (lam ^ W * (lam ^ (u - A)) ^ 2)))) := by
                have := mul_le_mul_of_nonneg_left hden_ge
                  (by positivity : 0 ≤ 9216 * (lam ^ W) ^ 2 * (lam ^ L) ^ 3)
                linarith
          _ = 9216 * ((c : ℝ) + 1) * (lam ^ (u - A)) ^ 2 * ((lam ^ W) ^ 3 * (lam ^ L) ^ 3) := by ring
          _ ≤ 9216 * ((c : ℝ) + 1) * (lam ^ (u - A)) ^ 2 * (2704 * ((c : ℝ) + 1) ^ 2 * S ^ 2) ^ 3 :=
                mul_le_mul_of_nonneg_left hW3_le (by positivity)
          _ = (13498368 : ℝ) ^ 2 * ((c : ℝ) + 1) ^ 7 * (S ^ 3) ^ 2 * (lam ^ (u - A)) ^ 2 := by ring
          _ ≤ (13498368 : ℝ) ^ 2 * ((c : ℝ) + 1) ^ 8 * (S ^ 3) ^ 2 * (lam ^ (u - A)) ^ 2 := by
                have := mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hc7_le_c8 (by positivity : (0 : ℝ) ≤ 13498368 ^ 2))
                  (by positivity : 0 ≤ (S ^ 3) ^ 2 * (lam ^ (u - A)) ^ 2)
                linarith
          _ = (13498368 * ((c : ℝ) + 1) ^ 4 * S ^ 3 * lam ^ (u - A)) ^ 2 := by ring
      rw [div_le_div_iff₀ hpos_uA hpos_2L]
      have hnn_r : 0 ≤ 13498368 * ((c : ℝ) + 1) ^ 4 * S ^ 3 * lam ^ (u - A) := by positivity
      by_contra hgt
      push Not at hgt
      have hrev := pow_lt_pow_left₀ hgt hnn_r (by norm_num : 2 ≠ 0)
      linarith
    have hη_lt_div := lt_of_lt_of_le hη_lt96 h96_le
    have hpos_2L : 0 < lam ^ (2 * L) := by positivity
    exact (lt_div_iff₀ hpos_2L).mp hη_lt_div
  · -- `lam ^ (2 * L) < 2704 * (c + 1)^2 * S^2`
    push Not at hregime
    have hc1_pow : ((c : ℝ) + 1) ^ 2 ≤ ((c : ℝ) + 1) ^ 4 :=
      pow_le_pow_right₀ (by linarith [hc1_ge2]) (by omega)
    have hS_pow : S ^ 2 ≤ S ^ 3 :=
      pow_le_pow_right₀ (by linarith [hS_ge2]) (by omega)
    have hpos_2L : 0 < lam ^ (2 * L) := by positivity
    calc η₀ * lam ^ (2 * L)
        < 1 * lam ^ (2 * L) := mul_lt_mul_of_pos_right hη_lt1 hpos_2L
      _ < 2704 * ((c : ℝ) + 1) ^ 2 * S ^ 2 := by linarith
      _ ≤ 2704 * ((c : ℝ) + 1) ^ 4 * S ^ 3 := by
          have h1 : 2704 * ((c : ℝ) + 1) ^ 2 * S ^ 2 ≤ 2704 * ((c : ℝ) + 1) ^ 4 * S ^ 2 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hc1_pow (by norm_num)) (by positivity)
          have h2 : 2704 * ((c : ℝ) + 1) ^ 4 * S ^ 2 ≤ 2704 * ((c : ℝ) + 1) ^ 4 * S ^ 3 :=
            mul_le_mul_of_nonneg_left hS_pow (by positivity)
          exact le_trans h1 h2
      _ ≤ 13498368 * ((c : ℝ) + 1) ^ 4 * S ^ 3 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) (by positivity)

/-- **Unconditional Sub-`2/3` Metallic Coprime Zero-Run Coincidence Littlewood Criterion**:
for **every** metallic irrational `α ∈ ℝ \ ℚ` (`gaussPQ (fract α) = fun _ => c`, `c ≥ 1`,
`λ_c = metallicRoot c` — including `√2`, `(1 + √5) / 2`, and every `√(a² + 1)`) and `β ∈ ℝ`, if
for every `δ > 0` and `N₀ : ℕ` there exist coprime multipliers `p₁, p₂ ≥ 1`, start index
`A ≥ max 1 N₀`, and window length `L ≥ 2` such that `(p₁ + p₂)³ < δ · λ_c^{2 L}` and both
`±p₁ β` and `±p₂ β` have length-`L` base-`α` inhomogeneous Ostrowski zero runs starting at `A`,
then `LittlewoodPair α β` holds unconditionally. -/
theorem littlewoodPair_metallic_of_sub_two_thirds_coprime_zero_runs
    {α β : ℝ} {c : ℕ} (hirr : ∀ r : ℚ, (r : ℝ) ≠ α) (hc : 1 ≤ c)
    (hconst : gaussPQ (Int.fract α) = fun _ => c)
    (hsub : ∀ δ > (0 : ℝ), ∀ N₀ : ℕ,
      ∃ (p₁ p₂ A L : ℕ), 1 ≤ p₁ ∧ 1 ≤ p₂ ∧ Nat.Coprime p₁ p₂ ∧
        1 ≤ A ∧ N₀ ≤ A ∧ 2 ≤ L ∧
        ((p₁ : ℝ) + (p₂ : ℝ)) ^ 3 < δ * metallicRoot c ^ (2 * L) ∧
        ((∀ j < L, inhomOstrowskiDigitReal α ((p₁ : ℝ) * β) (A + j) = 0) ∨
          (∀ j < L, inhomOstrowskiDigitReal α (-((p₁ : ℝ) * β)) (A + j) = 0)) ∧
        ((∀ j < L, inhomOstrowskiDigitReal α ((p₂ : ℝ) * β) (A + j) = 0) ∨
          (∀ j < L, inhomOstrowskiDigitReal α (-((p₂ : ℝ) * β)) (A + j) = 0))) :
    LittlewoodPair α β := by
  by_contra hnot
  dsimp [LittlewoodPair] at hnot
  push Not at hnot
  obtain ⟨η₀, hη₀, N₀, hlb⟩ := hnot
  let lam := metallicRoot c
  obtain ⟨hlam_gt1, _⟩ := metallicRoot_bounds_cs hc
  have hlam_pos : 0 < lam := lt_trans zero_lt_one hlam_gt1
  have hη_lt1 : η₀ < 1 := convergent_eta_lt_one_cs hirr hlb
  obtain ⟨K_thr, _, hK_gt⟩ := exists_pow_gt_of_one_lt_cs hlam_gt1 (8 / η₀)
  let L_thr : ℕ := 2 * K_thr + 2
  let δ : ℝ := min (η₀ / (13498368 * ((c : ℝ) + 1) ^ 4)) (8 / lam ^ (2 * L_thr))
  have hδ_pos : 0 < δ := by
    dsimp [δ]
    exact lt_min (by positivity) (by positivity)
  obtain ⟨p₁, p₂, A, L, hp₁, hp₂, hcop, hA1, hAN₀, hL2, hS3_lt, hz₁, hz₂⟩ :=
    hsub δ hδ_pos N₀
  by_cases hfloor : 1 ≤ η₀ * (max p₁ p₂ : ℝ) ^ 2
  · have hceil := metallic_two_thirds_coprime_zero_run_ceiling_of_lower_bound
      hirr hc hconst hη₀ hlb hp₁ hp₂ hcop hA1 hAN₀ hL2 hfloor hz₁ hz₂
    have hδ_le : δ ≤ η₀ / (13498368 * ((c : ℝ) + 1) ^ 4) := min_le_left _ _
    have hc1_pos : 0 < 13498368 * ((c : ℝ) + 1) ^ 4 := by positivity
    have h1 : 13498368 * ((c : ℝ) + 1) ^ 4 * ((p₁ : ℝ) + (p₂ : ℝ)) ^ 3 <
        13498368 * ((c : ℝ) + 1) ^ 4 * (δ * lam ^ (2 * L)) :=
      mul_lt_mul_of_pos_left hS3_lt hc1_pos
    have h2 : 13498368 * ((c : ℝ) + 1) ^ 4 * (δ * lam ^ (2 * L)) ≤ η₀ * lam ^ (2 * L) := by
      calc 13498368 * ((c : ℝ) + 1) ^ 4 * (δ * lam ^ (2 * L))
          ≤ 13498368 * ((c : ℝ) + 1) ^ 4 *
              ((η₀ / (13498368 * ((c : ℝ) + 1) ^ 4)) * lam ^ (2 * L)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hδ_le (by positivity)) (le_of_lt hc1_pos)
        _ = η₀ * lam ^ (2 * L) := by field_simp [ne_of_gt hc1_pos]
    linarith
  · -- Sub-floor case `η₀ * max(p₁, p₂)^2 < 1`: `δ` forces `L > L_thr`, triggering Phase 27!
    push Not at hfloor
    let S : ℝ := (p₁ : ℝ) + (p₂ : ℝ)
    have hp1_r : (1 : ℝ) ≤ (p₁ : ℝ) := by exact_mod_cast hp₁
    have hp2_r : (1 : ℝ) ≤ (p₂ : ℝ) := by exact_mod_cast hp₂
    have hS_ge2 : 2 ≤ S := by dsimp [S]; linarith
    have h8_le_S3 : 8 ≤ S ^ 3 := by
      calc (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
        _ ≤ S ^ 3 := pow_le_pow_left₀ two_pos.le hS_ge2 3
    have hδ_le2 : δ ≤ 8 / lam ^ (2 * L_thr) := min_le_right _ _
    have h8_lt : 8 < (8 / lam ^ (2 * L_thr)) * lam ^ (2 * L) :=
      lt_of_le_of_lt h8_le_S3
        (lt_of_lt_of_le hS3_lt (mul_le_mul_of_nonneg_right hδ_le2 (by positivity)))
    have hpow_lt : lam ^ (2 * L_thr) < lam ^ (2 * L) := by
      have hpos_t : 0 < lam ^ (2 * L_thr) := by positivity
      have h1 := (lt_div_iff₀ hpos_t).mp (by
        calc (1 : ℝ) < ((8 / lam ^ (2 * L_thr)) * lam ^ (2 * L)) / 8 := by linarith
          _ = lam ^ (2 * L) / lam ^ (2 * L_thr) := by ring)
      linarith
    have hL_gt : L_thr < L := by
      by_contra hle
      push Not at hle
      have := pow_le_pow_right₀ (le_of_lt hlam_gt1) (by omega : 2 * L ≤ 2 * L_thr)
      linarith
    have hK_le_L2 : K_thr ≤ L / 2 := by dsimp [L_thr] at hL_gt; omega
    have h8eta_lt : 8 / η₀ < lam ^ (L / 2) :=
      lt_of_lt_of_le hK_gt (pow_le_pow_right₀ (le_of_lt hlam_gt1) hK_le_L2)
    have hmax_ge1 : (1 : ℝ) ≤ (max p₁ p₂ : ℝ) := by
      exact_mod_cast le_trans hp₁ (le_max_left p₁ p₂)
    have hmax_le_sq : (max p₁ p₂ : ℝ) ≤ (max p₁ p₂ : ℝ) ^ 2 := by nlinarith
    have hmax_lt_inv : (max p₁ p₂ : ℝ) < 1 / η₀ := by
      rw [lt_div_iff₀ hη₀]
      have := mul_le_mul_of_nonneg_left hmax_le_sq (le_of_lt hη₀)
      linarith
    have hS_le_2max : S ≤ 2 * (max p₁ p₂ : ℝ) := by
      dsimp [S]
      have h1 : (p₁ : ℝ) ≤ (max p₁ p₂ : ℝ) := by exact_mod_cast le_max_left p₁ p₂
      have h2 : (p₂ : ℝ) ≤ (max p₁ p₂ : ℝ) := by exact_mod_cast le_max_right p₁ p₂
      linarith
    have h4S_lt : 4 * S < lam ^ (L / 2) := by
      calc 4 * S ≤ 8 * (max p₁ p₂ : ℝ) := by linarith
        _ < 8 * (1 / η₀) := mul_lt_mul_of_pos_left hmax_lt_inv (by norm_num)
        _ = 8 / η₀ := by ring
        _ < lam ^ (L / 2) := h8eta_lt
    -- Now Phase 27 collapses at `j = A + L / 2`
    let b := gaussPQ (Int.fract α)
    have hb : ∀ n, 1 ≤ b n := by dsimp [b]; rw [hconst]; intro _; exact hc
    let B : ℕ := A + L - 1
    let j : ℕ := A + L / 2
    have hAj : A ≤ j := Nat.le_add_right A (L / 2)
    have hjB : j ≤ B := by dsimp [j, B]; omega
    have hrat_down :
        ∀ a d : ℕ, a ≤ d → (cfDen b a : ℝ) / (cfDen b d : ℝ) ≤ 2 / lam ^ (d - a) := by
      intro a d had
      have hQd_pos : (0 : ℝ) < (cfDen b d : ℝ) := (cfDen_pos_cs hb d).2
      have hpow_pos : (0 : ℝ) < lam ^ (d - a) := by positivity
      rw [div_le_div_iff₀ hQd_pos hpow_pos]
      have hsa : (cfDen b a : ℝ) ≤ lam ^ a := by
        dsimp [b]; rw [hconst]; exact (cfDen_const_metallic_geometric_sandwich hc a).2
      have hsd : lam ^ d / 2 ≤ (cfDen b d : ℝ) := by
        dsimp [b]; rw [hconst]; exact (cfDen_const_metallic_geometric_sandwich hc d).1
      have hpow_eq : lam ^ a * lam ^ (d - a) = lam ^ d := by
        rw [← pow_add, Nat.add_sub_of_le had]
      calc (cfDen b a : ℝ) * lam ^ (d - a)
          ≤ lam ^ a * lam ^ (d - a) := mul_le_mul_of_nonneg_right hsa (by positivity)
        _ = 2 * (lam ^ d / 2) := by rw [hpow_eq]; ring
        _ ≤ 2 * (cfDen b d : ℝ) := mul_le_mul_of_nonneg_left hsd two_pos.le
    have hTj :
        (gaussConvDen α A : ℝ) / (gaussConvDen α (j + 1) : ℝ) +
          (gaussConvDen α j : ℝ) / (gaussConvDen α (B + 1) : ℝ) ≤
        4 / lam ^ (L / 2) := by
      have hr1 := hrat_down A (j + 1) (by omega)
      have hr2 := hrat_down j (B + 1) (by omega)
      have hd1 : 2 / lam ^ (j + 1 - A) ≤ 2 / lam ^ (L / 2) :=
        div_le_div_of_nonneg_left two_pos.le (by positivity)
          (pow_le_pow_right₀ (le_of_lt hlam_gt1) (by dsimp [j]; omega))
      have hd2 : 2 / lam ^ (B + 1 - j) ≤ 2 / lam ^ (L / 2) :=
        div_le_div_of_nonneg_left two_pos.le (by positivity)
          (pow_le_pow_right₀ (le_of_lt hlam_gt1) (by dsimp [j, B]; omega))
      change (cfDen b A : ℝ) / (cfDen b (j + 1) : ℝ) +
        (cfDen b j : ℝ) / (cfDen b (B + 1) : ℝ) ≤ 4 / lam ^ (L / 2)
      linarith [show 2 / lam ^ (L / 2) + 2 / lam ^ (L / 2) = 4 / lam ^ (L / 2) by ring]
    have hthr :
        S * ((gaussConvDen α A : ℝ) / (gaussConvDen α (j + 1) : ℝ) +
            (gaussConvDen α j : ℝ) / (gaussConvDen α (B + 1) : ℝ)) ≤ 1 := by
      have hpow_pos : 0 < lam ^ (L / 2) := by positivity
      calc S * ((gaussConvDen α A : ℝ) / (gaussConvDen α (j + 1) : ℝ) +
              (gaussConvDen α j : ℝ) / (gaussConvDen α (B + 1) : ℝ))
          ≤ S * (4 / lam ^ (L / 2)) := mul_le_mul_of_nonneg_left hTj (by positivity)
        _ = (4 * S) / lam ^ (L / 2) := by ring
        _ ≤ lam ^ (L / 2) / lam ^ (L / 2) :=
            div_le_div_of_nonneg_right (le_of_lt h4S_lt) (le_of_lt hpow_pos)
        _ = 1 := div_self (ne_of_gt hpow_pos)
    have hz₁_Icc :
        (∀ k ∈ Finset.Icc A B, inhomOstrowskiDigitReal α ((p₁ : ℝ) * β) k = 0) ∨
          (∀ k ∈ Finset.Icc A B, inhomOstrowskiDigitReal α (-((p₁ : ℝ) * β)) k = 0) := by
      rcases hz₁ with h1 | h2
      · refine Or.inl (fun k hk => ?_)
        rw [Finset.mem_Icc] at hk; rw [show k = A + (k - A) by omega]; exact h1 (k - A) (by omega)
      · refine Or.inr (fun k hk => ?_)
        rw [Finset.mem_Icc] at hk; rw [show k = A + (k - A) by omega]; exact h2 (k - A) (by omega)
    have hz₂_Icc :
        (∀ k ∈ Finset.Icc A B, inhomOstrowskiDigitReal α ((p₂ : ℝ) * β) k = 0) ∨
          (∀ k ∈ Finset.Icc A B, inhomOstrowskiDigitReal α (-((p₂ : ℝ) * β)) k = 0) := by
      rcases hz₂ with h1 | h2
      · refine Or.inl (fun k hk => ?_)
        rw [Finset.mem_Icc] at hk; rw [show k = A + (k - A) by omega]; exact h1 (k - A) (by omega)
      · refine Or.inr (fun k hk => ?_)
        rw [Finset.mem_Icc] at hk; rw [show k = A + (k - A) by omega]; exact h2 (k - A) (by omega)
    have hpl := coprime_zero_run_carry_phase_locking_and_hyperbolic_collapse
      hirr β hp₁ hp₂ hcop hAj hjB hthr hz₁_Icc hz₂_Icc
    dsimp only at hpl
    have hQj_ge_N0 : N₀ ≤ gaussConvDen α j :=
      le_trans (le_trans hAN₀ hAj) (cfDen_ge_index_cs hb j)
    have hη_le := hlb (gaussConvDen α j) hQj_ge_N0 (cfDen_pos_cs hb j).1
    have hprod_lt :
        (gaussConvDen α j : ℝ) * nearestIntDist ((gaussConvDen α j : ℝ) * α) *
          nearestIntDist ((gaussConvDen α j : ℝ) * β) <
        4 / lam ^ (L / 2) := by
      calc (gaussConvDen α j : ℝ) * nearestIntDist ((gaussConvDen α j : ℝ) * α) *
              nearestIntDist ((gaussConvDen α j : ℝ) * β)
          < ((gaussConvDen α A : ℝ) / (gaussConvDen α (j + 1) : ℝ) +
              (gaussConvDen α j : ℝ) / (gaussConvDen α (B + 1) : ℝ)) / (max p₁ p₂ : ℝ) := hpl.2.2.2
        _ ≤ (4 / lam ^ (L / 2)) / 1 :=
            div_le_div₀ (by positivity) hTj zero_lt_one hmax_ge1
        _ = 4 / lam ^ (L / 2) := div_one _
    have h4_lt : 4 / lam ^ (L / 2) < η₀ / 2 := by
      have hpow_pos : 0 < lam ^ (L / 2) := by positivity
      rw [div_lt_div_iff₀ hpow_pos two_pos]
      have h1 := (div_lt_iff₀ hη₀).mp h8eta_lt
      linarith
    linarith

/-- **Super-Quadratic `2 L / 3` Consecutive `(2 + √3)^r` Pell-Unit Criterion for `(√2, √3)`**:
extending Phase 26's `(2 + √3)^{3 r} < δ (1 + √2)^L` (`r ≪ L / 3`) and Phase 27's
`8 (2 + √3)^{r + 1} ≤ (1 + √2)^{L / 2}` (`r ≪ L / 2`) up to **`r ≪ 2 L / 3`**, if for every
`δ > 0` and `N₀ : ℕ` there exist `r ≥ 1`, `A ≥ max 1 N₀`, and `L ≥ 2` such that
`(2 + √3)^{3 (r + 1)} < δ · (1 + √2)^{2 L}` and `±(2 + √3)^r`, `±(2 + √3)^{r + 1}` both have
length-`L` base-`√2` inhomogeneous Ostrowski zero runs starting at `A`, then
`LittlewoodPair (Real.sqrt 2) (Real.sqrt 3)` holds unconditionally! -/
theorem sqrt2_sqrt3_pell3_two_thirds_consecutive_zero_run_criterion
    (hsub : ∀ δ > (0 : ℝ), ∀ N₀ : ℕ,
      ∃ (r A L : ℕ), 1 ≤ r ∧ 1 ≤ A ∧ N₀ ≤ A ∧ 2 ≤ L ∧
        (2 + Real.sqrt 3) ^ (3 * (r + 1)) < δ * (1 + Real.sqrt 2) ^ (2 * L) ∧
        ((∀ j < L,
            inhomOstrowskiDigitReal (Real.sqrt 2) ((2 + Real.sqrt 3) ^ r) (A + j) = 0) ∨
          (∀ j < L,
            inhomOstrowskiDigitReal (Real.sqrt 2) (-((2 + Real.sqrt 3) ^ r)) (A + j) = 0)) ∧
        ((∀ j < L,
            inhomOstrowskiDigitReal (Real.sqrt 2) ((2 + Real.sqrt 3) ^ (r + 1)) (A + j) = 0) ∨
          (∀ j < L,
            inhomOstrowskiDigitReal (Real.sqrt 2) (-((2 + Real.sqrt 3) ^ (r + 1))) (A + j) = 0))) :
    LittlewoodPair (Real.sqrt 2) (Real.sqrt 3) := by
  have hirr2 : ∀ q : ℚ, (q : ℝ) ≠ Real.sqrt 2 := sqrt2_irrational_cs
  have hconst2 : gaussPQ (Int.fract (Real.sqrt 2)) = fun _ => 2 := by
    funext n
    have h1 := gaussPQ_fract_sqrt_sq_add_one (a := 1) le_rfl n
    norm_num at h1; exact h1
  have hroot2 : metallicRoot 2 = 1 + Real.sqrt 2 := by
    dsimp [metallicRoot]
    have h8 : (2 : ℝ) ^ 2 + 4 = (2 : ℝ) ^ 2 * 2 := by norm_num
    rw [h8, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]; ring
  apply littlewoodPair_metallic_of_sub_two_thirds_coprime_zero_runs hirr2 (by norm_num) hconst2
  intro δ hδ N₀
  obtain ⟨r, A, L, hr1, hA1, hAN₀, hL2, hpow_lt, hz_r, hz_r1⟩ := hsub δ hδ N₀
  let b₂ := gaussPQ (Int.fract (Real.sqrt 2))
  have hpell : (2 : ℤ) ^ 2 - (3 : ℤ) * (1 : ℤ) ^ 2 = 1 := by norm_num
  have hiso_r := pellUnitOrbit_ostrowski_digit_isomorphism (by norm_num) (by norm_num) hpell b₂ r
  have hiso_r1 := pellUnitOrbit_ostrowski_digit_isomorphism (by norm_num) (by norm_num) hpell b₂ (r + 1)
  dsimp only at hiso_r hiso_r1
  let Y_r : ℕ := (pellUnitCoord 2 1 3 r).2
  let Y_r1 : ℕ := (pellUnitCoord 2 1 3 (r + 1)).2
  have hYr_pos : 1 ≤ Y_r := hiso_r.1.2.2.2.1 hr1
  have hYr1_pos : 1 ≤ Y_r1 := hiso_r1.1.2.2.2.1 (by omega)
  have hcop : Nat.Coprime Y_r Y_r1 := hiso_r.1.2.2.2.2.2 rfl
  have hε_eq : ((2 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) * Real.sqrt ((3 : ℕ) : ℝ) = 2 + Real.sqrt 3 := by
    push_cast; ring
  have hsqrt3_eq : Real.sqrt ((3 : ℕ) : ℝ) = Real.sqrt 3 := by norm_num
  have hsqrt3_gt1 : (1 : ℝ) < Real.sqrt 3 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by norm_num]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hY_sum_lt : (Y_r : ℝ) + (Y_r1 : ℝ) < (2 + Real.sqrt 3) ^ (r + 1) := by
    have heq0 := hiso_r.1.1
    have heq1 := hiso_r1.1.1
    rw [hε_eq, hsqrt3_eq] at heq0 heq1
    have hX0_pos : (1 : ℝ) ≤ ((pellUnitCoord 2 1 3 r).1 : ℝ) := by
      exact_mod_cast hiso_r.1.2.2.1
    have hX1_pos : (1 : ℝ) ≤ ((pellUnitCoord 2 1 3 (r + 1)).1 : ℝ) := by
      exact_mod_cast hiso_r1.1.2.2.1
    have hYr_lt : (Y_r : ℝ) * Real.sqrt 3 < (2 + Real.sqrt 3) ^ r := by
      dsimp [Y_r]; linarith
    have hYr1_lt : (Y_r1 : ℝ) * Real.sqrt 3 < (2 + Real.sqrt 3) ^ (r + 1) := by
      dsimp [Y_r1]; linarith
    have hmul_s3 :
        ((Y_r : ℝ) + (Y_r1 : ℝ)) * Real.sqrt 3 <
          (2 + Real.sqrt 3) ^ (r + 1) * Real.sqrt 3 := by
      have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
      have hpow_pos : (0 : ℝ) < (2 + Real.sqrt 3) ^ r := by positivity
      calc ((Y_r : ℝ) + (Y_r1 : ℝ)) * Real.sqrt 3
          < (2 + Real.sqrt 3) ^ r + (2 + Real.sqrt 3) ^ (r + 1) := by linarith
        _ = (2 + Real.sqrt 3) ^ r * (3 + Real.sqrt 3) := by rw [pow_succ]; ring
        _ < (2 + Real.sqrt 3) ^ r * ((2 + Real.sqrt 3) * Real.sqrt 3) := by
            apply mul_lt_mul_of_pos_left _ hpow_pos
            nlinarith [hsq3, hsqrt3_gt1]
        _ = (2 + Real.sqrt 3) ^ (r + 1) * Real.sqrt 3 := by rw [pow_succ]; ring
    exact lt_of_mul_lt_mul_right hmul_s3 (by positivity : (0 : ℝ) ≤ Real.sqrt 3)
  have hcube_lt :
      ((Y_r : ℝ) + (Y_r1 : ℝ)) ^ 3 < δ * metallicRoot 2 ^ (2 * L) := by
    rw [hroot2]
    rw [show 3 * (r + 1) = (r + 1) * 3 by omega, pow_mul] at hpow_lt
    exact lt_trans (pow_lt_pow_left₀ hY_sum_lt (by positivity) (by norm_num)) hpow_lt
  have hz_Y0 :
      (∀ j < L, inhomOstrowskiDigitReal (Real.sqrt 2) ((Y_r : ℝ) * Real.sqrt 3) (A + j) = 0) ∨
        (∀ j < L, inhomOstrowskiDigitReal (Real.sqrt 2) (-((Y_r : ℝ) * Real.sqrt 3)) (A + j) = 0) := by
    rcases hz_r with hpos | hneg
    · refine Or.inl (fun j hj => ?_)
      have hd := (hiso_r.2 (A + j)).1
      rw [hε_eq, hsqrt3_eq] at hd
      exact hd.symm.trans (hpos j hj)
    · refine Or.inr (fun j hj => ?_)
      have hd := (hiso_r.2 (A + j)).2.1
      rw [hε_eq, hsqrt3_eq] at hd
      exact hd.symm.trans (hneg j hj)
  have hz_Y1 :
      (∀ j < L, inhomOstrowskiDigitReal (Real.sqrt 2) ((Y_r1 : ℝ) * Real.sqrt 3) (A + j) = 0) ∨
        (∀ j < L, inhomOstrowskiDigitReal (Real.sqrt 2) (-((Y_r1 : ℝ) * Real.sqrt 3)) (A + j) = 0) := by
    rcases hz_r1 with hpos | hneg
    · refine Or.inl (fun j hj => ?_)
      have hd := (hiso_r1.2 (A + j)).1
      rw [hε_eq, hsqrt3_eq] at hd
      exact hd.symm.trans (hpos j hj)
    · refine Or.inr (fun j hj => ?_)
      have hd := (hiso_r1.2 (A + j)).2.1
      rw [hε_eq, hsqrt3_eq] at hd
      exact hd.symm.trans (hneg j hj)
  exact ⟨Y_r, Y_r1, A, L, hYr_pos, hYr1_pos, hcop, hA1, hAN₀, hL2, hcube_lt, hz_Y0, hz_Y1⟩

/-- **Super-Quadratic `2 L / 3` Disjoint Prime Zero-Run Cesàro Packing on `(√2, √3)`**:
extending Phase 28's `(1 + √2)^{L / 2}` prime packing horizon up to **`(1 + √2)^{2 L / 3}`**,
under any putative uniform lower bound
`∀ q ≥ N₀, 1 ≤ q → η₀ ≤ q ‖q √2‖ ‖q √3‖` (`η₀ > 0`, `1 ≤ N₀`, `2 ≤ L`), for **every** finite
set of primes `P_primes : Finset ℕ` satisfying `1 ≤ η₀ p²` and
`8746942464 · p³ ≤ η₀ · (1 + √2)^{2 L}`, the length-`L` zero-run start sets `Z_L(p) ⊆ [N₀, M)`
are **100% pairwise disjoint** and obey `∑_{p ∈ P_primes} |Z_L(p)| ≤ M - N₀`! -/
theorem sqrt2_sqrt3_superquadratic_two_thirds_prime_cesaro_packing
    {η₀ : ℝ} {N₀ L M : ℕ} (hη₀ : 0 < η₀) (hN₀1 : 1 ≤ N₀) (hL2 : 2 ≤ L)
    (hlb : ∀ q : ℕ, N₀ ≤ q → 1 ≤ q →
      η₀ ≤ (q : ℝ) * nearestIntDist ((q : ℝ) * Real.sqrt 2) *
        nearestIntDist ((q : ℝ) * Real.sqrt 3))
    (_hNM : N₀ ≤ M)
    (P_primes : Finset ℕ)
    (hprime : ∀ p ∈ P_primes, Nat.Prime p)
    (hfloor : ∀ p ∈ P_primes, 1 ≤ η₀ * (p : ℝ) ^ 2)
    (hcap : ∀ p ∈ P_primes, 8746942464 * (p : ℝ) ^ 3 ≤ η₀ * (1 + Real.sqrt 2) ^ (2 * L)) :
    let Z : ℕ → Finset ℕ := fun p =>
      (Finset.Ico N₀ M).filter (fun m =>
        (∀ j < L, inhomOstrowskiDigitReal (Real.sqrt 2) ((p : ℝ) * Real.sqrt 3) (m + j) = 0) ∨
          (∀ j < L, inhomOstrowskiDigitReal (Real.sqrt 2) (-((p : ℝ) * Real.sqrt 3)) (m + j) = 0))
    (∀ p₁ ∈ P_primes, ∀ p₂ ∈ P_primes, p₁ ≠ p₂ → Disjoint (Z p₁) (Z p₂)) ∧
      (∑ p ∈ P_primes, (Z p).card) ≤ M - N₀ := by
  intro Z
  have hirr2 : ∀ q : ℚ, (q : ℝ) ≠ Real.sqrt 2 := sqrt2_irrational_cs
  have hconst2 : gaussPQ (Int.fract (Real.sqrt 2)) = fun _ => 2 := by
    funext n
    have h1 := gaussPQ_fract_sqrt_sq_add_one (a := 1) le_rfl n
    norm_num at h1; exact h1
  have hroot2 : metallicRoot 2 = 1 + Real.sqrt 2 := by
    dsimp [metallicRoot]
    have h8 : (2 : ℝ) ^ 2 + 4 = (2 : ℝ) ^ 2 * 2 := by norm_num
    rw [h8, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]; ring
  have hdisj : ∀ p₁ ∈ P_primes, ∀ p₂ ∈ P_primes, p₁ ≠ p₂ → Disjoint (Z p₁) (Z p₂) := by
    intro p₁ hp₁ p₂ hp₂ hne
    rw [Finset.disjoint_left]
    intro m hm₁ hm₂
    dsimp [Z] at hm₁ hm₂
    rw [Finset.mem_filter] at hm₁ hm₂
    have hm_ge : N₀ ≤ m := (Finset.mem_Ico.mp hm₁.1).1
    have hm1 : 1 ≤ m := le_trans hN₀1 hm_ge
    have hp₁_pos : 1 ≤ p₁ := le_trans (by norm_num) (hprime p₁ hp₁).two_le
    have hp₂_pos : 1 ≤ p₂ := le_trans (by norm_num) (hprime p₂ hp₂).two_le
    have hcop : Nat.Coprime p₁ p₂ :=
      (Nat.coprime_primes (hprime p₁ hp₁) (hprime p₂ hp₂)).mpr hne
    have hf_max : 1 ≤ η₀ * (max p₁ p₂ : ℝ) ^ 2 := by
      have hp1_le : (p₁ : ℝ) ≤ (max p₁ p₂ : ℝ) := by exact_mod_cast le_max_left p₁ p₂
      have hsq : (p₁ : ℝ) ^ 2 ≤ (max p₁ p₂ : ℝ) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hp1_le 2
      exact le_trans (hfloor p₁ hp₁) (mul_le_mul_of_nonneg_left hsq (le_of_lt hη₀))
    have hceil := metallic_two_thirds_coprime_zero_run_ceiling_of_lower_bound
      hirr2 (by norm_num) hconst2 hη₀ hlb hp₁_pos hp₂_pos hcop hm1 hm_ge hL2 hf_max hm₁.2 hm₂.2
    rw [hroot2] at hceil
    rcases max_choice p₁ p₂ with hmax1 | hmax2
    · have hp2_le : (p₂ : ℝ) ≤ (p₁ : ℝ) := by
        have : p₂ ≤ max p₁ p₂ := le_max_right p₁ p₂
        rw [hmax1] at this; exact_mod_cast this
      have hsum_cube : ((p₁ : ℝ) + (p₂ : ℝ)) ^ 3 ≤ 8 * (p₁ : ℝ) ^ 3 := by
        have : (0 : ℝ) ≤ (p₁ : ℝ) := Nat.cast_nonneg _
        have : (0 : ℝ) ≤ (p₂ : ℝ) := Nat.cast_nonneg _
        have hle : (p₁ : ℝ) + (p₂ : ℝ) ≤ 2 * (p₁ : ℝ) := by linarith
        calc ((p₁ : ℝ) + (p₂ : ℝ)) ^ 3 ≤ (2 * (p₁ : ℝ)) ^ 3 :=
              pow_le_pow_left₀ (by positivity) hle 3
          _ = 8 * (p₁ : ℝ) ^ 3 := by ring
      have hc1 := hcap p₁ hp₁
      norm_num at hceil
      linarith
    · have hp1_le : (p₁ : ℝ) ≤ (p₂ : ℝ) := by
        have : p₁ ≤ max p₁ p₂ := le_max_left p₁ p₂
        rw [hmax2] at this; exact_mod_cast this
      have hsum_cube : ((p₁ : ℝ) + (p₂ : ℝ)) ^ 3 ≤ 8 * (p₂ : ℝ) ^ 3 := by
        have : (0 : ℝ) ≤ (p₁ : ℝ) := Nat.cast_nonneg _
        have : (0 : ℝ) ≤ (p₂ : ℝ) := Nat.cast_nonneg _
        have hle : (p₁ : ℝ) + (p₂ : ℝ) ≤ 2 * (p₂ : ℝ) := by linarith
        calc ((p₁ : ℝ) + (p₂ : ℝ)) ^ 3 ≤ (2 * (p₂ : ℝ)) ^ 3 :=
              pow_le_pow_left₀ (by positivity) hle 3
          _ = 8 * (p₂ : ℝ) ^ 3 := by ring
      have hc2 := hcap p₂ hp₂
      norm_num at hceil
      linarith
  refine ⟨hdisj, ?_⟩
  have hbiUnion_sub : P_primes.biUnion Z ⊆ Finset.Ico N₀ M := by
    intro m hm
    rw [Finset.mem_biUnion] at hm
    obtain ⟨p, _, hmp⟩ := hm
    exact (Finset.mem_filter.mp hmp).1
  calc (∑ p ∈ P_primes, (Z p).card)
      = (P_primes.biUnion Z).card :=
        (Finset.card_biUnion (fun p₁ hp₁ p₂ hp₂ hne => hdisj p₁ hp₁ p₂ hp₂ hne)).symm
    _ ≤ (Finset.Ico N₀ M).card := Finset.card_le_card hbiUnion_sub
    _ = M - N₀ := Nat.card_Ico N₀ M

/-- **Amplified `(Δ + 1)`-Multiplicity Left-Maximal Shift-Overlap Cesàro Packing Theorem**:
for any pair `(α, β)` and any multiplier family `P_set : Finset ℕ` whose length-`L` (`L ≥ 1`)
zero-run start sets `Z_ext(p) ⊆ [N₀, M + Δ)` are pairwise disjoint across `p ∈ P_set`, let
`M_pos(p) ⊆ [N₀, M)` denote the **left-maximal positive-stream excess-length `(L + Δ)` zero-run
starts** (`1 ≤ m`, `d_{m - 1}(p β) ≠ 0`, `∀ j < L + Δ, d_{m + j}(p β) = 0`). Then:
1. every `m ∈ M_pos(p)` carves out an entire shift interval `[m, m + Δ] ⊆ Z_ext(p)` of width
   `Δ + 1`,
2. distinct left-maximal starts `m₁ ≠ m₂` in `M_pos(p)` automatically have disjoint shift
   intervals (`m₁ < m₂ ⟹ m₁ + L + Δ ≤ m₂ ⟹ m₁ + Δ < m₂`, zero external separation needed!),
3. **`(Δ + 1) · ∑_{p ∈ P_set} |M_pos(p)| ≤ ∑_{p ∈ P_set} |Z_ext(p)| ≤ M + Δ - N₀`**! -/
theorem amplified_leftMaximal_shift_overlap_cesaro_packing
    (α β : ℝ) {N₀ M L Δ : ℕ} (hL1 : 1 ≤ L) (P_set : Finset ℕ)
    (hdisj_ext :
      let Z_ext : ℕ → Finset ℕ := fun p =>
        (Finset.Ico N₀ (M + Δ)).filter (fun m =>
          (∀ j < L, inhomOstrowskiDigitReal α ((p : ℝ) * β) (m + j) = 0) ∨
            (∀ j < L, inhomOstrowskiDigitReal α (-((p : ℝ) * β)) (m + j) = 0))
      ∀ p₁ ∈ P_set, ∀ p₂ ∈ P_set, p₁ ≠ p₂ → Disjoint (Z_ext p₁) (Z_ext p₂)) :
    let Z_ext : ℕ → Finset ℕ := fun p =>
      (Finset.Ico N₀ (M + Δ)).filter (fun m =>
        (∀ j < L, inhomOstrowskiDigitReal α ((p : ℝ) * β) (m + j) = 0) ∨
          (∀ j < L, inhomOstrowskiDigitReal α (-((p : ℝ) * β)) (m + j) = 0))
    let M_pos : ℕ → Finset ℕ := fun p =>
      (Finset.Ico N₀ M).filter (fun m =>
        1 ≤ m ∧ inhomOstrowskiDigitReal α ((p : ℝ) * β) (m - 1) ≠ 0 ∧
          ∀ j < L + Δ, inhomOstrowskiDigitReal α ((p : ℝ) * β) (m + j) = 0)
    (∀ p : ℕ, ∀ m ∈ M_pos p, Finset.Icc m (m + Δ) ⊆ Z_ext p) ∧
      (∀ p : ℕ, ∀ m₁ ∈ M_pos p, ∀ m₂ ∈ M_pos p, m₁ ≠ m₂ →
        Disjoint (Finset.Icc m₁ (m₁ + Δ)) (Finset.Icc m₂ (m₂ + Δ))) ∧
      (Δ + 1) * (∑ p ∈ P_set, (M_pos p).card) ≤ M + Δ - N₀ := by
  intro Z_ext M_pos
  have hsub_interval : ∀ p : ℕ, ∀ m ∈ M_pos p, Finset.Icc m (m + Δ) ⊆ Z_ext p := by
    intro p m hm s hs
    dsimp [M_pos] at hm
    rw [Finset.mem_filter, Finset.mem_Ico] at hm
    rw [Finset.mem_Icc] at hs
    dsimp [Z_ext]
    rw [Finset.mem_filter, Finset.mem_Ico]
    refine ⟨⟨by omega, by omega⟩, Or.inl (fun j hj => ?_)⟩
    rw [show s + j = m + ((s - m) + j) by omega]
    exact hm.2.2.2 ((s - m) + j) (by omega)
  have hself_disj :
      ∀ p : ℕ, ∀ m₁ ∈ M_pos p, ∀ m₂ ∈ M_pos p, m₁ ≠ m₂ →
        Disjoint (Finset.Icc m₁ (m₁ + Δ)) (Finset.Icc m₂ (m₂ + Δ)) := by
    intro p m₁ hm₁ m₂ hm₂ hne
    have hsep : ∀ a ∈ M_pos p, ∀ c ∈ M_pos p, a < c → a + L + Δ ≤ c := by
      intro a ha c hc hlt
      dsimp [M_pos] at ha hc
      rw [Finset.mem_filter] at ha hc
      by_contra hnot_le
      have hlt_run : (c - 1) - a < L + Δ := by omega
      have hz := ha.2.2.2 ((c - 1) - a) hlt_run
      rw [show a + ((c - 1) - a) = c - 1 by omega] at hz
      exact hc.2.2.1 hz
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rw [Finset.mem_Icc] at hx₁ hx₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := hsep m₁ hm₁ m₂ hm₂ hlt; omega
    · have := hsep m₂ hm₂ m₁ hm₁ hgt; omega
  refine ⟨hsub_interval, hself_disj, ?_⟩
  have hcard_per_p : ∀ p : ℕ, (Δ + 1) * (M_pos p).card ≤ (Z_ext p).card := by
    intro p
    have hbi_sub : (M_pos p).biUnion (fun m => Finset.Icc m (m + Δ)) ⊆ Z_ext p := by
      intro s hs
      rw [Finset.mem_biUnion] at hs
      obtain ⟨m, hm, hms⟩ := hs
      exact hsub_interval p m hm hms
    have hbi_card :
        ((M_pos p).biUnion (fun m => Finset.Icc m (m + Δ))).card =
          (Δ + 1) * (M_pos p).card := by
      rw [Finset.card_biUnion (fun m₁ hm₁ m₂ hm₂ hne => hself_disj p m₁ hm₁ m₂ hm₂ hne)]
      have hconst_card : ∀ m ∈ M_pos p, (Finset.Icc m (m + Δ)).card = Δ + 1 := by
        intro m _
        rw [Nat.card_Icc]; omega
      rw [Finset.sum_const_nat hconst_card, mul_comm]
    rw [← hbi_card]
    exact Finset.card_le_card hbi_sub
  have hZ_sum_le : (∑ p ∈ P_set, (Z_ext p).card) ≤ M + Δ - N₀ := by
    have hbi_sub : P_set.biUnion Z_ext ⊆ Finset.Ico N₀ (M + Δ) := by
      intro s hs
      rw [Finset.mem_biUnion] at hs
      obtain ⟨p, _, hsp⟩ := hs
      exact (Finset.mem_filter.mp hsp).1
    calc (∑ p ∈ P_set, (Z_ext p).card)
        = (P_set.biUnion Z_ext).card :=
          (Finset.card_biUnion (fun p₁ hp₁ p₂ hp₂ hne => hdisj_ext p₁ hp₁ p₂ hp₂ hne)).symm
      _ ≤ (Finset.Ico N₀ (M + Δ)).card := Finset.card_le_card hbi_sub
      _ = M + Δ - N₀ := Nat.card_Ico N₀ (M + Δ)
  calc (Δ + 1) * (∑ p ∈ P_set, (M_pos p).card)
      = ∑ p ∈ P_set, (Δ + 1) * (M_pos p).card := Finset.mul_sum _ _ _
    _ ≤ ∑ p ∈ P_set, (Z_ext p).card := Finset.sum_le_sum (fun p _ => hcard_per_p p)
    _ ≤ M + Δ - N₀ := hZ_sum_le

/-! ## Section 4: Three-Multiplier Full-Horizon (`P ≪ λ^L`) Wronskian Carry & Convergent Syzygy Theorem -/

private lemma homogeneous_carry_eq_zero_of_two_consecutive (b : ℕ → ℕ) (δ : ℕ → ℤ)
    {A M B : ℕ} (hA : 1 ≤ A) (hAM : A ≤ M) (hMB : M + 1 ≤ B)
    (hhom : ∀ k ∈ Finset.Icc A B, δ (k + 1) + (b k : ℤ) * δ k - δ (k - 1) = 0)
    (h0 : δ M = 0) (h1 : δ (M + 1) = 0) :
    ∀ k ∈ Finset.Icc (A - 1) (B + 1), δ k = 0 := by
  have hfwd : ∀ t : ℕ, t ≤ B - M → δ (M + t) = 0 ∧ δ (M + t + 1) = 0 := by
    intro t
    induction t with
    | zero => intro _; simpa using ⟨h0, h1⟩
    | succ s ih =>
        intro hs
        obtain ⟨hd0, hd1⟩ := ih (by omega)
        have hmem : M + s + 1 ∈ Finset.Icc A B := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have heq := hhom (M + s + 1) hmem
        rw [show M + s + 1 - 1 = M + s by omega, hd0, hd1] at heq
        refine ⟨by simpa [Nat.add_assoc] using hd1, ?_⟩
        rw [show M + (s + 1) + 1 = M + s + 1 + 1 by omega]
        linarith
  have hbwd : ∀ t : ℕ, t ≤ M - (A - 1) → δ (M - t) = 0 ∧ δ (M - t + 1) = 0 := by
    intro t
    induction t with
    | zero => intro _; simpa using ⟨h0, h1⟩
    | succ s ih =>
        intro hs
        obtain ⟨hd0, hd1⟩ := ih (by omega)
        have hmem : M - s ∈ Finset.Icc A B := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have heq := hhom (M - s) hmem
        rw [hd0, hd1] at heq
        refine ⟨?_, ?_⟩
        · rw [show M - (s + 1) = M - s - 1 by omega]
          linarith
        · rw [show M - (s + 1) + 1 = M - s by omega]
          exact hd0
  intro k hk
  rw [Finset.mem_Icc] at hk
  by_cases hle : k ≤ M
  · have h := (hbwd (M - k) (by omega)).1
    rwa [show M - (M - k) = k by omega] at h
  · have h := (hfwd (k - 1 - M) (by omega)).2
    rwa [show M + (k - 1 - M) + 1 = k by omega] at h

/-- **Universal `Bad(ℝ)`-Free Three-Multiplier Full-Horizon (`P ≪ λ^L`) Wronskian Syzygy Theorem**:
for **every** partial-quotient sequence `b : ℕ → ℕ` (`∀ n, 1 ≤ b n`, **zero `Bad(ℝ)` hypothesis**),
every `β ∈ ℝ`, every **three** multipliers `p₁, p₂, p₃ ≥ 1` (no coprimality required!), and every
window `1 ≤ A ≤ M`, `M + 1 ≤ B` on which `±p₁ β`, `±p₂ β`, and `±p₃ β` all have zero base-`b`
inhomogeneous Ostrowski digits, setting
`T_M = Q_A / Q_{M + 1} + Q_M / Q_{B + 1}` and `T_{M + 1} = Q_A / Q_{M + 2} + Q_{M + 1} / Q_{B + 1}`:
whenever **`432 · max(p₁, p₂, p₃) · T_M · T_{M + 1} ≤ 1`**, there exist active carry streams
`γ₁, γ₂, γ₃ : ℕ → ℤ`, sign choices `s₁, s₂, s₃ ∈ {±1}`, active targets `γ'₁, γ'₂, γ'₃`, and an
explicit polynomial-height **nonzero** integer syzygy `u = (u₁, u₂, u₃) ∈ ℤ³ \ {0}` satisfying:
1. `max(|u₁|, |u₂|, |u₃|) ≤ max(1, ⌈1 / (3 T_M)⌉, ⌈1 / (3 T_{M + 1})⌉)`,
2. `u₁ p₁ + u₂ p₂ + u₃ p₃ = 0` (exact multiplier orthogonality),
3. `∀ k ∈ [A - 1, B + 1], u₁ γ₁(k) + u₂ γ₂(k) + u₃ γ₃(k) = 0` (global carry annihilation across
   the entire zero window and both boundaries),
4. `u₁ s₁ q_A(γ'₁) + u₂ s₂ q_A(γ'₂) + u₃ s₃ q_A(γ'₃) = 0` and
   `u₁ s₁ z_{B + 1}(γ'₁) + u₂ s₂ z_{B + 1}(γ'₂) + u₃ s₃ z_{B + 1}(γ'₃) = 0` (exact Wronskian
   syzygy of the inhomogeneous Ostrowski prefix convergents and future remainders!). -/
theorem three_multiplier_full_horizon_wronskian_syzygy {b : ℕ → ℕ} (hb : ∀ n, 1 ≤ b n)
    (β : ℝ) {p₁ p₂ p₃ A M B : ℕ}
    (hp₁ : 1 ≤ p₁) (_hp₂ : 1 ≤ p₂) (_hp₃ : 1 ≤ p₃)
    (hA : 1 ≤ A) (hAM : A ≤ M) (hMB : M + 1 ≤ B)
    (hthr :
      432 * (max p₁ (max p₂ p₃) : ℝ) *
        ((cfDen b A : ℝ) / (cfDen b (M + 1) : ℝ) + (cfDen b M : ℝ) / (cfDen b (B + 1) : ℝ)) *
        ((cfDen b A : ℝ) / (cfDen b (M + 2) : ℝ) + (cfDen b (M + 1) : ℝ) / (cfDen b (B + 1) : ℝ)) ≤ 1)
    (hzero₁ :
      (∀ k ∈ Finset.Icc A B, inhomOstrowskiDigit b ((p₁ : ℝ) * β) k = 0) ∨
        (∀ k ∈ Finset.Icc A B, inhomOstrowskiDigit b (-((p₁ : ℝ) * β)) k = 0))
    (hzero₂ :
      (∀ k ∈ Finset.Icc A B, inhomOstrowskiDigit b ((p₂ : ℝ) * β) k = 0) ∨
        (∀ k ∈ Finset.Icc A B, inhomOstrowskiDigit b (-((p₂ : ℝ) * β)) k = 0))
    (hzero₃ :
      (∀ k ∈ Finset.Icc A B, inhomOstrowskiDigit b ((p₃ : ℝ) * β) k = 0) ∨
        (∀ k ∈ Finset.Icc A B, inhomOstrowskiDigit b (-((p₃ : ℝ) * β)) k = 0)) :
    let T_M : ℝ := (cfDen b A : ℝ) / (cfDen b (M + 1) : ℝ) + (cfDen b M : ℝ) / (cfDen b (B + 1) : ℝ)
    let T_M1 : ℝ :=
      (cfDen b A : ℝ) / (cfDen b (M + 2) : ℝ) + (cfDen b (M + 1) : ℝ) / (cfDen b (B + 1) : ℝ)
    let R_bd : ℕ := max 1 (max (Nat.ceil (1 / (3 * T_M))) (Nat.ceil (1 / (3 * T_M1))))
    ∃ (γ₁ γ₂ γ₃ : ℕ → ℤ) (s₁ s₂ s₃ : ℤ) (γ'₁ γ'₂ γ'₃ : ℝ) (u₁ u₂ u₃ : ℤ),
      |s₁| = 1 ∧ |s₂| = 1 ∧ |s₃| = 1 ∧
      (∀ k : ℕ,
        (γ₁ k : ℝ) = (p₁ : ℝ) * inhomOstrowskiTwoSidedErr b β k +
            (s₁ : ℝ) * inhomOstrowskiTwoSidedErr b γ'₁ k ∧
          (γ₂ k : ℝ) = (p₂ : ℝ) * inhomOstrowskiTwoSidedErr b β k +
            (s₂ : ℝ) * inhomOstrowskiTwoSidedErr b γ'₂ k ∧
          (γ₃ k : ℝ) = (p₃ : ℝ) * inhomOstrowskiTwoSidedErr b β k +
            (s₃ : ℝ) * inhomOstrowskiTwoSidedErr b γ'₃ k) ∧
      (u₁ ≠ 0 ∨ u₂ ≠ 0 ∨ u₃ ≠ 0) ∧
      max |u₁| (max |u₂| |u₃|) ≤ (R_bd : ℤ) ∧
      u₁ * (p₁ : ℤ) + u₂ * (p₂ : ℤ) + u₃ * (p₃ : ℤ) = 0 ∧
      (∀ k ∈ Finset.Icc (A - 1) (B + 1),
        u₁ * γ₁ k + u₂ * γ₂ k + u₃ * γ₃ k = 0) ∧
      u₁ * s₁ * (inhomOstrowskiConv b γ'₁ A : ℤ) +
          u₂ * s₂ * (inhomOstrowskiConv b γ'₂ A : ℤ) +
          u₃ * s₃ * (inhomOstrowskiConv b γ'₃ A : ℤ) = 0 ∧
      (u₁ : ℝ) * (s₁ : ℝ) * inhomOstrowskiRem b γ'₁ (B + 1) +
          (u₂ : ℝ) * (s₂ : ℝ) * inhomOstrowskiRem b γ'₂ (B + 1) +
          (u₃ : ℝ) * (s₃ : ℝ) * inhomOstrowskiRem b γ'₃ (B + 1) = 0 := by
  intro T_M T_M1 R_bd
  have hAB : A ≤ B := le_trans hAM (le_trans (Nat.le_succ M) hMB)
  obtain ⟨γ₁, s₁, γ'₁, hs₁, _, hcar₁, hreal₁, hz'₁⟩ :=
    active_mulCarry_stream_of_zero_window hb β hA hAB hzero₁
  obtain ⟨γ₂, s₂, γ'₂, hs₂, _, hcar₂, hreal₂, hz'₂⟩ :=
    active_mulCarry_stream_of_zero_window hb β hA hAB hzero₂
  obtain ⟨γ₃, s₃, γ'₃, hs₃, _, hcar₃, hreal₃, hz'₃⟩ :=
    active_mulCarry_stream_of_zero_window hb β hA hAB hzero₃
  -- Interior error bounds `|E_m(γ'_i)| < T_m` at `m = M` and `m = M + 1`
  have herr_lt :
      ∀ (γ' : ℝ), (∀ k ∈ Finset.Icc A B, inhomOstrowskiDigit b γ' k = 0) →
        |inhomOstrowskiTwoSidedErr b γ' M| < T_M ∧
          |inhomOstrowskiTwoSidedErr b γ' (M + 1)| < T_M1 := by
    intro γ' hz'
    have hmode := twoSidedErr_exact_two_mode_of_zero_window hb γ' hAB hz'
    have hqA_lt : (inhomOstrowskiConv b γ' A : ℝ) < (cfDen b A : ℝ) := by
      exact_mod_cast (inhomOstrowskiConv_ostrowskiDigit_eq hb γ' A).1
    have hzB := (inhomOstrowskiDigit_spec hb γ').2.2.2.2 (B + 1) (by omega)
    have hzB_lt : |inhomOstrowskiRem b γ' (B + 1)| < 1 / (cfDen b (B + 1) : ℝ) :=
      lt_of_le_of_lt hzB.1 hzB.2
    have hQA_pos := (cfDen_pos_cs hb A).2
    have hbound_at :
        ∀ m : ℕ, A ≤ m → m ≤ B →
          |inhomOstrowskiTwoSidedErr b γ' m| <
            (cfDen b A : ℝ) / (cfDen b (m + 1) : ℝ) +
              (cfDen b m : ℝ) / (cfDen b (B + 1) : ℝ) := by
      intro m hAm hmB
      rw [hmode m (Finset.mem_Icc.mpr ⟨hAm, hmB⟩)]
      have hDm_pos := (cfAbsErr_pos_and_lt_inv_cs hb m).1
      have hDm_lt := (cfAbsErr_pos_and_lt_inv_cs hb m).2
      have hQm_pos := (cfDen_pos_cs hb m).2
      have htri := abs_sub
        ((inhomOstrowskiConv b γ' A : ℝ) * cfAbsErr b m)
        ((-1 : ℝ) ^ m * (-1 : ℝ) ^ B * (cfDen b m : ℝ) * inhomOstrowskiRem b γ' (B + 1))
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (inhomOstrowskiConv b γ' A)), abs_of_pos hDm_pos,
        abs_mul, abs_mul, abs_mul, abs_pow, abs_pow, abs_neg, abs_one,
        one_pow, one_pow, one_mul, one_mul, abs_of_pos hQm_pos] at htri
      have hb1 : (inhomOstrowskiConv b γ' A : ℝ) * cfAbsErr b m <
          (cfDen b A : ℝ) / (cfDen b (m + 1) : ℝ) := by
        calc (inhomOstrowskiConv b γ' A : ℝ) * cfAbsErr b m
            ≤ (cfDen b A : ℝ) * cfAbsErr b m :=
              mul_le_mul_of_nonneg_right (le_of_lt hqA_lt) (le_of_lt hDm_pos)
          _ < (cfDen b A : ℝ) * (1 / (cfDen b (m + 1) : ℝ)) :=
              mul_lt_mul_of_pos_left hDm_lt hQA_pos
          _ = (cfDen b A : ℝ) / (cfDen b (m + 1) : ℝ) := by ring
      have hb2 : (cfDen b m : ℝ) * |inhomOstrowskiRem b γ' (B + 1)| <
          (cfDen b m : ℝ) / (cfDen b (B + 1) : ℝ) := by
        calc (cfDen b m : ℝ) * |inhomOstrowskiRem b γ' (B + 1)|
            < (cfDen b m : ℝ) * (1 / (cfDen b (B + 1) : ℝ)) :=
              mul_lt_mul_of_pos_left hzB_lt hQm_pos
          _ = (cfDen b m : ℝ) / (cfDen b (B + 1) : ℝ) := by ring
      linarith
    exact ⟨hbound_at M hAM (le_trans (Nat.le_succ M) hMB),
      hbound_at (M + 1) (le_trans hAM (Nat.le_succ M)) hMB⟩
  have hTM_pos : 0 < T_M := by
    have h1 := (cfDen_pos_cs hb A).2
    have h2 := (cfDen_pos_cs hb (M + 1)).2
    have h3 := (cfDen_pos_cs hb M).2
    have h4 := (cfDen_pos_cs hb (B + 1)).2
    dsimp [T_M]; positivity
  have hTM1_pos : 0 < T_M1 := by
    have h1 := (cfDen_pos_cs hb A).2
    have h2 := (cfDen_pos_cs hb (M + 2)).2
    have h3 := (cfDen_pos_cs hb (M + 1)).2
    have h4 := (cfDen_pos_cs hb (B + 1)).2
    dsimp [T_M1]; positivity
  -- Thue–Siegel box pigeonhole on `Box = Fin (R_bd + 1) × Fin (R_bd + 1) × Fin (R_bd + 1)`
  let P : ℕ := max p₁ (max p₂ p₃)
  have hP1 : 1 ≤ P := le_trans hp₁ (le_max_left _ _)
  let K_M : ℕ := Nat.floor (3 * (R_bd : ℝ) * T_M) + 1
  let K_M1 : ℕ := Nat.floor (3 * (R_bd : ℝ) * T_M1) + 1
  let Box := Fin (R_bd + 1) × Fin (R_bd + 1) × Fin (R_bd + 1)
  let H_dot : Box → ℕ := fun v => v.1.val * p₁ + v.2.1.val * p₂ + v.2.2.val * p₃
  let ξ_at : ℕ → Box → ℝ := fun m v =>
    ((v.1.val : ℝ) * (γ₁ m : ℝ) + (v.2.1.val : ℝ) * (γ₂ m : ℝ) + (v.2.2.val : ℝ) * (γ₃ m : ℝ)) -
      (H_dot v : ℝ) * inhomOstrowskiTwoSidedErr b β m
  have hξ_eq :
      ∀ (m : ℕ) (v : Box),
        ξ_at m v =
          (v.1.val : ℝ) * (s₁ : ℝ) * inhomOstrowskiTwoSidedErr b γ'₁ m +
            (v.2.1.val : ℝ) * (s₂ : ℝ) * inhomOstrowskiTwoSidedErr b γ'₂ m +
            (v.2.2.val : ℝ) * (s₃ : ℝ) * inhomOstrowskiTwoSidedErr b γ'₃ m := by
    intro m v
    dsimp [ξ_at, H_dot]
    rw [hreal₁ m, hreal₂ m, hreal₃ m]
    push_cast; ring
  have hξ_bd :
      ∀ v : Box,
        |ξ_at M v| ≤ 3 * (R_bd : ℝ) * T_M ∧ |ξ_at (M + 1) v| ≤ 3 * (R_bd : ℝ) * T_M1 := by
    intro v
    have hv1 : (v.1.val : ℝ) ≤ (R_bd : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp v.1.isLt
    have hv2 : (v.2.1.val : ℝ) ≤ (R_bd : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp v.2.1.isLt
    have hv3 : (v.2.2.val : ℝ) ≤ (R_bd : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp v.2.2.isLt
    have hs1_r : |(s₁ : ℝ)| = 1 := by exact_mod_cast hs₁
    have hs2_r : |(s₂ : ℝ)| = 1 := by exact_mod_cast hs₂
    have hs3_r : |(s₃ : ℝ)| = 1 := by exact_mod_cast hs₃
    have he1 := herr_lt γ'₁ hz'₁
    have he2 := herr_lt γ'₂ hz'₂
    have he3 := herr_lt γ'₃ hz'₃
    have hbound_one :
        ∀ (m : ℕ) (T : ℝ),
          0 < T →
          |inhomOstrowskiTwoSidedErr b γ'₁ m| < T →
          |inhomOstrowskiTwoSidedErr b γ'₂ m| < T →
          |inhomOstrowskiTwoSidedErr b γ'₃ m| < T →
          |ξ_at m v| ≤ 3 * (R_bd : ℝ) * T := by
      intro m T hT_pos h1 h2 h3
      rw [hξ_eq m v]
      have htri1 := abs_add_le
        ((v.1.val : ℝ) * (s₁ : ℝ) * inhomOstrowskiTwoSidedErr b γ'₁ m +
          (v.2.1.val : ℝ) * (s₂ : ℝ) * inhomOstrowskiTwoSidedErr b γ'₂ m)
        ((v.2.2.val : ℝ) * (s₃ : ℝ) * inhomOstrowskiTwoSidedErr b γ'₃ m)
      have htri2 := abs_add_le
        ((v.1.val : ℝ) * (s₁ : ℝ) * inhomOstrowskiTwoSidedErr b γ'₁ m)
        ((v.2.1.val : ℝ) * (s₂ : ℝ) * inhomOstrowskiTwoSidedErr b γ'₂ m)
      rw [abs_mul, abs_mul, hs1_r, mul_one, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) v.1.val)] at htri2
      rw [abs_mul, abs_mul, hs2_r, mul_one, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) v.2.1.val)] at htri2
      rw [abs_mul, abs_mul, hs3_r, mul_one, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) v.2.2.val)] at htri1
      have m1 : (v.1.val : ℝ) * |inhomOstrowskiTwoSidedErr b γ'₁ m| ≤ (R_bd : ℝ) * T :=
        mul_le_mul hv1 (le_of_lt h1) (abs_nonneg _) (Nat.cast_nonneg _)
      have m2 : (v.2.1.val : ℝ) * |inhomOstrowskiTwoSidedErr b γ'₂ m| ≤ (R_bd : ℝ) * T :=
        mul_le_mul hv2 (le_of_lt h2) (abs_nonneg _) (Nat.cast_nonneg _)
      have m3 : (v.2.2.val : ℝ) * |inhomOstrowskiTwoSidedErr b γ'₃ m| ≤ (R_bd : ℝ) * T :=
        mul_le_mul hv3 (le_of_lt h3) (abs_nonneg _) (Nat.cast_nonneg _)
      linarith
    exact ⟨hbound_one M T_M hTM_pos he1.1 he2.1 he3.1,
      hbound_one (M + 1) T_M1 hTM1_pos he1.2 he2.2 he3.2⟩
  have hfloor_in_range :
      ∀ {x B_r : ℝ} {K : ℕ}, 0 ≤ B_r → |x| ≤ B_r → B_r < (K : ℝ) →
        0 ≤ ⌊x⌋ + (K : ℤ) ∧ (⌊x⌋ + (K : ℤ)).toNat < 2 * K := by
    intro x B_r K _ hx hBK
    obtain ⟨hlo, hhi⟩ := abs_le.mp hx
    have hlt_K : ⌊x⌋ < (K : ℤ) := Int.floor_lt.mpr (by exact_mod_cast lt_of_le_of_lt hhi hBK)
    have hge_nK : -(K : ℤ) ≤ ⌊x⌋ := by
      by_contra hlt_n
      push Not at hlt_n
      have hle_z : ⌊x⌋ + 1 ≤ -(K : ℤ) := by omega
      have hlt_x : x < (⌊x⌋ : ℝ) + 1 := Int.lt_floor_add_one x
      have hcast_le : (⌊x⌋ : ℝ) + 1 ≤ -(K : ℝ) := by exact_mod_cast hle_z
      linarith
    omega
  let Bins := Fin (3 * P * R_bd + 1) × Fin (2 * K_M) × Fin (2 * K_M1)
  let pigeonMap : Box → Bins := fun v =>
    (⟨H_dot v, by
        have hv1 : v.1.val ≤ R_bd := Nat.lt_succ_iff.mp v.1.isLt
        have hv2 : v.2.1.val ≤ R_bd := Nat.lt_succ_iff.mp v.2.1.isLt
        have hv3 : v.2.2.val ≤ R_bd := Nat.lt_succ_iff.mp v.2.2.isLt
        have hp1P : p₁ ≤ P := le_max_left _ _
        have hp2P : p₂ ≤ P := le_trans (le_max_left _ _) (le_max_right _ _)
        have hp3P : p₃ ≤ P := le_trans (le_max_right _ _) (le_max_right _ _)
        dsimp [H_dot]
        nlinarith⟩,
      ⟨(⌊ξ_at M v⌋ + (K_M : ℤ)).toNat,
        (hfloor_in_range (by positivity) (hξ_bd v).1
          (by dsimp [K_M]; push_cast; exact Nat.lt_floor_add_one _)).2⟩,
      ⟨(⌊ξ_at (M + 1) v⌋ + (K_M1 : ℤ)).toNat,
        (hfloor_in_range (by positivity) (hξ_bd v).2
          (by dsimp [K_M1]; push_cast; exact Nat.lt_floor_add_one _)).2⟩)
  have hcard_lt : Fintype.card Bins < Fintype.card Box := by
    simp only [Bins, Box, Fintype.card_prod, Fintype.card_fin]
    have hP_r : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP1
    have hR_ge_M : 1 / (3 * T_M) ≤ (R_bd : ℝ) := by
      have h1 : Nat.ceil (1 / (3 * T_M)) ≤ R_bd :=
        le_trans (le_max_left _ _) (le_max_right 1 _)
      exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
    have hR_ge_M1 : 1 / (3 * T_M1) ≤ (R_bd : ℝ) := by
      have h1 : Nat.ceil (1 / (3 * T_M1)) ≤ R_bd :=
        le_trans (le_max_right _ _) (le_max_right 1 _)
      exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
    have h2_le_6M : 2 ≤ 6 * (R_bd : ℝ) * T_M := by
      have := (div_le_iff₀ (by positivity : 0 < 3 * T_M)).mp hR_ge_M
      linarith
    have h2_le_6M1 : 2 ≤ 6 * (R_bd : ℝ) * T_M1 := by
      have := (div_le_iff₀ (by positivity : 0 < 3 * T_M1)).mp hR_ge_M1
      linarith
    have hf1 : ((3 * P * R_bd + 1 : ℕ) : ℝ) < 3 * (P : ℝ) * ((R_bd : ℝ) + 1) := by
      push_cast; linarith
    have hf2 : ((2 * K_M : ℕ) : ℝ) < 12 * ((R_bd : ℝ) + 1) * T_M := by
      have hfl : (Nat.floor (3 * (R_bd : ℝ) * T_M) : ℝ) ≤ 3 * (R_bd : ℝ) * T_M :=
        Nat.floor_le (by positivity)
      dsimp [K_M]; push_cast; linarith
    have hf3 : ((2 * K_M1 : ℕ) : ℝ) < 12 * ((R_bd : ℝ) + 1) * T_M1 := by
      have hfl : (Nat.floor (3 * (R_bd : ℝ) * T_M1) : ℝ) ≤ 3 * (R_bd : ℝ) * T_M1 :=
        Nat.floor_le (by positivity)
      dsimp [K_M1]; push_cast; linarith
    have hprod_r :
        (((3 * P * R_bd + 1) * ((2 * K_M) * (2 * K_M1)) : ℕ) : ℝ) <
          (((R_bd + 1) * ((R_bd + 1) * (R_bd + 1)) : ℕ) : ℝ) := by
      have hm23 :
          ((2 * K_M : ℕ) : ℝ) * ((2 * K_M1 : ℕ) : ℝ) <
            (12 * ((R_bd : ℝ) + 1) * T_M) * (12 * ((R_bd : ℝ) + 1) * T_M1) :=
        mul_lt_mul'' hf2 hf3 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have hm123 :
          ((3 * P * R_bd + 1 : ℕ) : ℝ) * (((2 * K_M : ℕ) : ℝ) * ((2 * K_M1 : ℕ) : ℝ)) <
            (3 * (P : ℝ) * ((R_bd : ℝ) + 1)) *
              ((12 * ((R_bd : ℝ) + 1) * T_M) * (12 * ((R_bd : ℝ) + 1) * T_M1)) :=
        mul_lt_mul'' hf1 hm23 (Nat.cast_nonneg _) (by positivity)
      have hthr_P : 432 * (P : ℝ) * T_M * T_M1 ≤ 1 := by
        dsimp [P, T_M, T_M1]; push_cast; exact_mod_cast hthr
      push_cast at hm123 ⊢
      calc ((3 * (P : ℝ) * (R_bd : ℝ) + 1) * ((2 * (K_M : ℝ)) * (2 * (K_M1 : ℝ))))
          < (3 * (P : ℝ) * ((R_bd : ℝ) + 1)) *
              ((12 * ((R_bd : ℝ) + 1) * T_M) * (12 * ((R_bd : ℝ) + 1) * T_M1)) := hm123
        _ = (432 * (P : ℝ) * T_M * T_M1) * (((R_bd : ℝ) + 1) * (((R_bd : ℝ) + 1) * ((R_bd : ℝ) + 1))) := by
            ring
        _ ≤ 1 * (((R_bd : ℝ) + 1) * (((R_bd : ℝ) + 1) * ((R_bd : ℝ) + 1))) :=
            mul_le_mul_of_nonneg_right hthr_P (by positivity)
        _ = ((R_bd : ℝ) + 1) * (((R_bd : ℝ) + 1) * ((R_bd : ℝ) + 1)) := one_mul _
    exact_mod_cast hprod_r
  obtain ⟨v, w, hvw_ne, hmap_eq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt pigeonMap hcard_lt
  let u₁ : ℤ := (v.1.val : ℤ) - (w.1.val : ℤ)
  let u₂ : ℤ := (v.2.1.val : ℤ) - (w.2.1.val : ℤ)
  let u₃ : ℤ := (v.2.2.val : ℤ) - (w.2.2.val : ℤ)
  have hu_ne : u₁ ≠ 0 ∨ u₂ ≠ 0 ∨ u₃ ≠ 0 := by
    by_contra h0
    push Not at h0
    rcases h0 with ⟨h01, h02, h03⟩
    apply hvw_ne
    refine Prod.ext (Fin.ext (by dsimp [u₁] at h01; omega))
      (Prod.ext (Fin.ext (by dsimp [u₂] at h02; omega))
        (Fin.ext (by dsimp [u₃] at h03; omega)))
  have hu_bd : max |u₁| (max |u₂| |u₃|) ≤ (R_bd : ℤ) := by
    have hv1 := Nat.lt_succ_iff.mp v.1.isLt
    have hw1 := Nat.lt_succ_iff.mp w.1.isLt
    have hv2 := Nat.lt_succ_iff.mp v.2.1.isLt
    have hw2 := Nat.lt_succ_iff.mp w.2.1.isLt
    have hv3 := Nat.lt_succ_iff.mp v.2.2.isLt
    have hw3 := Nat.lt_succ_iff.mp w.2.2.isLt
    refine max_le (abs_le.mpr ⟨by dsimp [u₁]; omega, by dsimp [u₁]; omega⟩)
      (max_le (abs_le.mpr ⟨by dsimp [u₂]; omega, by dsimp [u₂]; omega⟩)
        (abs_le.mpr ⟨by dsimp [u₃]; omega, by dsimp [u₃]; omega⟩))
  have hH_eq : H_dot v = H_dot w := congrArg (fun x => x.1.val) hmap_eq
  have hu_orth : u₁ * (p₁ : ℤ) + u₂ * (p₂ : ℤ) + u₃ * (p₃ : ℤ) = 0 := by
    have hz : (H_dot v : ℤ) = (H_dot w : ℤ) := by exact_mod_cast hH_eq
    dsimp [H_dot, u₁, u₂, u₃] at hz ⊢
    linarith
  -- Extract `δ_u M = 0` and `δ_u (M + 1) = 0` from equal floors
  let δ_u : ℕ → ℤ := fun k => u₁ * γ₁ k + u₂ * γ₂ k + u₃ * γ₃ k
  have hδ_M_zero : δ_u M = 0 := by
    have hbin2 : (pigeonMap v).2.1.val = (pigeonMap w).2.1.val :=
      congrArg (fun x => x.2.1.val) hmap_eq
    dsimp [pigeonMap] at hbin2
    have hnn_v := (hfloor_in_range (K := K_M) (by positivity) (hξ_bd v).1
      (by dsimp [K_M]; push_cast; exact Nat.lt_floor_add_one _)).1
    have hnn_w := (hfloor_in_range (K := K_M) (by positivity) (hξ_bd w).1
      (by dsimp [K_M]; push_cast; exact Nat.lt_floor_add_one _)).1
    have hfl_eq : ⌊ξ_at M v⌋ = ⌊ξ_at M w⌋ := by omega
    have hv_lo : (⌊ξ_at M v⌋ : ℝ) ≤ ξ_at M v := Int.floor_le _
    have hv_hi : ξ_at M v < (⌊ξ_at M v⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    have hw_lo : (⌊ξ_at M w⌋ : ℝ) ≤ ξ_at M w := Int.floor_le _
    have hw_hi : ξ_at M w < (⌊ξ_at M w⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    rw [← hfl_eq] at hw_lo hw_hi
    have hdiff_eq : ξ_at M v - ξ_at M w = (δ_u M : ℝ) := by
      dsimp [ξ_at, δ_u, u₁, u₂, u₃]
      rw [hH_eq]; push_cast; ring
    have habs_lt1 : |(δ_u M : ℝ)| < 1 := by
      rw [← hdiff_eq, abs_lt]; constructor <;> linarith
    have hz_abs : |δ_u M| < 1 := by exact_mod_cast habs_lt1
    obtain ⟨h1, h2⟩ := abs_lt.mp hz_abs
    omega
  have hδ_M1_zero : δ_u (M + 1) = 0 := by
    have hbin3 : (pigeonMap v).2.2.val = (pigeonMap w).2.2.val :=
      congrArg (fun x => x.2.2.val) hmap_eq
    dsimp [pigeonMap] at hbin3
    have hnn_v := (hfloor_in_range (K := K_M1) (by positivity) (hξ_bd v).2
      (by dsimp [K_M1]; push_cast; exact Nat.lt_floor_add_one _)).1
    have hnn_w := (hfloor_in_range (K := K_M1) (by positivity) (hξ_bd w).2
      (by dsimp [K_M1]; push_cast; exact Nat.lt_floor_add_one _)).1
    have hfl_eq : ⌊ξ_at (M + 1) v⌋ = ⌊ξ_at (M + 1) w⌋ := by omega
    have hv_lo : (⌊ξ_at (M + 1) v⌋ : ℝ) ≤ ξ_at (M + 1) v := Int.floor_le _
    have hv_hi : ξ_at (M + 1) v < (⌊ξ_at (M + 1) v⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    have hw_lo : (⌊ξ_at (M + 1) w⌋ : ℝ) ≤ ξ_at (M + 1) w := Int.floor_le _
    have hw_hi : ξ_at (M + 1) w < (⌊ξ_at (M + 1) w⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    rw [← hfl_eq] at hw_lo hw_hi
    have hdiff_eq : ξ_at (M + 1) v - ξ_at (M + 1) w = (δ_u (M + 1) : ℝ) := by
      dsimp [ξ_at, δ_u, u₁, u₂, u₃]
      rw [hH_eq]; push_cast; ring
    have habs_lt1 : |(δ_u (M + 1) : ℝ)| < 1 := by
      rw [← hdiff_eq, abs_lt]; constructor <;> linarith
    have hz_abs : |δ_u (M + 1)| < 1 := by exact_mod_cast habs_lt1
    obtain ⟨h1, h2⟩ := abs_lt.mp hz_abs
    omega
  -- Propagate `δ_u = 0` across `[A - 1, B + 1]`
  have hhom_u : ∀ k ∈ Finset.Icc A B, δ_u (k + 1) + (b k : ℤ) * δ_u k - δ_u (k - 1) = 0 := by
    intro k hk
    have c1 := hcar₁ k hk
    have c2 := hcar₂ k hk
    have c3 := hcar₃ k hk
    have heq :
        δ_u (k + 1) + (b k : ℤ) * δ_u k - δ_u (k - 1) =
          (u₁ * (p₁ : ℤ) + u₂ * (p₂ : ℤ) + u₃ * (p₃ : ℤ)) * (inhomOstrowskiDigit b β k : ℤ) := by
      dsimp [δ_u]
      linear_combination u₁ * c1.symm + u₂ * c2.symm + u₃ * c3.symm
    rw [heq, hu_orth, zero_mul]
  have hall_zero := homogeneous_carry_eq_zero_of_two_consecutive b δ_u hA hAM hMB
    hhom_u hδ_M_zero hδ_M1_zero
  -- Wronskian determinant `Q_{M + 1} D_M + Q_M D_{M + 1} = 1` kills both `C_past_u` and `C_fut_u`
  let C_past_u : ℤ :=
    u₁ * s₁ * (inhomOstrowskiConv b γ'₁ A : ℤ) +
      u₂ * s₂ * (inhomOstrowskiConv b γ'₂ A : ℤ) +
      u₃ * s₃ * (inhomOstrowskiConv b γ'₃ A : ℤ)
  let R_fut_u : ℝ :=
    (u₁ : ℝ) * (s₁ : ℝ) * inhomOstrowskiRem b γ'₁ (B + 1) +
      (u₂ : ℝ) * (s₂ : ℝ) * inhomOstrowskiRem b γ'₂ (B + 1) +
      (u₃ : ℝ) * (s₃ : ℝ) * inhomOstrowskiRem b γ'₃ (B + 1)
  have hmode_u :
      ∀ j ∈ Finset.Icc A B,
        (δ_u j : ℝ) =
          (C_past_u : ℝ) * cfAbsErr b j -
            (-1 : ℝ) ^ j * (-1 : ℝ) ^ B * R_fut_u * (cfDen b j : ℝ) := by
    intro j hj
    have e1 := twoSidedErr_exact_two_mode_of_zero_window hb γ'₁ hAB hz'₁ j hj
    have e2 := twoSidedErr_exact_two_mode_of_zero_window hb γ'₂ hAB hz'₂ j hj
    have e3 := twoSidedErr_exact_two_mode_of_zero_window hb γ'₃ hAB hz'₃ j hj
    have horth_r : (u₁ : ℝ) * (p₁ : ℝ) + (u₂ : ℝ) * (p₂ : ℝ) + (u₃ : ℝ) * (p₃ : ℝ) = 0 := by
      exact_mod_cast hu_orth
    dsimp [δ_u, C_past_u, R_fut_u]
    push_cast
    rw [hreal₁ j, hreal₂ j, hreal₃ j, e1, e2, e3]
    linear_combination inhomOstrowskiTwoSidedErr b β j * horth_r
  have heq_M := hmode_u M (Finset.mem_Icc.mpr ⟨hAM, le_trans (Nat.le_succ M) hMB⟩)
  have heq_M1 := hmode_u (M + 1) (Finset.mem_Icc.mpr ⟨le_trans hAM (Nat.le_succ M), hMB⟩)
  rw [hδ_M_zero, Int.cast_zero] at heq_M
  rw [hδ_M1_zero, Int.cast_zero, pow_succ (-1 : ℝ) M] at heq_M1
  have hdet := cfDen_cfAbsErr_fundamental_det b M
  have hC_past_r_zero : (C_past_u : ℝ) = 0 := by
    have hcomb :
        (C_past_u : ℝ) * ((cfDen b (M + 1) : ℝ) * cfAbsErr b M + (cfDen b M : ℝ) * cfAbsErr b (M + 1)) = 0 := by
      linear_combination -(cfDen b (M + 1) : ℝ) * heq_M - (cfDen b M : ℝ) * heq_M1
    rw [hdet, mul_one] at hcomb
    exact hcomb
  have hC_past_zero : C_past_u = 0 := by exact_mod_cast hC_past_r_zero
  have hR_fut_zero : R_fut_u = 0 := by
    rw [hC_past_r_zero, zero_mul, zero_sub] at heq_M
    have hQM_ne : (cfDen b M : ℝ) ≠ 0 := ne_of_gt (cfDen_pos_cs hb M).2
    have hpowM_ne : (-1 : ℝ) ^ M ≠ 0 := pow_ne_zero M (by norm_num)
    have hpowB_ne : (-1 : ℝ) ^ B ≠ 0 := pow_ne_zero B (by norm_num)
    have hprod_z : (-1 : ℝ) ^ M * (-1 : ℝ) ^ B * R_fut_u * (cfDen b M : ℝ) = 0 := by
      linarith
    rcases mul_eq_zero.mp hprod_z with hleft | hqm
    · rcases mul_eq_zero.mp hleft with hsigns | hrf
      · exfalso; exact mul_ne_zero hpowM_ne hpowB_ne hsigns
      · exact hrf
    · exfalso; exact hQM_ne hqm
  exact ⟨γ₁, γ₂, γ₃, s₁, s₂, s₃, γ'₁, γ'₂, γ'₃, u₁, u₂, u₃,
    hs₁, hs₂, hs₃, fun k => ⟨hreal₁ k, hreal₂ k, hreal₃ k⟩,
    hu_ne, hu_bd, hu_orth, hall_zero, hC_past_zero, hR_fut_zero⟩

/-- **Metallic Full-Horizon (`P ≪ λ_c^L`) Three-Multiplier Wronskian Syzygy Corollary**:
for **every** metallic irrational `α ∈ ℝ \ ℚ` (`gaussPQ (fract α) = fun _ => c`, `c ≥ 1`,
`λ_c = metallicRoot c` — including `√2` at `c = 2`, `φ` at `c = 1`, and `√(a² + 1)` at `c = 2 a`),
every `β ∈ ℝ`, every three multipliers `p₁, p₂, p₃ ≥ 1`, and every window `[A, A + L - 1]`
(`1 ≤ A`, `3 ≤ L`) on which `±p₁ β`, `±p₂ β`, `±p₃ β` all have zero base-`α` inhomogeneous
Ostrowski digits, **whenever `6912 · (c + 1) · max(p₁, p₂, p₃) ≤ λ_c^L`** (the full linear-exponent
`λ_c^L` horizon!), there exists a nonzero integer syzygy `u = (u₁, u₂, u₃) ∈ ℤ³ \ {0}` with
`u₁ p₁ + u₂ p₂ + u₃ p₃ = 0` annihilating both the carry streams across `[A - 1, A + L]` and the
boundary prefix convergents and remainders! -/
theorem metallic_three_multiplier_full_horizon_syzygy
    {α : ℝ} {c : ℕ} (hirr : ∀ r : ℚ, (r : ℝ) ≠ α) (hc : 1 ≤ c)
    (hconst : gaussPQ (Int.fract α) = fun _ => c) (β : ℝ)
    {p₁ p₂ p₃ A L : ℕ} (hp₁ : 1 ≤ p₁) (hp₂ : 1 ≤ p₂) (hp₃ : 1 ≤ p₃)
    (hA : 1 ≤ A) (hL3 : 3 ≤ L)
    (hcap : 6912 * ((c : ℝ) + 1) * (max p₁ (max p₂ p₃) : ℝ) ≤ metallicRoot c ^ L)
    (hzero₁ :
      (∀ j < L, inhomOstrowskiDigitReal α ((p₁ : ℝ) * β) (A + j) = 0) ∨
        (∀ j < L, inhomOstrowskiDigitReal α (-((p₁ : ℝ) * β)) (A + j) = 0))
    (hzero₂ :
      (∀ j < L, inhomOstrowskiDigitReal α ((p₂ : ℝ) * β) (A + j) = 0) ∨
        (∀ j < L, inhomOstrowskiDigitReal α (-((p₂ : ℝ) * β)) (A + j) = 0))
    (hzero₃ :
      (∀ j < L, inhomOstrowskiDigitReal α ((p₃ : ℝ) * β) (A + j) = 0) ∨
        (∀ j < L, inhomOstrowskiDigitReal α (-((p₃ : ℝ) * β)) (A + j) = 0)) :
    let b := gaussPQ (Int.fract α)
    ∃ (γ₁ γ₂ γ₃ : ℕ → ℤ) (s₁ s₂ s₃ : ℤ) (γ'₁ γ'₂ γ'₃ : ℝ) (u₁ u₂ u₃ : ℤ),
      |s₁| = 1 ∧ |s₂| = 1 ∧ |s₃| = 1 ∧
      (u₁ ≠ 0 ∨ u₂ ≠ 0 ∨ u₃ ≠ 0) ∧
      u₁ * (p₁ : ℤ) + u₂ * (p₂ : ℤ) + u₃ * (p₃ : ℤ) = 0 ∧
      (∀ k ∈ Finset.Icc (A - 1) (A + L),
        u₁ * γ₁ k + u₂ * γ₂ k + u₃ * γ₃ k = 0) ∧
      u₁ * s₁ * (inhomOstrowskiConv b γ'₁ A : ℤ) +
          u₂ * s₂ * (inhomOstrowskiConv b γ'₂ A : ℤ) +
          u₃ * s₃ * (inhomOstrowskiConv b γ'₃ A : ℤ) = 0 ∧
      (u₁ : ℝ) * (s₁ : ℝ) * inhomOstrowskiRem b γ'₁ (A + L) +
          (u₂ : ℝ) * (s₂ : ℝ) * inhomOstrowskiRem b γ'₂ (A + L) +
          (u₃ : ℝ) * (s₃ : ℝ) * inhomOstrowskiRem b γ'₃ (A + L) = 0 := by
  intro b
  have hfirr : ∀ r : ℚ, (r : ℝ) ≠ Int.fract α := by
    intro r hr; apply hirr (r + (⌊α⌋ : ℚ)); push_cast; linarith [Int.fract_add_floor α]
  have hf0 : 0 < Int.fract α :=
    lt_of_le_of_ne (Int.fract_nonneg α) (by simpa using hfirr 0)
  have hf1 : Int.fract α < 1 := Int.fract_lt_one α
  have hb : ∀ n, 1 ≤ b n := gaussPQ_ge_one hfirr hf0 hf1
  let lam := metallicRoot c
  obtain ⟨hlam_gt1, hlam_lt_c1⟩ := metallicRoot_bounds_cs hc
  have hlam_pos : 0 < lam := lt_trans zero_lt_one hlam_gt1
  let M : ℕ := A + L / 2
  let B : ℕ := A + L - 1
  have hAM : A ≤ M := Nat.le_add_right A _
  have hMB : M + 1 ≤ B := by dsimp [M, B]; omega
  have hB1 : B + 1 = A + L := by omega
  have hrat_down :
      ∀ a d : ℕ, a ≤ d → (cfDen b a : ℝ) / (cfDen b d : ℝ) ≤ 2 / lam ^ (d - a) := by
    intro a d had
    have hQd_pos : (0 : ℝ) < (cfDen b d : ℝ) := (cfDen_pos_cs hb d).2
    have hpow_pos : (0 : ℝ) < lam ^ (d - a) := by positivity
    rw [div_le_div_iff₀ hQd_pos hpow_pos]
    have hsa : (cfDen b a : ℝ) ≤ lam ^ a := by
      dsimp [b]; rw [hconst]; exact (cfDen_const_metallic_geometric_sandwich hc a).2
    have hsd : lam ^ d / 2 ≤ (cfDen b d : ℝ) := by
      dsimp [b]; rw [hconst]; exact (cfDen_const_metallic_geometric_sandwich hc d).1
    have hpow_eq : lam ^ a * lam ^ (d - a) = lam ^ d := by
      rw [← pow_add, Nat.add_sub_of_le had]
    calc (cfDen b a : ℝ) * lam ^ (d - a)
        ≤ lam ^ a * lam ^ (d - a) := mul_le_mul_of_nonneg_right hsa (by positivity)
      _ = 2 * (lam ^ d / 2) := by rw [hpow_eq]; ring
      _ ≤ 2 * (cfDen b d : ℝ) := mul_le_mul_of_nonneg_left hsd two_pos.le
  -- Bound `T_M ≤ 4 / lam ^ (L / 2)` and `T_{M + 1} ≤ 4 / lam ^ (L - L / 2 - 1)` so `T_M * T_{M + 1} ≤ 16 (c + 1) / lam^L`
  have hTM_le :
      (cfDen b A : ℝ) / (cfDen b (M + 1) : ℝ) + (cfDen b M : ℝ) / (cfDen b (B + 1) : ℝ) ≤
        4 / lam ^ (L / 2) := by
    have r1 := hrat_down A (M + 1) (by omega)
    have r2 := hrat_down M (B + 1) (by omega)
    have d1 : 2 / lam ^ (M + 1 - A) ≤ 2 / lam ^ (L / 2) :=
      div_le_div_of_nonneg_left two_pos.le (by positivity)
        (pow_le_pow_right₀ (le_of_lt hlam_gt1) (by dsimp [M]; omega))
    have d2 : 2 / lam ^ (B + 1 - M) ≤ 2 / lam ^ (L / 2) :=
      div_le_div_of_nonneg_left two_pos.le (by positivity)
        (pow_le_pow_right₀ (le_of_lt hlam_gt1) (by dsimp [M, B]; omega))
    linarith [show 2 / lam ^ (L / 2) + 2 / lam ^ (L / 2) = 4 / lam ^ (L / 2) by ring]
  have hTM1_le :
      (cfDen b A : ℝ) / (cfDen b (M + 2) : ℝ) + (cfDen b (M + 1) : ℝ) / (cfDen b (B + 1) : ℝ) ≤
        4 / lam ^ (L - L / 2 - 1) := by
    have r1 := hrat_down A (M + 2) (by omega)
    have r2 := hrat_down (M + 1) (B + 1) (by omega)
    have d1 : 2 / lam ^ (M + 2 - A) ≤ 2 / lam ^ (L - L / 2 - 1) :=
      div_le_div_of_nonneg_left two_pos.le (by positivity)
        (pow_le_pow_right₀ (le_of_lt hlam_gt1) (by dsimp [M]; omega))
    have d2 : 2 / lam ^ (B + 1 - (M + 1)) ≤ 2 / lam ^ (L - L / 2 - 1) :=
      div_le_div_of_nonneg_left two_pos.le (by positivity)
        (pow_le_pow_right₀ (le_of_lt hlam_gt1) (by dsimp [M, B]; omega))
    linarith [show 2 / lam ^ (L - L / 2 - 1) + 2 / lam ^ (L - L / 2 - 1) =
      4 / lam ^ (L - L / 2 - 1) by ring]
  have hthr :
      432 * (max p₁ (max p₂ p₃) : ℝ) *
        ((cfDen b A : ℝ) / (cfDen b (M + 1) : ℝ) + (cfDen b M : ℝ) / (cfDen b (B + 1) : ℝ)) *
        ((cfDen b A : ℝ) / (cfDen b (M + 2) : ℝ) + (cfDen b (M + 1) : ℝ) / (cfDen b (B + 1) : ℝ)) ≤ 1 := by
    have hprod_T :
        ((cfDen b A : ℝ) / (cfDen b (M + 1) : ℝ) + (cfDen b M : ℝ) / (cfDen b (B + 1) : ℝ)) *
            ((cfDen b A : ℝ) / (cfDen b (M + 2) : ℝ) + (cfDen b (M + 1) : ℝ) / (cfDen b (B + 1) : ℝ)) ≤
          16 * ((c : ℝ) + 1) / lam ^ L := by
      have hm := mul_le_mul hTM_le hTM1_le (by positivity) (by positivity)
      have hpow_eq : lam ^ (L / 2) * lam ^ (L - L / 2 - 1) * lam = lam ^ L := by
        rw [← pow_add, ← pow_succ, show L / 2 + (L - L / 2 - 1) + 1 = L by omega]
      have hdiv_le :
          (4 / lam ^ (L / 2)) * (4 / lam ^ (L - L / 2 - 1)) ≤
            16 * ((c : ℝ) + 1) / lam ^ L := by
        rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
        calc (4 : ℝ) * 4 * lam ^ L
            = 16 * lam * (lam ^ (L / 2) * lam ^ (L - L / 2 - 1)) := by
                rw [← hpow_eq]; ring
          _ ≤ 16 * ((c : ℝ) + 1) * (lam ^ (L / 2) * lam ^ (L - L / 2 - 1)) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (le_of_lt hlam_lt_c1) (by norm_num))
                (by positivity)
      exact le_trans hm hdiv_le
    have hlamL_pos : 0 < lam ^ L := by positivity
    calc 432 * (max p₁ (max p₂ p₃) : ℝ) *
            ((cfDen b A : ℝ) / (cfDen b (M + 1) : ℝ) + (cfDen b M : ℝ) / (cfDen b (B + 1) : ℝ)) *
            ((cfDen b A : ℝ) / (cfDen b (M + 2) : ℝ) + (cfDen b (M + 1) : ℝ) / (cfDen b (B + 1) : ℝ))
        = 432 * (max p₁ (max p₂ p₃) : ℝ) *
            (((cfDen b A : ℝ) / (cfDen b (M + 1) : ℝ) + (cfDen b M : ℝ) / (cfDen b (B + 1) : ℝ)) *
              ((cfDen b A : ℝ) / (cfDen b (M + 2) : ℝ) + (cfDen b (M + 1) : ℝ) / (cfDen b (B + 1) : ℝ))) := by
            ring
      _ ≤ 432 * (max p₁ (max p₂ p₃) : ℝ) * (16 * ((c : ℝ) + 1) / lam ^ L) :=
          mul_le_mul_of_nonneg_left hprod_T (by positivity)
      _ = (6912 * ((c : ℝ) + 1) * (max p₁ (max p₂ p₃) : ℝ)) / lam ^ L := by ring
      _ ≤ lam ^ L / lam ^ L := div_le_div_of_nonneg_right hcap (le_of_lt hlamL_pos)
      _ = 1 := div_self (ne_of_gt hlamL_pos)
  have to_Icc :
      ∀ (p : ℕ),
        ((∀ j < L, inhomOstrowskiDigitReal α ((p : ℝ) * β) (A + j) = 0) ∨
          (∀ j < L, inhomOstrowskiDigitReal α (-((p : ℝ) * β)) (A + j) = 0)) →
        (∀ k ∈ Finset.Icc A B, inhomOstrowskiDigit b ((p : ℝ) * β) k = 0) ∨
          (∀ k ∈ Finset.Icc A B, inhomOstrowskiDigit b (-((p : ℝ) * β)) k = 0) := by
    intro p hz
    rcases hz with h1 | h2
    · refine Or.inl (fun k hk => ?_)
      rw [Finset.mem_Icc] at hk; rw [show k = A + (k - A) by omega]; exact h1 (k - A) (by omega)
    · refine Or.inr (fun k hk => ?_)
      rw [Finset.mem_Icc] at hk; rw [show k = A + (k - A) by omega]; exact h2 (k - A) (by omega)
  obtain ⟨γ₁, γ₂, γ₃, s₁, s₂, s₃, γ'₁, γ'₂, γ'₃, u₁, u₂, u₃,
      hs₁, hs₂, hs₃, _, hu_ne, _, hu_orth, hall_zero, hC_past, hR_fut⟩ :=
    three_multiplier_full_horizon_wronskian_syzygy hb β hp₁ hp₂ hp₃ hA hAM hMB hthr
      (to_Icc p₁ hzero₁) (to_Icc p₂ hzero₂) (to_Icc p₃ hzero₃)
  rw [hB1] at hall_zero hR_fut
  exact ⟨γ₁, γ₂, γ₃, s₁, s₂, s₃, γ'₁, γ'₂, γ'₃, u₁, u₂, u₃,
    hs₁, hs₂, hs₃, hu_ne, hu_orth, hall_zero, hC_past, hR_fut⟩

end TruthMines.LittlewoodConjecture
