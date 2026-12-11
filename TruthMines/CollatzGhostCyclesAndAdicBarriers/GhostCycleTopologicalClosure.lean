import TruthMines.CollatzGhostCyclesAndAdicBarriers.GeneralizedCollatzAndGhostCycles

/-!
# Formalization of the Bernstein–Lagarias `2`-Adic Ghost-Cycle Closure Dichotomy (`Canad. J. Math.` 1996, §4; `arXiv:2601.12772v1` Appendix A.1 & B)

By the generalized `q x + d` `2`-adic parity-vector conjugacy of Daniel J. Bernstein and Jeffrey C.
Lagarias (*The `3x + 1` Conjugacy Map*, *Canad. J. Math.* **48** (1996), no. 1, 28–54, §4; see also
Bernstein, *Proc. Amer. Math. Soc.* **121** (1994), 405–408), any finite binary parity prefix can be
extended by a `1` and sufficiently many `0`s so that `q ^ y < 2 ^ x` and repeated periodically to
produce a positive rational `2`-adic periodic point in the prescribed `2`-adic residue class, with
prefixes starting in `1` (`σ 0 = 0`) yielding odd `2`-adic integers. In particular, this classical
conjugacy consequence already settles the `2`-adic topological density and `5 n + 1` vs `3 n + 1`
closure questions later posed in Madhav Dhiman and Rohan Pandey (*2-Adic Obstructions to
Presburger-Definable Characterizations of Collatz Cycles*, `arXiv:2601.12772v1`, Jan 19, 2026,
Appendix A.1 and Appendix B).

This module formalizes this closure dichotomy directly in Mathlib's `2`-adic integer ring `ℤ_[2]`
for all odd multipliers `q ≥ 1` and odd offsets `d ≥ 1` (serving as the `2`-adic foundation for our
separate new advances in `PrefixCertificatesAndTailBlindness.lean` and
`KramerTwoThreeInfinityPhaseTransition.lean`):

1. **Odd-Anchored Ghost Cycles Are Not Dense in `ℤ_[2]`; Their Exact Closure Is `(ℤ_[2])ˣ`
   (`closure_oddAnchoredGhostCycleSet_eq_units`, `not_dense_oddAnchoredGhostCycleSet`)**:
   Under Definition 3.1 of `arXiv:2601.12772v1` (`σ 0 = 0` and `q ^ y < 2 ^ x`), every ghost cycle
   is a `2`-adic unit (`‖n₀‖ = 1`) at exact `2`-adic distance `1` from every non-unit (`0`, `2`,
   etc.), refuting density in all of `ℤ_[2]`. Conversely, via an explicit greedy Syracuse valuation
   climb, every `2`-adic unit `u ∈ ℤ_[2]` is approximated modulo `2 ^ N` (for every `N ≥ 1`) by a
   strictly positive rational odd-anchored ghost cycle with `y ≤ N` odd steps and `q ^ y < 2 ^ x`,
   proving `closure (oddAnchoredGhostCycleSet hq d) = {z : ℤ_[2] | IsUnit z}`.
2. **Orbit-Shifted Positive Rational Ghost Cycles Are Dense in All of `ℤ_[2]`
   (`dense_unanchoredGhostCycleSet`, `closure_unanchoredGhostCycleSet_eq_univ`)**:
   Allowing cyclic halving shifts (`0 ≤ σ 0 < σ 1 < ... < σ (y - 1) < x` with `q ^ y < 2 ^ x`),
   strictly positive rational ghost-cycle points approximate *every* `z ∈ ℤ_[2]` modulo `2 ^ N`.
3. **Complete `2`-Adic Topological Indistinguishability of `3 n + 1` and `5 n + 1`
   (`threeNPlusOne_and_fiveNPlusOne_identical_closures`)**:
   Both `oddAnchoredGhostCycleSet` and `unanchoredGhostCycleSet` have identical topological closures
   in `ℤ_[2]` for `(q, d) = (3, 1)` and `(q, d) = (5, 1)`, demonstrating that the existence of
   positive-integer cycles in `5 n + 1` versus their conjectured absence in `3 n + 1` leaves zero
   trace on the `2`-adic topological closure of ghost cycles.
-/

namespace TruthMines.CollatzGhostCyclesAndAdicBarriers

section DefinitionsAndUnitSeparation

/-- The set of `2`-adic units `{z : ℤ_[2] | IsUnit z}` (clopen unit sphere `‖z‖ = 1` in `ℤ_[2]`). -/
def padicTwoUnitSet : Set ℤ_[2] :=
  {z : ℤ_[2] | IsUnit z}

/-- Set of odd-anchored (`σ 0 = 0`, `q ^ y < 2 ^ x`) ghost cycles in `ℤ_[2]`
(`arXiv:2601.12772v1` Definition 3.1 & Definition 4.2). -/
def oddAnchoredGhostCycleSet {q : ℕ} (hq : Odd q) (d : ℕ) : Set ℤ_[2] :=
  {z : ℤ_[2] | ∃ P : CyclePattern q, P.IsOddAnchored ∧ z = ghostCyclePadic hq d P}

/-- Set of all unanchored / orbit-shifted (`0 ≤ σ 0 < ... < x`, `q ^ y < 2 ^ x`) ghost-cycle points
in `ℤ_[2]`. -/
def unanchoredGhostCycleSet {q : ℕ} (hq : Odd q) (d : ℕ) : Set ℤ_[2] :=
  {z : ℤ_[2] | ∃ P : CyclePattern q, z = ghostCyclePadic hq d P}

/-- Every `2`-adic unit `u` and non-unit `z` in `ℤ_[2]` lie at exact `2`-adic distance `1`. -/
theorem dist_eq_one_of_isUnit_of_not_isUnit {u z : ℤ_[2]} (hu : IsUnit u) (hz : ¬ IsUnit z) :
    dist u z = 1 := by
  rw [dist_eq_norm]
  have hu1 : ‖u‖ = 1 := PadicInt.isUnit_iff.mp hu
  have hz_lt : ‖z‖ < 1 :=
    lt_of_le_of_ne (PadicInt.norm_le_one z) (fun h => hz (PadicInt.isUnit_iff.mpr h))
  have hle : ‖u - z‖ ≤ 1 := PadicInt.norm_le_one (u - z)
  refine le_antisymm hle ?_
  by_contra hlt_not
  have hlt_not' : ‖u - z‖ < 1 := lt_of_not_ge hlt_not
  have htri : ‖u‖ ≤ max ‖u - z‖ ‖z‖ := by
    have heq : u = (u - z) + z := by ring
    conv_lhs => rw [heq]
    exact PadicInt.nonarchimedean (u - z) z
  rw [hu1] at htri
  exact lt_irrefl (1 : ℝ) (lt_of_le_of_lt htri (max_lt hlt_not' hz_lt))

/-- If `(2 : ℤ_[2]) ^ N ∣ (a - b)`, then `dist a b ≤ ((2 : ℝ) ^ N)⁻¹`. -/
theorem dist_le_inv_two_pow_of_pow_dvd_sub {a b : ℤ_[2]} {N : ℕ}
    (hdvd : (2 : ℤ_[2]) ^ N ∣ a - b) :
    dist a b ≤ ((2 : ℝ) ^ N)⁻¹ := by
  rcases hdvd with ⟨c, hc⟩
  rw [dist_eq_norm, hc, norm_mul, norm_pow]
  have hnorm2 : ‖(2 : ℤ_[2])‖ = (2 : ℝ)⁻¹ := by
    simpa using (PadicInt.norm_p (p := 2))
  rw [hnorm2, inv_pow]
  calc
    ((2 : ℝ) ^ N)⁻¹ * ‖c‖ ≤ ((2 : ℝ) ^ N)⁻¹ * 1 :=
      mul_le_mul_of_nonneg_left (PadicInt.norm_le_one c) (by positivity)
    _ = ((2 : ℝ) ^ N)⁻¹ := mul_one _

/-- Every element in the topological closure of `oddAnchoredGhostCycleSet hq d` (`Odd d`) is a
`2`-adic unit. -/
theorem closure_oddAnchored_subset_units {q d : ℕ} (hq : Odd q) (hd : Odd d) :
    closure (oddAnchoredGhostCycleSet hq d) ⊆ padicTwoUnitSet := by
  intro z hz
  by_contra hnot_unit
  rw [Metric.mem_closure_iff] at hz
  obtain ⟨u, ⟨P, hanc, rfl⟩, hdist⟩ := hz (1 / 2) (by norm_num)
  have hu_unit : IsUnit (ghostCyclePadic hq d P) :=
    isUnit_ghostCyclePadic_of_isOddAnchored hq hd hanc
  have hd1 : dist z (ghostCyclePadic hq d P) = 1 := by
    rw [dist_comm]
    exact dist_eq_one_of_isUnit_of_not_isUnit hu_unit hnot_unit
  linarith

end DefinitionsAndUnitSeparation

section GreedySyracuseValuationClimb

/-- Extracts `(v, m')` from any positive natural number `n` such that `n = 2 ^ v * m'` and `Odd m'`. -/
def stripTwo (n : ℕ) : ℕ × ℕ :=
  if h : 0 < n ∧ Even n then
    let p := stripTwo (n / 2)
    (p.1 + 1, p.2)
  else
    (0, n)
termination_by n
decreasing_by
  exact Nat.div_lt_self h.1 (by decide)

theorem stripTwo_spec (n : ℕ) :
    0 < n → n = 2 ^ (stripTwo n).1 * (stripTwo n).2 ∧
      0 < (stripTwo n).2 ∧ Odd (stripTwo n).2 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    rw [stripTwo]
    by_cases h : 0 < n ∧ Even n
    · simp only [h]
      rcases h.2 with ⟨k, hk⟩
      have hk_pos : 0 < k := by omega
      have hdiv : n / 2 = k := by omega
      have hlt : n / 2 < n := Nat.div_lt_self hn (by decide)
      obtain ⟨heq, hpos2, hodd2⟩ := ih (n / 2) hlt (by omega)
      refine ⟨?_, hpos2, hodd2⟩
      calc
        n = 2 * (n / 2) := by omega
        _ = 2 * (2 ^ (stripTwo (n / 2)).1 * (stripTwo (n / 2)).2) := by
          exact congr_arg (2 * ·) heq
        _ = 2 ^ ((stripTwo (n / 2)).1 + 1) * (stripTwo (n / 2)).2 := by rw [pow_succ']; ring
    · have hnot_ev : ¬ Even n := fun hev => h ⟨hn, hev⟩
      simp [hn, hnot_ev]
      exact Nat.not_even_iff_odd.mp hnot_ev

theorem stripTwo_fst_pos_of_even {n : ℕ} (hn : 0 < n) (hev : Even n) :
    1 ≤ (stripTwo n).1 := by
  rw [stripTwo]
  have h : 0 < n ∧ Even n := ⟨hn, hev⟩
  simp [h]

/-- Accelerated Syracuse `(m_k, σ_k)` state sequence starting from `(u₀, 0)`. -/
def syrSeq (q d u₀ : ℕ) : ℕ → ℕ × ℕ
  | 0 => (u₀, 0)
  | k + 1 =>
    let cur := syrSeq q d u₀ k
    let st := stripTwo (q * cur.1 + d)
    (st.2, cur.2 + st.1)

theorem syrSeq_invariants {q d u₀ : ℕ} (hq : Odd q) (hd : Odd d)
    (hu_pos : 0 < u₀) (hu_odd : Odd u₀) :
    ∀ k : ℕ,
      0 < (syrSeq q d u₀ k).1 ∧
        Odd (syrSeq q d u₀ k).1 ∧
        k ≤ (syrSeq q d u₀ k).2 ∧
        (syrSeq q d u₀ k).2 < (syrSeq q d u₀ (k + 1)).2 ∧
        q * (syrSeq q d u₀ k).1 + d =
          2 ^ ((syrSeq q d u₀ (k + 1)).2 - (syrSeq q d u₀ k).2) * (syrSeq q d u₀ (k + 1)).1 := by
  have step_prop : ∀ m σ : ℕ, 0 < m → Odd m →
      let st := stripTwo (q * m + d)
      0 < st.2 ∧ Odd st.2 ∧ 1 ≤ st.1 ∧ q * m + d = 2 ^ st.1 * st.2 := by
    intro m _ hm_pos hm_odd
    have hE_pos : 0 < q * m + d := by
      have := Odd.pos hd
      omega
    have hE_even : Even (q * m + d) := Odd.add_odd (Odd.mul hq hm_odd) hd
    obtain ⟨heq, hpos2, hodd2⟩ := stripTwo_spec (q * m + d) hE_pos
    exact ⟨hpos2, hodd2, stripTwo_fst_pos_of_even hE_pos hE_even, heq⟩
  intro k
  induction k with
  | zero =>
    obtain ⟨hp2, ho2, hs1, heq1⟩ := step_prop u₀ 0 hu_pos hu_odd
    dsimp [syrSeq] at *
    refine ⟨hu_pos, hu_odd, Nat.zero_le 0, by omega, ?_⟩
    simpa using heq1
  | succ k ih =>
    rcases ih with ⟨hm_pos, hm_odd, hk_le, hlt_prev, _⟩
    dsimp [syrSeq]
    set m1 := (stripTwo (q * (syrSeq q d u₀ k).1 + d)).2
    set s1 := (stripTwo (q * (syrSeq q d u₀ k).1 + d)).1
    have hcur_pos : 0 < m1 ∧ Odd m1 ∧ 1 ≤ s1 := by
      obtain ⟨hp, ho, hs1_pos, _⟩ := step_prop (syrSeq q d u₀ k).1 (syrSeq q d u₀ k).2 hm_pos hm_odd
      exact ⟨hp, ho, hs1_pos⟩
    obtain ⟨_, _, hs2, heq2⟩ := step_prop m1 ((syrSeq q d u₀ k).2 + s1) hcur_pos.1 hcur_pos.2.1
    refine ⟨hcur_pos.1, hcur_pos.2.1, by omega, by omega, ?_⟩
    have hsub :
        (syrSeq q d u₀ k).2 + s1 + (stripTwo (q * m1 + d)).1 - ((syrSeq q d u₀ k).2 + s1) =
          (stripTwo (q * m1 + d)).1 := by omega
    rw [hsub]
    exact heq2

/-- For every odd positive integer `u₀`, desired `2`-adic precision `N ≥ 1`, and shift headroom
`e : ℕ`, there exists an odd-anchored cycle-admissible pattern `P : CyclePattern q` with
`P.y ≤ N` and `N + e ≤ P.x` such that `(2 : ℤ_[2]) ^ N ∣ (ghostCyclePadic hq d P - (u₀ : ℤ_[2]))`. -/
theorem exists_oddAnchored_ghostCycle_mod_two_pow {q d u₀ : ℕ} (hq : Odd q) (hd : Odd d)
    (hu_pos : 0 < u₀) (hu_odd : Odd u₀) {N : ℕ} (hN : 1 ≤ N) (e : ℕ) :
    ∃ P : CyclePattern q,
      P.IsOddAnchored ∧
        P.y ≤ N ∧
        (∀ k : Fin P.y, P.σ k + e < P.x) ∧
        (2 : ℤ_[2]) ^ N ∣ (ghostCyclePadic hq d P - (u₀ : ℤ_[2])) := by
  classical
  let mSeq (k : ℕ) : ℕ := (syrSeq q d u₀ k).1
  let σSeq (k : ℕ) : ℕ := (syrSeq q d u₀ k).2
  have hinv := syrSeq_invariants hq hd hu_pos hu_odd
  have hσ0 : σSeq 0 = 0 := rfl
  have hσ_strict : StrictMono σSeq :=
    strictMono_nat_of_lt_succ fun k => (hinv k).2.2.2.1
  have hex : ∃ t : ℕ, N ≤ σSeq t := ⟨N, (hinv N).2.2.1⟩
  let y : ℕ := Nat.find hex
  have hy_ge : N ≤ σSeq y := Nat.find_spec hex
  have hy_pos : 1 ≤ y := by
    by_contra hy0
    have hy_eq : y = 0 := by omega
    rw [hy_eq, hσ0] at hy_ge
    omega
  have hy_le_N : y ≤ N := Nat.find_min' hex (hinv N).2.2.1
  have hlt_N : ∀ k < y, σSeq k < N := fun k hk => lt_of_not_ge (Nat.find_min hex hk)
  let x : ℕ := max (σSeq y + e) (q * y)
  have hpow_lt : q ^ y < 2 ^ x := by
    have hq_lt : q < 2 ^ q := Nat.lt_two_pow_self
    have h1 : q ^ y < (2 ^ q) ^ y := Nat.pow_lt_pow_left hq_lt (by omega)
    rw [← pow_mul] at h1
    exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
  let P : CyclePattern q :=
    { y := y
      x := x
      σ := fun k => σSeq k.1
      y_pos := hy_pos
      strictMono_σ := fun a b hab => hσ_strict hab
      σ_lt_x := fun k => by
        have hkN : σSeq k.1 < N := hlt_N k.1 k.2
        have h1 : σSeq y + e ≤ x := le_max_left _ _
        omega
      pow_lt := hpow_lt }
  have hanc : P.IsOddAnchored := rfl
  have hheadroom : ∀ k : Fin P.y, P.σ k + e < P.x := fun k => by
    dsimp [P, x]
    have hkN : σSeq k.1 < N := hlt_N k.1 k.2
    have h1 : σSeq y + e ≤ max (σSeq y + e) (q * y) := le_max_left _ _
    omega
  obtain ⟨_, _, htel⟩ :=
    oddOrbit_telescope q d y mSeq σSeq hσ0
      (fun k _ => (hinv k).2.2.2.1)
      (fun k _ => (hinv k).2.1)
      (fun k _ => (hinv k).2.2.2.2)
  have hsum_eq :
      (∑ k ∈ Finset.range y, q ^ (y - 1 - k) * 2 ^ σSeq k) = cycleKernelNat q P := by
    rw [cycleKernelNat_eq_sum_range]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k < y := Finset.mem_range.mp hk
    simp [P, hk']
  rw [hsum_eq] at htel
  -- In `ℤ_[2]`, `D * (ghostCyclePadic P - u₀) = 2^(σSeq y) * mSeq y - 2^x * u₀`:
  have hD_diff :
      ((cycleDenomInt q P : ℤ) : ℤ_[2]) * (ghostCyclePadic hq d P - (u₀ : ℤ_[2])) =
        (2 : ℤ_[2]) ^ (σSeq y) * (mSeq y : ℤ_[2]) - (2 : ℤ_[2]) ^ x * (u₀ : ℤ_[2]) := by
    rw [mul_sub, ghostCyclePadic_mul_denom]
    have htel_padic :
        (2 : ℤ_[2]) ^ (σSeq y) * (mSeq y : ℤ_[2]) =
          (q : ℤ_[2]) ^ y * (u₀ : ℤ_[2]) + ((d * cycleKernelNat q P : ℕ) : ℤ_[2]) := by
      have hcast := congr_arg (Nat.cast (R := ℤ_[2])) htel
      push_cast at hcast ⊢
      exact hcast
    unfold cycleDenomInt
    dsimp [P, mSeq] at *
    push_cast at htel_padic ⊢
    linear_combination -htel_padic
  have hdvd_rhs :
      (2 : ℤ_[2]) ^ N ∣
        ((2 : ℤ_[2]) ^ (σSeq y) * (mSeq y : ℤ_[2]) - (2 : ℤ_[2]) ^ x * (u₀ : ℤ_[2])) := by
    have hx_ge : N ≤ x := le_trans hy_ge (le_trans (Nat.le_add_right _ e) (le_max_left _ _))
    exact dvd_sub
      (dvd_mul_of_dvd_left (pow_dvd_pow (2 : ℤ_[2]) hy_ge) _)
      (dvd_mul_of_dvd_left (pow_dvd_pow (2 : ℤ_[2]) hx_ge) _)
  rw [← hD_diff] at hdvd_rhs
  rcases hdvd_rhs with ⟨c, hc⟩
  refine ⟨P, hanc, hy_le_N, hheadroom, ↑(isUnit_cycleDenomPadic hq P).unit⁻¹ * c, ?_⟩
  calc
    ghostCyclePadic hq d P - (u₀ : ℤ_[2])
      = ↑(isUnit_cycleDenomPadic hq P).unit⁻¹ *
          (((cycleDenomInt q P : ℤ) : ℤ_[2]) * (ghostCyclePadic hq d P - (u₀ : ℤ_[2]))) := by
        rw [← mul_assoc, IsUnit.val_inv_mul (isUnit_cycleDenomPadic hq P), one_mul]
    _ = ↑(isUnit_cycleDenomPadic hq P).unit⁻¹ * ((2 : ℤ_[2]) ^ N * c) := by rw [hc]
    _ = (2 : ℤ_[2]) ^ N * (↑(isUnit_cycleDenomPadic hq P).unit⁻¹ * c) := by ring

end GreedySyracuseValuationClimb

section CompleteClosureResolution

/-- Helper: for every `z : ℤ_[2]` and `N : ℕ`, `z₀ := z.appr N + 2 ^ N` is strictly positive and
satisfies `(2 : ℤ_[2]) ^ N ∣ (z - (z₀ : ℤ_[2]))`. -/
theorem appr_add_two_pow_spec (z : ℤ_[2]) (N : ℕ) :
    0 < z.appr N + 2 ^ N ∧ (2 : ℤ_[2]) ^ N ∣ (z - ((z.appr N + 2 ^ N : ℕ) : ℤ_[2])) := by
  refine ⟨Nat.add_pos_right _ (Nat.pow_pos (by decide)), ?_⟩
  have happr : (2 : ℤ_[2]) ^ N ∣ (z - (z.appr N : ℤ_[2])) :=
    Ideal.mem_span_singleton.mp (PadicInt.appr_spec N z)
  have heq : z - ((z.appr N + 2 ^ N : ℕ) : ℤ_[2]) =
      (z - (z.appr N : ℤ_[2])) - (2 : ℤ_[2]) ^ N := by
    push_cast; ring
  rw [heq]
  exact dvd_sub happr (dvd_refl _)

/-- **Exact Topological Closure of Odd-Anchored Ghost Cycles (formalizing the Bernstein–Lagarias
1996 §4 parity-conjugacy consequence; cf. `arXiv:2601.12772v1` Appendix A.1)**:
for every odd multiplier `q` and odd offset `d`, the topological closure in `ℤ_[2]` of the set of
odd-anchored (`σ 0 = 0`, `q ^ y < 2 ^ x`) ghost cycles equals the clopen unit sphere
`padicTwoUnitSet = {z : ℤ_[2] | IsUnit z}`. -/
theorem closure_oddAnchoredGhostCycleSet_eq_units {q d : ℕ} (hq : Odd q) (hd : Odd d) :
    closure (oddAnchoredGhostCycleSet hq d) = padicTwoUnitSet := by
  refine Set.Subset.antisymm (closure_oddAnchored_subset_units hq hd) ?_
  intro u hu
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / ε)
  let N : ℕ := max 1 M
  have hN1 : 1 ≤ N := le_max_left 1 M
  let u₀ : ℕ := u.appr N + 2 ^ N
  obtain ⟨hu₀_pos, hdvd_u⟩ := appr_add_two_pow_spec u N
  have hu₀_odd : Odd u₀ := by
    rw [← Nat.not_even_iff_odd]
    intro hev
    rcases hev with ⟨t, ht⟩
    have h2_dvd_diff : (2 : ℤ_[2]) ∣ (u - (u₀ : ℤ_[2])) :=
      dvd_trans (pow_dvd_pow (2 : ℤ_[2]) hN1) hdvd_u
    have h2_dvd_u0 : (2 : ℤ_[2]) ∣ (u₀ : ℤ_[2]) := ⟨(t : ℤ_[2]), by rw [ht]; push_cast; ring⟩
    have h2_dvd_u : (2 : ℤ_[2]) ∣ u := by
      have := dvd_add h2_dvd_diff h2_dvd_u0
      simpa using this
    have hlt1 : ‖u‖ < 1 := (PadicInt.norm_lt_one_iff_dvd u).mpr h2_dvd_u
    rw [PadicInt.isUnit_iff.mp hu] at hlt1
    exact lt_irrefl 1 hlt1
  obtain ⟨P, hanc, _, _, hdvd_P⟩ :=
    exists_oddAnchored_ghostCycle_mod_two_pow hq hd hu₀_pos hu₀_odd hN1 0
  have hdvd_tot : (2 : ℤ_[2]) ^ N ∣ (u - ghostCyclePadic hq d P) := by
    have hsub := dvd_sub hdvd_u hdvd_P
    have heq : (u - (u₀ : ℤ_[2])) - (ghostCyclePadic hq d P - (u₀ : ℤ_[2])) =
        u - ghostCyclePadic hq d P := by ring
    rwa [heq] at hsub
  refine ⟨ghostCyclePadic hq d P, ⟨P, hanc, rfl⟩, ?_⟩
  have hdist_le := dist_le_inv_two_pow_of_pow_dvd_sub hdvd_tot
  have hpow_gt : 1 / ε < (2 : ℝ) ^ N := by
    have hM_le : (M : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (le_max_right 1 M)
    have hN_lt_pow : (N : ℝ) < (2 : ℝ) ^ N := by exact_mod_cast (Nat.lt_two_pow_self : N < 2 ^ N)
    linarith
  have hinv_lt : ((2 : ℝ) ^ N)⁻¹ < ε := by
    rw [inv_eq_one_div, div_lt_iff₀ (by positivity)]
    have := (div_lt_iff₀ hε).mp hpow_gt
    linarith
  exact lt_of_le_of_lt hdist_le hinv_lt

/-- **Non-Density of Odd-Anchored Ghost Cycles in `ℤ_[2]` (Bernstein–Lagarias 1996 §4 consequence;
cf. `arXiv:2601.12772v1` Appendix A.1)**:
`oddAnchoredGhostCycleSet hq d` is never dense in `ℤ_[2]` (`0 ∉ closure`). -/
theorem not_dense_oddAnchoredGhostCycleSet {q d : ℕ} (hq : Odd q) (hd : Odd d) :
    ¬ Dense (oddAnchoredGhostCycleSet hq d) := by
  intro hdense
  have h0_mem : (0 : ℤ_[2]) ∈ closure (oddAnchoredGhostCycleSet hq d) := hdense.closure_eq ▸ trivial
  rw [closure_oddAnchoredGhostCycleSet_eq_units hq hd] at h0_mem
  have hnorm0 : ‖(0 : ℤ_[2])‖ = 1 := PadicInt.isUnit_iff.mp h0_mem
  rw [norm_zero] at hnorm0
  norm_num at hnorm0

/-- **Full-Space `ℤ_[2]` Density of Orbit-Shifted Positive Rational Ghost Cycles (formalizing the
Bernstein–Lagarias 1996 §4 parity-conjugacy consequence; cf. `arXiv:2601.12772v1` Appendix A.1)**:
for every odd `q` and odd `d`, allowing cyclic halving shifts (`0 ≤ σ 0 < σ 1 < ... < x`,
`q ^ y < 2 ^ x`), `unanchoredGhostCycleSet hq d` is topologically dense in all of `ℤ_[2]`. -/
theorem dense_unanchoredGhostCycleSet {q d : ℕ} (hq : Odd q) (hd : Odd d) :
    Dense (unanchoredGhostCycleSet hq d) := by
  rw [Metric.dense_iff]
  intro z ε hε
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / ε)
  let N : ℕ := max 1 M
  have hN1 : 1 ≤ N := le_max_left 1 M
  let z₀ : ℕ := z.appr N + 2 ^ N
  obtain ⟨hz₀_pos, hdvd_z⟩ := appr_add_two_pow_spec z N
  let e : ℕ := (stripTwo z₀).1
  let u₀ : ℕ := (stripTwo z₀).2
  obtain ⟨hz₀_eq, hu₀_pos, hu₀_odd⟩ := stripTwo_spec z₀ hz₀_pos
  obtain ⟨P₀, _, _, hheadroom, hdvd_P₀⟩ :=
    exists_oddAnchored_ghostCycle_mod_two_pow hq hd hu₀_pos hu₀_odd hN1 e
  let P_shift : CyclePattern q :=
    { y := P₀.y
      x := P₀.x
      σ := fun k => P₀.σ k + e
      y_pos := P₀.y_pos
      strictMono_σ := fun _ _ hab => Nat.add_lt_add_right (P₀.strictMono_σ hab) e
      σ_lt_x := hheadroom
      pow_lt := P₀.pow_lt }
  have hker_shift : cycleKernelNat q P_shift = 2 ^ e * cycleKernelNat q P₀ := by
    unfold cycleKernelNat
    dsimp [P_shift]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pow_add]
    ring
  have hghost_shift :
      ghostCyclePadic hq d P_shift = (2 : ℤ_[2]) ^ e * ghostCyclePadic hq d P₀ := by
    symm
    rw [eq_ghostCyclePadic_iff]
    have hden_eq : cycleDenomInt q P_shift = cycleDenomInt q P₀ := rfl
    rw [hden_eq, ← mul_assoc, mul_comm ((cycleDenomInt q P₀ : ℤ) : ℤ_[2]) ((2 : ℤ_[2]) ^ e),
      mul_assoc, ghostCyclePadic_mul_denom, hker_shift]
    push_cast
    ring
  have hdvd_scaled : (2 : ℤ_[2]) ^ N ∣ (ghostCyclePadic hq d P_shift - (z₀ : ℤ_[2])) := by
    have hz₀_cast : (z₀ : ℤ_[2]) = (2 : ℤ_[2]) ^ e * (u₀ : ℤ_[2]) := by
      change (z₀ : ℤ_[2]) = (2 : ℤ_[2]) ^ (stripTwo z₀).1 * ((stripTwo z₀).2 : ℤ_[2])
      have hc := congr_arg (Nat.cast (R := ℤ_[2])) hz₀_eq
      push_cast at hc
      exact hc
    rw [hghost_shift, hz₀_cast, ← mul_sub]
    exact dvd_mul_of_dvd_right hdvd_P₀ _
  have hdvd_tot : (2 : ℤ_[2]) ^ N ∣ (ghostCyclePadic hq d P_shift - z) := by
    have hsub := dvd_sub hdvd_scaled hdvd_z
    have heq : (ghostCyclePadic hq d P_shift - (z₀ : ℤ_[2])) - (z - (z₀ : ℤ_[2])) =
        ghostCyclePadic hq d P_shift - z := by ring
    rwa [heq] at hsub
  refine ⟨ghostCyclePadic hq d P_shift, ?_, ⟨P_shift, rfl⟩⟩
  rw [Metric.mem_ball]
  have hdist_le := dist_le_inv_two_pow_of_pow_dvd_sub hdvd_tot
  have hpow_gt : 1 / ε < (2 : ℝ) ^ N := by
    have hM_le : (M : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (le_max_right 1 M)
    have hN_lt_pow : (N : ℝ) < (2 : ℝ) ^ N := by exact_mod_cast (Nat.lt_two_pow_self : N < 2 ^ N)
    linarith
  have hinv_lt : ((2 : ℝ) ^ N)⁻¹ < ε := by
    rw [inv_eq_one_div, div_lt_iff₀ (by positivity)]
    have := (div_lt_iff₀ hε).mp hpow_gt
    linarith
  exact lt_of_le_of_lt hdist_le hinv_lt

/-- **`2`-Adic Topological Closure Equivalence of `3 n + 1` and `5 n + 1` Ghost Cycles
(Bernstein–Lagarias 1996 §4 consequence; cf. `arXiv:2601.12772v1` Appendix B)**:
although `5 n + 1` admits nontrivial positive-integer cycles (at `13` and `17`) while `3 n + 1` is
conjectured to have none, their odd-anchored and unanchored ghost-cycle sets have identical
topological closures in `ℤ_[2]`. -/
theorem threeNPlusOne_and_fiveNPlusOne_identical_closures :
    let h3 : Odd 3 := ⟨1, rfl⟩
    let h5 : Odd 5 := ⟨2, rfl⟩
    closure (oddAnchoredGhostCycleSet h3 1) = closure (oddAnchoredGhostCycleSet h5 1) ∧
      closure (oddAnchoredGhostCycleSet h3 1) = padicTwoUnitSet ∧
      closure (unanchoredGhostCycleSet h3 1) = closure (unanchoredGhostCycleSet h5 1) ∧
      closure (unanchoredGhostCycleSet h3 1) = Set.univ := by
  intro h3 h5
  have h1 : Odd 1 := ⟨0, rfl⟩
  rw [closure_oddAnchoredGhostCycleSet_eq_units h3 h1,
    closure_oddAnchoredGhostCycleSet_eq_units h5 h1,
    (dense_unanchoredGhostCycleSet h3 h1).closure_eq,
    (dense_unanchoredGhostCycleSet h5 h1).closure_eq]
  exact ⟨rfl, rfl, rfl, rfl⟩

end CompleteClosureResolution

end TruthMines.CollatzGhostCyclesAndAdicBarriers
