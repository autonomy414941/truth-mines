import TruthMines.CollatzGhostCyclesAndAdicBarriers.GhostCycleTopologicalClosure

/-!
# Sound One-Sided Prefix Non-Integrality Certificates, Minimum-Anchored Pruning, Fixed-Prefix Ambiguity, and Non-Semilinearity (`arXiv:2601.12772v1` Appendix A.2 & §7)

Advances **Open Question A.2** (*Effective Certificates of Non-Integrality* from initial segments of
the parity vector) of Madhav Dhiman and Rohan Pandey (`arXiv:2601.12772v1`, Jan 19, 2026) and
formalizes from first principles the non-semilinearity of the generalized `q n + d` cycle
integrality predicate:

1. **Unconditional Sound One-Sided `O(r + log y)` Prefix Envelope Non-Integrality Certificate for
   Specified Totals `(x, y)` (`prefixEnvelope_certifies_nonIntegrality`,
   `prefixEnvelope_upper_certifies_nonIntegrality`,
   `halfLength_prefix_certifies_exponential_family_nonIntegral`)**:
   For *any* cycle-admissible pattern `P : CyclePattern 3` with known totals `(x, y)` and initial
   segment `(σ_0, ..., σ_r)` (`r < y`, leaving `u = y - 1 - r` unread entries and requiring **no**
   ordering hypothesis on the orbit), `cycleKernelNat 3 P` is sandwiched inside the sharp
   suffix-free envelope `[prefixCycleKernelMin y r σ, prefixCycleKernelMax x y r σ]` while
   `(2^x - 3^y) * n₀ ≡ 3^u * prefixKernelNat 3 (r + 1) σ (mod 2^(σ_r + 1))`. Whenever the unique
   canonical residue `R < 2^(σ_r + 1)` has no lift `R + t * 2^(σ_r + 1)` in `[C_min / D, C_max / D]`
   (in particular whenever `C_max < (2^x - 3^y) * R`), *every* completion of `(x, y, σ_0, ..., σ_r)`
   is unconditionally certified non-integral in `O(r + log y)` operations without reading
   `(σ_{r+1}, ..., σ_{y-1})`. In `halfLength_prefix_certifies_exponential_family_nonIntegral`, we
   prove that for every `m ≥ 2` at `(x, y) = (5 m, 2 m)`, inspecting only the first half
   `σ_k = 3 k` (`0 ≤ k ≤ m`) simultaneously certifies non-integrality across all `C(2 m - 1, m - 1)`
   admissible completions of the unread second half.
2. **`(x, y)`-Free Contracting-Prefix Pruning for `m₀ ≤ mᵣ`-Ordered Orbits
   (`ghostCyclePadic_prefix_congruence`, `contractingPrefix_pins_minimum_oddCycle`)**:
   Without specifying `(x, y)` in advance, any prefix `(σ_0, ..., σ_r)` fixes `n₀ mod 2^(σ_r)`, and
   for any positive-integer `3 n + 1` odd-Syracuse orbit satisfying `m 0 ≤ m r` (such as a cycle
   canonically anchored at its minimum odd element) with `2 * r ≤ σ_r` (`1 ≤ r`), uniquely pins
   `m 0 = R_r` and forces `(2^(σ_r) - 3^r) * R_r ≤ prefixKernelNat 3 r σ`; failing this inequality
   excludes completions satisfying `m 0 ≤ m r`.
3. **Fixed-Prefix Two-Sided Ambiguity Even at Identical Totals `(x, y)`
   (`sameTotals_prefix_ambiguity`, `prefix_tail_blindness_impossibility`)**:
   For every `r : ℕ`, even at the identical totals `(x, y) = (2 r + 6, r + 3)` (as well as across
   varying totals), the specific prefix `σ_k = 2 k` (`0 ≤ k ≤ r`) admits both an integral completion
   (`ghostCycleRat = 1`) and a strictly non-integral completion
   (`ghostCycleRat = (58 * 4^r - 27 * 3^r) / (64 * 4^r - 27 * 3^r) ∈ (0, 1)`), showing that no
   prefix algorithm can decide integrality in *both* directions on that prefix (while leaving open
   sound one-sided certificates on other prefixes, such as (1)).
4. **First-Principles `2`-Dimensional Non-Semilinearity of Cycle Integrality
   (`not_isSemilinearSet2D_cycleIntegrality`)**:
   Formalizes directly from the definition of `2`-dimensional semilinear sets (`ℕ × ℕ`) that for
   every `q ≥ 1` and `y ≥ 1`, `{(x, c) ∈ ℕ × ℕ | q ^ y < 2 ^ x ∧ (2 ^ x - q ^ y) ∣ c}` is not
   semilinear (`arXiv:2601.12772v1` Theorem 7.2).
-/

namespace TruthMines.CollatzGhostCyclesAndAdicBarriers

section PrefixCongruenceAndMinimumCertificate

/-- Initial length-`r` prefix kernel sum `∑_{j = 0}^{r - 1} q^{r - 1 - j} 2^{σ_j}`. -/
def prefixKernelNat (q r : ℕ) (σ : ℕ → ℕ) : ℕ :=
  ∑ j ∈ Finset.range r, q ^ (r - 1 - j) * 2 ^ (σ j)

/-- Exact prefix-suffix decomposition of `cycleKernelNat q P` at any prefix index `r : Fin P.y`:
`cycleKernelNat q P = q^(y - r) * prefixKernel + tail`, where `2^(P.σ r)` divides `tail`. -/
theorem cycleKernelNat_prefix_split (q : ℕ) (P : CyclePattern q) (r : Fin P.y) :
    ∃ tail : ℕ,
      cycleKernelNat q P =
        q ^ (P.y - r.1) *
          prefixKernelNat q r.1 (fun j => if hj : j < P.y then P.σ ⟨j, hj⟩ else 0) +
          2 ^ (P.σ r) * tail := by
  have hr_le : r.1 ≤ P.y := le_of_lt r.2
  let f (j : ℕ) : ℕ :=
    if hj : j < P.y then q ^ (P.y - 1 - j) * 2 ^ (P.σ ⟨j, hj⟩) else 0
  have hker : cycleKernelNat q P = ∑ j ∈ Finset.range P.y, f j :=
    cycleKernelNat_eq_sum_range q P
  have hsplit : P.y = r.1 + (P.y - r.1) := (Nat.add_sub_of_le hr_le).symm
  have hker' : cycleKernelNat q P =
      (∑ j ∈ Finset.range r.1, f j) + ∑ t ∈ Finset.range (P.y - r.1), f (r.1 + t) := by
    rw [hker]
    conv_lhs => rw [hsplit]
    exact Finset.sum_range_add f r.1 (P.y - r.1)
  have hhead :
      (∑ j ∈ Finset.range r.1, f j) =
        q ^ (P.y - r.1) *
          prefixKernelNat q r.1 (fun j => if hj : j < P.y then P.σ ⟨j, hj⟩ else 0) := by
    unfold prefixKernelNat
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj_r : j < r.1 := Finset.mem_range.mp hj
    have hj_y : j < P.y := lt_trans hj_r r.2
    dsimp [f]
    simp only [hj_y, ↓reduceDIte]
    have hexp : P.y - 1 - j = (P.y - r.1) + (r.1 - 1 - j) := by omega
    rw [hexp, pow_add]
    ring
  have htail_dvd : 2 ^ (P.σ r) ∣ ∑ t ∈ Finset.range (P.y - r.1), f (r.1 + t) := by
    refine Finset.dvd_sum fun t ht => ?_
    have ht_lt : t < P.y - r.1 := Finset.mem_range.mp ht
    have hrt_y : r.1 + t < P.y := by omega
    dsimp [f]
    simp only [hrt_y, ↓reduceDIte]
    have hσ_le : P.σ r ≤ P.σ ⟨r.1 + t, hrt_y⟩ := by
      rcases Nat.eq_zero_or_pos t with rfl | htp
      · simp
      · exact le_of_lt (P.strictMono_σ (Fin.lt_def.mpr (by dsimp; omega)))
    exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow 2 hσ_le) _
  rcases htail_dvd with ⟨tail, htail⟩
  exact ⟨tail, by rw [hker', hhead, htail]⟩

/-- **Suffix- and `(x, y)`-Independent `2`-Adic Prefix Congruence**:
for any odd `q`, any `d`, any cycle-admissible pattern `P : CyclePattern q`, and any prefix index
`r : Fin P.y`, `(2 : ℤ_[2]) ^ (P.σ r)` divides `q^r * ghostCyclePadic hq d P + d * prefixKernelNat`,
pinning `ghostCyclePadic hq d P mod 2^(P.σ r)` purely from `(σ_0, ..., σ_r)`. -/
theorem ghostCyclePadic_prefix_congruence {q : ℕ} (hq : Odd q) (d : ℕ)
    (P : CyclePattern q) (r : Fin P.y) :
    (2 : ℤ_[2]) ^ (P.σ r) ∣
      ((q : ℤ_[2]) ^ r.1 * ghostCyclePadic hq d P +
        (d : ℤ_[2]) *
          (prefixKernelNat q r.1 (fun j => if hj : j < P.y then P.σ ⟨j, hj⟩ else 0) : ℤ_[2])) := by
  obtain ⟨tail, hsplit⟩ := cycleKernelNat_prefix_split q P r
  set pref := prefixKernelNat q r.1 (fun j => if hj : j < P.y then P.σ ⟨j, hj⟩ else 0)
  have hmul := ghostCyclePadic_mul_denom hq d P
  unfold cycleDenomInt at hmul
  have hId :
      (q : ℤ_[2]) ^ (P.y - r.1) *
          ((q : ℤ_[2]) ^ r.1 * ghostCyclePadic hq d P + (d : ℤ_[2]) * (pref : ℤ_[2])) =
        (2 : ℤ_[2]) ^ P.x * ghostCyclePadic hq d P -
          (d : ℤ_[2]) * (2 : ℤ_[2]) ^ (P.σ r) * (tail : ℤ_[2]) := by
    have hpow_q : (q : ℤ_[2]) ^ (P.y - r.1) * (q : ℤ_[2]) ^ r.1 = (q : ℤ_[2]) ^ P.y := by
      rw [← pow_add]
      congr 1
      have := r.2
      omega
    have hker_cast :
        ((d * cycleKernelNat q P : ℕ) : ℤ_[2]) =
          (d : ℤ_[2]) * (q : ℤ_[2]) ^ (P.y - r.1) * (pref : ℤ_[2]) +
            (d : ℤ_[2]) * (2 : ℤ_[2]) ^ (P.σ r) * (tail : ℤ_[2]) := by
      rw [hsplit]
      push_cast
      ring
    push_cast at hmul hker_cast
    calc
      (q : ℤ_[2]) ^ (P.y - r.1) *
          ((q : ℤ_[2]) ^ r.1 * ghostCyclePadic hq d P + (d : ℤ_[2]) * (pref : ℤ_[2]))
        = ((q : ℤ_[2]) ^ (P.y - r.1) * (q : ℤ_[2]) ^ r.1) * ghostCyclePadic hq d P +
            (d : ℤ_[2]) * (q : ℤ_[2]) ^ (P.y - r.1) * (pref : ℤ_[2]) := by ring
      _ = (q : ℤ_[2]) ^ P.y * ghostCyclePadic hq d P +
            (d : ℤ_[2]) * (q : ℤ_[2]) ^ (P.y - r.1) * (pref : ℤ_[2]) := by rw [hpow_q]
      _ = (2 : ℤ_[2]) ^ P.x * ghostCyclePadic hq d P -
            (d : ℤ_[2]) * (2 : ℤ_[2]) ^ (P.σ r) * (tail : ℤ_[2]) := by
          linear_combination -hmul - hker_cast
  have hdvd_rhs :
      (2 : ℤ_[2]) ^ (P.σ r) ∣
        ((2 : ℤ_[2]) ^ P.x * ghostCyclePadic hq d P -
          (d : ℤ_[2]) * (2 : ℤ_[2]) ^ (P.σ r) * (tail : ℤ_[2])) := by
    have hle_x : P.σ r ≤ P.x := le_of_lt (P.σ_lt_x r)
    exact dvd_sub
      (dvd_mul_of_dvd_left (pow_dvd_pow (2 : ℤ_[2]) hle_x) _)
      ⟨(d : ℤ_[2]) * (tail : ℤ_[2]), by ring⟩
  rw [← hId] at hdvd_rhs
  have hq_unit : IsUnit ((q : ℤ_[2]) ^ (P.y - r.1)) := by
    refine IsUnit.pow _ ?_
    have hqZ : Odd (q : ℤ) := by rcases hq with ⟨m, rfl⟩; exact ⟨m, by push_cast; ring⟩
    simpa using isUnit_intCast_padicTwo_of_odd hqZ
  rcases hdvd_rhs with ⟨c, hc⟩
  refine ⟨↑hq_unit.unit⁻¹ * c, ?_⟩
  calc
    (q : ℤ_[2]) ^ r.1 * ghostCyclePadic hq d P + (d : ℤ_[2]) * (pref : ℤ_[2])
      = ↑hq_unit.unit⁻¹ *
          ((q : ℤ_[2]) ^ (P.y - r.1) *
            ((q : ℤ_[2]) ^ r.1 * ghostCyclePadic hq d P + (d : ℤ_[2]) * (pref : ℤ_[2]))) := by
        rw [← mul_assoc, IsUnit.val_inv_mul hq_unit, one_mul]
    _ = ↑hq_unit.unit⁻¹ * ((2 : ℤ_[2]) ^ (P.σ r) * c) := by rw [hc]
    _ = (2 : ℤ_[2]) ^ (P.σ r) * (↑hq_unit.unit⁻¹ * c) := by ring

/-- Upper bound `prefixKernelNat 3 r σ ≤ 2^(σ r - r) * (3^r - 2^r)` for any strictly increasing
sequence `σ`. -/
theorem prefixKernelNat_three_le (r : ℕ) (σ : ℕ → ℕ) (hinc : ∀ k < r, σ k < σ (k + 1)) :
    prefixKernelNat 3 r σ ≤ 2 ^ (σ r - r) * (3 ^ r - 2 ^ r) := by
  have hgap : ∀ j ≤ r, σ j + (r - j) ≤ σ r := by
    intro j hj
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hj
    have hstep : ∀ u : ℕ, j + u ≤ r → σ j + u ≤ σ (j + u) := by
      intro u
      induction u with
      | zero => intro _; rw [Nat.add_zero, Nat.add_zero]
      | succ u ih =>
        intro hju
        have h1 := ih (by omega)
        have h2 := hinc (j + u) (by omega)
        have heq : j + (u + 1) = j + u + 1 := by omega
        rw [heq]
        omega
    have hfinal := hstep t (by omega)
    rw [← ht] at hfinal
    omega
  have hgeom : ∀ n : ℕ, (∑ j ∈ Finset.range n, 3 ^ (n - 1 - j) * 2 ^ j) = 3 ^ n - 2 ^ n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Finset.sum_range_succ]
      simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
      have hrew :
          (∑ j ∈ Finset.range n, 3 ^ (n - j) * 2 ^ j) =
            3 * ∑ j ∈ Finset.range n, 3 ^ (n - 1 - j) * 2 ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj' : j < n := Finset.mem_range.mp hj
        have hexp : n - j = (n - 1 - j) + 1 := by omega
        rw [hexp, pow_succ']
        ring
      rw [hrew, ih]
      have h2le3 : 2 ^ n ≤ 3 ^ n := Nat.pow_le_pow_left (by decide) n
      have h2le3' : 2 ^ (n + 1) ≤ 3 ^ (n + 1) := Nat.pow_le_pow_left (by decide) (n + 1)
      rw [pow_succ', pow_succ']
      omega
  unfold prefixKernelNat
  rw [← hgeom r, Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  have hj_lt : j < r := Finset.mem_range.mp hj
  have hσ_le : σ j ≤ (σ r - r) + j := by
    have := hgap j (le_of_lt hj_lt)
    omega
  calc
    3 ^ (r - 1 - j) * 2 ^ σ j
      ≤ 3 ^ (r - 1 - j) * 2 ^ ((σ r - r) + j) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hσ_le)
    _ = 2 ^ (σ r - r) * (3 ^ (r - 1 - j) * 2 ^ j) := by rw [pow_add]; ring

/-- Whenever `1 ≤ r` and `2 * r ≤ σ r`, `prefixKernelNat 3 r σ < 2^(σ r) * (2^(σ r) - 3^r)`. -/
theorem prefixKernelNat_three_lt_window {r : ℕ} (hr : 1 ≤ r) (σ : ℕ → ℕ)
    (hinc : ∀ k < r, σ k < σ (k + 1)) (h2r : 2 * r ≤ σ r) :
    prefixKernelNat 3 r σ < 2 ^ (σ r) * (2 ^ (σ r) - 3 ^ r) := by
  have hub := prefixKernelNat_three_le r σ hinc
  have hconv : ∀ n : ℕ, 3 ^ n - 2 ^ n ≤ 4 ^ n - 3 ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h23 : 2 ^ n ≤ 3 ^ n := Nat.pow_le_pow_left (by decide) n
      have h34 : 3 ^ n ≤ 4 ^ n := Nat.pow_le_pow_left (by decide) n
      rw [pow_succ', pow_succ', pow_succ']
      omega
  have h3_lt_4 : 3 ^ r < 4 ^ r := Nat.pow_lt_pow_left (by decide) (by omega)
  have h4_le_σ : 4 ^ r ≤ 2 ^ (σ r) := by
    have h4 : 4 ^ r = 2 ^ (2 * r) := by
      have : (4 : ℕ) = 2 ^ 2 := by decide
      rw [this, ← pow_mul]
    rw [h4]
    exact Nat.pow_le_pow_right (by decide) h2r
  have hpos_diff : 0 < 2 ^ (σ r) - 3 ^ r := by omega
  have h2r_gt1 : 1 < 2 ^ r := Nat.one_lt_pow (by omega) (by decide)
  have hlt_inner : 3 ^ r - 2 ^ r < 2 ^ r * (2 ^ (σ r) - 3 ^ r) := by
    have h1 : 3 ^ r - 2 ^ r ≤ 2 ^ (σ r) - 3 ^ r :=
      le_trans (hconv r) (Nat.sub_le_sub_right h4_le_σ _)
    have h2 : 1 * (2 ^ (σ r) - 3 ^ r) < 2 ^ r * (2 ^ (σ r) - 3 ^ r) :=
      Nat.mul_lt_mul_of_pos_right h2r_gt1 hpos_diff
    omega
  have hpow_split : 2 ^ (σ r) = 2 ^ (σ r - r) * 2 ^ r := by
    rw [← pow_add]
    congr 1
    omega
  calc
    prefixKernelNat 3 r σ ≤ 2 ^ (σ r - r) * (3 ^ r - 2 ^ r) := hub
    _ < 2 ^ (σ r - r) * (2 ^ r * (2 ^ (σ r) - 3 ^ r)) :=
        Nat.mul_lt_mul_of_pos_left hlt_inner (Nat.pow_pos (by decide))
    _ = 2 ^ (σ r) * (2 ^ (σ r) - 3 ^ r) := by rw [← mul_assoc, ← hpow_split]

/-- **`(x, y)`-Free Contracting-Prefix Pruning Certificate Under `m 0 ≤ m r`
(cf. `arXiv:2601.12772v1` Appendix A.2)**:
let `m : ℕ → ℕ` be any positive-integer `3 n + 1` odd-Syracuse trajectory satisfying `m 0 ≤ m r`
(`1 ≤ r`, e.g. a cycle canonically anchored at its minimum odd element), with contracting prefix
`2 * r ≤ σ r` (`σ 0 = 0`, `σ` strictly increasing). If `R_r < 2 ^ (σ r)` is the unique canonical
prefix residue satisfying `2 ^ (σ r) ∣ (3 ^ r * R_r + prefixKernelNat 3 r σ)`, then `m 0 = R_r` and
`(2 ^ (σ r) - 3 ^ r) * R_r ≤ prefixKernelNat 3 r σ`; failing this inequality excludes any
completion with `m 0 ≤ m r`. -/
theorem contractingPrefix_pins_minimum_oddCycle {r : ℕ} (hr : 1 ≤ r)
    (m σ : ℕ → ℕ) (hσ0 : σ 0 = 0)
    (hlt : ∀ k < r, σ k < σ (k + 1))
    (hodd : ∀ k < r, Odd (m k))
    (htr : ∀ k < r, 3 * m k + 1 = 2 ^ (σ (k + 1) - σ k) * m (k + 1))
    (hmin : m 0 ≤ m r) (h2r : 2 * r ≤ σ r)
    {R_r : ℕ} (hR_lt : R_r < 2 ^ (σ r))
    (hR_cong : 2 ^ (σ r) ∣ (3 ^ r * R_r + prefixKernelNat 3 r σ)) :
    m 0 = R_r ∧ (2 ^ (σ r) - 3 ^ r) * R_r ≤ prefixKernelNat 3 r σ := by
  obtain ⟨_, _, htel⟩ := oddOrbit_telescope 3 1 r m σ hσ0 hlt hodd htr
  simp only [one_mul] at htel
  change 2 ^ σ r * m r = 3 ^ r * m 0 + prefixKernelNat 3 r σ at htel
  have h3_lt_2σ : 3 ^ r < 2 ^ (σ r) := by
    have h1 : 3 ^ r < 4 ^ r := Nat.pow_lt_pow_left (by decide) (by omega)
    have h2 : 4 ^ r ≤ 2 ^ (σ r) := by
      have : 4 ^ r = 2 ^ (2 * r) := by
        have h4 : (4 : ℕ) = 2 ^ 2 := by decide
        rw [h4, ← pow_mul]
      rw [this]
      exact Nat.pow_le_pow_right (by decide) h2r
    exact lt_of_lt_of_le h1 h2
  have harch : (2 ^ (σ r) - 3 ^ r) * m 0 ≤ prefixKernelNat 3 r σ := by
    have hle : 2 ^ (σ r) * m 0 ≤ 2 ^ (σ r) * m r := Nat.mul_le_mul_left _ hmin
    rw [htel] at hle
    rw [Nat.sub_mul]
    omega
  have hm0_lt : m 0 < 2 ^ (σ r) := by
    have hwin := prefixKernelNat_three_lt_window hr σ hlt h2r
    have hpos : 0 < 2 ^ (σ r) - 3 ^ r := by omega
    by_contra hge
    have hge' : 2 ^ (σ r) ≤ m 0 := by omega
    have hmul_le : (2 ^ (σ r) - 3 ^ r) * 2 ^ (σ r) ≤ (2 ^ (σ r) - 3 ^ r) * m 0 :=
      Nat.mul_le_mul_left _ hge'
    rw [mul_comm] at hmul_le
    omega
  -- Both `m 0` and `R_r` lie in `[0, 2^(σ r))` and satisfy `3^r * z + pref ≡ 0 (mod 2^(σ r))`:
  have hm0_cong : 2 ^ (σ r) ∣ (3 ^ r * m 0 + prefixKernelNat 3 r σ) :=
    ⟨m r, htel.symm⟩
  have heq : m 0 = R_r := by
    have hZ_m : ((2 ^ (σ r) : ℕ) : ℤ) ∣ ((3 ^ r * m 0 + prefixKernelNat 3 r σ : ℕ) : ℤ) :=
      Int.natCast_dvd_natCast.mpr hm0_cong
    have hZ_R : ((2 ^ (σ r) : ℕ) : ℤ) ∣ ((3 ^ r * R_r + prefixKernelNat 3 r σ : ℕ) : ℤ) :=
      Int.natCast_dvd_natCast.mpr hR_cong
    have hZ_diff : ((2 ^ (σ r) : ℕ) : ℤ) ∣ (3 : ℤ) ^ r * ((m 0 : ℤ) - (R_r : ℤ)) := by
      have hsub := dvd_sub hZ_m hZ_R
      have halg : ((3 ^ r * m 0 + prefixKernelNat 3 r σ : ℕ) : ℤ) -
          ((3 ^ r * R_r + prefixKernelNat 3 r σ : ℕ) : ℤ) =
          (3 : ℤ) ^ r * ((m 0 : ℤ) - (R_r : ℤ)) := by push_cast; ring
      rwa [halg] at hsub
    have hcop_nat : Nat.Coprime (2 ^ (σ r)) (3 ^ r) :=
      Nat.Coprime.pow (σ r) r (by decide : Nat.Coprime 2 3)
    have hcop_int : IsCoprime ((2 ^ (σ r) : ℕ) : ℤ) ((3 : ℤ) ^ r) := by
      have := hcop_nat.isCoprime
      simpa using this
    have hdvd_diff : ((2 ^ (σ r) : ℕ) : ℤ) ∣ ((m 0 : ℤ) - (R_r : ℤ)) :=
      hcop_int.dvd_of_dvd_mul_left hZ_diff
    rcases hdvd_diff with ⟨k, hk⟩
    have hk0 : k = 0 := by
      by_contra hknz
      rcases lt_or_gt_of_ne hknz with hk_neg | hk_pos
      · have hle1 : ((2 ^ (σ r) : ℕ) : ℤ) * k ≤ - ((2 ^ (σ r) : ℕ) : ℤ) := by
          have : k ≤ -1 := by omega
          nlinarith
        omega
      · have hge1 : ((2 ^ (σ r) : ℕ) : ℤ) ≤ ((2 ^ (σ r) : ℕ) : ℤ) * k := by
          have : 1 ≤ k := by omega
          nlinarith
        omega
    rw [hk0, mul_zero] at hk
    omega
  rw [← heq]
  exact ⟨rfl, harch⟩

end PrefixCongruenceAndMinimumCertificate

section AllLengthPrefixTailBlindness

/-- Integral completion `(y = r + 1, x = 2(r + 1), σ_k = 2 k)` of the prefix `σ_k = 2 k` (`k ≤ r`). -/
def trivialPrefixIntegralCompletion (r : ℕ) : CyclePattern 3 where
  y := r + 1
  x := 2 * (r + 1)
  σ := fun k => 2 * k.1
  y_pos := by omega
  strictMono_σ := fun _ _ hab => by dsimp; omega
  σ_lt_x := fun k => by have := k.2; omega
  pow_lt := by
    have h4 : 2 ^ (2 * (r + 1)) = 4 ^ (r + 1) := by
      have : (4 : ℕ) = 2 ^ 2 := by decide
      rw [this, ← pow_mul]
    rw [h4]
    exact Nat.pow_lt_pow_left (by decide) (by omega)

/-- Non-integral completion `(y = r + 2, x = 2 r + 4, σ_k = 2 k` for `k ≤ r`, `σ_{r+1} = 2 r + 1)`
sharing the identical initial prefix `(σ_0, ..., σ_r) = (0, 2, ..., 2 r)`. -/
def trivialPrefixNonIntegralCompletion (r : ℕ) : CyclePattern 3 where
  y := r + 2
  x := 2 * r + 4
  σ := fun k => if k.1 ≤ r then 2 * k.1 else 2 * r + 1
  y_pos := by omega
  strictMono_σ := fun a b hab => by
    have ha := a.2
    have hb := b.2
    have hab' : a.1 < b.1 := hab
    dsimp
    split_ifs <;> omega
  σ_lt_x := fun k => by
    split_ifs <;> omega
  pow_lt := by
    have h2 : 2 ^ (2 * r + 4) = 16 * 4 ^ r := by
      calc
        2 ^ (2 * r + 4) = 2 ^ (2 * r) * 2 ^ 4 := pow_add 2 (2 * r) 4
        _ = (2 ^ 2) ^ r * 16 := by rw [pow_mul]; norm_num
        _ = 16 * 4 ^ r := by ring
    have h3 : 3 ^ (r + 2) = 9 * 3 ^ r := by rw [pow_add]; ring
    rw [h2, h3]
    have hle : 3 ^ r ≤ 4 ^ r := Nat.pow_le_pow_left (by decide) r
    have hpos : 0 < 4 ^ r := Nat.pow_pos (by decide)
    omega

theorem sum_three_four_geom (n : ℕ) :
    (∑ j ∈ Finset.range n, 3 ^ (n - 1 - j) * 2 ^ (2 * j)) = 4 ^ n - 3 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
    have h4 : 2 ^ (2 * n) = 4 ^ n := by
      have : (4 : ℕ) = 2 ^ 2 := by decide
      rw [this, ← pow_mul]
    rw [h4]
    have hrew :
        (∑ j ∈ Finset.range n, 3 ^ (n - j) * 2 ^ (2 * j)) =
          3 * ∑ j ∈ Finset.range n, 3 ^ (n - 1 - j) * 2 ^ (2 * j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j < n := Finset.mem_range.mp hj
      have hexp : n - j = (n - 1 - j) + 1 := by omega
      rw [hexp, pow_succ']
      ring
    rw [hrew, ih]
    have hle : 3 ^ n ≤ 4 ^ n := Nat.pow_le_pow_left (by decide) n
    have hle1 : 3 ^ (n + 1) ≤ 4 ^ (n + 1) := Nat.pow_le_pow_left (by decide) (n + 1)
    rw [pow_succ', pow_succ']
    omega

/-- **Fixed-Prefix Ambiguity Across Varying Totals `(x, y)` (cf. `arXiv:2601.12772v1` Appendix A.2)**:
for every initial prefix length `r : ℕ`, the two odd-anchored cycle-admissible patterns
`P_int := trivialPrefixIntegralCompletion r` and `P_non := trivialPrefixNonIntegralCompletion r`
agree on all `r + 1` prefix entries `0 ≤ k ≤ r` (`σ_k = 2 k`), yet `P_int` has integral ghost cycle
`1` while `P_non` has strictly non-integral ghost cycle `0 < ghostCycleRat 3 1 P_non < 1`
(`∀ z : ℤ, ghostCyclePadic h3 1 P_non ≠ (z : ℤ_[2])`). See `sameTotals_prefix_ambiguity` below for
the corresponding ambiguity witness with identical totals `(x, y)`. -/
theorem prefix_tail_blindness_impossibility (r : ℕ) :
    let h3 : Odd 3 := ⟨1, rfl⟩
    let P_int := trivialPrefixIntegralCompletion r
    let P_non := trivialPrefixNonIntegralCompletion r
    P_int.IsOddAnchored ∧ P_non.IsOddAnchored ∧
      (∀ (k : ℕ) (hk1 : k ≤ r),
        P_int.σ ⟨k, by dsimp [P_int, trivialPrefixIntegralCompletion]; omega⟩ =
          P_non.σ ⟨k, by dsimp [P_non, trivialPrefixNonIntegralCompletion]; omega⟩) ∧
      ghostCycleRat 3 1 P_int = 1 ∧
      ghostCyclePadic h3 1 P_int = 1 ∧
      0 < ghostCycleRat 3 1 P_non ∧
      ghostCycleRat 3 1 P_non < 1 ∧
      (∀ z : ℤ, ghostCyclePadic h3 1 P_non ≠ (z : ℤ_[2])) := by
  intro h3 P_int P_non
  have hanc1 : P_int.IsOddAnchored := rfl
  have hanc2 : P_non.IsOddAnchored := by
    change (if (0 : ℕ) ≤ r then 2 * 0 else 2 * r + 1) = 0
    simp
  have hagree : ∀ (k : ℕ) (hk1 : k ≤ r),
      P_int.σ ⟨k, by dsimp [P_int, trivialPrefixIntegralCompletion]; omega⟩ =
        P_non.σ ⟨k, by dsimp [P_non, trivialPrefixNonIntegralCompletion]; omega⟩ := by
    intro k hk1
    change 2 * k = (if k ≤ r then 2 * k else 2 * r + 1)
    simp [hk1]
  have hker_int : cycleKernelNat 3 P_int = 4 ^ (r + 1) - 3 ^ (r + 1) := by
    change (∑ k : Fin (r + 1), 3 ^ ((r + 1) - 1 - k.1) * 2 ^ (2 * k.1)) = _
    rw [Fin.sum_univ_eq_sum_range (fun k => 3 ^ ((r + 1) - 1 - k) * 2 ^ (2 * k)) (r + 1)]
    exact sum_three_four_geom (r + 1)
  have hden_int : cycleDenomInt 3 P_int = ((4 ^ (r + 1) - 3 ^ (r + 1) : ℕ) : ℤ) := by
    change (2 : ℤ) ^ (2 * (r + 1)) - (3 : ℤ) ^ (r + 1) = _
    have h4 : (2 : ℤ) ^ (2 * (r + 1)) = (4 : ℤ) ^ (r + 1) := by
      have : (4 : ℤ) = (2 : ℤ) ^ 2 := by norm_num
      rw [this, ← pow_mul]
    rw [h4]
    have hle : 3 ^ (r + 1) ≤ 4 ^ (r + 1) := Nat.pow_le_pow_left (by decide) (r + 1)
    rw [Nat.cast_sub hle]
    push_cast
    rfl
  have hrat_int : ghostCycleRat 3 1 P_int = 1 := by
    unfold ghostCycleRat
    have hpos := cycleDenomInt_pos P_int
    rw [one_mul, hker_int, hden_int]
    have hposQ : (0 : ℚ) < ((4 ^ (r + 1) - 3 ^ (r + 1) : ℕ) : ℚ) := by
      have : (0 : ℤ) < ((4 ^ (r + 1) - 3 ^ (r + 1) : ℕ) : ℤ) := by rw [← hden_int]; exact hpos
      exact_mod_cast this
    rw [Int.cast_natCast]
    exact div_self hposQ.ne'
  have hpadic_int : ghostCyclePadic h3 1 P_int = 1 := by
    symm
    rw [eq_ghostCyclePadic_iff, mul_one, one_mul, hker_int, hden_int, Int.cast_natCast]
  -- Compute `cycleKernelNat 3 P_non = 14 * 4^r - 9 * 3^r` and `cycleDenomInt 3 P_non = 16 * 4^r - 9 * 3^r`:
  have hker_non : (cycleKernelNat 3 P_non : ℤ) = 14 * (4 : ℤ) ^ r - 9 * (3 : ℤ) ^ r := by
    have hnat : cycleKernelNat 3 P_non = 9 * (4 ^ r - 3 ^ r) + 3 * 4 ^ r + 2 * 4 ^ r := by
      change (∑ k : Fin (r + 2),
        3 ^ (r + 2 - 1 - k.1) * 2 ^ (if k.1 ≤ r then 2 * k.1 else 2 * r + 1)) = _
      rw [Fin.sum_univ_eq_sum_range
        (fun k => 3 ^ (r + 2 - 1 - k) * 2 ^ (if k ≤ r then 2 * k else 2 * r + 1)) (r + 2)]
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have hnot : ¬ (r + 1 ≤ r) := by omega
      simp only [le_rfl, hnot, ↓reduceIte]
      have hhead :
          (∑ k ∈ Finset.range r,
            3 ^ (r + 2 - 1 - k) * 2 ^ (if k ≤ r then 2 * k else 2 * r + 1)) =
          9 * (4 ^ r - 3 ^ r) := by
        rw [← sum_three_four_geom r, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk_r : k < r := Finset.mem_range.mp hk
        have hk_le : k ≤ r := le_of_lt hk_r
        simp only [hk_le, ↓reduceIte]
        have hexp : r + 2 - 1 - k = (r - 1 - k) + 2 := by omega
        rw [hexp, pow_add]
        ring
      rw [hhead]
      have h2r : 2 ^ (2 * r) = 4 ^ r := by
        have : (4 : ℕ) = 2 ^ 2 := by decide
        rw [this, ← pow_mul]
      have h2r1 : 2 ^ (2 * r + 1) = 2 * 4 ^ r := by rw [pow_succ', h2r]
      have hsub1 : r + 2 - 1 - r = 1 := by omega
      have hsub2 : r + 2 - 1 - (r + 1) = 0 := by omega
      rw [hsub1, hsub2, h2r, h2r1]
      ring
    rw [hnat]
    have hle : 3 ^ r ≤ 4 ^ r := Nat.pow_le_pow_left (by decide) r
    push_cast [Nat.cast_sub hle]
    ring
  have hden_non : cycleDenomInt 3 P_non = 16 * (4 : ℤ) ^ r - 9 * (3 : ℤ) ^ r := by
    unfold cycleDenomInt
    dsimp [P_non, trivialPrefixNonIntegralCompletion]
    have h2 : (2 : ℤ) ^ (2 * r + 4) = 16 * (4 : ℤ) ^ r := by
      rw [pow_add, pow_mul]
      norm_num
      ring
    have h3' : (3 : ℤ) ^ (r + 2) = 9 * (3 : ℤ) ^ r := by rw [pow_add]; ring
    rw [h2, h3']
  have hle34Z : (3 : ℤ) ^ r ≤ (4 : ℤ) ^ r :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) r
  have hpos4Z : (0 : ℤ) < (4 : ℤ) ^ r := by positivity
  have hker_posZ : (0 : ℤ) < (cycleKernelNat 3 P_non : ℤ) := by linarith
  have hker_lt_den : (cycleKernelNat 3 P_non : ℤ) < cycleDenomInt 3 P_non := by linarith
  have hrat_pos : 0 < ghostCycleRat 3 1 P_non :=
    ghostCycleRat_pos (by decide) (by decide) P_non
  have hrat_lt1 : ghostCycleRat 3 1 P_non < 1 := by
    unfold ghostCycleRat
    rw [one_mul, div_lt_one (by exact_mod_cast cycleDenomInt_pos P_non)]
    exact_mod_cast hker_lt_den
  have hnot_int_padic : ∀ z : ℤ, ghostCyclePadic h3 1 P_non ≠ (z : ℤ_[2]) := by
    intro z hz
    have hmul := ghostCyclePadic_mul_denom h3 1 P_non
    rw [hz, one_mul] at hmul
    have hZ_eq : cycleDenomInt 3 P_non * z = (cycleKernelNat 3 P_non : ℤ) := by
      apply Int.cast_injective (α := ℤ_[2])
      push_cast
      exact hmul
    rcases le_or_gt z 0 with hz_le | hz_gt
    · have : cycleDenomInt 3 P_non * z ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (le_of_lt (cycleDenomInt_pos P_non)) hz_le
      linarith
    · have hz1 : 1 ≤ z := by omega
      have : cycleDenomInt 3 P_non ≤ cycleDenomInt 3 P_non * z :=
        le_mul_of_one_le_right (le_of_lt (cycleDenomInt_pos P_non)) hz1
      linarith
  exact ⟨hanc1, hanc2, hagree, hrat_int, hpadic_int, hrat_pos, hrat_lt1, hnot_int_padic⟩

/-- Integral completion at fixed totals `(y = r + 3, x = 2 r + 6)` of the prefix `σ_k = 2 k`
(`0 ≤ k ≤ r`). -/
def sameTotalsIntegralCompletion (r : ℕ) : CyclePattern 3 :=
  trivialPrefixIntegralCompletion (r + 2)

/-- Non-integral completion at the *identical* totals `(y = r + 3, x = 2 r + 6)` sharing the
initial prefix `σ_k = 2 k` (`0 ≤ k ≤ r`), with `σ_{r+1} = 2 r + 1` and `σ_{r+2} = 2 r + 4`. -/
def sameTotalsNonIntegralCompletion (r : ℕ) : CyclePattern 3 where
  y := r + 3
  x := 2 * (r + 2 + 1)
  σ := fun k =>
    if k.1 ≤ r then 2 * k.1
    else if k.1 = r + 1 then 2 * r + 1
    else 2 * r + 4
  y_pos := by omega
  strictMono_σ := fun a b hab => by
    have ha := a.2
    have hb := b.2
    have hab' : a.1 < b.1 := hab
    dsimp
    split_ifs <;> omega
  σ_lt_x := fun k => by
    have hk := k.2
    split_ifs <;> omega
  pow_lt := (trivialPrefixIntegralCompletion (r + 2)).pow_lt

/-- **Fixed-Prefix Two-Sided Ambiguity at Identical Totals `(x, y)`**:
for every prefix length `r : ℕ`, `sameTotalsIntegralCompletion r` and
`sameTotalsNonIntegralCompletion r` have the *same* odd-step count `y = r + 3` and the *same*
even-step count `x = 2 r + 6`, and agree on all `r + 1` initial entries `0 ≤ k ≤ r` (`σ_k = 2 k`),
yet the former has integral ghost cycle `1` while the latter has strictly non-integral ghost cycle
`(58 * 4^r - 27 * 3^r) / (64 * 4^r - 27 * 3^r) ∈ (0, 1)`. -/
theorem sameTotals_prefix_ambiguity (r : ℕ) :
    let hthree : Odd 3 := ⟨1, rfl⟩
    let Pint := sameTotalsIntegralCompletion r
    let Pnon := sameTotalsNonIntegralCompletion r
    Pint.y = Pnon.y ∧ Pint.x = Pnon.x ∧
      Pint.IsOddAnchored ∧ Pnon.IsOddAnchored ∧
      r < Pint.y ∧
      (∀ (k : ℕ) (hk1 : k < Pint.y) (hk2 : k < Pnon.y),
        k ≤ r → Pint.σ ⟨k, hk1⟩ = Pnon.σ ⟨k, hk2⟩) ∧
      ghostCycleRat 3 1 Pint = 1 ∧
      ghostCyclePadic hthree 1 Pint = 1 ∧
      0 < ghostCycleRat 3 1 Pnon ∧
      ghostCycleRat 3 1 Pnon < 1 ∧
      (∀ z : ℤ, ghostCyclePadic hthree 1 Pnon ≠ (z : ℤ_[2])) := by
  intro hthree Pint Pnon
  have hbase := prefix_tail_blindness_impossibility (r + 2)
  rcases hbase with ⟨hanc_int, _, _, hrat_int, hpad_int, _, _, _⟩
  have hanc_non : Pnon.IsOddAnchored := by
    change (if (0 : ℕ) ≤ r then 2 * 0 else if 0 = r + 1 then 2 * r + 1 else 2 * r + 4) = 0
    simp
  have hagree : ∀ (k : ℕ) (hk1 : k < Pint.y) (hk2 : k < Pnon.y),
      k ≤ r → Pint.σ ⟨k, hk1⟩ = Pnon.σ ⟨k, hk2⟩ := by
    intro k _ _ hkr
    change 2 * k = (if k ≤ r then 2 * k else if k = r + 1 then 2 * r + 1 else 2 * r + 4)
    simp [hkr]
  have hker_non : (cycleKernelNat 3 Pnon : ℤ) = 58 * (4 : ℤ) ^ r - 27 * (3 : ℤ) ^ r := by
    have hnat :
        cycleKernelNat 3 Pnon =
          27 * (4 ^ r - 3 ^ r) + 9 * 4 ^ r + 3 * (2 * 4 ^ r) + 16 * 4 ^ r := by
      change (∑ k : Fin (r + 3),
        3 ^ (r + 3 - 1 - k.1) *
          2 ^ (if k.1 ≤ r then 2 * k.1 else if k.1 = r + 1 then 2 * r + 1 else 2 * r + 4)) = _
      rw [Fin.sum_univ_eq_sum_range
        (fun k => 3 ^ (r + 3 - 1 - k) *
          2 ^ (if k ≤ r then 2 * k else if k = r + 1 then 2 * r + 1 else 2 * r + 4)) (r + 3)]
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
      have hnr1 : ¬ (r + 1 ≤ r) := by omega
      have hnr2 : ¬ (r + 2 ≤ r) := by omega
      have hne21 : ¬ (r + 2 = r + 1) := by omega
      simp only [le_rfl, hnr1, hnr2, hne21, ↓reduceIte]
      have hhead :
          (∑ k ∈ Finset.range r,
            3 ^ (r + 3 - 1 - k) *
              2 ^ (if k ≤ r then 2 * k else if k = r + 1 then 2 * r + 1 else 2 * r + 4)) =
          27 * (4 ^ r - 3 ^ r) := by
        rw [← sum_three_four_geom r, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk_r : k < r := Finset.mem_range.mp hk
        have hk_le : k ≤ r := le_of_lt hk_r
        simp only [hk_le, ↓reduceIte]
        have hexp : r + 3 - 1 - k = (r - 1 - k) + 3 := by omega
        rw [hexp, pow_add]
        ring
      rw [hhead]
      have h2r : 2 ^ (2 * r) = 4 ^ r := by
        have : (4 : ℕ) = 2 ^ 2 := by decide
        rw [this, ← pow_mul]
      have h2r1 : 2 ^ (2 * r + 1) = 2 * 4 ^ r := by rw [pow_succ', h2r]
      have h2r4 : 2 ^ (2 * r + 4) = 16 * 4 ^ r := by
        rw [pow_add, h2r]; ring
      have hs0 : r + 3 - 1 - r = 2 := by omega
      have hs1 : r + 3 - 1 - (r + 1) = 1 := by omega
      have hs2 : r + 3 - 1 - (r + 2) = 0 := by omega
      rw [hs0, hs1, hs2, h2r, h2r1, h2r4]
      ring
    rw [hnat]
    have hle : 3 ^ r ≤ 4 ^ r := Nat.pow_le_pow_left (by decide) r
    push_cast [Nat.cast_sub hle]
    ring
  have hden_non : cycleDenomInt 3 Pnon = 64 * (4 : ℤ) ^ r - 27 * (3 : ℤ) ^ r := by
    unfold cycleDenomInt
    dsimp [Pnon, sameTotalsNonIntegralCompletion]
    have h2 : (2 : ℤ) ^ (2 * (r + 2 + 1)) = 64 * (4 : ℤ) ^ r := by
      have hexp : 2 * (r + 2 + 1) = 2 * r + 6 := by omega
      rw [hexp, pow_add, pow_mul]
      norm_num
      ring
    have h3p : (3 : ℤ) ^ (r + 3) = 27 * (3 : ℤ) ^ r := by rw [pow_add]; ring
    rw [h2, h3p]
  have hpos4Z : (0 : ℤ) < (4 : ℤ) ^ r := by positivity
  have hle34Z : (3 : ℤ) ^ r ≤ (4 : ℤ) ^ r := pow_le_pow_left₀ (by norm_num) (by norm_num) r
  have hker_posZ : (0 : ℤ) < (cycleKernelNat 3 Pnon : ℤ) := by linarith
  have hker_lt_den : (cycleKernelNat 3 Pnon : ℤ) < cycleDenomInt 3 Pnon := by linarith
  have hrat_pos : 0 < ghostCycleRat 3 1 Pnon :=
    ghostCycleRat_pos (by decide) (by decide) Pnon
  have hrat_lt1 : ghostCycleRat 3 1 Pnon < 1 := by
    unfold ghostCycleRat
    rw [one_mul, div_lt_one (by exact_mod_cast cycleDenomInt_pos Pnon)]
    exact_mod_cast hker_lt_den
  have hnotZ : ∀ z : ℤ, ghostCyclePadic hthree 1 Pnon ≠ (z : ℤ_[2]) := by
    intro z hz
    have hmul := ghostCyclePadic_mul_denom hthree 1 Pnon
    rw [hz, one_mul] at hmul
    have hZ_eq : cycleDenomInt 3 Pnon * z = (cycleKernelNat 3 Pnon : ℤ) := by
      apply Int.cast_injective (α := ℤ_[2])
      push_cast
      exact hmul
    rcases le_or_gt z 0 with hz_le | hz_gt
    · have : cycleDenomInt 3 Pnon * z ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (le_of_lt (cycleDenomInt_pos Pnon)) hz_le
      linarith
    · have hz1 : 1 ≤ z := by omega
      have : cycleDenomInt 3 Pnon ≤ cycleDenomInt 3 Pnon * z :=
        le_mul_of_one_le_right (le_of_lt (cycleDenomInt_pos Pnon)) hz1
      linarith
  exact ⟨rfl, rfl, hanc_int, hanc_non, by dsimp [Pint, sameTotalsIntegralCompletion, trivialPrefixIntegralCompletion]; omega,
    hagree, hrat_int, hpad_int, hrat_pos, hrat_lt1, hnotZ⟩

end AllLengthPrefixTailBlindness

section UnconditionalPrefixEnvelopeCertificate

theorem sum_three_two_geom (u : ℕ) :
    (∑ j ∈ Finset.range u, 3 ^ (u - 1 - j) * 2 ^ j) = 3 ^ u - 2 ^ u := by
  induction u with
  | zero => simp
  | succ u ih =>
    rw [Finset.sum_range_succ]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
    have hrew :
        (∑ j ∈ Finset.range u, 3 ^ (u - j) * 2 ^ j) =
          3 * ∑ j ∈ Finset.range u, 3 ^ (u - 1 - j) * 2 ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j < u := Finset.mem_range.mp hj
      have hexp : u - j = (u - 1 - j) + 1 := by omega
      rw [hexp, pow_succ']
      ring
    rw [hrew, ih]
    have hle : 2 ^ u ≤ 3 ^ u := Nat.pow_le_pow_left (by decide) u
    have hle_succ : 2 ^ (u + 1) ≤ 3 ^ (u + 1) := Nat.pow_le_pow_left (by decide) (u + 1)
    rw [pow_succ', pow_succ']
    omega

/-- Sharp suffix-free lower bound on `cycleKernelNat 3 P` determined solely by `y` and the initial
prefix `(σ_0, ..., σ_r)` (`r < y`). -/
def prefixCycleKernelMin (y r : ℕ) (σ : ℕ → ℕ) : ℕ :=
  3 ^ (y - 1 - r) * prefixKernelNat 3 (r + 1) σ +
    2 ^ (σ r + 1) * (3 ^ (y - 1 - r) - 2 ^ (y - 1 - r))

/-- Sharp suffix-free upper bound on `cycleKernelNat 3 P` determined solely by `(x, y)` and the
initial prefix `(σ_0, ..., σ_r)` (`r < y`). -/
def prefixCycleKernelMax (x y r : ℕ) (σ : ℕ → ℕ) : ℕ :=
  3 ^ (y - 1 - r) * prefixKernelNat 3 (r + 1) σ +
    2 ^ (x - (y - 1 - r)) * (3 ^ (y - 1 - r) - 2 ^ (y - 1 - r))

/-- Monotone gap lemma for `CyclePattern`: for `a ≤ b < P.y`, `P.σ a + (b - a) ≤ P.σ b`. -/
theorem cyclePattern_sigma_add_sub_le {q : ℕ} (P : CyclePattern q)
    {a b : ℕ} (hab : a ≤ b) (hb : b < P.y) :
    P.σ ⟨a, lt_of_le_of_lt hab hb⟩ + (b - a) ≤ P.σ ⟨b, hb⟩ := by
  have hstep : ∀ d : ℕ, ∀ hlt : a + d < P.y,
      P.σ ⟨a, lt_of_le_of_lt (Nat.le_add_right a d) hlt⟩ + d ≤ P.σ ⟨a + d, hlt⟩ := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hlt
      have hd : a + d < P.y := by omega
      have h1 := ih hd
      have h2 : P.σ ⟨a + d, hd⟩ < P.σ ⟨a + (d + 1), hlt⟩ :=
        P.strictMono_σ (show (⟨a + d, hd⟩ : Fin P.y) < ⟨a + (d + 1), hlt⟩ from by
          change a + d < a + (d + 1); omega)
      omega
  have h := hstep (b - a) (by omega)
  have hfin : (⟨a + (b - a), by omega⟩ : Fin P.y) = ⟨b, hb⟩ := by ext; dsimp; omega
  rwa [hfin] at h

/-- Exact suffix-free envelope and modulo-`2 ^ (σ_r + 1)` decomposition of `cycleKernelNat 3 P`
from `(P.x, P.y)` and `(σ_0, ..., σ_r)` alone (`r < P.y`). -/
theorem cycleKernelNat_prefix_envelope_split (P : CyclePattern 3) {r : ℕ} (hr : r < P.y)
    (σ : ℕ → ℕ) (hagree : ∀ (k : ℕ) (hk : k < P.y), k ≤ r → P.σ ⟨k, hk⟩ = σ k) :
    ∃ tail : ℕ,
      cycleKernelNat 3 P = 3 ^ (P.y - 1 - r) * prefixKernelNat 3 (r + 1) σ + tail ∧
      2 ^ (σ r + 1) ∣ tail ∧
      prefixCycleKernelMin P.y r σ ≤ cycleKernelNat 3 P ∧
      cycleKernelNat 3 P ≤ prefixCycleKernelMax P.x P.y r σ := by
  let u : ℕ := P.y - 1 - r
  have hy_split : P.y = (r + 1) + u := by dsimp [u]; omega
  let f : ℕ → ℕ := fun k =>
    if hk : k < P.y then 3 ^ (P.y - 1 - k) * 2 ^ (P.σ ⟨k, hk⟩) else 0
  have hker_eq : cycleKernelNat 3 P = ∑ k ∈ Finset.range P.y, f k := by
    unfold cycleKernelNat
    rw [← Fin.sum_univ_eq_sum_range f P.y]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [f, k.2, ↓reduceDIte]
  rw [hy_split, Finset.sum_range_add] at hker_eq
  have hhead :
      (∑ k ∈ Finset.range (r + 1), f k) = 3 ^ u * prefixKernelNat 3 (r + 1) σ := by
    unfold prefixKernelNat
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_le : k ≤ r := by have := Finset.mem_range.mp hk; omega
    have hk_lt : k < P.y := by omega
    simp only [f, hk_lt, ↓reduceDIte, Nat.add_sub_cancel]
    rw [hagree k hk_lt hk_le]
    have hexp : P.y - 1 - k = u + (r - k) := by dsimp [u]; omega
    rw [hexp, pow_add]
    ring
  let tail : ℕ := ∑ j ∈ Finset.range u, f (r + 1 + j)
  have htot : cycleKernelNat 3 P = 3 ^ u * prefixKernelNat 3 (r + 1) σ + tail := by
    rw [hker_eq, hhead]
  have hdvd_tail : 2 ^ (σ r + 1) ∣ tail := by
    refine Finset.dvd_sum fun j hj => ?_
    have hj_lt : j < u := Finset.mem_range.mp hj
    have hkj_lt : r + 1 + j < P.y := by omega
    simp only [f, hkj_lt, ↓reduceDIte]
    have hgap := cyclePattern_sigma_add_sub_le P (by omega : r ≤ r + 1 + j) hkj_lt
    rw [hagree r hr le_rfl] at hgap
    have hle_exp : σ r + 1 ≤ P.σ ⟨r + 1 + j, hkj_lt⟩ := by omega
    exact dvd_mul_of_dvd_right (pow_dvd_pow 2 hle_exp) _
  have htail_lo : 2 ^ (σ r + 1) * (3 ^ u - 2 ^ u) ≤ tail := by
    rw [← sum_three_two_geom u, Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    have hj_lt : j < u := Finset.mem_range.mp hj
    have hkj_lt : r + 1 + j < P.y := by omega
    simp only [f, hkj_lt, ↓reduceDIte]
    have hgap := cyclePattern_sigma_add_sub_le P (by omega : r ≤ r + 1 + j) hkj_lt
    rw [hagree r hr le_rfl] at hgap
    have hle_exp : (σ r + 1) + j ≤ P.σ ⟨r + 1 + j, hkj_lt⟩ := by omega
    have hexp3 : P.y - 1 - (r + 1 + j) = u - 1 - j := by dsimp [u]; omega
    rw [hexp3]
    calc
      2 ^ (σ r + 1) * (3 ^ (u - 1 - j) * 2 ^ j)
        = 3 ^ (u - 1 - j) * 2 ^ ((σ r + 1) + j) := by rw [pow_add]; ring
      _ ≤ 3 ^ (u - 1 - j) * 2 ^ (P.σ ⟨r + 1 + j, hkj_lt⟩) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hle_exp)
  have htail_hi : tail ≤ 2 ^ (P.x - u) * (3 ^ u - 2 ^ u) := by
    rw [← sum_three_two_geom u, Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    have hj_lt : j < u := Finset.mem_range.mp hj
    have hkj_lt : r + 1 + j < P.y := by omega
    have hy1_lt : P.y - 1 < P.y := by have := P.y_pos; omega
    simp only [f, hkj_lt, ↓reduceDIte]
    have hgap_top := cyclePattern_sigma_add_sub_le P (by omega : r + 1 + j ≤ P.y - 1) hy1_lt
    have htop_lt : P.σ ⟨P.y - 1, hy1_lt⟩ < P.x := P.σ_lt_x ⟨P.y - 1, hy1_lt⟩
    have hgap_r := cyclePattern_sigma_add_sub_le P (by omega : r ≤ P.y - 1) hy1_lt
    have hr_lt_x : P.σ ⟨r, hr⟩ < P.x := P.σ_lt_x ⟨r, hr⟩
    have hu_le_x : u ≤ P.x := by dsimp [u]; omega
    have hle_exp : P.σ ⟨r + 1 + j, hkj_lt⟩ ≤ (P.x - u) + j := by dsimp [u] at *; omega
    have hexp3 : P.y - 1 - (r + 1 + j) = u - 1 - j := by dsimp [u]; omega
    rw [hexp3]
    calc
      3 ^ (u - 1 - j) * 2 ^ (P.σ ⟨r + 1 + j, hkj_lt⟩)
        ≤ 3 ^ (u - 1 - j) * 2 ^ ((P.x - u) + j) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hle_exp)
      _ = 2 ^ (P.x - u) * (3 ^ (u - 1 - j) * 2 ^ j) := by rw [pow_add]; ring
  refine ⟨tail, htot, hdvd_tail, ?_, ?_⟩
  · unfold prefixCycleKernelMin; dsimp [u] at *; omega
  · unfold prefixCycleKernelMax; dsimp [u] at *; omega

/-- Existence and uniqueness of the canonical prefix residue `R < 2 ^ M` solving
`(2 ^ M : ℤ) ∣ (D * R - B)` for any odd integer `D` (such as `D = 2 ^ x - 3 ^ y`). -/
theorem existsUnique_prefixCanonicalResidue (D B : ℤ) (hodd : Odd D) (M : ℕ) :
    ∃! R : ℕ, R < 2 ^ M ∧ ((2 : ℤ) ^ M) ∣ (D * (R : ℤ) - B) := by
  have hnot2 : ¬ ((2 : ℤ) ∣ D) := by
    rcases hodd with ⟨t, ht⟩; rw [ht]; omega
  have hcop : IsCoprime ((2 : ℤ) ^ M) D :=
    (Int.prime_two.coprime_iff_not_dvd.mpr hnot2).pow_left
  rcases hcop with ⟨u, v, huv⟩
  let Mz : ℤ := (2 : ℤ) ^ M
  have hMz_pos : 0 < Mz := by dsimp [Mz]; positivity
  let raw : ℤ := (v * B) % Mz
  have hraw_nn : 0 ≤ raw := Int.emod_nonneg _ hMz_pos.ne'
  have hraw_lt : raw < Mz := Int.emod_lt_of_pos _ hMz_pos
  let R₀ : ℕ := raw.toNat
  have hR₀_Z : (R₀ : ℤ) = raw := Int.toNat_of_nonneg hraw_nn
  have hR₀_lt : R₀ < 2 ^ M := by
    have : (R₀ : ℤ) < ((2 ^ M : ℕ) : ℤ) := by push_cast; rwa [hR₀_Z]
    exact_mod_cast this
  have hR₀_dvd : Mz ∣ (D * (R₀ : ℤ) - B) := by
    rw [hR₀_Z]
    have hmod : Mz ∣ (raw - v * B) := by
      dsimp [raw]
      refine ⟨- ((v * B) / Mz), ?_⟩
      have := Int.mul_ediv_add_emod (v * B) Mz
      linarith
    have hvD : Mz ∣ (D * (v * B) - B) := by
      refine ⟨- (u * B), ?_⟩
      have hmul := congr_arg (· * B) huv
      dsimp [Mz] at *
      linarith
    have hcomb := dvd_add (dvd_mul_of_dvd_right hmod D) hvD
    have halg : D * (raw - v * B) + (D * (v * B) - B) = D * raw - B := by ring
    rwa [halg] at hcomb
  refine ⟨R₀, ⟨hR₀_lt, hR₀_dvd⟩, ?_⟩
  intro R ⟨hR_lt, hR_dvd⟩
  have hcop' : IsCoprime Mz D :=
    (Int.prime_two.coprime_iff_not_dvd.mpr hnot2).pow_left
  have hdiff : Mz ∣ D * ((R : ℤ) - (R₀ : ℤ)) := by
    have hsub := dvd_sub hR_dvd hR₀_dvd
    have halg : (D * (R : ℤ) - B) - (D * (R₀ : ℤ) - B) = D * ((R : ℤ) - (R₀ : ℤ)) := by ring
    rwa [halg] at hsub
  rcases hcop'.dvd_of_dvd_mul_left hdiff with ⟨t, ht⟩
  have ht0 : t = 0 := by
    by_contra htnz
    have hR_Z : (R : ℤ) < Mz := by
      have : (R : ℤ) < ((2 ^ M : ℕ) : ℤ) := by exact_mod_cast hR_lt
      push_cast at this; exact this
    have hR₀_Zlt : (R₀ : ℤ) < Mz := by rwa [hR₀_Z]
    rcases lt_or_gt_of_ne htnz with hneg | hpos
    · have : Mz * t ≤ - Mz := by
        exact le_trans (mul_le_mul_of_nonneg_left (by omega : t ≤ -1) (le_of_lt hMz_pos))
          (by ring_nf; exact le_rfl)
      linarith
    · have : Mz ≤ Mz * t := by
        exact le_trans (by ring_nf; exact le_rfl)
          (mul_le_mul_of_nonneg_left (by omega : 1 ≤ t) (le_of_lt hMz_pos))
      linarith
  rw [ht0, mul_zero] at ht
  omega

/-- **Unconditional Sound One-Sided `O(r + log y)` Prefix Envelope Non-Integrality Certificate
(`arXiv:2601.12772v1` Appendix A.2)**:
for *any* cycle-admissible pattern `P : CyclePattern 3` (with known totals `P.x, P.y` and **no**
orbit-ordering hypothesis) agreeing with `σ` on `0 ≤ k ≤ r` (`r < P.y`), let `R < 2 ^ (σ r + 1)`
satisfy `2 ^ (σ r + 1) ∣ ((2^x - 3^y) * R - 3^(y - 1 - r) * prefixKernelNat 3 (r + 1) σ)`. If no
lift `R + t * 2 ^ (σ r + 1)` (`t : ℕ`) places `(2^x - 3^y) * (R + t * 2 ^ (σ r + 1))` inside
`[prefixCycleKernelMin y r σ, prefixCycleKernelMax x y r σ]`, then `P` has a strictly non-integral
ghost cycle (`¬ (cycleDenomInt 3 P ∣ cycleKernelNat 3 P)` and
`∀ z : ℤ, ghostCyclePadic h3 1 P ≠ (z : ℤ_[2])`). -/
theorem prefixEnvelope_certifies_nonIntegrality (P : CyclePattern 3)
    {r : ℕ} (hr : r < P.y) (σ : ℕ → ℕ)
    (hagree : ∀ (k : ℕ) (hk : k < P.y), k ≤ r → P.σ ⟨k, hk⟩ = σ k)
    {R : ℕ} (hR_lt : R < 2 ^ (σ r + 1))
    (hR_cong : ((2 : ℤ) ^ (σ r + 1)) ∣
      (cycleDenomInt 3 P * (R : ℤ) -
        ((3 ^ (P.y - 1 - r) * prefixKernelNat 3 (r + 1) σ : ℕ) : ℤ)))
    (hmiss : ∀ t : ℕ,
      ¬ (prefixCycleKernelMin P.y r σ ≤
            (2 ^ P.x - 3 ^ P.y) * (R + t * 2 ^ (σ r + 1)) ∧
          (2 ^ P.x - 3 ^ P.y) * (R + t * 2 ^ (σ r + 1)) ≤
            prefixCycleKernelMax P.x P.y r σ)) :
    let hthree : Odd 3 := ⟨1, rfl⟩
    ¬ (cycleDenomInt 3 P ∣ (cycleKernelNat 3 P : ℤ)) ∧
      (∀ z : ℤ, ghostCyclePadic hthree 1 P ≠ (z : ℤ_[2])) := by
  intro hthree
  have hnot_dvd : ¬ (cycleDenomInt 3 P ∣ (cycleKernelNat 3 P : ℤ)) := by
    rintro ⟨z, hz⟩
    have hD_pos : 0 < cycleDenomInt 3 P := cycleDenomInt_pos P
    have hCk_pos : (0 : ℤ) < (cycleKernelNat 3 P : ℤ) := by
      exact_mod_cast cycleKernelNat_pos (by decide) P
    have hz_pos : 0 < z := by
      by_contra hle
      have : cycleDenomInt 3 P * z ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (le_of_lt hD_pos) (by omega)
      linarith
    let n₀ : ℕ := z.toNat
    have hn₀_Z : (n₀ : ℤ) = z := Int.toNat_of_nonneg (le_of_lt hz_pos)
    rw [← hn₀_Z] at hz
    obtain ⟨tail, htot, hdvd_tail, hlo, hhi⟩ :=
      cycleKernelNat_prefix_envelope_split P hr σ hagree
    have hdvd_n₀ : ((2 : ℤ) ^ (σ r + 1)) ∣
        (cycleDenomInt 3 P * (n₀ : ℤ) -
          ((3 ^ (P.y - 1 - r) * prefixKernelNat 3 (r + 1) σ : ℕ) : ℤ)) := by
      rw [← hz, htot]
      push_cast
      have halg :
          ((3 : ℤ) ^ (P.y - 1 - r) * (prefixKernelNat 3 (r + 1) σ : ℤ) + (tail : ℤ)) -
            (3 : ℤ) ^ (P.y - 1 - r) * (prefixKernelNat 3 (r + 1) σ : ℤ) = (tail : ℤ) := by ring
      rw [halg]
      have hZ := Int.natCast_dvd_natCast.mpr hdvd_tail
      push_cast at hZ
      exact hZ
    have hdiff : ((2 : ℤ) ^ (σ r + 1)) ∣ cycleDenomInt 3 P * ((n₀ : ℤ) - (R : ℤ)) := by
      have hsub := dvd_sub hdvd_n₀ hR_cong
      have halg :
          (cycleDenomInt 3 P * (n₀ : ℤ) -
            ((3 ^ (P.y - 1 - r) * prefixKernelNat 3 (r + 1) σ : ℕ) : ℤ)) -
          (cycleDenomInt 3 P * (R : ℤ) -
            ((3 ^ (P.y - 1 - r) * prefixKernelNat 3 (r + 1) σ : ℕ) : ℤ)) =
          cycleDenomInt 3 P * ((n₀ : ℤ) - (R : ℤ)) := by ring
      rwa [halg] at hsub
    have hoddD : Odd (cycleDenomInt 3 P) := odd_cycleDenomInt hthree P
    have hnot2 : ¬ ((2 : ℤ) ∣ cycleDenomInt 3 P) := by
      rcases hoddD with ⟨k, hk⟩; rw [hk]; omega
    have hcop : IsCoprime ((2 : ℤ) ^ (σ r + 1)) (cycleDenomInt 3 P) :=
      (Int.prime_two.coprime_iff_not_dvd.mpr hnot2).pow_left
    rcases hcop.dvd_of_dvd_mul_left hdiff with ⟨t, ht⟩
    have ht_nn : 0 ≤ t := by
      by_contra hneg
      have hR_Z : (R : ℤ) < (2 : ℤ) ^ (σ r + 1) := by
        have : (R : ℤ) < ((2 ^ (σ r + 1) : ℕ) : ℤ) := by exact_mod_cast hR_lt
        push_cast at this; exact this
      have hle : (2 : ℤ) ^ (σ r + 1) * t ≤ - (2 : ℤ) ^ (σ r + 1) := by
        exact le_trans (mul_le_mul_of_nonneg_left (by omega : t ≤ -1) (by positivity))
          (by ring_nf; exact le_rfl)
      linarith
    let t_nat : ℕ := t.toNat
    have ht_Z : (t_nat : ℤ) = t := Int.toNat_of_nonneg ht_nn
    have hn₀_eq : n₀ = R + t_nat * 2 ^ (σ r + 1) := by
      have hZ : (n₀ : ℤ) = (R : ℤ) + (t_nat : ℤ) * (2 : ℤ) ^ (σ r + 1) := by
        rw [ht_Z]; linarith
      have hZ' : (n₀ : ℤ) = ((R + t_nat * 2 ^ (σ r + 1) : ℕ) : ℤ) := by
        push_cast; exact hZ
      exact_mod_cast hZ'
    have hD_nat : ((2 ^ P.x - 3 ^ P.y : ℕ) : ℤ) = cycleDenomInt 3 P := by
      unfold cycleDenomInt
      rw [Nat.cast_sub (le_of_lt P.pow_lt)]
      push_cast; rfl
    have hprod_eq : (2 ^ P.x - 3 ^ P.y) * (R + t_nat * 2 ^ (σ r + 1)) = cycleKernelNat 3 P := by
      have hZ : (((2 ^ P.x - 3 ^ P.y) * (R + t_nat * 2 ^ (σ r + 1)) : ℕ) : ℤ) =
          (cycleKernelNat 3 P : ℤ) := by
        rw [Nat.cast_mul, hD_nat, ← hn₀_eq]
        exact hz.symm
      exact_mod_cast hZ
    exact hmiss t_nat ⟨by rw [hprod_eq]; exact hlo, by rw [hprod_eq]; exact hhi⟩
  refine ⟨hnot_dvd, ?_⟩
  intro z hz
  have hmul := ghostCyclePadic_mul_denom hthree 1 P
  rw [hz, one_mul] at hmul
  have hZ_eq : cycleDenomInt 3 P * z = (cycleKernelNat 3 P : ℤ) := by
    apply Int.cast_injective (α := ℤ_[2])
    push_cast
    exact hmul
  exact hnot_dvd ⟨z, hZ_eq.symm⟩

/-- Direct single-inequality corollary of `prefixEnvelope_certifies_nonIntegrality`: whenever
`prefixCycleKernelMax P.x P.y r σ < (2 ^ P.x - 3 ^ P.y) * R`, every completion `P` is non-integral. -/
theorem prefixEnvelope_upper_certifies_nonIntegrality (P : CyclePattern 3)
    {r : ℕ} (hr : r < P.y) (σ : ℕ → ℕ)
    (hagree : ∀ (k : ℕ) (hk : k < P.y), k ≤ r → P.σ ⟨k, hk⟩ = σ k)
    {R : ℕ} (hR_lt : R < 2 ^ (σ r + 1))
    (hR_cong : ((2 : ℤ) ^ (σ r + 1)) ∣
      (cycleDenomInt 3 P * (R : ℤ) -
        ((3 ^ (P.y - 1 - r) * prefixKernelNat 3 (r + 1) σ : ℕ) : ℤ)))
    (hgt : prefixCycleKernelMax P.x P.y r σ < (2 ^ P.x - 3 ^ P.y) * R) :
    let hthree : Odd 3 := ⟨1, rfl⟩
    ¬ (cycleDenomInt 3 P ∣ (cycleKernelNat 3 P : ℤ)) ∧
      (∀ z : ℤ, ghostCyclePadic hthree 1 P ≠ (z : ℤ_[2])) := by
  refine prefixEnvelope_certifies_nonIntegrality P hr σ hagree hR_lt hR_cong ?_
  intro t ⟨_, hhi⟩
  have hle : (2 ^ P.x - 3 ^ P.y) * R ≤ (2 ^ P.x - 3 ^ P.y) * (R + t * 2 ^ (σ r + 1)) :=
    Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
  omega

theorem five_mul_prefixKernelNat_step_three (n : ℕ) :
    5 * prefixKernelNat 3 n (fun j => 3 * j) = 8 ^ n - 3 ^ n := by
  induction n with
  | zero => simp [prefixKernelNat]
  | succ n ih =>
    unfold prefixKernelNat at ih ⊢
    rw [Finset.sum_range_succ, mul_add]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
    have h8 : 2 ^ (3 * n) = 8 ^ n := by
      have : (8 : ℕ) = 2 ^ 3 := by decide
      rw [this, ← pow_mul]
    rw [h8]
    have hrew :
        5 * (∑ j ∈ Finset.range n, 3 ^ (n - j) * 2 ^ (3 * j)) =
          3 * (5 * ∑ j ∈ Finset.range n, 3 ^ (n - 1 - j) * 2 ^ (3 * j)) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j < n := Finset.mem_range.mp hj
      have hexp : n - j = (n - 1 - j) + 1 := by omega
      rw [hexp, pow_succ']
      ring
    rw [hrew, ih]
    have hle : 3 ^ n ≤ 8 ^ n := Nat.pow_le_pow_left (by decide) n
    have hle1 : 3 ^ (n + 1) ≤ 8 ^ (n + 1) := Nat.pow_le_pow_left (by decide) (n + 1)
    rw [pow_succ', pow_succ']
    omega

/-- **Infinite Half-Length Exponential Family Unconditionally Certified Non-Integral by
`prefixEnvelope_upper_certifies_nonIntegrality`**:
for every `m ≥ 2` and *every* cycle-admissible pattern `P : CyclePattern 3` with totals
`(x, y) = (5 m, 2 m)` whose initial half `0 ≤ k ≤ m` is `σ_k = 3 k` (simultaneously covering all
`C(2 m - 1, m - 1)` completions of the unread second half `(σ_{m+1}, ..., σ_{2 m - 1})`), the
one-sided prefix envelope certificate fires (`prefixCycleKernelMax < (2^(5 m) - 3^(2 m)) * R`) and
certifies `∀ z : ℤ, ghostCyclePadic h3 1 P ≠ (z : ℤ_[2])` without inspecting the unread half. -/
theorem halfLength_prefix_certifies_exponential_family_nonIntegral {m : ℕ} (hm : 2 ≤ m)
    (P : CyclePattern 3) (hx : P.x = 5 * m) (hy : P.y = 2 * m)
    (hpref : ∀ (k : ℕ) (hk : k < P.y), k ≤ m → P.σ ⟨k, hk⟩ = 3 * k) :
    let hthree : Odd 3 := ⟨1, rfl⟩
    ¬ (cycleDenomInt 3 P ∣ (cycleKernelNat 3 P : ℤ)) ∧
      (∀ z : ℤ, ghostCyclePadic hthree 1 P ≠ (z : ℤ_[2])) := by
  let hthree : Odd 3 := ⟨1, rfl⟩
  let σ : ℕ → ℕ := fun j => 3 * j
  have hr : m < P.y := by omega
  have hoddD : Odd (cycleDenomInt 3 P) := odd_cycleDenomInt hthree P
  obtain ⟨R, ⟨hR_lt, hR_cong⟩, _⟩ :=
    existsUnique_prefixCanonicalResidue (cycleDenomInt 3 P)
      ((3 ^ (P.y - 1 - m) * prefixKernelNat 3 (m + 1) σ : ℕ) : ℤ) hoddD (σ m + 1)
  refine prefixEnvelope_upper_certifies_nonIntegrality P hr σ hpref hR_lt hR_cong ?_
  -- Prove `5 * R ≥ 2 ^ (3 * m + 1) + 1` via `2 ^ (3 * m + 1) ∣ (5 * R - 1)`:
  have hσm : σ m + 1 = 3 * m + 1 := rfl
  have hu_eq : P.y - 1 - m = m - 1 := by omega
  have hD_eq : cycleDenomInt 3 P = (2 : ℤ) ^ (5 * m) - (3 : ℤ) ^ (2 * m) := by
    unfold cycleDenomInt; rw [hx, hy]; push_cast; rfl
  have h5prefZ :
      (5 : ℤ) * ((3 ^ (m - 1) * prefixKernelNat 3 (m + 1) σ : ℕ) : ℤ) =
        (3 : ℤ) ^ (m - 1) * (2 : ℤ) ^ (3 * m + 3) - (3 : ℤ) ^ (2 * m) := by
    have h5 := five_mul_prefixKernelNat_step_three (m + 1)
    have hle : 3 ^ (m + 1) ≤ 8 ^ (m + 1) := Nat.pow_le_pow_left (by decide) (m + 1)
    have hZ : (5 : ℤ) * (prefixKernelNat 3 (m + 1) σ : ℤ) =
        (8 : ℤ) ^ (m + 1) - (3 : ℤ) ^ (m + 1) := by
      have hc := congr_arg (Nat.cast (R := ℤ)) h5
      rw [Nat.cast_sub hle] at hc
      push_cast at hc
      exact hc
    push_cast
    calc
      (5 : ℤ) * ((3 : ℤ) ^ (m - 1) * (prefixKernelNat 3 (m + 1) σ : ℤ))
        = (3 : ℤ) ^ (m - 1) * ((5 : ℤ) * (prefixKernelNat 3 (m + 1) σ : ℤ)) := by ring
      _ = (3 : ℤ) ^ (m - 1) * ((8 : ℤ) ^ (m + 1) - (3 : ℤ) ^ (m + 1)) := by rw [hZ]
      _ = (3 : ℤ) ^ (m - 1) * (8 : ℤ) ^ (m + 1) - ((3 : ℤ) ^ (m - 1) * (3 : ℤ) ^ (m + 1)) := by ring
      _ = (3 : ℤ) ^ (m - 1) * (2 : ℤ) ^ (3 * m + 3) - (3 : ℤ) ^ (2 * m) := by
        have h82 : (8 : ℤ) ^ (m + 1) = (2 : ℤ) ^ (3 * m + 3) := by
          have h8 : (8 : ℤ) = (2 : ℤ) ^ 3 := by norm_num
          have hexp : 3 * (m + 1) = 3 * m + 3 := by omega
          rw [h8, ← pow_mul, hexp]
        have h32 : (3 : ℤ) ^ (m - 1) * (3 : ℤ) ^ (m + 1) = (3 : ℤ) ^ (2 * m) := by
          rw [← pow_add]; congr 1; omega
        rw [h82, h32]
  have hdvd5 : ((2 : ℤ) ^ (3 * m + 1)) ∣ (3 : ℤ) ^ (2 * m) * (5 * (R : ℤ) - 1) := by
    have hm5 := dvd_mul_of_dvd_left hR_cong (5 : ℤ)
    rw [hσm, hu_eq, hD_eq] at hm5
    have hsplit :
        (((2 : ℤ) ^ (5 * m) - (3 : ℤ) ^ (2 * m)) * (R : ℤ) -
          ((3 ^ (m - 1) * prefixKernelNat 3 (m + 1) σ : ℕ) : ℤ)) * 5 =
        (2 : ℤ) ^ (3 * m + 1) *
            ((2 : ℤ) ^ (2 * m - 1) * (5 * (R : ℤ)) - 4 * (3 : ℤ) ^ (m - 1)) -
          (3 : ℤ) ^ (2 * m) * (5 * (R : ℤ) - 1) := by
      rw [sub_mul]
      have h1 :
          ((3 ^ (m - 1) * prefixKernelNat 3 (m + 1) σ : ℕ) : ℤ) * 5 =
            (3 : ℤ) ^ (m - 1) * (2 : ℤ) ^ (3 * m + 3) - (3 : ℤ) ^ (2 * m) := by
        linarith [h5prefZ]
      rw [h1]
      have hp5 : (2 : ℤ) ^ (5 * m) = (2 : ℤ) ^ (3 * m + 1) * (2 : ℤ) ^ (2 * m - 1) := by
        rw [← pow_add]; congr 1; omega
      have hp3 : (2 : ℤ) ^ (3 * m + 3) = (2 : ℤ) ^ (3 * m + 1) * 4 := by
        have : 3 * m + 3 = (3 * m + 1) + 2 := by omega
        rw [this, pow_add]; norm_num
      rw [hp5, hp3]
      ring
    rw [hsplit] at hm5
    have hsub := dvd_sub (dvd_mul_right ((2 : ℤ) ^ (3 * m + 1))
      ((2 : ℤ) ^ (2 * m - 1) * (5 * (R : ℤ)) - 4 * (3 : ℤ) ^ (m - 1))) hm5
    have halg :
        (2 : ℤ) ^ (3 * m + 1) *
            ((2 : ℤ) ^ (2 * m - 1) * (5 * (R : ℤ)) - 4 * (3 : ℤ) ^ (m - 1)) -
          ((2 : ℤ) ^ (3 * m + 1) *
              ((2 : ℤ) ^ (2 * m - 1) * (5 * (R : ℤ)) - 4 * (3 : ℤ) ^ (m - 1)) -
            (3 : ℤ) ^ (2 * m) * (5 * (R : ℤ) - 1)) =
          (3 : ℤ) ^ (2 * m) * (5 * (R : ℤ) - 1) := by ring
    rwa [halg] at hsub
  have hcop23 : IsCoprime ((2 : ℤ) ^ (3 * m + 1)) ((3 : ℤ) ^ (2 * m)) := by
    simpa using (Nat.Coprime.pow (3 * m + 1) (2 * m) (by decide : Nat.Coprime 2 3)).isCoprime
  rcases hcop23.dvd_of_dvd_mul_left hdvd5 with ⟨q5, hq5⟩
  have hq5_ge1 : 1 ≤ q5 := by
    by_contra hlt1
    rcases lt_or_eq_of_le (by omega : q5 ≤ 0) with hneg | hzero
    · have hpow_ge : (4 : ℤ) ≤ (2 : ℤ) ^ (3 * m + 1) := by
        have : 2 ≤ 3 * m + 1 := by omega
        calc
          (4 : ℤ) = (2 : ℤ) ^ 2 := by norm_num
          _ ≤ (2 : ℤ) ^ (3 * m + 1) := pow_le_pow_right₀ (by norm_num) this
      have : (2 : ℤ) ^ (3 * m + 1) * q5 ≤ - (2 : ℤ) ^ (3 * m + 1) := by
        exact le_trans (mul_le_mul_of_nonneg_left (by omega : q5 ≤ -1) (by positivity))
          (by ring_nf; exact le_rfl)
      linarith
    · rw [hzero, mul_zero] at hq5
      omega
  have h5R_ge : 2 ^ (3 * m + 1) + 1 ≤ 5 * R := by
    have hZ : (2 : ℤ) ^ (3 * m + 1) + 1 ≤ 5 * (R : ℤ) := by
      have : (2 : ℤ) ^ (3 * m + 1) ≤ (2 : ℤ) ^ (3 * m + 1) * q5 :=
        le_mul_of_one_le_right (by positivity) hq5_ge1
      linarith
    have hZ' : ((2 ^ (3 * m + 1) + 1 : ℕ) : ℤ) ≤ ((5 * R : ℕ) : ℤ) := by push_cast; exact hZ
    exact_mod_cast hZ'
  -- Bound `5 * prefixCycleKernelMax < 2 ^ (6 * m + 3) ≤ 2 ^ (8 * m) < 5 * D * R`:
  rw [hx, hy]
  unfold prefixCycleKernelMax
  have hsub_u : 2 * m - 1 - m = m - 1 := by omega
  have hsub_xu : 5 * m - (m - 1) = 4 * m + 1 := by omega
  rw [hsub_u, hsub_xu]
  have hterm1 : 5 * (3 ^ (m - 1) * prefixKernelNat 3 (m + 1) σ) < 2 ^ (5 * m + 1) := by
    have h5 := five_mul_prefixKernelNat_step_three (m + 1)
    have hlt8 : 5 * prefixKernelNat 3 (m + 1) σ < 2 ^ (3 * m + 3) := by
      rw [h5]
      have h8 : 8 ^ (m + 1) = 2 ^ (3 * m + 3) := by
        have h8eq : (8 : ℕ) = 2 ^ 3 := by decide
        have hexp : 3 * (m + 1) = 3 * m + 3 := by omega
        rw [h8eq, ← pow_mul, hexp]
      rw [h8]
      exact Nat.sub_lt (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
    have h3_le_4 : 3 ^ (m - 1) ≤ 2 ^ (2 * m - 2) := by
      calc
        3 ^ (m - 1) ≤ 4 ^ (m - 1) := Nat.pow_le_pow_left (by decide) (m - 1)
        _ = 2 ^ (2 * m - 2) := by
          have h4eq : (4 : ℕ) = 2 ^ 2 := by decide
          have hexp : 2 * (m - 1) = 2 * m - 2 := by omega
          rw [h4eq, ← pow_mul, hexp]
    calc
      5 * (3 ^ (m - 1) * prefixKernelNat 3 (m + 1) σ)
        = 3 ^ (m - 1) * (5 * prefixKernelNat 3 (m + 1) σ) := by ring
      _ < 3 ^ (m - 1) * 2 ^ (3 * m + 3) :=
        Nat.mul_lt_mul_of_pos_left hlt8 (Nat.pow_pos (by decide))
      _ ≤ 2 ^ (2 * m - 2) * 2 ^ (3 * m + 3) := Nat.mul_le_mul_right _ h3_le_4
      _ = 2 ^ (5 * m + 1) := by rw [← pow_add]; congr 1; omega
  have hterm2 : 5 * (2 ^ (4 * m + 1) * (3 ^ (m - 1) - 2 ^ (m - 1))) < 2 ^ (6 * m + 2) := by
    have hdiff_lt : 3 ^ (m - 1) - 2 ^ (m - 1) < 2 ^ (2 * m - 2) := by
      have h3_le_4 : 3 ^ (m - 1) ≤ 2 ^ (2 * m - 2) := by
        calc
          3 ^ (m - 1) ≤ 4 ^ (m - 1) := Nat.pow_le_pow_left (by decide) (m - 1)
          _ = 2 ^ (2 * m - 2) := by
            have h4eq : (4 : ℕ) = 2 ^ 2 := by decide
            have hexp : 2 * (m - 1) = 2 * m - 2 := by omega
            rw [h4eq, ← pow_mul, hexp]
      exact lt_of_lt_of_le (Nat.sub_lt (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))) h3_le_4
    calc
      5 * (2 ^ (4 * m + 1) * (3 ^ (m - 1) - 2 ^ (m - 1)))
        < 8 * (2 ^ (4 * m + 1) * 2 ^ (2 * m - 2)) := by
        have h1 : 2 ^ (4 * m + 1) * (3 ^ (m - 1) - 2 ^ (m - 1)) <
            2 ^ (4 * m + 1) * 2 ^ (2 * m - 2) :=
          Nat.mul_lt_mul_of_pos_left hdiff_lt (Nat.pow_pos (by decide))
        omega
      _ = 2 ^ 3 * 2 ^ (4 * m + 1) * 2 ^ (2 * m - 2) := by ring
      _ = 2 ^ (6 * m + 2) := by rw [← pow_add, ← pow_add]; congr 1; omega
  have hmax_lt :
      5 * (3 ^ (m - 1) * prefixKernelNat 3 (m + 1) σ +
            2 ^ (4 * m + 1) * (3 ^ (m - 1) - 2 ^ (m - 1))) < 2 ^ (6 * m + 3) := by
    have hpow_le : 2 ^ (5 * m + 1) ≤ 2 ^ (6 * m + 2) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have hdouble : 2 ^ (6 * m + 2) + 2 ^ (6 * m + 2) = 2 ^ (6 * m + 3) := by
      rw [← two_mul, ← pow_succ']
    omega
  have hD_gt : 2 ^ (5 * m - 1) < 2 ^ (5 * m) - 3 ^ (2 * m) := by
    have h3_lt : 2 * 3 ^ (2 * m) < 2 ^ (5 * m) := by
      calc
        2 * 3 ^ (2 * m) = 2 * 9 ^ m := by
          have : 3 ^ (2 * m) = (3 ^ 2) ^ m := pow_mul 3 2 m
          rw [this]; norm_num
        _ < 2 * 16 ^ m :=
          Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left (by decide) (by omega)) (by decide)
        _ = 2 ^ (4 * m + 1) := by
          have : 16 ^ m = 2 ^ (4 * m) := by
            have h16 : (16 : ℕ) = 2 ^ 4 := by decide
            rw [h16, ← pow_mul]
          rw [this, ← pow_succ']
        _ ≤ 2 ^ (5 * m) := Nat.pow_le_pow_right (by decide) (by omega)
    have h2_split : 2 ^ (5 * m) = 2 * 2 ^ (5 * m - 1) := by
      have : 5 * m = (5 * m - 1) + 1 := by omega
      nth_rw 1 [this]
      rw [pow_succ']
    omega
  have hprod_gt : 2 ^ (8 * m) < (2 ^ (5 * m) - 3 ^ (2 * m)) * (5 * R) := by
    calc
      2 ^ (8 * m) = 2 ^ (5 * m - 1) * 2 ^ (3 * m + 1) := by
        rw [← pow_add]; congr 1; omega
      _ < (2 ^ (5 * m) - 3 ^ (2 * m)) * (2 ^ (3 * m + 1) + 1) :=
        Nat.mul_lt_mul_of_lt_of_le hD_gt (by omega) (by positivity)
      _ ≤ (2 ^ (5 * m) - 3 ^ (2 * m)) * (5 * R) :=
        Nat.mul_le_mul_left _ h5R_ge
  have h68 : 2 ^ (6 * m + 3) ≤ 2 ^ (8 * m) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have h5_tot :
      5 * (3 ^ (m - 1) * prefixKernelNat 3 (m + 1) σ +
            2 ^ (4 * m + 1) * (3 ^ (m - 1) - 2 ^ (m - 1))) <
        5 * ((2 ^ (5 * m) - 3 ^ (2 * m)) * R) := by
    have : (2 ^ (5 * m) - 3 ^ (2 * m)) * (5 * R) = 5 * ((2 ^ (5 * m) - 3 ^ (2 * m)) * R) := by ring
    omega
  omega

end UnconditionalPrefixEnvelopeCertificate

section FirstPrinciplesNonSemilinearity

/-- Finite generator data `(base, periods)` of a `2`-dimensional linear subset of `ℕ × ℕ`. -/
structure LinearSetData2D where
  base : ℕ × ℕ
  periods : List (ℕ × ℕ)

/-- Set of points `{base + ∑_i λ_i v_i : λ_i ∈ ℕ} ⊆ ℕ × ℕ` generated by `L : LinearSetData2D`. -/
def evalLinear2D (L : LinearSetData2D) : Set (ℕ × ℕ) :=
  {p : ℕ × ℕ |
    ∃ coeffs : Fin L.periods.length → ℕ,
      p.1 = L.base.1 + ∑ i : Fin L.periods.length, coeffs i * L.periods[i].1 ∧
      p.2 = L.base.2 + ∑ i : Fin L.periods.length, coeffs i * L.periods[i].2}

/-- A subset `S ⊆ ℕ × ℕ` is semilinear (`IsSemilinearSet2D S`, equivalently Presburger-definable by
Ginsburg–Spanier 1966) if it is a finite union of `2`-dimensional linear sets. -/
def IsSemilinearSet2D (S : Set (ℕ × ℕ)) : Prop :=
  ∃ comps : List LinearSetData2D, S = ⋃ L ∈ comps, evalLinear2D L

/-- Every `2`-dimensional semilinear set `S ⊆ ℕ × ℕ` admits a uniform vertical period `W ≥ 1` and
linear threshold `K` such that for all `(x, c) ∈ S` with `c > K * (x + 1)`, `(x, c + W) ∈ S`. -/
theorem semilinear2D_uniform_vertical_shift {S : Set (ℕ × ℕ)} (hS : IsSemilinearSet2D S) :
    ∃ (W K : ℕ), 1 ≤ W ∧
      ∀ x c : ℕ, K * (x + 1) < c → (x, c) ∈ S → (x, c + W) ∈ S := by
  rcases hS with ⟨comps, rfl⟩
  let vertProd (L : LinearSetData2D) : ℕ :=
    ((L.periods.filter fun v => v.1 == 0 && 0 < v.2).map Prod.snd).prod
  let W : ℕ := (comps.map vertProd).prod
  have hvert_pos : ∀ L : LinearSetData2D, 1 ≤ vertProd L := by
    intro L
    dsimp [vertProd]
    refine Nat.one_le_iff_ne_zero.mpr (List.prod_ne_zero ?_)
    intro h0
    rcases List.mem_map.mp h0 with ⟨v, hv, hv0⟩
    have hf := (List.mem_filter.mp hv).2
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hf
    omega
  have hW_pos : 1 ≤ W := by
    dsimp [W]
    refine Nat.one_le_iff_ne_zero.mpr (List.prod_ne_zero ?_)
    intro h0
    rcases List.mem_map.mp h0 with ⟨L, _, hL0⟩
    have := hvert_pos L
    omega
  let compBound (L : LinearSetData2D) : ℕ :=
    L.base.2 + (L.periods.map Prod.snd).sum
  let K : ℕ := 1 + (comps.map compBound).sum
  refine ⟨W, K, hW_pos, fun x c hc_gt hmem => ?_⟩
  simp only [Set.mem_iUnion] at hmem ⊢
  rcases hmem with ⟨L, hL_mem, coeffs, hx_eq, hc_eq⟩
  dsimp only at hx_eq hc_eq
  have hcomp_le_K : compBound L ≤ K := by
    have hle : compBound L ≤ (comps.map compBound).sum :=
      List.single_le_sum (fun _ _ => Nat.zero_le _) (compBound L) (List.mem_map_of_mem hL_mem)
    dsimp [K]; omega
  -- Prove `∃ i₀ : Fin L.periods.length, L.periods[i₀].1 = 0 ∧ 0 < L.periods[i₀].2`:
  have hex_vert :
      ∃ i₀ : Fin L.periods.length,
        L.periods[i₀].1 = 0 ∧ 0 < L.periods[i₀].2 := by
    by_contra hnone
    have hterm_le : ∀ i : Fin L.periods.length,
        coeffs i * L.periods[i].2 ≤ x * L.periods[i].2 := by
      intro i
      rcases Nat.eq_zero_or_pos L.periods[i].2 with hw0 | hwp
      · rw [hw0]; simp
      · have hu_pos : 1 ≤ L.periods[i].1 := by
          by_contra hu0
          have hu_eq : L.periods[i].1 = 0 := by omega
          exact hnone ⟨i, hu_eq, hwp⟩
        have hci_le_x : coeffs i ≤ x := by
          have hsingle : coeffs i * L.periods[i].1 ≤
              ∑ j : Fin L.periods.length, coeffs j * L.periods[j].1 :=
            Finset.single_le_sum
              (f := fun j : Fin L.periods.length => coeffs j * L.periods[j].1)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
          have h1 : coeffs i * 1 ≤ coeffs i * L.periods[i].1 :=
            Nat.mul_le_mul_left _ hu_pos
          omega
        exact Nat.mul_le_mul_right _ hci_le_x
    have hsum_snd :
        (∑ i : Fin L.periods.length, L.periods[i].2) = (L.periods.map Prod.snd).sum := by
      have : L.periods.map Prod.snd = List.ofFn (fun i : Fin L.periods.length => L.periods[i].2) := by
        ext idx val
        simp [List.getElem?_map]
      rw [this, List.sum_ofFn]
    have hc_ub : c ≤ compBound L * (x + 1) := by
      rw [hc_eq]
      calc
        L.base.2 + ∑ i : Fin L.periods.length, coeffs i * L.periods[i].2
          ≤ L.base.2 + ∑ i : Fin L.periods.length, x * L.periods[i].2 :=
            Nat.add_le_add_left (Finset.sum_le_sum fun i _ => hterm_le i) _
        _ = L.base.2 + x * ∑ i : Fin L.periods.length, L.periods[i].2 := by
            rw [← Finset.mul_sum]
        _ = L.base.2 + x * (L.periods.map Prod.snd).sum := by rw [hsum_snd]
        _ ≤ (L.base.2 + (L.periods.map Prod.snd).sum) * (x + 1) := by
            have hid : (L.base.2 + (L.periods.map Prod.snd).sum) * (x + 1) =
                (L.base.2 + x * (L.periods.map Prod.snd).sum) +
                  (L.base.2 * x + (L.periods.map Prod.snd).sum) := by ring
            omega
    have hK_ub : compBound L * (x + 1) ≤ K * (x + 1) :=
      Nat.mul_le_mul_right _ hcomp_le_K
    omega
  rcases hex_vert with ⟨i₀, hu0, hwp⟩
  -- `L.periods[i₀].2` divides `vertProd L`, which divides `W`:
  have hdvd_vert : L.periods[i₀].2 ∣ vertProd L := by
    dsimp [vertProd]
    refine List.dvd_prod (List.mem_map_of_mem ?_)
    rw [List.mem_filter]
    refine ⟨List.getElem_mem i₀.2, ?_⟩
    have hu0' : L.periods[i₀.1].1 = 0 := hu0
    have hwp' : 0 < L.periods[i₀.1].2 := hwp
    simp [hu0', hwp']
  have hdvd_W : L.periods[i₀].2 ∣ W :=
    dvd_trans hdvd_vert (List.dvd_prod (List.mem_map_of_mem hL_mem))
  rcases hdvd_W with ⟨stepMult, hW_eq⟩
  let coeffs' : Fin L.periods.length → ℕ :=
    fun i => if i = i₀ then coeffs i + stepMult else coeffs i
  refine ⟨L, hL_mem, coeffs', ?_, ?_⟩
  · dsimp only
    rw [hx_eq]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp [coeffs']
    by_cases hi : i = i₀
    · subst hi
      have hu0' : L.periods[i.1].1 = 0 := hu0
      simp [hu0']
    · simp [hi]
  · dsimp only
    rw [hc_eq]
    have hsplit_old :=
      (Finset.add_sum_erase Finset.univ (fun i => coeffs i * L.periods[i].2)
        (Finset.mem_univ i₀)).symm
    have hsplit_new :=
      (Finset.add_sum_erase Finset.univ (fun i => coeffs' i * L.periods[i].2)
        (Finset.mem_univ i₀)).symm
    have herase_eq :
        (∑ i ∈ Finset.univ.erase i₀, coeffs' i * L.periods[i].2) =
          ∑ i ∈ Finset.univ.erase i₀, coeffs i * L.periods[i].2 := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hne : i ≠ i₀ := Finset.ne_of_mem_erase hi
      simp [coeffs', hne]
    have hi₀_new :
        coeffs' i₀ * L.periods[i₀].2 = coeffs i₀ * L.periods[i₀].2 + W := by
      dsimp [coeffs']
      simp only [↓reduceIte, add_mul]
      have hW_eq' : W = L.periods[i₀.1].2 * stepMult := hW_eq
      rw [mul_comm stepMult, ← hW_eq']
    rw [hsplit_new, herase_eq, hi₀_new, hsplit_old]
    ring

/-- The cycle-integrality divisibility relation `{(x, c) ∈ ℕ × ℕ | q^y < 2^x ∧ (2^x - q^y) ∣ c}`
for fixed multiplier `q` and odd-step count `y` (`arXiv:2601.12772v1` §7). -/
def cycleIntegralitySet2D (q y : ℕ) : Set (ℕ × ℕ) :=
  {p : ℕ × ℕ | q ^ y < 2 ^ p.1 ∧ (2 ^ p.1 - q ^ y) ∣ p.2}

/-- **First-Principles Non-Semilinearity of Cycle Integrality for All `q ≥ 1, y ≥ 1`
(`arXiv:2601.12772v1` Theorem 7.2 Generalized)**:
for every multiplier `q ≥ 1` and odd-step count `y ≥ 1`, `cycleIntegralitySet2D q y` is not a
semilinear subset of `ℕ × ℕ`. -/
theorem not_isSemilinearSet2D_cycleIntegrality {q y : ℕ} (_hq : 1 ≤ q) (hy : 1 ≤ y) :
    ¬ IsSemilinearSet2D (cycleIntegralitySet2D q y) := by
  intro hsemi
  obtain ⟨W, K, hW1, hshift⟩ := semilinear2D_uniform_vertical_shift hsemi
  let x : ℕ := q * y + W + 2
  have hqy_le : q ^ y ≤ 2 ^ (q * y) := by
    have h1 : q ≤ 2 ^ q := le_of_lt Nat.lt_two_pow_self
    calc
      q ^ y ≤ (2 ^ q) ^ y := Nat.pow_le_pow_left h1 y
      _ = 2 ^ (q * y) := (pow_mul 2 q y).symm
  have hD_gt_W : W < 2 ^ x - q ^ y := by
    have hx_split : 2 ^ x = 2 ^ (q * y) * 2 ^ (W + 2) := by
      dsimp [x]
      rw [Nat.add_assoc, pow_add]
    have hqy_pos : 1 ≤ 2 ^ (q * y) := Nat.one_le_pow _ 2 (by decide)
    have hW_lt : W + 2 < 2 ^ (W + 2) := Nat.lt_two_pow_self
    have hprod_ge : 2 ^ (q * y) + (W + 2) ≤ 2 ^ (q * y) * 2 ^ (W + 2) := by
      have h2_ge : W + 3 ≤ 2 ^ (W + 2) := by omega
      calc
        2 ^ (q * y) + (W + 2) ≤ 2 ^ (q * y) + 2 ^ (q * y) * (W + 2) :=
          Nat.add_le_add_left (Nat.le_mul_of_pos_left _ hqy_pos) _
        _ = 2 ^ (q * y) * (W + 3) := by ring
        _ ≤ 2 ^ (q * y) * 2 ^ (W + 2) := Nat.mul_le_mul_left _ h2_ge
    have _ := hy
    omega
  have hlt_pow : q ^ y < 2 ^ x := by omega
  let D : ℕ := 2 ^ x - q ^ y
  let c : ℕ := (K * (x + 1) + 1) * D
  have hD_ge2 : 2 ≤ D := by dsimp [D]; omega
  have hc_gt : K * (x + 1) < c := by
    dsimp [c]
    calc
      K * (x + 1) < K * (x + 1) + 1 := Nat.lt_succ_self _
      _ = (K * (x + 1) + 1) * 1 := (mul_one _).symm
      _ ≤ (K * (x + 1) + 1) * D := Nat.mul_le_mul_left _ (by omega)
  have hmem : (x, c) ∈ cycleIntegralitySet2D q y :=
    ⟨hlt_pow, ⟨K * (x + 1) + 1, mul_comm _ D⟩⟩
  have hmem_shift : (x, c + W) ∈ cycleIntegralitySet2D q y :=
    hshift x c hc_gt hmem
  have hdvd_c : D ∣ c := ⟨K * (x + 1) + 1, mul_comm _ D⟩
  have hdvd_cW : D ∣ (c + W) := hmem_shift.2
  have hdvd_W : D ∣ W := (Nat.dvd_add_right hdvd_c).mp hdvd_cW
  have hD_le_W : D ≤ W := Nat.le_of_dvd hW1 hdvd_W
  dsimp [D] at hD_le_W
  omega

end FirstPrinciplesNonSemilinearity

end TruthMines.CollatzGhostCyclesAndAdicBarriers
