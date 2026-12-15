import TruthMines.LittlewoodConjecture.SturmLiouvilleGreensOperatorAndCarryAutomaton
import TruthMines.LittlewoodConjecture.GaussOstrowskiRenormalizationAndTailCoalescence

/-!
# Carry–Wronskian Convolution Collapse, Subquadratic `p^{3/2}` Quantum Carry Cancellation, Exact `↔` Even-Shift Renormalization, and Biquadratic `(2 + √3)^r` Pell-Unit Orbit Symmetry

Building directly on `TwoSidedOstrowskiNaturalExtensionAndGreensKernel.lean` (Phase 23),
`SturmLiouvilleGreensOperatorAndCarryAutomaton.lean` (Phase 24), and
`GaussOstrowskiRenormalizationAndTailCoalescence.lean` (Phase 25), this module establishes four new
structural pillars for the 1930 real Littlewood conjecture on `(√2, √3)` and general `(α, β)`:

1. **Discrete Sturm–Liouville Green's Second Identity & Carry–Wronskian Convolution Collapse**:
   for the continuant difference operator `(Δ_b f)_k = f_{k+1} - b_k f_k - f_{k-1}` and its
   carry-adjoint `(Δ_b^+ g)_k = g_{k+1} + b_k g_k - g_{k-1}`, the symmetric Wronskian
   `W(f, g)_k = f_k g_{k+1} + f_{k+1} g_k` satisfies the exact telescoping law
   `f_k (Δ_b^+ g)_k + (Δ_b f)_k g_k = W(f, g)_k - W(f, g)_{k-1}`. Pairing `f_k = K_b(j, k)` against
   the multiplicative carry stream `τ_k(p, β)` (or `σ_k(p, β)`) across **any** one-sided zero run
   `[A, B]` of `±p β` collapses `p` times the entire 2D irrational Green's-kernel double sum
   `∑_{j ∈ [u, U]} ∑_{k ∈ [A, B]} c_j d_k(β) K_b(j, k)` to the **exact integer dot product**
   `∑_{j ∈ [u, U]} (-1)^j c_j γ_j ∈ ℤ` plus exponentially tiny boundary Wronskians whose `O(p)`
   carry magnitude cancels `1 / p` identically (`ostrowskiGreensPotential_carry_wronskian_collapse`,
   `ostrowskiSignedWord_mod_p_carry_cancellation_bound`).
2. **`Bad(ℝ)`-Free Subquadratic `p^{3/2}` Quantum Carry Cancellation (Breaking the `p²` Barrier)**:
   lifting canonical base-`(cfShift b u)` Ostrowski expansions `0 ≤ r < cfDen (cfShift b u) W` into
   `[u, u + W - 1]` produces `cfDen (cfShift b u) W` integers `Φ_u(r)` whose pairwise differences
   satisfy `cfDen b u ≤ Φ_u(r₂) - Φ_u(r₁) < cfDen b (u + W)` and universal `Bad(ℝ)`-free
   telescoping error `< 2 / cfDen b u`. As soon as `p < cfDen (cfShift b u) W`, pigeonhole modulo
   `p` forces exact cancellation `(p : ℤ) ∣ ∑ (-1)^j c_j γ_j`, yielding `q` (`Q_u ≤ q < Q_{u+W}`)
   with `q ‖q α‖ ‖q β‖ < (12 Q_{u+W} / Q_u) · (Q_A / Q_u + Q_{u+W} / Q_{B+1})`
   (`universal_subquadratic_carry_cancellation_zero_run_bound`). For `α = √2`, this breaks the
   single-multiplier `p²` barrier down to **`p √p = p^{3/2}`**, sharpens the `(√2, √3)` zero-run
   ceiling under `q ‖q √2‖ ‖q √3‖ ≥ η₀ > 0` from `(1 + √2)^L ≪ p^4 / η₀^2` down to the **cubic**
   ceiling `η₀^2 · (1 + √2)^L < 3686400 · p^3` (`L ≤ 3 log_{1+√2} P + O(1)`), and proves
   `LittlewoodPair √2 β` whenever `±p_n β` exhibits zero runs of length `L_n` with
   `p_n^3 / (1 + √2)^{L_n} → 0` (`sqrt2_subquadratic_p_three_halves_zero_run_bound`,
   `sqrt2_cubic_ostrowski_zero_run_ceiling_of_lower_bound`,
   `littlewoodPair_sqrt2_of_subcubic_ostrowski_zero_runs`).
3. **Exact Necessary-and-Sufficient (`↔`) Even-Shift Renormalization**:
   proves that for **every** `b : ℕ → ℕ` (`∀ n, 1 ≤ b n`), every `β ∈ ℝ`, and every `s ≥ 1`, exact
   even-step digit conjugacy `∀ m, d_m^{(T^{2s} b)}(z_{2s}(β) / D_{2s-1}) = d_{2s + m}^{(b)}(β)`
   holds **if and only if** `d_{2s}^{(b)}(β) < b(2 s)` — and therefore holds **unconditionally** at
   every even index of any zero run (`d_{2s}(β) = 0`) regardless of `d_{2s - 1}(β)`
   (`inhomOstrowski_even_shift_renormalization_iff`).
4. **Biquadratic Pell-Unit Geometric Orbit Isomorphism & Consecutive-Power Mutual Exclusion**:
   for any Pell unit `ε_d = x₁ + y₁ √d` (`x₁² - d y₁² = 1`), writing `(x₁ + y₁ √d)^r = X_r + Y_r √d`
   yields `X_r² - d Y_r² = 1`, `Nat.Coprime X_r Y_r`, `Nat.Coprime Y_r Y_{r+1}` (when `y₁ = 1`),
   and **exact base-`b` Ostrowski digit equality** `d_m(±(x₁ + y₁ √d)^r) = d_m(±Y_r √d)` and
   `d_m(±(x₁ + y₁ √d)^r √d) = d_m(±X_r √d)` across all `m : ℕ`
   (`pellUnitOrbit_ostrowski_digit_isomorphism`). Specializing to `(√2, √3)` with `ε₃ = 2 + √3`
   establishes both the subcubic `3 r` single-orbit criterion and exponential mutual exclusion of
   simultaneous zero runs between `(2 + √3)^r` and `(2 + √3)^{r+1}` (or `√3 (2 + √3)^r`)
   (`sqrt2_sqrt3_pell3_unit_orbit_subcubic_and_mutual_exclusion`).
-/

namespace TruthMines.LittlewoodConjecture

open scoped BigOperators

/-! ## Section 1: Discrete Sturm–Liouville Green's Second Identity & Carry–Wronskian Collapse -/

/-- Symmetric continuant Wronskian `W(f, g)_k = f(k) g(k + 1) + f(k + 1) g(k)` pairing solutions
of `Δ_b f` against solutions of the carry-adjoint operator `g(k + 1) + b_k g(k) - g(k - 1)`. -/
def continuantWronskian (f g : ℕ → ℝ) (k : ℕ) : ℝ :=
  f k * g (k + 1) + f (k + 1) * g k

/-- Carry-adjoint continuant difference operator
`(Δ_b^+ g)(k) = g(k + 1) + b_k g(k) - g(k - 1)` governing all Ostrowski carry streams. -/
def continuantCarryOp (b : ℕ → ℕ) (g : ℕ → ℝ) (k : ℕ) : ℝ :=
  g (k + 1) + (b k : ℝ) * g k - g (k - 1)

private lemma sum_Icc_succ_right_cw {M : Type*} [AddCommMonoid M] (f : ℕ → M)
    {u W : ℕ} (hu : u ≤ W) :
    (∑ k ∈ Finset.Icc u (W + 1), f k) = (∑ k ∈ Finset.Icc u W, f k) + f (W + 1) := by
  have hins : Finset.Icc u (W + 1) = insert (W + 1) (Finset.Icc u W) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnot : W + 1 ∉ Finset.Icc u W := by
    simp only [Finset.mem_Icc]; omega
  rw [hins, Finset.sum_insert hnot, add_comm]

private lemma cfDen_pos_cw {b : ℕ → ℕ} (hb : ∀ n, 1 ≤ b n) :
    ∀ n : ℕ, 1 ≤ cfDen b n ∧ (0 : ℝ) < (cfDen b n : ℝ)
  | 0 => ⟨le_rfl, by norm_num [cfDen]⟩
  | 1 => ⟨hb 0, by exact_mod_cast (hb 0)⟩
  | n + 2 => by
      have ih1 := (cfDen_pos_cw hb (n + 1)).1
      have ih0 := (cfDen_pos_cw hb n).1
      have hge : 1 ≤ cfDen b (n + 2) := by
        change 1 ≤ b (n + 1) * cfDen b (n + 1) + cfDen b n
        omega
      exact ⟨hge, by exact_mod_cast hge⟩

private lemma cfDen_mono_cw {b : ℕ → ℕ} (hb : ∀ n, 1 ≤ b n) :
    ∀ {m n : ℕ}, m ≤ n → cfDen b m ≤ cfDen b n := by
  intro m n hmn
  have hstep_all : ∀ k : ℕ, cfDen b (m + k) ≤ cfDen b (m + k + 1) := by
    intro k
    rcases eq_zero_or_pos (m + k) with hz | hp
    · rw [hz]; dsimp [cfDen]; exact hb 0
    · let j : ℕ := m + k - 1
      have hj : m + k = j + 1 := by omega
      rw [hj]
      have hr : cfDen b (j + 2) = b (j + 1) * cfDen b (j + 1) + cfDen b j := rfl
      have hm1 : cfDen b (j + 1) ≤ b (j + 1) * cfDen b (j + 1) :=
        Nat.le_mul_of_pos_left _ (hb (j + 1))
      rw [hr]; omega
  have hmono_k : ∀ k : ℕ, cfDen b m ≤ cfDen b (m + k) := by
    intro k
    induction k with
    | zero => simp
    | succ s ih =>
        rw [show m + (s + 1) = m + s + 1 by omega]
        exact le_trans ih (hstep_all s)
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hmn
  exact hk ▸ hmono_k k

private lemma cfAbsErr_pos_and_lt_inv_cw {b : ℕ → ℕ} (hb : ∀ n, 1 ≤ b n) (n : ℕ) :
    0 < cfAbsErr b n ∧ cfAbsErr b n < 1 / (cfDen b (n + 1) : ℝ) := by
  have hspec := (inhomOstrowskiDigit_spec hb 0).2.2.2.2 (n + 1) (by omega)
  have hnn : 0 ≤ |inhomOstrowskiRem b 0 (n + 1)| := abs_nonneg _
  have hlt : cfAbsErr b n < 1 / (cfDen b (n + 1) : ℝ) := hspec.2
  -- Strict positivity from fundamental determinant `Q_{n+1} D_n + Q_n D_{n+1} = 1`
  have hdet := cfDen_cfAbsErr_fundamental_det b n
  have hD_nn : 0 ≤ cfAbsErr b n := le_trans hnn hspec.1
  rcases eq_or_lt_of_le hD_nn with hz | hpos
  · exfalso
    rw [← hz, mul_zero, zero_add] at hdet
    have hlt1 := ((inhomOstrowskiDigit_spec hb 0).2.2.2.2 (n + 2) (by omega)).2
    have hQn2_pos : (0 : ℝ) < (cfDen b (n + 2) : ℝ) := (cfDen_pos_cw hb (n + 2)).2
    have hle : (cfDen b n : ℝ) < (cfDen b (n + 2) : ℝ) := by
      have hrec : cfDen b (n + 2) = b (n + 1) * cfDen b (n + 1) + cfDen b n := rfl
      have h1 : 1 ≤ b (n + 1) * cfDen b (n + 1) :=
        Nat.mul_pos (hb (n + 1)) (cfDen_pos_cw hb (n + 1)).1
      exact_mod_cast (by rw [hrec]; omega : cfDen b n < cfDen b (n + 2))
    have hmul_lt : (cfDen b n : ℝ) * cfAbsErr b (n + 1) < 1 := by
      have h1 := (lt_div_iff₀ hQn2_pos).mp hlt1
      rw [show n + 2 - 1 = n + 1 by omega] at h1
      have hD1_nn : 0 ≤ cfAbsErr b (n + 1) :=
        le_trans (abs_nonneg _) ((inhomOstrowskiDigit_spec hb 0).2.2.2.2 (n + 2) (by omega)).1
      rcases eq_or_lt_of_le hD1_nn with hz1 | hp1
      · rw [← hz1, mul_zero]; norm_num
      · nlinarith
    linarith
  · exact ⟨hpos, hlt⟩

private lemma cfAbsErr_rec_cw (b : ℕ → ℕ) (k : ℕ) :
    cfAbsErr b k = (b (k + 1) : ℝ) * cfAbsErr b (k + 1) + cfAbsErr b (k + 2) := by
  dsimp [cfAbsErr, cfSignedErr, cfDen, cfNum]
  have hpow : (-1 : ℝ) ^ (k + 2) = (-1 : ℝ) ^ k := by
    rw [pow_add]; norm_num
  have hpow1 : (-1 : ℝ) ^ (k + 1) = -((-1 : ℝ) ^ k) := by
    rw [pow_succ]; ring
  rw [hpow, hpow1]
  push_cast
  ring

/-- **Pointwise & Summed Sturm–Liouville Discrete Green's Second Identity**:
for **every** `b : ℕ → ℕ`, `f g : ℕ → ℝ`, and `1 ≤ A ≤ B`,
`∑_{k ∈ [A, B]} (f_k (Δ_b^+ g)_k + (Δ_b f)_k g_k) = W(f, g)_B - W(f, g)_{A - 1}`. -/
theorem continuant_greens_second_identity (b : ℕ → ℕ) (f g : ℕ → ℝ)
    {A B : ℕ} (hA : 1 ≤ A) (hAB : A ≤ B) :
    (∑ k ∈ Finset.Icc A B,
        (f k * continuantCarryOp b g k + continuantDiffOp b f k * g k)) =
      continuantWronskian f g B - continuantWronskian f g (A - 1) := by
  have hpt :
      ∀ k : ℕ, 1 ≤ k →
        f k * continuantCarryOp b g k + continuantDiffOp b f k * g k =
          continuantWronskian f g k - continuantWronskian f g (k - 1) := by
    intro k hk
    dsimp [continuantCarryOp, continuantDiffOp, continuantWronskian]
    rw [show k - 1 + 1 = k by omega]
    ring
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hAB
  induction s with
  | zero =>
      simp only [Nat.add_zero, Finset.Icc_self, Finset.sum_singleton]
      exact hpt A hA
  | succ t ih =>
      have hAt : A ≤ A + t := Nat.le_add_right A t
      rw [show A + (t + 1) = (A + t) + 1 by omega, sum_Icc_succ_right_cw _ hAt,
        ih hAt, hpt (A + t + 1) (by omega), show A + t + 1 - 1 = A + t by omega]
      ring

/-- **Exact Carry–Wronskian Collapse of the Finite-Window Green's Potential**:
for **every** `b : ℕ → ℕ`, every `β ∈ ℝ`, every `p : ℕ`, every integer stream `γ : ℕ → ℤ` satisfying
`∀ k ∈ Finset.Icc A B, (p : ℤ) * (d_k(β) : ℤ) = γ(k + 1) + b_k γ(k) - γ(k - 1)`, and every
`j ∈ Finset.Icc A B` (`1 ≤ A ≤ B`),
`p · V_j(β; A, B) = (-1)^j γ_j + W(K_b(j, ·), γ)_B - W(K_b(j, ·), γ)_{A - 1}`.
In particular, this holds for `γ = ostrowskiMulCarry b p β` across any zero run of `p β` on `[A, B]`
and for `γ = ostrowskiNegMulCarry b p β` across any zero run of `-p β` on `[A, B]`. -/
theorem ostrowskiGreensPotential_carry_wronskian_collapse (b : ℕ → ℕ) (p : ℕ) (β : ℝ)
    (γ : ℕ → ℤ) {A B : ℕ} (hA : 1 ≤ A) (hAB : A ≤ B)
    (hcarry : ∀ k ∈ Finset.Icc A B,
      (p : ℤ) * (inhomOstrowskiDigit b β k : ℤ) =
        γ (k + 1) + (b k : ℤ) * γ k - γ (k - 1)) :
    ∀ j ∈ Finset.Icc A B,
      (p : ℝ) * ostrowskiGreensPotential b β A B j =
        (-1 : ℝ) ^ j * (γ j : ℝ) +
          continuantWronskian (fun k => ostrowskiGreensKernel b j k) (fun k => (γ k : ℝ)) B -
          continuantWronskian (fun k => ostrowskiGreensKernel b j k) (fun k => (γ k : ℝ)) (A - 1) := by
  intro j hj
  let f : ℕ → ℝ := fun k => ostrowskiGreensKernel b j k
  let g : ℕ → ℝ := fun k => (γ k : ℝ)
  have hgreen := continuant_greens_second_identity b f g hA hAB
  have hterm1 :
      (∑ k ∈ Finset.Icc A B, f k * continuantCarryOp b g k) =
        (p : ℝ) * ostrowskiGreensPotential b β A B j := by
    dsimp [ostrowskiGreensPotential, f, g, continuantCarryOp]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    have hc_k := congrArg (fun z : ℤ => (z : ℝ)) (hcarry k hk)
    push_cast at hc_k
    rw [← hc_k]; ring
  have hterm2 :
      (∑ k ∈ Finset.Icc A B, continuantDiffOp b f k * g k) =
        (-1 : ℝ) ^ (j + 1) * (γ j : ℝ) := by
    have hcongr :
        ∀ k ∈ Finset.Icc A B,
          continuantDiffOp b f k * g k =
            if k = j then (-1 : ℝ) ^ (k + 1) * (γ k : ℝ) else 0 := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      have hk1 : 1 ≤ k := le_trans hA hk.1
      have hsym : continuantDiffOp b f k =
          continuantDiffOp b (fun i => ostrowskiGreensKernel b i j) k := by
        dsimp [continuantDiffOp, f]
        rw [ostrowskiGreensKernel_symm b j (k + 1),
          ostrowskiGreensKernel_symm b j k,
          ostrowskiGreensKernel_symm b j (k - 1)]
      rw [hsym, ostrowskiGreensKernel_sturm_liouville_fundamental_solution b hk1 j]
      dsimp [g]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl hcongr, Finset.sum_eq_single j]
    · simp
    · intro k _ hkj; simp [hkj]
    · intro hnot; exact absurd hj hnot
  rw [Finset.sum_add_distrib, hterm1, hterm2] at hgreen
  have hpow : (-1 : ℝ) ^ (j + 1) = -((-1 : ℝ) ^ j) := by rw [pow_succ]; ring
  rw [hpow] at hgreen
  linarith

/-- **Universal `Bad(ℝ)`-Free Modulo-`p` Carry-Cancellation Bound for Signed Ostrowski Words**:
for **every** `b : ℕ → ℕ` (`∀ n, 1 ≤ b n`), every `β ∈ ℝ`, every `p ≥ 1`, every window
`1 ≤ A ≤ u ≤ U ≤ B`, every carry stream `γ : ℕ → ℤ` satisfying `∀ k, |γ k| ≤ p` and
`∀ k ∈ [A, B], p d_k(β) = γ_{k+1} + b_k γ_k - γ_{k-1}`, and every signed weight vector `c : ℕ → ℤ`
satisfying:
- `∀ j ∈ [u, U], |c j| ≤ b j`,
- `0 < q_c` and `q_c < cfDen b (U + 1)` where `q_c = ∑_{j ∈ [u, U]} c_j Q_j`,
- `(p : ℤ) ∣ ∑_{j ∈ [u, U]} (-1)^j c_j γ_j` (**exact modulo-`p` carry orthogonality**),
we have:
1. `‖(q_c : ℝ) * cfReal b‖ < 2 / cfDen b u`,
2. `‖(q_c : ℝ) * β‖ < 6 * (cfDen b A / cfDen b u + cfDen b (U + 1) / cfDen b (B + 1))`, and
3. `q_c · ‖q_c · cfReal b‖ · ‖q_c · β‖ < (12 Q_{U+1} / Q_u) · (Q_A / Q_u + Q_{U+1} / Q_{B+1})`
   (**completely independent of `p`!**). -/
theorem ostrowskiSignedWord_mod_p_carry_cancellation_bound {b : ℕ → ℕ} (hb : ∀ n, 1 ≤ b n)
    (β : ℝ) {p A u U B : ℕ} (hp : 1 ≤ p) (hA : 1 ≤ A) (hAu : A ≤ u) (huU : u ≤ U) (hUB : U ≤ B)
    (γ : ℕ → ℤ) (hγ_bd : ∀ k : ℕ, |γ k| ≤ (p : ℤ))
    (hcarry : ∀ k ∈ Finset.Icc A B,
      (p : ℤ) * (inhomOstrowskiDigit b β k : ℤ) =
        γ (k + 1) + (b k : ℤ) * γ k - γ (k - 1))
    (c : ℕ → ℤ) (hc_bd : ∀ j ∈ Finset.Icc u U, |c j| ≤ (b j : ℤ))
    (hq_pos : 0 < ∑ j ∈ Finset.Icc u U, c j * (cfDen b j : ℤ))
    (hq_lt : (∑ j ∈ Finset.Icc u U, c j * (cfDen b j : ℤ)) < (cfDen b (U + 1) : ℤ))
    (hdiv : (p : ℤ) ∣ ∑ j ∈ Finset.Icc u U, (-1 : ℤ) ^ j * c j * γ j) :
    let q_c : ℕ := (∑ j ∈ Finset.Icc u U, c j * (cfDen b j : ℤ)).toNat
    1 ≤ q_c ∧ q_c < cfDen b (U + 1) ∧
      nearestIntDist ((q_c : ℝ) * cfReal b) < 2 / (cfDen b u : ℝ) ∧
      nearestIntDist ((q_c : ℝ) * β) <
        6 * ((cfDen b A : ℝ) / (cfDen b u : ℝ) +
          (cfDen b (U + 1) : ℝ) / (cfDen b (B + 1) : ℝ)) ∧
      (q_c : ℝ) * nearestIntDist ((q_c : ℝ) * cfReal b) * nearestIntDist ((q_c : ℝ) * β) <
        (12 * (cfDen b (U + 1) : ℝ) / (cfDen b u : ℝ)) *
          ((cfDen b A : ℝ) / (cfDen b u : ℝ) +
            (cfDen b (U + 1) : ℝ) / (cfDen b (B + 1) : ℝ)) := by
  intro q_c
  let q_z : ℤ := ∑ j ∈ Finset.Icc u U, c j * (cfDen b j : ℤ)
  let P_z : ℤ := ∑ j ∈ Finset.Icc u U, c j * (cfNum b j : ℤ)
  let R_z : ℤ := ∑ j ∈ Finset.Icc u U, c j * inhomOstrowskiConvRound b β j
  let S_z : ℤ := ∑ j ∈ Finset.Icc u U, (-1 : ℤ) ^ j * c j * γ j
  have hqc_z : (q_c : ℤ) = q_z := Int.toNat_of_nonneg (le_of_lt hq_pos)
  have hqc_r : (q_c : ℝ) = (q_z : ℝ) := by exact_mod_cast hqc_z
  have hqc_ge1 : 1 ≤ q_c := by omega
  have hqc_lt : q_c < cfDen b (U + 1) := by omega
  have hu1 : 1 ≤ u := le_trans hA hAu
  have hAB : A ≤ B := le_trans hAu (le_trans huU hUB)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hp_ne : (p : ℝ) ≠ 0 := ne_of_gt hp_pos
  have hQu_pos : (0 : ℝ) < (cfDen b u : ℝ) := (cfDen_pos_cw hb u).2
  have hQB1_pos : (0 : ℝ) < (cfDen b (B + 1) : ℝ) := (cfDen_pos_cw hb (B + 1)).2
  -- Telescoping bound 1: `∑_{j ∈ [u, U]} |c_j| D_j < 2 / Q_u`
  have hsum_D_lt :
      (∑ j ∈ Finset.Icc u U, |(c j : ℝ)| * cfAbsErr b j) < 2 / (cfDen b u : ℝ) := by
    have hle_b :
        (∑ j ∈ Finset.Icc u U, |(c j : ℝ)| * cfAbsErr b j) ≤
          ∑ j ∈ Finset.Icc u U, (b j : ℝ) * cfAbsErr b j := by
      apply Finset.sum_le_sum
      intro j hj
      have hDj_nn : 0 ≤ cfAbsErr b j := le_of_lt (cfAbsErr_pos_and_lt_inv_cw hb j).1
      have hcj : |(c j : ℝ)| ≤ (b j : ℝ) := by
        have h1 : (|c j| : ℝ) ≤ ((b j : ℤ) : ℝ) := by exact_mod_cast hc_bd j hj
        simpa using h1
      exact mul_le_mul_of_nonneg_right hcj hDj_nn
    have htel_D :
        ∀ s : ℕ,
          (∑ j ∈ Finset.Icc u (u + s), (b j : ℝ) * cfAbsErr b j) =
            cfAbsErr b (u - 1) + cfAbsErr b u -
              cfAbsErr b (u + s) - cfAbsErr b (u + s + 1) := by
      intro s
      induction s with
      | zero =>
          simp only [Nat.add_zero, Finset.Icc_self, Finset.sum_singleton]
          have hr := cfAbsErr_rec_cw b (u - 1)
          rw [show u - 1 + 1 = u by omega, show u - 1 + 2 = u + 1 by omega] at hr
          linarith
      | succ t ih =>
          rw [show u + (t + 1) = (u + t) + 1 by omega,
            sum_Icc_succ_right_cw _ (Nat.le_add_right u t), ih]
          have hr := cfAbsErr_rec_cw b (u + t)
          linarith
    obtain ⟨s₀, hs₀⟩ := Nat.exists_eq_add_of_le huU
    have hsum_eq :
        (∑ j ∈ Finset.Icc u U, (b j : ℝ) * cfAbsErr b j) =
          cfAbsErr b (u - 1) + cfAbsErr b u - cfAbsErr b U - cfAbsErr b (U + 1) := by
      rw [hs₀]; exact htel_D s₀
    have hDU_pos := (cfAbsErr_pos_and_lt_inv_cw hb U).1
    have hDU1_pos := (cfAbsErr_pos_and_lt_inv_cw hb (U + 1)).1
    have hDu1_lt : cfAbsErr b (u - 1) < 1 / (cfDen b u : ℝ) := by
      have h := (cfAbsErr_pos_and_lt_inv_cw hb (u - 1)).2
      rwa [show u - 1 + 1 = u by omega] at h
    have hDu_lt : cfAbsErr b u < 1 / (cfDen b u : ℝ) := by
      have h := (cfAbsErr_pos_and_lt_inv_cw hb u).2
      have hmono : (cfDen b u : ℝ) ≤ (cfDen b (u + 1) : ℝ) := by
        exact_mod_cast cfDen_mono_cw hb (Nat.le_succ u)
      exact lt_of_lt_of_le h (one_div_le_one_div_of_le hQu_pos hmono)
    linarith [show 1 / (cfDen b u : ℝ) + 1 / (cfDen b u : ℝ) = 2 / (cfDen b u : ℝ) by ring]
  -- Telescoping bound 2: `∑_{j ∈ [u, U]} |c_j| Q_j < 2 * Q_{U + 1}`
  have hsum_Q_lt :
      (∑ j ∈ Finset.Icc u U, |(c j : ℝ)| * (cfDen b j : ℝ)) < 2 * (cfDen b (U + 1) : ℝ) := by
    have hle_b :
        (∑ j ∈ Finset.Icc u U, |(c j : ℝ)| * (cfDen b j : ℝ)) ≤
          ∑ j ∈ Finset.Icc u U, (b j : ℝ) * (cfDen b j : ℝ) := by
      apply Finset.sum_le_sum
      intro j hj
      have hcj : |(c j : ℝ)| ≤ (b j : ℝ) := by
        have h1 : (|c j| : ℝ) ≤ ((b j : ℤ) : ℝ) := by exact_mod_cast hc_bd j hj
        simpa using h1
      exact mul_le_mul_of_nonneg_right hcj (Nat.cast_nonneg _)
    have hQ_rec_pos :
        ∀ j : ℕ, 1 ≤ j →
          (b j : ℝ) * (cfDen b j : ℝ) = (cfDen b (j + 1) : ℝ) - (cfDen b (j - 1) : ℝ) := by
      intro j hj
      let m : ℕ := j - 1
      have hm1 : j = m + 1 := by omega
      rw [hm1]
      simp only [Nat.add_sub_cancel]
      have hr : cfDen b (m + 2) = b (m + 1) * cfDen b (m + 1) + cfDen b m := rfl
      have hrr : (cfDen b (m + 2) : ℝ) =
          (b (m + 1) : ℝ) * (cfDen b (m + 1) : ℝ) + (cfDen b m : ℝ) := by exact_mod_cast hr
      linarith
    have htel_Q :
        ∀ s : ℕ,
          (∑ j ∈ Finset.Icc u (u + s), (b j : ℝ) * (cfDen b j : ℝ)) =
            (cfDen b (u + s + 1) : ℝ) + (cfDen b (u + s) : ℝ) -
              (cfDen b u : ℝ) - (cfDen b (u - 1) : ℝ) := by
      intro s
      induction s with
      | zero =>
          simp only [Nat.add_zero, Finset.Icc_self, Finset.sum_singleton]
          rw [hQ_rec_pos u hu1]; ring
      | succ t ih =>
          rw [show u + (t + 1) = (u + t) + 1 by omega,
            sum_Icc_succ_right_cw _ (Nat.le_add_right u t), ih,
            hQ_rec_pos (u + t + 1) (by omega), show u + t + 1 - 1 = u + t by omega]
          ring
    obtain ⟨s₀, hs₀⟩ := Nat.exists_eq_add_of_le huU
    have hsum_eq :
        (∑ j ∈ Finset.Icc u U, (b j : ℝ) * (cfDen b j : ℝ)) =
          (cfDen b (U + 1) : ℝ) + (cfDen b U : ℝ) -
            (cfDen b u : ℝ) - (cfDen b (u - 1) : ℝ) := by
      rw [hs₀]; exact htel_Q s₀
    have hQU_le : (cfDen b U : ℝ) ≤ (cfDen b (U + 1) : ℝ) := by
      exact_mod_cast cfDen_mono_cw hb (Nat.le_succ U)
    have hQu1_pos : (0 : ℝ) < (cfDen b (u - 1) : ℝ) := (cfDen_pos_cw hb (u - 1)).2
    linarith
  -- Bound 1: `‖(q_c : ℝ) * cfReal b‖ < 2 / Q_u`
  let err_α : ℝ := ∑ j ∈ Finset.Icc u U, (c j : ℝ) * ((-1 : ℝ) ^ j * cfAbsErr b j)
  have herr_α_eq : (q_z : ℝ) * cfReal b - (P_z : ℝ) = err_α := by
    dsimp [q_z, P_z, err_α]
    push_cast
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    have hs : (cfDen b j : ℝ) * cfReal b - (cfNum b j : ℝ) = (-1 : ℝ) ^ j * cfAbsErr b j := by
      dsimp [cfAbsErr, cfSignedErr]
      have hev : ((-1 : ℝ) ^ j) * ((-1 : ℝ) ^ j) = 1 := by
        rw [← pow_add, show j + j = 2 * j by omega, pow_mul]; norm_num
      calc (cfDen b j : ℝ) * cfReal b - (cfNum b j : ℝ)
          = ((-1 : ℝ) ^ j * (-1 : ℝ) ^ j) * ((cfDen b j : ℝ) * cfReal b - (cfNum b j : ℝ)) := by
              rw [hev, one_mul]
        _ = (-1 : ℝ) ^ j * ((-1 : ℝ) ^ j * ((cfDen b j : ℝ) * cfReal b - (cfNum b j : ℝ))) := by ring
    rw [← hs]; ring
  have herr_α_abs : |err_α| < 2 / (cfDen b u : ℝ) := by
    have hle1 : |err_α| ≤ ∑ j ∈ Finset.Icc u U, |(c j : ℝ) * ((-1 : ℝ) ^ j * cfAbsErr b j)| :=
      Finset.abs_sum_le_sum_abs _ _
    have heq_abs :
        (∑ j ∈ Finset.Icc u U, |(c j : ℝ) * ((-1 : ℝ) ^ j * cfAbsErr b j)|) =
          ∑ j ∈ Finset.Icc u U, |(c j : ℝ)| * cfAbsErr b j := by
      apply Finset.sum_congr rfl
      intro j _
      have hDj_pos := (cfAbsErr_pos_and_lt_inv_cw hb j).1
      rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos hDj_pos]
    rw [heq_abs] at hle1
    exact lt_of_le_of_lt hle1 hsum_D_lt
  have hnd_α : nearestIntDist ((q_c : ℝ) * cfReal b) < 2 / (cfDen b u : ℝ) := by
    have h1 := nearestIntDist_le_abs_sub_int ((q_c : ℝ) * cfReal b) P_z
    have heq : |(q_c : ℝ) * cfReal b - (P_z : ℝ)| = |err_α| := by rw [hqc_r, herr_α_eq]
    rw [heq] at h1
    exact lt_of_le_of_lt h1 herr_α_abs
  -- Bound 2: Exact carry-Wronskian identity for `(p : ℝ) * ((q_z : ℝ) * β - (R_z : ℝ)) - (S_z : ℝ)`
  have hpot_closed := (ostrowskiGreensPotential_closed_form_and_laplacian hb β hAB).1
  have hpot_wron := ostrowskiGreensPotential_carry_wronskian_collapse b p β γ hA hAB hcarry
  let WB : ℕ → ℝ := fun j =>
    continuantWronskian (fun k => ostrowskiGreensKernel b j k) (fun k => (γ k : ℝ)) B
  let WA : ℕ → ℝ := fun j =>
    continuantWronskian (fun k => ostrowskiGreensKernel b j k) (fun k => (γ k : ℝ)) (A - 1)
  have hpt_j :
      ∀ j ∈ Finset.Icc u U,
        (p : ℝ) * ((c j : ℝ) * ((cfDen b j : ℝ) * β - (inhomOstrowskiConvRound b β j : ℝ))) -
            ((-1 : ℝ) ^ j * (c j : ℝ) * (γ j : ℝ)) =
          (p : ℝ) * (inhomOstrowskiConv b β A : ℝ) *
              ((c j : ℝ) * ((-1 : ℝ) ^ j * cfAbsErr b j)) -
            (-1 : ℝ) ^ B * (p : ℝ) * ((c j : ℝ) * (cfDen b j : ℝ)) *
              inhomOstrowskiRem b β (B + 1) +
            (c j : ℝ) * WB j - (c j : ℝ) * WA j := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have hjAB : j ∈ Finset.Icc A B := Finset.mem_Icc.mpr ⟨le_trans hAu hj.1, le_trans hj.2 hUB⟩
    have hphase := (inhomOstrowski_twoSided_convergent_identity hb β j).1
    have hpc := hpot_closed j hjAB
    have hpw := hpot_wron j hjAB
    change (p : ℝ) * ostrowskiGreensPotential b β A B j =
      (-1 : ℝ) ^ j * (γ j : ℝ) + WB j - WA j at hpw
    rw [hphase]
    have hp_mul := congrArg ((p : ℝ) * (c j : ℝ) * ·) hpc
    have hw_mul := congrArg ((c j : ℝ) * ·) hpw
    linarith
  have hsum_ident :
      (p : ℝ) * ((q_z : ℝ) * β - (R_z : ℝ)) - (S_z : ℝ) =
        (p : ℝ) * (inhomOstrowskiConv b β A : ℝ) * err_α -
          (-1 : ℝ) ^ B * (p : ℝ) * (q_z : ℝ) * inhomOstrowskiRem b β (B + 1) +
          (∑ j ∈ Finset.Icc u U, (c j : ℝ) * WB j) -
          (∑ j ∈ Finset.Icc u U, (c j : ℝ) * WA j) := by
    have hlhs :
        (∑ j ∈ Finset.Icc u U,
            ((p : ℝ) * ((c j : ℝ) * ((cfDen b j : ℝ) * β - (inhomOstrowskiConvRound b β j : ℝ))) -
              ((-1 : ℝ) ^ j * (c j : ℝ) * (γ j : ℝ)))) =
          (p : ℝ) * ((q_z : ℝ) * β - (R_z : ℝ)) - (S_z : ℝ) := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      have h1 :
          (∑ j ∈ Finset.Icc u U,
              (c j : ℝ) * ((cfDen b j : ℝ) * β - (inhomOstrowskiConvRound b β j : ℝ))) =
            (q_z : ℝ) * β - (R_z : ℝ) := by
        dsimp [q_z, R_z]; push_cast
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro j _; ring
      have h2 :
          (∑ j ∈ Finset.Icc u U, (-1 : ℝ) ^ j * (c j : ℝ) * (γ j : ℝ)) = (S_z : ℝ) := by
        dsimp [S_z]; push_cast; rfl
      rw [h1, h2]
    have hrhs :
        (∑ j ∈ Finset.Icc u U,
            ((p : ℝ) * (inhomOstrowskiConv b β A : ℝ) *
                ((c j : ℝ) * ((-1 : ℝ) ^ j * cfAbsErr b j)) -
              (-1 : ℝ) ^ B * (p : ℝ) * ((c j : ℝ) * (cfDen b j : ℝ)) *
                inhomOstrowskiRem b β (B + 1) +
              (c j : ℝ) * WB j - (c j : ℝ) * WA j)) =
          (p : ℝ) * (inhomOstrowskiConv b β A : ℝ) * err_α -
            (-1 : ℝ) ^ B * (p : ℝ) * (q_z : ℝ) * inhomOstrowskiRem b β (B + 1) +
            (∑ j ∈ Finset.Icc u U, (c j : ℝ) * WB j) -
            (∑ j ∈ Finset.Icc u U, (c j : ℝ) * WA j) := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum]
      have hmid :
          (∑ j ∈ Finset.Icc u U,
              (-1 : ℝ) ^ B * (p : ℝ) * ((c j : ℝ) * (cfDen b j : ℝ)) *
                inhomOstrowskiRem b β (B + 1)) =
            (-1 : ℝ) ^ B * (p : ℝ) * (q_z : ℝ) * inhomOstrowskiRem b β (B + 1) := by
        dsimp [q_z]; push_cast
        simp only [Finset.mul_sum, Finset.sum_mul]
      rw [hmid]
    rw [← hlhs, ← hrhs]
    exact Finset.sum_congr rfl hpt_j
  -- Use `(p : ℤ) ∣ S_z` (`S_z = p * K_c`) and divide by `p`
  obtain ⟨K_c, hKc⟩ := hdiv
  have hSz_eq : (S_z : ℝ) = (p : ℝ) * (K_c : ℝ) := by
    have h1 : (S_z : ℝ) = (((p : ℤ) * K_c : ℤ) : ℝ) := congrArg (fun z : ℤ => (z : ℝ)) hKc
    push_cast at h1; exact h1
  let M_int : ℤ := R_z + K_c
  have hdiv_ident :
      (q_c : ℝ) * β - (M_int : ℝ) =
        (inhomOstrowskiConv b β A : ℝ) * err_α -
          (-1 : ℝ) ^ B * (q_c : ℝ) * inhomOstrowskiRem b β (B + 1) +
          ((∑ j ∈ Finset.Icc u U, (c j : ℝ) * WB j) / (p : ℝ)) -
          ((∑ j ∈ Finset.Icc u U, (c j : ℝ) * WA j) / (p : ℝ)) := by
    rw [hqc_r]
    dsimp [M_int]; push_cast
    rw [hSz_eq] at hsum_ident
    apply mul_left_cancel₀ hp_ne
    calc (p : ℝ) * ((q_z : ℝ) * β - ((R_z : ℝ) + (K_c : ℝ)))
        = (p : ℝ) * ((q_z : ℝ) * β - (R_z : ℝ)) - (p : ℝ) * (K_c : ℝ) := by ring
      _ = (p : ℝ) * (inhomOstrowskiConv b β A : ℝ) * err_α -
            (-1 : ℝ) ^ B * (p : ℝ) * (q_z : ℝ) * inhomOstrowskiRem b β (B + 1) +
            (∑ j ∈ Finset.Icc u U, (c j : ℝ) * WB j) -
            (∑ j ∈ Finset.Icc u U, (c j : ℝ) * WA j) := hsum_ident
      _ = (p : ℝ) *
            ((inhomOstrowskiConv b β A : ℝ) * err_α -
              (-1 : ℝ) ^ B * (q_z : ℝ) * inhomOstrowskiRem b β (B + 1) +
              ((∑ j ∈ Finset.Icc u U, (c j : ℝ) * WB j) / (p : ℝ)) -
              ((∑ j ∈ Finset.Icc u U, (c j : ℝ) * WA j) / (p : ℝ))) := by
            field_simp [hp_ne]
  -- Bound the 4 pieces on the right-hand side of `hdiv_ident`
  have hpiece1 :
      |(inhomOstrowskiConv b β A : ℝ) * err_α| <
        2 * ((cfDen b A : ℝ) / (cfDen b u : ℝ)) := by
    have hqA_lt : (inhomOstrowskiConv b β A : ℝ) < (cfDen b A : ℝ) := by
      exact_mod_cast (inhomOstrowskiConv_ostrowskiDigit_eq hb β A).1
    have hqA_nn : (0 : ℝ) ≤ (inhomOstrowskiConv b β A : ℝ) := Nat.cast_nonneg _
    rw [abs_mul, abs_of_nonneg hqA_nn]
    calc (inhomOstrowskiConv b β A : ℝ) * |err_α|
        ≤ (cfDen b A : ℝ) * |err_α| :=
          mul_le_mul_of_nonneg_right (le_of_lt hqA_lt) (abs_nonneg _)
      _ < (cfDen b A : ℝ) * (2 / (cfDen b u : ℝ)) :=
          mul_lt_mul_of_pos_left herr_α_abs (cfDen_pos_cw hb A).2
      _ = 2 * ((cfDen b A : ℝ) / (cfDen b u : ℝ)) := by ring
  have hpiece2 :
      |(-1 : ℝ) ^ B * (q_c : ℝ) * inhomOstrowskiRem b β (B + 1)| <
        (cfDen b (U + 1) : ℝ) / (cfDen b (B + 1) : ℝ) := by
    have hzB_spec := (inhomOstrowskiDigit_spec hb β).2.2.2.2 (B + 1) (by omega)
    have hzB_lt : |inhomOstrowskiRem b β (B + 1)| < 1 / (cfDen b (B + 1) : ℝ) :=
      lt_of_le_of_lt hzB_spec.1 hzB_spec.2
    have hqc_pos_r : (0 : ℝ) < (q_c : ℝ) := by exact_mod_cast hqc_ge1
    have hqc_lt_r : (q_c : ℝ) < (cfDen b (U + 1) : ℝ) := by exact_mod_cast hqc_lt
    rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos hqc_pos_r]
    calc (q_c : ℝ) * |inhomOstrowskiRem b β (B + 1)|
        < (q_c : ℝ) * (1 / (cfDen b (B + 1) : ℝ)) :=
          mul_lt_mul_of_pos_left hzB_lt hqc_pos_r
      _ < (cfDen b (U + 1) : ℝ) * (1 / (cfDen b (B + 1) : ℝ)) :=
          mul_lt_mul_of_pos_right hqc_lt_r (one_div_pos.mpr hQB1_pos)
      _ = (cfDen b (U + 1) : ℝ) / (cfDen b (B + 1) : ℝ) := by ring
  have hγ_abs_r : ∀ k : ℕ, |(γ k : ℝ)| ≤ (p : ℝ) := by
    intro k
    have h1 : (|γ k| : ℝ) ≤ ((p : ℤ) : ℝ) := by exact_mod_cast hγ_bd k
    simpa using h1
  have hK_abs : ∀ i k : ℕ,
      |ostrowskiGreensKernel b i k| = (cfDen b (min i k) : ℝ) * cfAbsErr b (max i k) := by
    intro i k
    dsimp [ostrowskiGreensKernel]
    have hD_pos := (cfAbsErr_pos_and_lt_inv_cw hb (max i k)).1
    rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos hD_pos]
  have hpiece3 :
      |(∑ j ∈ Finset.Icc u U, (c j : ℝ) * WB j) / (p : ℝ)| <
        4 * ((cfDen b (U + 1) : ℝ) / (cfDen b (B + 1) : ℝ)) := by
    rw [abs_div, abs_of_pos hp_pos, div_lt_iff₀ hp_pos]
    have hWB_pt :
        ∀ j ∈ Finset.Icc u U,
          |(c j : ℝ) * WB j| ≤
            |(c j : ℝ)| * (cfDen b j : ℝ) * (2 * (p : ℝ) / (cfDen b (B + 1) : ℝ)) := by
      intro j hj
      rw [Finset.mem_Icc] at hj
      have hjB : j ≤ B := le_trans hj.2 hUB
      have hjB1 : j ≤ B + 1 := le_trans hjB (Nat.le_succ B)
      dsimp [WB, continuantWronskian]
      rw [abs_mul]
      have htri := abs_add_le
        (ostrowskiGreensKernel b j B * (γ (B + 1) : ℝ))
        (ostrowskiGreensKernel b j (B + 1) * (γ B : ℝ))
      rw [abs_mul, abs_mul, hK_abs j B, hK_abs j (B + 1),
        Nat.min_eq_left hjB, Nat.max_eq_right hjB,
        Nat.min_eq_left hjB1, Nat.max_eq_right hjB1] at htri
      have hDB_lt : cfAbsErr b B < 1 / (cfDen b (B + 1) : ℝ) :=
        (cfAbsErr_pos_and_lt_inv_cw hb B).2
      have hDB1_lt : cfAbsErr b (B + 1) < 1 / (cfDen b (B + 1) : ℝ) := by
        have h := (cfAbsErr_pos_and_lt_inv_cw hb (B + 1)).2
        have hm : (cfDen b (B + 1) : ℝ) ≤ (cfDen b (B + 2) : ℝ) := by
          exact_mod_cast cfDen_mono_cw hb (Nat.le_succ (B + 1))
        exact lt_of_lt_of_le h (one_div_le_one_div_of_le hQB1_pos hm)
      have hDB_pos := (cfAbsErr_pos_and_lt_inv_cw hb B).1
      have hDB1_pos := (cfAbsErr_pos_and_lt_inv_cw hb (B + 1)).1
      have h1 : (cfDen b j : ℝ) * cfAbsErr b B * |(γ (B + 1) : ℝ)| ≤
          (cfDen b j : ℝ) * (1 / (cfDen b (B + 1) : ℝ)) * (p : ℝ) := by
        have ha : (cfDen b j : ℝ) * cfAbsErr b B ≤ (cfDen b j : ℝ) * (1 / (cfDen b (B + 1) : ℝ)) :=
          mul_le_mul_of_nonneg_left (le_of_lt hDB_lt) (Nat.cast_nonneg _)
        exact mul_le_mul ha (hγ_abs_r (B + 1)) (abs_nonneg _) (by positivity)
      have h2 : (cfDen b j : ℝ) * cfAbsErr b (B + 1) * |(γ B : ℝ)| ≤
          (cfDen b j : ℝ) * (1 / (cfDen b (B + 1) : ℝ)) * (p : ℝ) := by
        have ha : (cfDen b j : ℝ) * cfAbsErr b (B + 1) ≤
            (cfDen b j : ℝ) * (1 / (cfDen b (B + 1) : ℝ)) :=
          mul_le_mul_of_nonneg_left (le_of_lt hDB1_lt) (Nat.cast_nonneg _)
        exact mul_le_mul ha (hγ_abs_r B) (abs_nonneg _) (by positivity)
      have hWB_le : |ostrowskiGreensKernel b j B * (γ (B + 1) : ℝ) +
          ostrowskiGreensKernel b j (B + 1) * (γ B : ℝ)| ≤
            (cfDen b j : ℝ) * (2 * (p : ℝ) / (cfDen b (B + 1) : ℝ)) := by
        have hsum12 :
            (cfDen b j : ℝ) * (1 / (cfDen b (B + 1) : ℝ)) * (p : ℝ) +
              (cfDen b j : ℝ) * (1 / (cfDen b (B + 1) : ℝ)) * (p : ℝ) =
            (cfDen b j : ℝ) * (2 * (p : ℝ) / (cfDen b (B + 1) : ℝ)) := by ring
        linarith
      calc |(c j : ℝ)| * |ostrowskiGreensKernel b j B * (γ (B + 1) : ℝ) +
              ostrowskiGreensKernel b j (B + 1) * (γ B : ℝ)|
          ≤ |(c j : ℝ)| * ((cfDen b j : ℝ) * (2 * (p : ℝ) / (cfDen b (B + 1) : ℝ))) :=
            mul_le_mul_of_nonneg_left hWB_le (abs_nonneg _)
        _ = |(c j : ℝ)| * (cfDen b j : ℝ) * (2 * (p : ℝ) / (cfDen b (B + 1) : ℝ)) := by ring
    have hsum_le := le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum hWB_pt)
    rw [← Finset.sum_mul] at hsum_le
    have hfac_pos : 0 < 2 * (p : ℝ) / (cfDen b (B + 1) : ℝ) := by positivity
    calc |∑ j ∈ Finset.Icc u U, (c j : ℝ) * WB j|
        ≤ (∑ j ∈ Finset.Icc u U, |(c j : ℝ)| * (cfDen b j : ℝ)) *
            (2 * (p : ℝ) / (cfDen b (B + 1) : ℝ)) := hsum_le
      _ < (2 * (cfDen b (U + 1) : ℝ)) * (2 * (p : ℝ) / (cfDen b (B + 1) : ℝ)) :=
          mul_lt_mul_of_pos_right hsum_Q_lt hfac_pos
      _ = 4 * ((cfDen b (U + 1) : ℝ) / (cfDen b (B + 1) : ℝ)) * (p : ℝ) := by ring
  have hpiece4 :
      |(∑ j ∈ Finset.Icc u U, (c j : ℝ) * WA j) / (p : ℝ)| <
        4 * ((cfDen b A : ℝ) / (cfDen b u : ℝ)) := by
    rw [abs_div, abs_of_pos hp_pos, div_lt_iff₀ hp_pos]
    have hWA_pt :
        ∀ j ∈ Finset.Icc u U,
          |(c j : ℝ) * WA j| ≤
            |(c j : ℝ)| * cfAbsErr b j * (2 * (p : ℝ) * (cfDen b A : ℝ)) := by
      intro j hj
      rw [Finset.mem_Icc] at hj
      have hAj : A ≤ j := le_trans hAu hj.1
      have hA1j : A - 1 ≤ j := le_trans (Nat.sub_le A 1) hAj
      have hA1_eq : A - 1 + 1 = A := by omega
      dsimp [WA, continuantWronskian]
      rw [hA1_eq, abs_mul]
      have htri := abs_add_le
        (ostrowskiGreensKernel b j (A - 1) * (γ A : ℝ))
        (ostrowskiGreensKernel b j A * (γ (A - 1) : ℝ))
      rw [abs_mul, abs_mul, hK_abs j (A - 1), hK_abs j A,
        Nat.min_eq_right hA1j, Nat.max_eq_left hA1j,
        Nat.min_eq_right hAj, Nat.max_eq_left hAj] at htri
      have hQA1_le : (cfDen b (A - 1) : ℝ) ≤ (cfDen b A : ℝ) := by
        exact_mod_cast cfDen_mono_cw hb (Nat.sub_le A 1)
      have hDj_pos := (cfAbsErr_pos_and_lt_inv_cw hb j).1
      have h1 : (cfDen b (A - 1) : ℝ) * cfAbsErr b j * |(γ A : ℝ)| ≤
          (cfDen b A : ℝ) * cfAbsErr b j * (p : ℝ) := by
        have ha : (cfDen b (A - 1) : ℝ) * cfAbsErr b j ≤ (cfDen b A : ℝ) * cfAbsErr b j :=
          mul_le_mul_of_nonneg_right hQA1_le (le_of_lt hDj_pos)
        exact mul_le_mul ha (hγ_abs_r A) (abs_nonneg _) (by positivity)
      have h2 : (cfDen b A : ℝ) * cfAbsErr b j * |(γ (A - 1) : ℝ)| ≤
          (cfDen b A : ℝ) * cfAbsErr b j * (p : ℝ) :=
        mul_le_mul_of_nonneg_left (hγ_abs_r (A - 1)) (by positivity)
      have hWA_le : |ostrowskiGreensKernel b j (A - 1) * (γ A : ℝ) +
          ostrowskiGreensKernel b j A * (γ (A - 1) : ℝ)| ≤
            cfAbsErr b j * (2 * (p : ℝ) * (cfDen b A : ℝ)) := by
        linarith [show (cfDen b A : ℝ) * cfAbsErr b j * (p : ℝ) +
            (cfDen b A : ℝ) * cfAbsErr b j * (p : ℝ) =
          cfAbsErr b j * (2 * (p : ℝ) * (cfDen b A : ℝ)) by ring]
      calc |(c j : ℝ)| * |ostrowskiGreensKernel b j (A - 1) * (γ A : ℝ) +
              ostrowskiGreensKernel b j A * (γ (A - 1) : ℝ)|
          ≤ |(c j : ℝ)| * (cfAbsErr b j * (2 * (p : ℝ) * (cfDen b A : ℝ))) :=
            mul_le_mul_of_nonneg_left hWA_le (abs_nonneg _)
        _ = |(c j : ℝ)| * cfAbsErr b j * (2 * (p : ℝ) * (cfDen b A : ℝ)) := by ring
    have hsum_le := le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum hWA_pt)
    rw [← Finset.sum_mul] at hsum_le
    have hfac_pos : 0 < 2 * (p : ℝ) * (cfDen b A : ℝ) := by
      have hQA_pos := (cfDen_pos_cw hb A).2
      positivity
    calc |∑ j ∈ Finset.Icc u U, (c j : ℝ) * WA j|
        ≤ (∑ j ∈ Finset.Icc u U, |(c j : ℝ)| * cfAbsErr b j) *
            (2 * (p : ℝ) * (cfDen b A : ℝ)) := hsum_le
      _ < (2 / (cfDen b u : ℝ)) * (2 * (p : ℝ) * (cfDen b A : ℝ)) :=
          mul_lt_mul_of_pos_right hsum_D_lt hfac_pos
      _ = 4 * ((cfDen b A : ℝ) / (cfDen b u : ℝ)) * (p : ℝ) := by ring
  have hnd_β :
      nearestIntDist ((q_c : ℝ) * β) <
        6 * ((cfDen b A : ℝ) / (cfDen b u : ℝ) +
          (cfDen b (U + 1) : ℝ) / (cfDen b (B + 1) : ℝ)) := by
    have hle_m := nearestIntDist_le_abs_sub_int ((q_c : ℝ) * β) M_int
    rw [hdiv_ident] at hle_m
    let X1 := (inhomOstrowskiConv b β A : ℝ) * err_α
    let X2 := -((-1 : ℝ) ^ B * (q_c : ℝ) * inhomOstrowskiRem b β (B + 1))
    let X3 := (∑ j ∈ Finset.Icc u U, (c j : ℝ) * WB j) / (p : ℝ)
    let X4 := -((∑ j ∈ Finset.Icc u U, (c j : ℝ) * WA j) / (p : ℝ))
    have hrewrite :
        (inhomOstrowskiConv b β A : ℝ) * err_α -
            (-1 : ℝ) ^ B * (q_c : ℝ) * inhomOstrowskiRem b β (B + 1) +
            ((∑ j ∈ Finset.Icc u U, (c j : ℝ) * WB j) / (p : ℝ)) -
            ((∑ j ∈ Finset.Icc u U, (c j : ℝ) * WA j) / (p : ℝ)) =
          ((X1 + X2) + X3) + X4 := by dsimp [X1, X2, X3, X4]; ring
    rw [hrewrite] at hle_m
    have ht1 := abs_add_le ((X1 + X2) + X3) X4
    have ht2 := abs_add_le (X1 + X2) X3
    have ht3 := abs_add_le X1 X2
    have habs2 : |X2| = |(-1 : ℝ) ^ B * (q_c : ℝ) * inhomOstrowskiRem b β (B + 1)| := abs_neg _
    have habs4 : |X4| = |(∑ j ∈ Finset.Icc u U, (c j : ℝ) * WA j) / (p : ℝ)| := abs_neg _
    have hQU1_B1_pos : 0 < (cfDen b (U + 1) : ℝ) / (cfDen b (B + 1) : ℝ) :=
      div_pos (cfDen_pos_cw hb (U + 1)).2 hQB1_pos
    dsimp [X1, X3] at ht1 ht2 ht3
    linarith
  have hprod :
      (q_c : ℝ) * nearestIntDist ((q_c : ℝ) * cfReal b) * nearestIntDist ((q_c : ℝ) * β) <
        (12 * (cfDen b (U + 1) : ℝ) / (cfDen b u : ℝ)) *
          ((cfDen b A : ℝ) / (cfDen b u : ℝ) +
            (cfDen b (U + 1) : ℝ) / (cfDen b (B + 1) : ℝ)) := by
    have hqc_lt_r : (q_c : ℝ) < (cfDen b (U + 1) : ℝ) := by exact_mod_cast hqc_lt
    have hndα_nn : 0 ≤ nearestIntDist ((q_c : ℝ) * cfReal b) := (by dsimp [nearestIntDist]; exact abs_nonneg _)
    have hndβ_nn : 0 ≤ nearestIntDist ((q_c : ℝ) * β) := (by dsimp [nearestIntDist]; exact abs_nonneg _)
    have hq_ndα :
        (q_c : ℝ) * nearestIntDist ((q_c : ℝ) * cfReal b) <
          2 * (cfDen b (U + 1) : ℝ) / (cfDen b u : ℝ) := by
      calc (q_c : ℝ) * nearestIntDist ((q_c : ℝ) * cfReal b)
          ≤ (cfDen b (U + 1) : ℝ) * nearestIntDist ((q_c : ℝ) * cfReal b) :=
            mul_le_mul_of_nonneg_right (le_of_lt hqc_lt_r) hndα_nn
        _ < (cfDen b (U + 1) : ℝ) * (2 / (cfDen b u : ℝ)) :=
            mul_lt_mul_of_pos_left hnd_α (cfDen_pos_cw hb (U + 1)).2
        _ = 2 * (cfDen b (U + 1) : ℝ) / (cfDen b u : ℝ) := by ring
    have hrhs_β_pos :
        0 < 6 * ((cfDen b A : ℝ) / (cfDen b u : ℝ) +
          (cfDen b (U + 1) : ℝ) / (cfDen b (B + 1) : ℝ)) := by
      have := (cfDen_pos_cw hb A).2
      have := (cfDen_pos_cw hb (U + 1)).2
      positivity
    calc (q_c : ℝ) * nearestIntDist ((q_c : ℝ) * cfReal b) * nearestIntDist ((q_c : ℝ) * β)
        ≤ (2 * (cfDen b (U + 1) : ℝ) / (cfDen b u : ℝ)) * nearestIntDist ((q_c : ℝ) * β) :=
          mul_le_mul_of_nonneg_right (le_of_lt hq_ndα) hndβ_nn
      _ < (2 * (cfDen b (U + 1) : ℝ) / (cfDen b u : ℝ)) *
            (6 * ((cfDen b A : ℝ) / (cfDen b u : ℝ) +
              (cfDen b (U + 1) : ℝ) / (cfDen b (B + 1) : ℝ))) :=
          mul_lt_mul_of_pos_left hnd_β (div_pos (mul_pos two_pos (cfDen_pos_cw hb (U + 1)).2) hQu_pos)
      _ = (12 * (cfDen b (U + 1) : ℝ) / (cfDen b u : ℝ)) *
            ((cfDen b A : ℝ) / (cfDen b u : ℝ) +
              (cfDen b (U + 1) : ℝ) / (cfDen b (B + 1) : ℝ)) := by ring
  exact ⟨hqc_ge1, hqc_lt, hnd_α, hnd_β, hprod⟩

/-! ## Section 2: `Bad(ℝ)`-Free Subquadratic `p^{3/2}` Quantum Carry Cancellation -/

/-- Canonical lifted integer on `[u, u + W - 1]` obtained by transporting the base-`(cfShift b u)`
Ostrowski digits of `r` to the base-`b` denominators `Q_u, Q_{u + 1}, ..., Q_{u + W - 1}`. -/
def shiftedOstrowskiLift (b : ℕ → ℕ) (u W r : ℕ) : ℕ :=
  ∑ i ∈ Finset.range W, ostrowskiDigit (cfShift b u) r i * cfDen b (u + i)

private lemma shiftedOstrowskiLift_prefix_bound {b : ℕ → ℕ} (hb : ∀ n, 1 ≤ b n)
    {u : ℕ} (hu : 1 ≤ u) (r : ℕ) :
    ∀ k : ℕ,
      (∑ i ∈ Finset.range k, ostrowskiDigit (cfShift b u) r i * cfDen b (u + i)) +
        cfDen b u ≤ cfDen b (u + k) := by
  let b' : ℕ → ℕ := cfShift b u
  have hb' : ∀ n, 1 ≤ b' n := fun n => hb (u + n)
  have hspec := ostrowskiDigit_spec hb' r
  have hd0 : ostrowskiDigit b' r 0 < b u := hspec.2.2.1
  have hdm : ∀ i : ℕ, 1 ≤ i → ostrowskiDigit b' r i ≤ b (u + i) := fun i hi => hspec.2.2.2.1 i hi
  have hmarkov : ∀ i : ℕ,
      ostrowskiDigit b' r (i + 1) = b (u + (i + 1)) → ostrowskiDigit b' r i = 0 :=
    fun i => hspec.2.2.2.2 i
  suffices hpair :
      ∀ k : ℕ,
        ((∑ i ∈ Finset.range k, ostrowskiDigit b' r i * cfDen b (u + i)) +
            cfDen b u ≤ cfDen b (u + k)) ∧
          ((∑ i ∈ Finset.range (k + 1), ostrowskiDigit b' r i * cfDen b (u + i)) +
            cfDen b u ≤ cfDen b (u + (k + 1))) from
    fun k => (hpair k).1
  intro k
  induction k with
  | zero =>
      refine ⟨by rw [Finset.range_zero, Finset.sum_empty, zero_add]; exact le_rfl, ?_⟩
      rw [Finset.range_one, Finset.sum_singleton, Nat.zero_add, Nat.add_zero]
      have h1 : (ostrowskiDigit b' r 0 + 1) * cfDen b u ≤ b u * cfDen b u :=
        Nat.mul_le_mul_right _ hd0
      rw [add_mul, one_mul] at h1
      let u0 : ℕ := u - 1
      have hu0 : u = u0 + 1 := by omega
      have hrec : cfDen b (u + 1) = b u * cfDen b u + cfDen b u0 := by
        rw [hu0]; rfl
      have hpos0 : 1 ≤ cfDen b u0 := (cfDen_pos_cw hb u0).1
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
        rw [Finset.sum_range_succ, Finset.sum_range_succ, htop, hz, zero_mul, add_zero, hrec]
        have := ih.1
        omega
      · have hle_m1 : ostrowskiDigit b' r (m + 1) ≤ b (u + (m + 1)) := hdm (m + 1) (by omega)
        have hlt_m1 : ostrowskiDigit b' r (m + 1) + 1 ≤ b (u + (m + 1)) := by omega
        have hmul :
            (ostrowskiDigit b' r (m + 1) + 1) * cfDen b (u + (m + 1)) ≤
              b (u + (m + 1)) * cfDen b (u + (m + 1)) :=
          Nat.mul_le_mul_right _ hlt_m1
        rw [Finset.sum_range_succ, hrec]
        have := ih.2
        nlinarith

private lemma ostrowskiDigit_prefix_sum_eq_of_lt_cfDen {b' : ℕ → ℕ} (hb' : ∀ n, 1 ≤ b' n)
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
      have hmono : cfDen b' W ≤ cfDen b' m := cfDen_mono_cw hb' hm
      have hmul : cfDen b' m ≤ ostrowskiDigit b' r m * cfDen b' m :=
        Nat.le_mul_of_pos_left _ hd1
      omega
  let M : ℕ := max W (r + 2)
  have h1 :
      (∑ i ∈ Finset.range W, ostrowskiDigit b' r i * cfDen b' i) =
        ∑ i ∈ Finset.range M, ostrowskiDigit b' r i * cfDen b' i := by
    apply Finset.sum_subset (Finset.range_mono (le_max_left _ _))
    intro x _ hx_not
    rw [Finset.mem_range] at hx_not
    rw [hhigh x (by omega), zero_mul]
  have h2 :
      (∑ i ∈ Finset.range (r + 2), ostrowskiDigit b' r i * cfDen b' i) =
        ∑ i ∈ Finset.range M, ostrowskiDigit b' r i * cfDen b' i := by
    apply Finset.sum_subset (Finset.range_mono (le_max_right _ _))
    intro x _ hx_not
    rw [Finset.mem_range] at hx_not
    rw [habove x (by omega), zero_mul]
  rw [h1, ← h2, hsum]

private lemma shiftedOstrowskiLift_gap_of_ne {b : ℕ → ℕ} (hb : ∀ n, 1 ≤ b n)
    {u W r₁ r₂ : ℕ} (hu : 1 ≤ u) (hr₁ : r₁ < cfDen (cfShift b u) W)
    (hr₂ : r₂ < cfDen (cfShift b u) W) (hne : r₁ ≠ r₂) :
    (shiftedOstrowskiLift b u W r₁ + cfDen b u ≤ shiftedOstrowskiLift b u W r₂ ∧
        shiftedOstrowskiLift b u W r₂ < cfDen b (u + W)) ∨
      (shiftedOstrowskiLift b u W r₂ + cfDen b u ≤ shiftedOstrowskiLift b u W r₁ ∧
        shiftedOstrowskiLift b u W r₁ < cfDen b (u + W)) := by
  let b' : ℕ → ℕ := cfShift b u
  have hb' : ∀ n, 1 ≤ b' n := fun n => hb (u + n)
  have hQu_pos : 1 ≤ cfDen b u := (cfDen_pos_cw hb u).1
  have htop₁ : shiftedOstrowskiLift b u W r₁ < cfDen b (u + W) := by
    have h := shiftedOstrowskiLift_prefix_bound hb hu r₁ W
    dsimp [shiftedOstrowskiLift]; omega
  have htop₂ : shiftedOstrowskiLift b u W r₂ < cfDen b (u + W) := by
    have h := shiftedOstrowskiLift_prefix_bound hb hu r₂ W
    dsimp [shiftedOstrowskiLift]; omega
  -- Find a differing digit `< W`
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
    have hs1 := ostrowskiDigit_prefix_sum_eq_of_lt_cfDen hb' hr₁
    have hs2 := ostrowskiDigit_prefix_sum_eq_of_lt_cfDen hb' hr₂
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
  -- Helper proving `Φ(lo) + Q_u ≤ Φ(hi)` whenever `d(lo, J) < d(hi, J)`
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
            (∑ i ∈ Finset.range J, ostrowskiDigit b' r i * cfDen b (u + i)) +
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
      intro t ht
      rw [Finset.mem_range] at ht
      rw [hhigh_ac (J + 1 + t) (by omega) (by omega)]
    rw [htail_eq]
    have hpref_a :
        (∑ i ∈ Finset.range J, ostrowskiDigit b' a i * cfDen b (u + i)) + cfDen b u ≤
          cfDen b (u + J) := shiftedOstrowskiLift_prefix_bound hb hu a J
    have hmul_J :
        (ostrowskiDigit b' a J + 1) * cfDen b (u + J) ≤
          ostrowskiDigit b' c J * cfDen b (u + J) :=
      Nat.mul_le_mul_right _ hlt_J
    rw [add_mul, one_mul] at hmul_J
    omega
  rcases lt_or_gt_of_ne hJ_diff with hlt | hgt
  · exact Or.inl ⟨hgap r₁ r₂ hlt hJ_high, htop₂⟩
  · exact Or.inr ⟨hgap r₂ r₁ hgt (fun i hJi hiW => (hJ_high i hJi hiW).symm), htop₁⟩

/-- **Universal `Bad(ℝ)`-Free Subquadratic Quantum Carry-Cancellation Zero-Run Theorem**:
for **every** irrational `α ∈ ℝ \ ℚ` (`b = gaussPQ (fract α)`, **zero `Bad(ℝ)` hypothesis**),
every `β ∈ ℝ`, every `p ≥ 1`, and every window `1 ≤ A ≤ u`, `1 ≤ W`, `u + W - 1 ≤ B` such that
`p < cfDen (cfShift b u) W` and either `p β` or `-p β` has zero base-`α` inhomogeneous Ostrowski
digits on `[A, B]`, there exists an integer `q` with `Q_u(α) ≤ q < Q_{u + W}(α)` satisfying:
`q · ‖q α‖ · ‖q β‖ < (12 Q_{u + W}(α) / Q_u(α)) · (Q_A(α) / Q_u(α) + Q_{u + W}(α) / Q_{B + 1}(α))`! -/
theorem universal_subquadratic_carry_cancellation_zero_run_bound
    {α : ℝ} (hirr : ∀ r : ℚ, (r : ℝ) ≠ α) (β : ℝ)
    {p A u W B : ℕ} (hp : 1 ≤ p) (hA : 1 ≤ A) (hAu : A ≤ u) (hW : 1 ≤ W)
    (hUB : u + W - 1 ≤ B)
    (hp_lt : p < cfDen (cfShift (gaussPQ (Int.fract α)) u) W)
    (hzero :
      (∀ k ∈ Finset.Icc A B, inhomOstrowskiDigitReal α ((p : ℝ) * β) k = 0) ∨
        (∀ k ∈ Finset.Icc A B, inhomOstrowskiDigitReal α (-((p : ℝ) * β)) k = 0)) :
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
  have hfract_irr : ∀ r : ℚ, (r : ℝ) ≠ Int.fract α := by
    intro r hr
    apply hirr (r + (⌊α⌋ : ℚ))
    push_cast
    linarith [Int.fract_add_floor α]
  have hf0 : 0 < Int.fract α :=
    lt_of_le_of_ne (Int.fract_nonneg α) (by simpa using hfract_irr 0)
  have hf1 : Int.fract α < 1 := Int.fract_lt_one α
  have hb : ∀ n, 1 ≤ b n := gaussPQ_ge_one hfract_irr hf0 hf1
  have hcf : cfReal b = Int.fract α := cfReal_gaussPQ_eq hfract_irr hf0 hf1
  have hu1 : 1 ≤ u := le_trans hA hAu
  let U : ℕ := u + W - 1
  have huU : u ≤ U := by omega
  have hU1 : U + 1 = u + W := by omega
  -- Unified carry stream `γ` from either `+p β` (`τ`) or `-p β` (`σ`)
  obtain ⟨γ, hγ_bd, hcarry⟩ :
      ∃ γ : ℕ → ℤ,
        (∀ k : ℕ, |γ k| ≤ (p : ℤ)) ∧
          (∀ k ∈ Finset.Icc A B,
            (p : ℤ) * (inhomOstrowskiDigit b β k : ℤ) =
              γ (k + 1) + (b k : ℤ) * γ k - γ (k - 1)) := by
    rcases hzero with hz_pos | hz_neg
    · refine ⟨ostrowskiMulCarry b p β,
        fun k => ((ostrowskiMulCarry_exact_automaton hb p β).1 k).2, ?_⟩
      intro k hk
      have hk1 : 1 ≤ k := le_trans hA (Finset.mem_Icc.mp hk).1
      have hlaw := (ostrowskiMulCarry_exact_automaton hb p β).2.2.2.2 k hk1
      have hzk : inhomOstrowskiDigit b ((p : ℝ) * β) k = 0 := hz_pos k hk
      rw [hzk] at hlaw
      simpa using hlaw
    · refine ⟨ostrowskiNegMulCarry b p β,
        fun k => ((ostrowskiNegMulCarry_exact_automaton hb p β).1 k).2, ?_⟩
      intro k hk
      have hk1 : 1 ≤ k := le_trans hA (Finset.mem_Icc.mp hk).1
      have hlaw := (ostrowskiNegMulCarry_exact_automaton hb p β).2.2 k hk1
      have hzk : inhomOstrowskiDigit b (-((p : ℝ) * β)) k = 0 := hz_neg k hk
      rw [hzk] at hlaw
      simpa using hlaw
  -- Pigeonhole modulo `p` over the `cfDen (cfShift b u) W > p` canonical blocks
  let b' : ℕ → ℕ := cfShift b u
  have hb' : ∀ n, 1 ≤ b' n := fun n => hb (u + n)
  let N_cand : ℕ := cfDen b' W
  let carryScore : ℕ → ℤ := fun r =>
    ∑ i ∈ Finset.range W,
      (-1 : ℤ) ^ (u + i) * (ostrowskiDigit b' r i : ℤ) * γ (u + i)
  have hp_z_pos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp
  let resMap : Fin N_cand → Fin p := fun r =>
    ⟨(carryScore r.val % (p : ℤ)).toNat, by
      have hnn := Int.emod_nonneg (carryScore r.val) (ne_of_gt hp_z_pos)
      have hlt := Int.emod_lt_of_pos (carryScore r.val) hp_z_pos
      omega⟩
  have hcard_lt : Fintype.card (Fin p) < Fintype.card (Fin N_cand) := by
    simp only [Fintype.card_fin]; exact hp_lt
  obtain ⟨idx₁, idx₂, hidx_ne, hres_eq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt resMap hcard_lt
  have hr_ne : idx₁.val ≠ idx₂.val := fun h => hidx_ne (Fin.ext h)
  have hmod_eq : carryScore idx₁.val % (p : ℤ) = carryScore idx₂.val % (p : ℤ) := by
    have hv : (resMap idx₁).val = (resMap idx₂).val := congrArg Fin.val hres_eq
    dsimp [resMap] at hv
    have hnn₁ := Int.emod_nonneg (carryScore idx₁.val) (ne_of_gt hp_z_pos)
    have hnn₂ := Int.emod_nonneg (carryScore idx₂.val) (ne_of_gt hp_z_pos)
    omega
  -- Orient `(r_lo, r_hi)` so `Φ_u(r_lo) + Q_u ≤ Φ_u(r_hi) < Q_{u + W}`
  obtain ⟨r_lo, r_hi, hlo_lt, hhi_lt, hgap_lo_hi, htop_hi, hmod_lh⟩ :
      ∃ r_lo r_hi : ℕ,
        r_lo < N_cand ∧ r_hi < N_cand ∧
          shiftedOstrowskiLift b u W r_lo + cfDen b u ≤ shiftedOstrowskiLift b u W r_hi ∧
          shiftedOstrowskiLift b u W r_hi < cfDen b (u + W) ∧
          carryScore r_hi % (p : ℤ) = carryScore r_lo % (p : ℤ) := by
    rcases shiftedOstrowskiLift_gap_of_ne hb hu1 idx₁.isLt idx₂.isLt hr_ne with h12 | h21
    · exact ⟨idx₁.val, idx₂.val, idx₁.isLt, idx₂.isLt, h12.1, h12.2, hmod_eq.symm⟩
    · exact ⟨idx₂.val, idx₁.val, idx₂.isLt, idx₁.isLt, h21.1, h21.2, hmod_eq⟩
  let c : ℕ → ℤ := fun j =>
    if u ≤ j ∧ j < u + W then
      (ostrowskiDigit b' r_hi (j - u) : ℤ) - (ostrowskiDigit b' r_lo (j - u) : ℤ)
    else 0
  -- Reindexing helper `∑_{j ∈ [u, U]} F j = ∑_{i ∈ range W} F (u + i)`
  have hsum_reindex :
      ∀ (F : ℕ → ℤ),
        (∑ j ∈ Finset.Icc u U, F j) = ∑ i ∈ Finset.range W, F (u + i) := by
    intro F
    symm
    refine Finset.sum_bij (fun i _ => u + i) ?_ ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_range] at hi
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro i₁ _ i₂ _ h; omega
    · intro j hj
      rw [Finset.mem_Icc] at hj
      exact ⟨j - u, Finset.mem_range.mpr (by omega), by omega⟩
    · intro i _; rfl
  have hc_at : ∀ i < W,
      c (u + i) = (ostrowskiDigit b' r_hi i : ℤ) - (ostrowskiDigit b' r_lo i : ℤ) := by
    intro i hi
    dsimp [c]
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
    rw [abs_le]
    omega
  have hqz_eq :
      (∑ j ∈ Finset.Icc u U, c j * (cfDen b j : ℤ)) =
        (shiftedOstrowskiLift b u W r_hi : ℤ) - (shiftedOstrowskiLift b u W r_lo : ℤ) := by
    rw [hsum_reindex (fun j => c j * (cfDen b j : ℤ))]
    dsimp [shiftedOstrowskiLift]
    push_cast
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    rw [hc_at i hi]; ring
  have hQu_ge1 : 1 ≤ cfDen b u := (cfDen_pos_cw hb u).1
  have hq_ge_Qu : (cfDen b u : ℤ) ≤ ∑ j ∈ Finset.Icc u U, c j * (cfDen b j : ℤ) := by
    rw [hqz_eq]; omega
  have hq_pos : 0 < ∑ j ∈ Finset.Icc u U, c j * (cfDen b j : ℤ) := by omega
  have hq_lt : (∑ j ∈ Finset.Icc u U, c j * (cfDen b j : ℤ)) < (cfDen b (U + 1) : ℤ) := by
    rw [hqz_eq, hU1]; omega
  have hSz_eq :
      (∑ j ∈ Finset.Icc u U, (-1 : ℤ) ^ j * c j * γ j) =
        carryScore r_hi - carryScore r_lo := by
    rw [hsum_reindex (fun j => (-1 : ℤ) ^ j * c j * γ j)]
    dsimp [carryScore]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    rw [hc_at i hi]; ring
  have hdiv : (p : ℤ) ∣ ∑ j ∈ Finset.Icc u U, (-1 : ℤ) ^ j * c j * γ j := by
    rw [hSz_eq]
    exact Int.dvd_of_emod_eq_zero (by
      rw [Int.sub_emod, hmod_lh, sub_self, Int.zero_emod])
  have hmain := ostrowskiSignedWord_mod_p_carry_cancellation_bound hb β hp hA hAu huU hUB
    γ hγ_bd hcarry c hc_bd hq_pos hq_lt hdiv
  dsimp only at hmain
  let q_c : ℕ := (∑ j ∈ Finset.Icc u U, c j * (cfDen b j : ℤ)).toNat
  have hqc_ge_Qu : cfDen b u ≤ q_c := by
    have hz : (q_c : ℤ) = ∑ j ∈ Finset.Icc u U, c j * (cfDen b j : ℤ) :=
      Int.toNat_of_nonneg (le_of_lt hq_pos)
    omega
  have hnd_α_eq : nearestIntDist ((q_c : ℝ) * α) = nearestIntDist ((q_c : ℝ) * cfReal b) := by
    rw [hcf]
    have hid : (q_c : ℝ) * α = (q_c : ℝ) * Int.fract α + (((q_c : ℤ) * ⌊α⌋ : ℤ) : ℝ) := by
      push_cast
      linarith [congrArg ((q_c : ℝ) * ·) (Int.fract_add_floor α)]
    rw [hid]
    -- `nearestIntDist (x + K) = nearestIntDist x`
    apply le_antisymm
    · have h1 := nearestIntDist_le_abs_sub_int
        ((q_c : ℝ) * Int.fract α + (((q_c : ℤ) * ⌊α⌋ : ℤ) : ℝ))
        (round ((q_c : ℝ) * Int.fract α) + (q_c : ℤ) * ⌊α⌋)
      have heq : (q_c : ℝ) * Int.fract α + (((q_c : ℤ) * ⌊α⌋ : ℤ) : ℝ) -
          ((round ((q_c : ℝ) * Int.fract α) + (q_c : ℤ) * ⌊α⌋ : ℤ) : ℝ) =
        (q_c : ℝ) * Int.fract α - (round ((q_c : ℝ) * Int.fract α) : ℝ) := by
        push_cast; ring
      rw [heq] at h1
      exact h1
    · have h1 := nearestIntDist_le_abs_sub_int
        ((q_c : ℝ) * Int.fract α)
        (round ((q_c : ℝ) * Int.fract α + (((q_c : ℤ) * ⌊α⌋ : ℤ) : ℝ)) - (q_c : ℤ) * ⌊α⌋)
      have heq : (q_c : ℝ) * Int.fract α -
          ((round ((q_c : ℝ) * Int.fract α + (((q_c : ℤ) * ⌊α⌋ : ℤ) : ℝ)) -
            (q_c : ℤ) * ⌊α⌋ : ℤ) : ℝ) =
        (q_c : ℝ) * Int.fract α + (((q_c : ℤ) * ⌊α⌋ : ℤ) : ℝ) -
          (round ((q_c : ℝ) * Int.fract α + (((q_c : ℤ) * ⌊α⌋ : ℤ) : ℝ)) : ℝ) := by
        push_cast; ring
      rw [heq] at h1
      exact h1
  rw [hU1] at hmain
  refine ⟨q_c, hqc_ge_Qu, hmain.2.1, ?_, hmain.2.2.2.1, ?_⟩
  · rw [hnd_α_eq]; exact hmain.2.2.1
  · rw [hnd_α_eq]; exact hmain.2.2.2.2

private lemma sqrt2_irrational_cw : ∀ r : ℚ, (r : ℝ) ≠ Real.sqrt 2 := by
  intro r hr
  have hsq : (r : ℝ) ^ 2 = 2 := by rw [hr]; exact Real.sq_sqrt (by norm_num)
  have hden_pos : (0 : ℝ) < (r.den : ℝ) := by exact_mod_cast r.pos
  have hrat_eq : (r : ℝ) = (r.num : ℝ) / (r.den : ℝ) := Rat.cast_def r
  rw [hrat_eq, div_pow] at hsq
  have hmul : (r.num : ℝ) ^ 2 = 2 * (r.den : ℝ) ^ 2 := by
    have hne : (r.den : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hden_pos)
    exact (div_eq_iff hne).mp hsq
  have hz : r.num ^ 2 = 2 * (r.den : ℤ) ^ 2 := by exact_mod_cast hmul
  have hnat : r.num.natAbs ^ 2 = 2 * r.den ^ 2 := by
    have h1 : ((r.num.natAbs ^ 2 : ℕ) : ℤ) = r.num ^ 2 := by
      push_cast; exact sq_abs r.num
    have h2 : ((2 * r.den ^ 2 : ℕ) : ℤ) = 2 * (r.den : ℤ) ^ 2 := by push_cast; rfl
    omega
  have h2_dvd_a : 2 ∣ r.num.natAbs :=
    Nat.Prime.dvd_of_dvd_pow Nat.prime_two ⟨r.den ^ 2, hnat⟩
  obtain ⟨k, hk⟩ := h2_dvd_a
  have hden_eq : r.den ^ 2 = 2 * k ^ 2 := by
    rw [hk] at hnat; nlinarith
  have h2_dvd_b : 2 ∣ r.den :=
    Nat.Prime.dvd_of_dvd_pow Nat.prime_two ⟨k ^ 2, hden_eq⟩
  have h2_dvd_gcd : 2 ∣ Nat.gcd r.num.natAbs r.den := Nat.dvd_gcd ⟨k, hk⟩ h2_dvd_b
  rw [r.reduced.gcd_eq_one] at h2_dvd_gcd
  omega

private lemma gaussPQ_fract_sqrt2_eq_two :
    gaussPQ (Int.fract (Real.sqrt 2)) = fun _ => 2 := by
  funext n
  have h1 := gaussPQ_fract_sqrt_sq_add_one (a := 1) le_rfl n
  norm_num at h1
  exact h1

private lemma cfDen_const_two_geometric_sandwich (m : ℕ) :
    (1 + Real.sqrt 2) ^ m / 2 ≤ (cfDen (fun _ => 2) m : ℝ) ∧
      (cfDen (fun _ => 2) m : ℝ) ≤ (1 + Real.sqrt 2) ^ m := by
  let lam : ℝ := 1 + Real.sqrt 2
  have hsqrt_bounds : (1 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < 2 := by
    constructor
    · rw [show (1 : ℝ) = Real.sqrt 1 by norm_num]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    · rw [show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hlam_sq : lam ^ 2 = 2 * lam + 1 := by
    dsimp [lam]
    calc (1 + Real.sqrt 2) ^ 2 = 1 + 2 * Real.sqrt 2 + Real.sqrt 2 ^ 2 := by ring
      _ = 2 * (1 + Real.sqrt 2) + 1 := by rw [Real.sq_sqrt (by norm_num)]; ring
  suffices hpair :
      ∀ k : ℕ,
        (lam ^ k / 2 ≤ (cfDen (fun _ => 2) k : ℝ) ∧ (cfDen (fun _ => 2) k : ℝ) ≤ lam ^ k) ∧
          (lam ^ (k + 1) / 2 ≤ (cfDen (fun _ => 2) (k + 1) : ℝ) ∧
            (cfDen (fun _ => 2) (k + 1) : ℝ) ≤ lam ^ (k + 1)) from
    (hpair m).1
  intro k
  induction k with
  | zero =>
      dsimp [cfDen, lam]
      refine ⟨⟨by norm_num, by norm_num⟩, ⟨by linarith [hsqrt_bounds.2], by linarith [hsqrt_bounds.1]⟩⟩
  | succ s ih =>
      refine ⟨ih.2, ?_⟩
      have hrec : (cfDen (fun _ => 2) (s + 2) : ℝ) =
          2 * (cfDen (fun _ => 2) (s + 1) : ℝ) + (cfDen (fun _ => 2) s : ℝ) := by
        have hr : cfDen (fun _ => 2) (s + 2) =
            2 * cfDen (fun _ => 2) (s + 1) + cfDen (fun _ => 2) s := rfl
        exact_mod_cast hr
      have hlam_rec : lam ^ (s + 2) = 2 * lam ^ (s + 1) + lam ^ s := by
        calc lam ^ (s + 2) = lam ^ s * lam ^ 2 := by ring
          _ = lam ^ s * (2 * lam + 1) := by rw [hlam_sq]
          _ = 2 * lam ^ (s + 1) + lam ^ s := by ring
      rw [show s + 1 + 1 = s + 2 by omega, hrec, hlam_rec]
      exact ⟨by linarith [ih.1.1, ih.2.1], by linarith [ih.1.2, ih.2.2]⟩

/-- **Subquadratic `p^{3/2}` Single-Multiplier Zero-Run Bound for `α = √2` (Breaking `p²`)**:
for **every** `β ∈ ℝ`, `p ≥ 1`, `A ≥ 1`, and `L ≥ 1` with `5 * (p : ℝ) ≤ (1 + √2)^L`, whenever
either `p β` or `-p β` has zero base-`√2` inhomogeneous Ostrowski digits on `[A, A + L)`, there
exists an integer `q ≥ Q_A(√2)` (`q < Q_{A + L}(√2)`) satisfying
`q · ‖q √2‖ · ‖q β‖ < 1920 · p √p / √((1 + √2)^L)`! -/
theorem sqrt2_subquadratic_p_three_halves_zero_run_bound (β : ℝ)
    {p A L : ℕ} (hp : 1 ≤ p) (hA : 1 ≤ A) (hL : 1 ≤ L)
    (hpL : 5 * (p : ℝ) ≤ (1 + Real.sqrt 2) ^ L)
    (hzero :
      (∀ j < L, inhomOstrowskiDigitReal (Real.sqrt 2) ((p : ℝ) * β) (A + j) = 0) ∨
        (∀ j < L, inhomOstrowskiDigitReal (Real.sqrt 2) (-((p : ℝ) * β)) (A + j) = 0)) :
    ∃ q : ℕ,
      gaussConvDen (Real.sqrt 2) A ≤ q ∧ q < gaussConvDen (Real.sqrt 2) (A + L) ∧
        (q : ℝ) * nearestIntDist ((q : ℝ) * Real.sqrt 2) * nearestIntDist ((q : ℝ) * β) <
          1920 * (p : ℝ) * Real.sqrt (p : ℝ) / Real.sqrt ((1 + Real.sqrt 2) ^ L) := by
  have hirr2 : ∀ r : ℚ, (r : ℝ) ≠ Real.sqrt 2 := sqrt2_irrational_cw
  let b₂ : ℕ → ℕ := gaussPQ (Int.fract (Real.sqrt 2))
  have hb₂_eq : b₂ = fun _ => 2 := gaussPQ_fract_sqrt2_eq_two
  let lam : ℝ := 1 + Real.sqrt 2
  have hsqrt2_gt1 : (1 : ℝ) < Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by norm_num]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsqrt2_lt2 : Real.sqrt 2 < 2 := by
    rw [show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hlam_gt1 : 1 < lam := by dsimp [lam]; linarith
  have hlam_pos : 0 < lam := by linarith
  -- Minimal `W ≥ 1` with `p < cfDen (fun _ => 2) W`
  have hex_W : ∃ w : ℕ, 1 ≤ w ∧ p < cfDen (fun _ => 2) w := by
    refine ⟨p + 1, by omega, ?_⟩
    have hge : ∀ n : ℕ, n ≤ cfDen (fun _ => 2) n ∧ n + 1 ≤ cfDen (fun _ => 2) (n + 1) := by
      intro n
      induction n with
      | zero => exact ⟨Nat.zero_le _, by norm_num [cfDen]⟩
      | succ k ih =>
          refine ⟨ih.2, ?_⟩
          have hr : cfDen (fun _ => 2) (k + 1 + 1) =
              2 * cfDen (fun _ => 2) (k + 1) + cfDen (fun _ => 2) k := rfl
          rw [hr]
          have := ih.2
          omega
    exact lt_of_lt_of_le (Nat.lt_succ_self p) (hge (p + 1)).1
  classical
  let W : ℕ := Nat.find hex_W
  have hW_spec := Nat.find_spec hex_W
  have hW1 : 1 ≤ W := hW_spec.1
  have hp_lt_QW : p < cfDen (fun _ => 2) W := hW_spec.2
  have hlamW_le_5p : lam ^ W ≤ 5 * (p : ℝ) := by
    by_cases hW_eq1 : W = 1
    · rw [hW_eq1, pow_one]
      have hp1 : p = 1 := by
        rw [hW_eq1] at hp_lt_QW
        change p < 2 at hp_lt_QW
        omega
      rw [hp1, Nat.cast_one]
      dsimp [lam]; linarith
    · have hW_ge2 : 2 ≤ W := by omega
      have hnot_prev : ¬ (1 ≤ W - 1 ∧ p < cfDen (fun _ => 2) (W - 1)) :=
        Nat.find_min hex_W (by omega : W - 1 < W)
      have hQW1_le_p : cfDen (fun _ => 2) (W - 1) ≤ p := by
        by_contra hgt
        exact hnot_prev ⟨by omega, by omega⟩
      have hQW1_r : (cfDen (fun _ => 2) (W - 1) : ℝ) ≤ (p : ℝ) := by exact_mod_cast hQW1_le_p
      have hlo := (cfDen_const_two_geometric_sandwich (W - 1)).1
      have hW_pow : lam ^ W = lam * lam ^ (W - 1) := by
        conv_lhs => rw [show W = (W - 1) + 1 by omega]
        rw [pow_succ']
      have hsqrt2_lt32 : Real.sqrt 2 < 3 / 2 := by
        rw [show (3 / 2 : ℝ) = Real.sqrt ((3 / 2 : ℝ) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      have h2lam_le5 : 2 * lam ≤ 5 := by dsimp [lam]; linarith
      have hp_nn : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg _
      nlinarith
  have hW_le_L : W ≤ L := by
    by_contra hgt
    have hL_lt_W : L < W := by omega
    have hpow_lt : lam ^ L < lam ^ W := pow_lt_pow_right₀ hlam_gt1 hL_lt_W
    linarith
  let M : ℕ := (L - W) / 2
  let u : ℕ := A + M
  let B : ℕ := A + L - 1
  have hAu : A ≤ u := Nat.le_add_right A M
  have hUB : u + W - 1 ≤ B := by omega
  have hB1 : B + 1 = A + L := by omega
  have hshift_b₂ : cfShift b₂ u = fun _ => 2 := by
    ext n; dsimp [cfShift]; rw [hb₂_eq]
  have hp_lt_shift : p < cfDen (cfShift b₂ u) W := by rwa [hshift_b₂]
  have hzero_Icc :
      (∀ k ∈ Finset.Icc A B, inhomOstrowskiDigitReal (Real.sqrt 2) ((p : ℝ) * β) k = 0) ∨
        (∀ k ∈ Finset.Icc A B, inhomOstrowskiDigitReal (Real.sqrt 2) (-((p : ℝ) * β)) k = 0) := by
    rcases hzero with hz1 | hz2
    · refine Or.inl (fun k hk => ?_)
      rw [Finset.mem_Icc] at hk
      have hkj : k = A + (k - A) := by omega
      rw [hkj]; exact hz1 (k - A) (by omega)
    · refine Or.inr (fun k hk => ?_)
      rw [Finset.mem_Icc] at hk
      have hkj : k = A + (k - A) := by omega
      rw [hkj]; exact hz2 (k - A) (by omega)
  obtain ⟨q, hq_lo, hq_hi, _, _, hprod⟩ :=
    universal_subquadratic_carry_cancellation_zero_run_bound
      hirr2 β hp hA hAu hW1 hUB hp_lt_shift hzero_Icc
  have hb₂_ge1 : ∀ n, 1 ≤ b₂ n := by rw [hb₂_eq]; intro _; norm_num
  have hQA_le_Qu : cfDen b₂ A ≤ cfDen b₂ u := cfDen_mono_cw hb₂_ge1 hAu
  have hQuW_le_QAL : cfDen b₂ (u + W) ≤ cfDen b₂ (A + L) :=
    cfDen_mono_cw hb₂_ge1 (by omega : u + W ≤ A + L)
  -- Bound the three denominator ratios in `hprod` via `cfDen_const_two_geometric_sandwich`
  have hQu_pos : (0 : ℝ) < (cfDen b₂ u : ℝ) := (cfDen_pos_cw hb₂_ge1 u).2
  have hQB1_pos : (0 : ℝ) < (cfDen b₂ (B + 1) : ℝ) := (cfDen_pos_cw hb₂_ge1 (B + 1)).2
  have hrat1 : (cfDen b₂ (u + W) : ℝ) / (cfDen b₂ u : ℝ) ≤ 10 * (p : ℝ) := by
    rw [div_le_iff₀ hQu_pos, hb₂_eq]
    have hhi := (cfDen_const_two_geometric_sandwich (u + W)).2
    have hlo := (cfDen_const_two_geometric_sandwich u).1
    have hpow_uW : lam ^ (u + W) = lam ^ u * lam ^ W := pow_add lam u W
    have hlamu_pos : 0 < lam ^ u := by positivity
    calc (cfDen (fun _ => 2) (u + W) : ℝ)
        ≤ lam ^ (u + W) := hhi
      _ = lam ^ u * lam ^ W := hpow_uW
      _ ≤ lam ^ u * (5 * (p : ℝ)) := mul_le_mul_of_nonneg_left hlamW_le_5p (le_of_lt hlamu_pos)
      _ = 10 * (p : ℝ) * (lam ^ u / 2) := by ring
      _ ≤ 10 * (p : ℝ) * (cfDen (fun _ => 2) u : ℝ) :=
          mul_le_mul_of_nonneg_left hlo (by positivity)
  have hrat2 : (cfDen b₂ A : ℝ) / (cfDen b₂ u : ℝ) ≤ 2 / lam ^ M := by
    rw [hb₂_eq, div_le_div_iff₀ (by rw [← hb₂_eq]; exact hQu_pos) (by positivity)]
    have hhi := (cfDen_const_two_geometric_sandwich A).2
    have hlo := (cfDen_const_two_geometric_sandwich u).1
    have hpow_u : lam ^ u = lam ^ A * lam ^ M := pow_add lam A M
    have hlamM_pos : 0 < lam ^ M := by positivity
    calc (cfDen (fun _ => 2) A : ℝ) * lam ^ M
        ≤ lam ^ A * lam ^ M := mul_le_mul_of_nonneg_right hhi (le_of_lt hlamM_pos)
      _ = 2 * (lam ^ u / 2) := by rw [← hpow_u]; ring
      _ ≤ 2 * (cfDen (fun _ => 2) u : ℝ) := mul_le_mul_of_nonneg_left hlo two_pos.le
  have hrat3 : (cfDen b₂ (u + W) : ℝ) / (cfDen b₂ (B + 1) : ℝ) ≤ 2 / lam ^ M := by
    rw [hB1, hb₂_eq, div_le_div_iff₀ (by rw [← hb₂_eq, ← hB1]; exact hQB1_pos) (by positivity)]
    have hhi := (cfDen_const_two_geometric_sandwich (u + W)).2
    have hlo := (cfDen_const_two_geometric_sandwich (A + L)).1
    have hle_exp : u + W + M ≤ A + L := by omega
    have hpow_le : lam ^ (u + W) * lam ^ M ≤ lam ^ (A + L) := by
      rw [← pow_add]
      exact pow_le_pow_right₀ (le_of_lt hlam_gt1) hle_exp
    have hlamM_pos : 0 < lam ^ M := by positivity
    calc (cfDen (fun _ => 2) (u + W) : ℝ) * lam ^ M
        ≤ lam ^ (u + W) * lam ^ M := mul_le_mul_of_nonneg_right hhi (le_of_lt hlamM_pos)
      _ ≤ lam ^ (A + L) := hpow_le
      _ = 2 * (lam ^ (A + L) / 2) := by ring
      _ ≤ 2 * (cfDen (fun _ => 2) (A + L) : ℝ) := mul_le_mul_of_nonneg_left hlo two_pos.le
  -- Bound `1 / λ^M < 4 * √p / √(λ^L)` using `L ≤ W + 2 M + 1` and `5 λ < 16`
  have hinv_lamM : 1 / lam ^ M < 4 * Real.sqrt (p : ℝ) / Real.sqrt (lam ^ L) := by
    have hlamM_pos : 0 < lam ^ M := by positivity
    have hsqrtL_pos : 0 < Real.sqrt (lam ^ L) := Real.sqrt_pos.mpr (by positivity)
    rw [div_lt_div_iff₀ hlamM_pos hsqrtL_pos, one_mul]
    have h5lam_lt16 : 5 * lam < 16 := by dsimp [lam]; linarith
    have hp_pos_r : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
    have hL_le : L ≤ W + 2 * M + 1 := by omega
    have hpow_L_le : lam ^ L ≤ lam ^ (W + 2 * M + 1) :=
      pow_le_pow_right₀ (le_of_lt hlam_gt1) hL_le
    have hpow_expand : lam ^ (W + 2 * M + 1) = (lam * lam ^ W) * (lam ^ M) ^ 2 := by ring
    have hsq_lt : lam ^ L < (4 * Real.sqrt (p : ℝ) * lam ^ M) ^ 2 := by
      have h1 : lam * lam ^ W ≤ 5 * lam * (p : ℝ) := by nlinarith
      have h2 : 5 * lam * (p : ℝ) < 16 * (p : ℝ) :=
        mul_lt_mul_of_pos_right h5lam_lt16 hp_pos_r
      have h3 : (4 * Real.sqrt (p : ℝ) * lam ^ M) ^ 2 = (16 * (p : ℝ)) * (lam ^ M) ^ 2 := by
        calc (4 * Real.sqrt (p : ℝ) * lam ^ M) ^ 2
            = 16 * Real.sqrt (p : ℝ) ^ 2 * (lam ^ M) ^ 2 := by ring
          _ = (16 * (p : ℝ)) * (lam ^ M) ^ 2 := by rw [Real.sq_sqrt (le_of_lt hp_pos_r)]
      rw [h3]
      have hlamM2_pos : 0 < (lam ^ M) ^ 2 := by positivity
      calc lam ^ L ≤ lam ^ (W + 2 * M + 1) := hpow_L_le
        _ = (lam * lam ^ W) * (lam ^ M) ^ 2 := hpow_expand
        _ ≤ (5 * lam * (p : ℝ)) * (lam ^ M) ^ 2 :=
            mul_le_mul_of_nonneg_right h1 (le_of_lt hlamM2_pos)
        _ < (16 * (p : ℝ)) * (lam ^ M) ^ 2 :=
            mul_lt_mul_of_pos_right h2 hlamM2_pos
    have hrhs_pos : 0 < 4 * Real.sqrt (p : ℝ) * lam ^ M := by positivity
    calc Real.sqrt (lam ^ L)
        < Real.sqrt ((4 * Real.sqrt (p : ℝ) * lam ^ M) ^ 2) :=
          Real.sqrt_lt_sqrt (by positivity) hsq_lt
      _ = 4 * Real.sqrt (p : ℝ) * lam ^ M := Real.sqrt_sq (le_of_lt hrhs_pos)
  refine ⟨q, le_trans hQA_le_Qu hq_lo, lt_of_lt_of_le hq_hi hQuW_le_QAL, ?_⟩
  have hsum_rat :
      (cfDen b₂ A : ℝ) / (cfDen b₂ u : ℝ) +
          (cfDen b₂ (u + W) : ℝ) / (cfDen b₂ (B + 1) : ℝ) <
        16 * Real.sqrt (p : ℝ) / Real.sqrt (lam ^ L) := by
    have h4 : 2 / lam ^ M + 2 / lam ^ M = 4 * (1 / lam ^ M) := by ring
    have hlt4 : 4 * (1 / lam ^ M) < 4 * (4 * Real.sqrt (p : ℝ) / Real.sqrt (lam ^ L)) :=
      mul_lt_mul_of_pos_left hinv_lamM (by norm_num)
    linarith [show 4 * (4 * Real.sqrt (p : ℝ) / Real.sqrt (lam ^ L)) =
      16 * Real.sqrt (p : ℝ) / Real.sqrt (lam ^ L) by ring]
  have h12_rat1 : 12 * (cfDen b₂ (u + W) : ℝ) / (cfDen b₂ u : ℝ) ≤ 120 * (p : ℝ) := by
    have : 12 * (cfDen b₂ (u + W) : ℝ) / (cfDen b₂ u : ℝ) =
        12 * ((cfDen b₂ (u + W) : ℝ) / (cfDen b₂ u : ℝ)) := by ring
    linarith
  have h120p_pos : (0 : ℝ) < 120 * (p : ℝ) := by
    have : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
    positivity
  have hsum_pos :
      0 < (cfDen b₂ A : ℝ) / (cfDen b₂ u : ℝ) +
        (cfDen b₂ (u + W) : ℝ) / (cfDen b₂ (B + 1) : ℝ) := by
    have := (cfDen_pos_cw hb₂_ge1 A).2
    have := (cfDen_pos_cw hb₂_ge1 (u + W)).2
    positivity
  calc (q : ℝ) * nearestIntDist ((q : ℝ) * Real.sqrt 2) * nearestIntDist ((q : ℝ) * β)
      < (12 * (cfDen b₂ (u + W) : ℝ) / (cfDen b₂ u : ℝ)) *
          ((cfDen b₂ A : ℝ) / (cfDen b₂ u : ℝ) +
            (cfDen b₂ (u + W) : ℝ) / (cfDen b₂ (B + 1) : ℝ)) := hprod
    _ ≤ (120 * (p : ℝ)) *
          ((cfDen b₂ A : ℝ) / (cfDen b₂ u : ℝ) +
            (cfDen b₂ (u + W) : ℝ) / (cfDen b₂ (B + 1) : ℝ)) :=
        mul_le_mul_of_nonneg_right h12_rat1 (le_of_lt hsum_pos)
    _ < (120 * (p : ℝ)) * (16 * Real.sqrt (p : ℝ) / Real.sqrt (lam ^ L)) :=
        mul_lt_mul_of_pos_left hsum_rat h120p_pos
    _ = 1920 * (p : ℝ) * Real.sqrt (p : ℝ) / Real.sqrt (lam ^ L) := by ring

/-- **Cubic Single-Multiplier Zero-Run Ceiling `(1 + √2)^L < (3686400 / η₀²) p³` for `(√2, β)`**:
under any uniform lower bound `∀ q ≥ N₀, 1 ≤ q → η₀ ≤ q ‖q √2‖ ‖q β‖` (`η₀ > 0`), for **every**
multiplier `p ≥ 1`, every scale `A ≥ max 1 N₀`, and every run length `L ≥ 1` (with **zero** side
condition on `p` vs `L`), if `±p β` vanishes on `[A, A + L)` in base `√2`, then
`η₀ ^ 2 * (1 + √2) ^ L < 3686400 * (p : ℝ) ^ 3` (improving the quartic `O(p⁴)` ceiling to cubic
`O(p³)`, i.e. `L ≤ 3 log_{1+√2} P + O(1)`). -/
theorem sqrt2_cubic_ostrowski_zero_run_ceiling_of_lower_bound
    {β η₀ : ℝ} {N₀ : ℕ} (hη₀ : 0 < η₀)
    (hlb : ∀ q : ℕ, N₀ ≤ q → 1 ≤ q →
      η₀ ≤ (q : ℝ) * nearestIntDist ((q : ℝ) * Real.sqrt 2) * nearestIntDist ((q : ℝ) * β))
    {p A L : ℕ} (hp : 1 ≤ p) (hA1 : 1 ≤ A) (hAN₀ : N₀ ≤ A) (hL : 1 ≤ L)
    (hzero :
      (∀ j < L, inhomOstrowskiDigitReal (Real.sqrt 2) ((p : ℝ) * β) (A + j) = 0) ∨
        (∀ j < L, inhomOstrowskiDigitReal (Real.sqrt 2) (-((p : ℝ) * β)) (A + j) = 0)) :
    η₀ ^ 2 * (1 + Real.sqrt 2) ^ L < 3686400 * (p : ℝ) ^ 3 := by
  let lam : ℝ := 1 + Real.sqrt 2
  have hsqrt2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hlam_pos : 0 < lam := by dsimp [lam]; positivity
  by_cases hpL : 5 * (p : ℝ) ≤ lam ^ L
  · obtain ⟨q, hq_ge_QA, _, hprod⟩ :=
      sqrt2_subquadratic_p_three_halves_zero_run_bound β hp hA1 hL hpL hzero
    -- `A ≤ Q_A(√2) ≤ q`
    have hQA_ge_A : A ≤ gaussConvDen (Real.sqrt 2) A := by
      let b₂ : ℕ → ℕ := gaussPQ (Int.fract (Real.sqrt 2))
      have hb₂_ge1 : ∀ n, 1 ≤ b₂ n := by
        rw [show b₂ = fun _ => 2 from gaussPQ_fract_sqrt2_eq_two]; intro _; norm_num
      suffices hrec : ∀ n : ℕ, n ≤ cfDen b₂ n ∧ n + 1 ≤ cfDen b₂ (n + 1) from (hrec A).1
      intro n
      induction n with
      | zero => exact ⟨Nat.zero_le _, hb₂_ge1 0⟩
      | succ k ih =>
          refine ⟨ih.2, ?_⟩
          have hr : cfDen b₂ (k + 2) = b₂ (k + 1) * cfDen b₂ (k + 1) + cfDen b₂ k := rfl
          have hp0 : 1 ≤ cfDen b₂ k := (cfDen_pos_cw hb₂_ge1 k).1
          have hm1 : k + 1 ≤ b₂ (k + 1) * cfDen b₂ (k + 1) :=
            le_trans ih.2 (Nat.le_mul_of_pos_left _ (hb₂_ge1 (k + 1)))
          rw [hr]; omega
    have hq_ge_N0 : N₀ ≤ q := le_trans hAN₀ (le_trans hQA_ge_A hq_ge_QA)
    have hq_ge_1 : 1 ≤ q := le_trans hA1 (le_trans hQA_ge_A hq_ge_QA)
    have hη_lt : η₀ < 1920 * (p : ℝ) * Real.sqrt (p : ℝ) / Real.sqrt (lam ^ L) :=
      lt_of_le_of_lt (hlb q hq_ge_N0 hq_ge_1) hprod
    have hsqrtL_pos : 0 < Real.sqrt (lam ^ L) := Real.sqrt_pos.mpr (by positivity)
    have hmul_lt : η₀ * Real.sqrt (lam ^ L) < 1920 * (p : ℝ) * Real.sqrt (p : ℝ) :=
      (lt_div_iff₀ hsqrtL_pos).mp hη_lt
    have hsq_lt : (η₀ * Real.sqrt (lam ^ L)) ^ 2 < (1920 * (p : ℝ) * Real.sqrt (p : ℝ)) ^ 2 :=
      pow_lt_pow_left₀ hmul_lt (by positivity) (by norm_num)
    have hlhs_sq : (η₀ * Real.sqrt (lam ^ L)) ^ 2 = η₀ ^ 2 * lam ^ L := by
      calc (η₀ * Real.sqrt (lam ^ L)) ^ 2 = η₀ ^ 2 * Real.sqrt (lam ^ L) ^ 2 := by ring
        _ = η₀ ^ 2 * lam ^ L := by rw [Real.sq_sqrt (by positivity)]
    have hp_nn : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg _
    have hrhs_sq : (1920 * (p : ℝ) * Real.sqrt (p : ℝ)) ^ 2 = 3686400 * (p : ℝ) ^ 3 := by
      calc (1920 * (p : ℝ) * Real.sqrt (p : ℝ)) ^ 2
          = 3686400 * (p : ℝ) ^ 2 * Real.sqrt (p : ℝ) ^ 2 := by ring
        _ = 3686400 * (p : ℝ) ^ 3 := by rw [Real.sq_sqrt hp_nn]; ring
    rw [hlhs_sq, hrhs_sq] at hsq_lt
    exact hsq_lt
  · push Not at hpL
    -- Show `η₀ ≤ 1` via `q = Q_A(√2)` (`Q_A ‖Q_A √2‖ < 1` and `‖Q_A β‖ ≤ 1 / 2`)
    let b₂ : ℕ → ℕ := gaussPQ (Int.fract (Real.sqrt 2))
    have hb₂_eq : b₂ = fun _ => 2 := gaussPQ_fract_sqrt2_eq_two
    have hb₂_ge1 : ∀ n, 1 ≤ b₂ n := by rw [hb₂_eq]; intro _; norm_num
    let Q_A : ℕ := gaussConvDen (Real.sqrt 2) A
    have hQA_ge_A : A ≤ Q_A := by
      suffices hrec : ∀ n : ℕ, n ≤ cfDen b₂ n ∧ n + 1 ≤ cfDen b₂ (n + 1) from (hrec A).1
      intro n
      induction n with
      | zero => exact ⟨Nat.zero_le _, hb₂_ge1 0⟩
      | succ k ih =>
          refine ⟨ih.2, ?_⟩
          have hr : cfDen b₂ (k + 2) = b₂ (k + 1) * cfDen b₂ (k + 1) + cfDen b₂ k := rfl
          have hp0 : 1 ≤ cfDen b₂ k := (cfDen_pos_cw hb₂_ge1 k).1
          have hm1 : k + 1 ≤ b₂ (k + 1) * cfDen b₂ (k + 1) :=
            le_trans ih.2 (Nat.le_mul_of_pos_left _ (hb₂_ge1 (k + 1)))
          rw [hr]; omega
    have hQA_nd2 : (Q_A : ℝ) * nearestIntDist ((Q_A : ℝ) * Real.sqrt 2) < 1 := by
      have hirr2 : ∀ r : ℚ, (r : ℝ) ≠ Real.sqrt 2 := sqrt2_irrational_cw
      have hfract_irr : ∀ r : ℚ, (r : ℝ) ≠ Int.fract (Real.sqrt 2) := by
        intro r hr
        apply hirr2 (r + (⌊Real.sqrt 2⌋ : ℚ))
        push_cast; linarith [Int.fract_add_floor (Real.sqrt 2)]
      have hf0 : 0 < Int.fract (Real.sqrt 2) :=
        lt_of_le_of_ne (Int.fract_nonneg _) (by simpa using hfract_irr 0)
      have hf1 : Int.fract (Real.sqrt 2) < 1 := Int.fract_lt_one _
      have hcf : cfReal b₂ = Int.fract (Real.sqrt 2) :=
        cfReal_gaussPQ_eq hfract_irr hf0 hf1
      let P_A : ℤ := ⌊Real.sqrt 2⌋ * (Q_A : ℤ) + (cfNum b₂ A : ℤ)
      have herr : |(Q_A : ℝ) * Real.sqrt 2 - (P_A : ℝ)| = cfAbsErr b₂ A := by
        have hid : (Q_A : ℝ) * Real.sqrt 2 - (P_A : ℝ) =
            (cfDen b₂ A : ℝ) * cfReal b₂ - (cfNum b₂ A : ℝ) := by
          have h1 := Int.fract_add_floor (Real.sqrt 2)
          rw [← hcf] at h1
          dsimp [P_A, Q_A, gaussConvDen, b₂]; push_cast
          linarith [congrArg ((cfDen b₂ A : ℝ) * ·) h1]
        rw [hid]
        have hs : cfAbsErr b₂ A =
            (-1 : ℝ) ^ A * ((cfDen b₂ A : ℝ) * cfReal b₂ - (cfNum b₂ A : ℝ)) := rfl
        have hev : ((-1 : ℝ) ^ A) * ((-1 : ℝ) ^ A) = 1 := by
          rw [← pow_add, show A + A = 2 * A by omega, pow_mul]; norm_num
        have hmul : (-1 : ℝ) ^ A * cfAbsErr b₂ A =
            (cfDen b₂ A : ℝ) * cfReal b₂ - (cfNum b₂ A : ℝ) := by
          rw [hs, ← mul_assoc, hev, one_mul]
        have hDA_pos := (cfAbsErr_pos_and_lt_inv_cw hb₂_ge1 A).1
        rw [← hmul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos hDA_pos]
      have hle1 := nearestIntDist_le_abs_sub_int ((Q_A : ℝ) * Real.sqrt 2) P_A
      rw [herr] at hle1
      have hDA_lt := (cfAbsErr_pos_and_lt_inv_cw hb₂_ge1 A).2
      have hQA_le_QA1 : (cfDen b₂ A : ℝ) ≤ (cfDen b₂ (A + 1) : ℝ) := by
        exact_mod_cast cfDen_mono_cw hb₂_ge1 (Nat.le_succ A)
      have hQA_pos : (0 : ℝ) < (cfDen b₂ A : ℝ) := (cfDen_pos_cw hb₂_ge1 A).2
      have hQA1_pos : (0 : ℝ) < (cfDen b₂ (A + 1) : ℝ) := (cfDen_pos_cw hb₂_ge1 (A + 1)).2
      calc (Q_A : ℝ) * nearestIntDist ((Q_A : ℝ) * Real.sqrt 2)
          ≤ (cfDen b₂ A : ℝ) * cfAbsErr b₂ A :=
            mul_le_mul_of_nonneg_left hle1 (Nat.cast_nonneg _)
        _ < (cfDen b₂ A : ℝ) * (1 / (cfDen b₂ (A + 1) : ℝ)) :=
            mul_lt_mul_of_pos_left hDA_lt hQA_pos
        _ ≤ (cfDen b₂ (A + 1) : ℝ) * (1 / (cfDen b₂ (A + 1) : ℝ)) :=
            mul_le_mul_of_nonneg_right hQA_le_QA1 (by positivity)
        _ = 1 := mul_one_div_cancel (ne_of_gt hQA1_pos)
    have hndβ_le1 : nearestIntDist ((Q_A : ℝ) * β) ≤ 1 := by
      have h1 := nearestIntDist_le_abs_sub_int ((Q_A : ℝ) * β) ⌊(Q_A : ℝ) * β⌋
      have hfl1 := Int.floor_le ((Q_A : ℝ) * β)
      have hfl2 := Int.lt_floor_add_one ((Q_A : ℝ) * β)
      rw [abs_of_nonneg (by linarith)] at h1
      linarith
    have hη_le1 : η₀ ≤ 1 := by
      have hge := hlb Q_A (le_trans hAN₀ hQA_ge_A) (le_trans hA1 hQA_ge_A)
      have hndβ_nn : 0 ≤ nearestIntDist ((Q_A : ℝ) * β) := by
        dsimp [nearestIntDist]; exact abs_nonneg _
      have h1 : (Q_A : ℝ) * nearestIntDist ((Q_A : ℝ) * Real.sqrt 2) *
          nearestIntDist ((Q_A : ℝ) * β) ≤ 1 := by
        nlinarith
      linarith
    have hη2_le1 : η₀ ^ 2 ≤ 1 := by nlinarith
    have hp1_r : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    have hp_le_p3 : (p : ℝ) ≤ (p : ℝ) ^ 3 := le_self_pow₀ hp1_r (by norm_num)
    have hlamL_pos : 0 < lam ^ L := by positivity
    calc η₀ ^ 2 * lam ^ L ≤ 1 * lam ^ L :=
          mul_le_mul_of_nonneg_right hη2_le1 (le_of_lt hlamL_pos)
      _ < 5 * (p : ℝ) := by rw [one_mul]; exact hpL
      _ ≤ 5 * (p : ℝ) ^ 3 := mul_le_mul_of_nonneg_left hp_le_p3 (by norm_num)
      _ ≤ 3686400 * (p : ℝ) ^ 3 := by linarith [show (0 : ℝ) ≤ (p : ℝ) ^ 3 by positivity]

/-- **Subcubic Zero-Run Littlewood Criterion for `(√2, β)` (and `(√2, √3)`)**:
if for every `δ > 0` and `N₀ : ℕ` there exist `p ≥ 1`, `A ≥ max 1 N₀`, and `L ≥ 1` such that
`(p : ℝ) ^ 3 < δ * (1 + √2) ^ L` and `±p β` exhibits a zero run of length `L` starting at `A` in
base `√2`, then `LittlewoodPair (Real.sqrt 2) β` holds unconditionally! -/
theorem littlewoodPair_sqrt2_of_subcubic_ostrowski_zero_runs {β : ℝ}
    (hsub : ∀ δ > (0 : ℝ), ∀ N₀ : ℕ,
      ∃ (p A L : ℕ), 1 ≤ p ∧ 1 ≤ A ∧ N₀ ≤ A ∧ 1 ≤ L ∧
        (p : ℝ) ^ 3 < δ * (1 + Real.sqrt 2) ^ L ∧
        ((∀ j < L, inhomOstrowskiDigitReal (Real.sqrt 2) ((p : ℝ) * β) (A + j) = 0) ∨
          (∀ j < L, inhomOstrowskiDigitReal (Real.sqrt 2) (-((p : ℝ) * β)) (A + j) = 0))) :
    LittlewoodPair (Real.sqrt 2) β := by
  by_contra hnot
  dsimp [LittlewoodPair] at hnot
  push Not at hnot
  obtain ⟨η₀, hη₀, N₀, hlb⟩ := hnot
  have hδ_pos : 0 < η₀ ^ 2 / 3686400 := by positivity
  obtain ⟨p, A, L, hp, hA1, hAN₀, hL, hp3_lt, hzero⟩ :=
    hsub (η₀ ^ 2 / 3686400) hδ_pos N₀
  have hceil := sqrt2_cubic_ostrowski_zero_run_ceiling_of_lower_bound
    hη₀ hlb hp hA1 hAN₀ hL hzero
  linarith

/-! ## Section 3: Exact Necessary-and-Sufficient (`↔`) Even-Shift Renormalization -/

/-- **Exact Necessary-and-Sufficient (`↔`) Even-Shift Ostrowski Renormalization Theorem**:
for **every** partial-quotient sequence `b : ℕ → ℕ` (`∀ n, 1 ≤ b n`), every `β ∈ ℝ`, and every
even shift `2 * s` (`s ≥ 1`), setting `β_{2s} = inhomOstrowskiRem b β (2 * s) / cfAbsErr b (2 * s - 1)`,
exact digit-shift conjugacy
`∀ m : ℕ, inhomOstrowskiDigit (cfShift b (2 * s)) β_{2s} m = inhomOstrowskiDigit b β (2 * s + m)`
holds **if and only if** `inhomOstrowskiDigit b β (2 * s) < b (2 * s)` — and in particular holds
**unconditionally** at every even index inside any zero run (`inhomOstrowskiDigit b β (2 * s) = 0`)
with **zero** assumption on `inhomOstrowskiDigit b β (2 * s - 1)`! -/
theorem inhomOstrowski_even_shift_renormalization_iff {b : ℕ → ℕ} (hb : ∀ n, 1 ≤ b n)
    (β : ℝ) {s : ℕ} (hs : 1 ≤ s) :
    let β_sh : ℝ := inhomOstrowskiRem b β (2 * s) / cfAbsErr b (2 * s - 1)
    (∀ m : ℕ,
      inhomOstrowskiDigit (cfShift b (2 * s)) β_sh m =
        inhomOstrowskiDigit b β (2 * s + m)) ↔
      inhomOstrowskiDigit b β (2 * s) < b (2 * s) := by
  intro β_sh
  let b' : ℕ → ℕ := cfShift b (2 * s)
  have hb' : ∀ n, 1 ≤ b' n := fun n => hb (2 * s + n)
  constructor
  · intro hall
    have h0 := hall 0
    simp only [Nat.add_zero] at h0
    rw [← h0]
    exact (inhomOstrowskiDigit_spec hb' β_sh).1
  · intro hd_lt
    let c : ℝ := cfAbsErr b (2 * s - 1)
    have h2s_pos : 1 ≤ 2 * s := by omega
    have hc_pos : 0 < c := (cfAbsErr_pos_and_lt_inv_cw hb (2 * s - 1)).1
    have hc_ne : c ≠ 0 := ne_of_gt hc_pos
    have hcoc : ∀ m : ℕ, cfAbsErr b (2 * s + m) = c * cfAbsErr b' m :=
      fun m => cfAbsErr_gauss_shift_cocycle hb h2s_pos m
    -- Show `-D_{2s} ≤ z_{2s}(β) < c - D_{2s}` directly from `d_{2s}(β) < b(2s)`
    have hz_lo : -cfAbsErr b (2 * s) ≤ inhomOstrowskiRem b β (2 * s) := by
      -- Prove `-D_{2k} ≤ z_{2k}(β)` and `-D_{2k+1} < z_{2k+1}(β)`? Even simpler:
      -- `|z_{2s}(β)| ≤ D_{2s-1}` isn't `-D_{2s} ≤ z_{2s}`, so verify `-D_m ≤ z_m` for all `m`!
      have hall_lo : ∀ m : ℕ, -cfAbsErr b m ≤ inhomOstrowskiRem b β m := by
        intro m
        induction m with
        | zero =>
            dsimp [inhomOstrowskiRem]
            linarith [Int.fract_nonneg (β + cfAbsErr b 0)]
        | succ k _ =>
            let z := inhomOstrowskiRem b β k
            change -cfAbsErr b (k + 1) ≤ (inhomOstrowskiDigitAt b k z : ℝ) * cfAbsErr b k - z
            have hDk_pos := (cfAbsErr_pos_and_lt_inv_cw hb k).1
            dsimp [inhomOstrowskiDigitAt]
            by_cases hev : k % 2 = 0
            · simp only [hev, ↓reduceIte]
              by_cases hlt : z < cfAbsErr b (k + 1)
              · simp only [hlt, ↓reduceIte, Nat.cast_zero, zero_mul, zero_sub]; linarith
              · simp only [hlt, ↓reduceIte]; push Not at hlt
                let t := (z - cfAbsErr b (k + 1)) / cfAbsErr b k
                have ht_lt : t < (Nat.floor t : ℝ) + 1 := Nat.lt_floor_add_one t
                have := (div_lt_iff₀ hDk_pos).mp ht_lt
                push_cast; linarith
            · simp only [hev, ↓reduceIte]
              by_cases hle : z ≤ cfAbsErr b (k + 1)
              · simp only [hle, ↓reduceIte, Nat.cast_zero, zero_mul, zero_sub]; linarith
              · simp only [hle, ↓reduceIte]; push Not at hle
                let t := (z - cfAbsErr b (k + 1)) / cfAbsErr b k
                have ht_le : t ≤ (Nat.ceil t : ℝ) := Nat.le_ceil t
                have := (div_le_iff₀ hDk_pos).mp ht_le
                linarith
      exact hall_lo (2 * s)
    have hz_hi : inhomOstrowskiRem b β (2 * s) < c - cfAbsErr b (2 * s) := by
      have hrec_prev := cfAbsErr_rec_cw b (2 * s - 1)
      rw [show 2 * s - 1 + 1 = 2 * s by omega, show 2 * s - 1 + 2 = 2 * s + 1 by omega] at hrec_prev
      have hsub :
          ((b (2 * s) - 1 : ℕ) : ℝ) * cfAbsErr b (2 * s) + cfAbsErr b (2 * s + 1) =
            c - cfAbsErr b (2 * s) := by
        dsimp [c]; rw [Nat.cast_sub (hb (2 * s)), Nat.cast_one, hrec_prev]; ring
      rw [← hsub]
      by_contra hnot_lt
      push Not at hnot_lt
      have hD2s_pos := (cfAbsErr_pos_and_lt_inv_cw hb (2 * s)).1
      have hD2s1_pos := (cfAbsErr_pos_and_lt_inv_cw hb (2 * s + 1)).1
      have h2s_ev : (2 * s) % 2 = 0 := by omega
      have hnot_z_lt : ¬ (inhomOstrowskiRem b β (2 * s) < cfAbsErr b (2 * s + 1)) := by
        have hnn : (0 : ℝ) ≤ ((b (2 * s) - 1 : ℕ) : ℝ) * cfAbsErr b (2 * s) := by positivity
        linarith
      have hd_eq :
          inhomOstrowskiDigit b β (2 * s) =
            Nat.floor ((inhomOstrowskiRem b β (2 * s) - cfAbsErr b (2 * s + 1)) /
              cfAbsErr b (2 * s)) + 1 := by
        change inhomOstrowskiDigitAt b (2 * s) (inhomOstrowskiRem b β (2 * s)) = _
        dsimp [inhomOstrowskiDigitAt]
        simp only [h2s_ev, hnot_z_lt, ↓reduceIte]
      have hquot_ge :
          ((b (2 * s) - 1 : ℕ) : ℝ) ≤
            (inhomOstrowskiRem b β (2 * s) - cfAbsErr b (2 * s + 1)) / cfAbsErr b (2 * s) :=
        (le_div_iff₀ hD2s_pos).mpr (by linarith)
      have hfl_ge :
          b (2 * s) - 1 ≤
            Nat.floor ((inhomOstrowskiRem b β (2 * s) - cfAbsErr b (2 * s + 1)) /
              cfAbsErr b (2 * s)) :=
        Nat.le_floor hquot_ge
      have := hb (2 * s)
      omega
    have hdigit_scale :
        ∀ (m : ℕ) (z : ℝ),
          inhomOstrowskiDigitAt b' m (z / c) = inhomOstrowskiDigitAt b (2 * s + m) z := by
      intro m z
      have hpar : (2 * s + m) % 2 = m % 2 := by omega
      have hD0 : cfAbsErr b (2 * s + m) = c * cfAbsErr b' m := hcoc m
      have hD1 : cfAbsErr b (2 * s + m + 1) = c * cfAbsErr b' (m + 1) := hcoc (m + 1)
      have hlt_iff : (z / c < cfAbsErr b' (m + 1)) ↔ (z < cfAbsErr b (2 * s + m + 1)) := by
        rw [div_lt_iff₀ hc_pos, hD1, mul_comm]
      have hle_iff : (z / c ≤ cfAbsErr b' (m + 1)) ↔ (z ≤ cfAbsErr b (2 * s + m + 1)) := by
        rw [div_le_iff₀ hc_pos, hD1, mul_comm]
      have hquot_eq :
          (z / c - cfAbsErr b' (m + 1)) / cfAbsErr b' m =
            (z - cfAbsErr b (2 * s + m + 1)) / cfAbsErr b (2 * s + m) := by
        rw [hD0, hD1]
        have hDm_ne : cfAbsErr b' m ≠ 0 := ne_of_gt (cfAbsErr_pos_and_lt_inv_cw hb' m).1
        field_simp [hc_ne, hDm_ne]
      dsimp [inhomOstrowskiDigitAt]
      rw [hpar]
      by_cases hm : m % 2 = 0
      · simp only [hm, ↓reduceIte]
        by_cases hlt : z < cfAbsErr b (2 * s + m + 1)
        · simp only [hlt_iff.mpr hlt, hlt, ↓reduceIte]
        · have hnot : ¬ (z / c < cfAbsErr b' (m + 1)) := fun h => hlt (hlt_iff.mp h)
          simp only [hnot, hlt, ↓reduceIte, hquot_eq]
      · simp only [hm, ↓reduceIte]
        by_cases hle : z ≤ cfAbsErr b (2 * s + m + 1)
        · simp only [hle_iff.mpr hle, hle, ↓reduceIte]
        · have hnot : ¬ (z / c ≤ cfAbsErr b' (m + 1)) := fun h => hle (hle_iff.mp h)
          simp only [hnot, hle, ↓reduceIte, hquot_eq]
    have hrem_all :
        ∀ m : ℕ, inhomOstrowskiRem b' β_sh m = inhomOstrowskiRem b β (2 * s + m) / c := by
      intro m
      induction m with
      | zero =>
          simp only [Nat.add_zero]
          have hD0 : cfAbsErr b (2 * s) = c * cfAbsErr b' 0 := by simpa using hcoc 0
          have hsum_nn : 0 ≤ β_sh + cfAbsErr b' 0 := by
            dsimp [β_sh]
            have h1 : -cfAbsErr b' 0 ≤ inhomOstrowskiRem b β (2 * s) / c := by
              rw [le_div_iff₀ hc_pos]; linarith [hz_lo, hD0]
            linarith
          have hsum_lt1 : β_sh + cfAbsErr b' 0 < 1 := by
            dsimp [β_sh]
            have h1 : inhomOstrowskiRem b β (2 * s) / c < 1 - cfAbsErr b' 0 := by
              rw [div_lt_iff₀ hc_pos]; linarith [hz_hi, hD0]
            linarith
          have hfract : Int.fract (β_sh + cfAbsErr b' 0) = β_sh + cfAbsErr b' 0 :=
            Int.fract_eq_iff.mpr ⟨hsum_nn, hsum_lt1, ⟨0, by simp⟩⟩
          dsimp [inhomOstrowskiRem]
          change Int.fract (β_sh + cfAbsErr b' 0) - cfAbsErr b' 0 = β_sh
          rw [hfract]; ring
      | succ k ih =>
          change (inhomOstrowskiDigitAt b' k (inhomOstrowskiRem b' β_sh k) : ℝ) * cfAbsErr b' k -
            inhomOstrowskiRem b' β_sh k = _
          rw [ih, hdigit_scale k (inhomOstrowskiRem b β (2 * s + k))]
          have hstep :
              inhomOstrowskiRem b β (2 * s + (k + 1)) =
                (inhomOstrowskiDigitAt b (2 * s + k) (inhomOstrowskiRem b β (2 * s + k)) : ℝ) *
                  cfAbsErr b (2 * s + k) - inhomOstrowskiRem b β (2 * s + k) := by
            rw [show 2 * s + (k + 1) = (2 * s + k) + 1 by omega]; rfl
          rw [hstep, hcoc k]
          field_simp [hc_ne]
    intro m
    change inhomOstrowskiDigitAt b' m (inhomOstrowskiRem b' β_sh m) =
      inhomOstrowskiDigitAt b (2 * s + m) (inhomOstrowskiRem b β (2 * s + m))
    rw [hrem_all m]
    exact hdigit_scale m (inhomOstrowskiRem b β (2 * s + m))

/-! ## Section 4: Biquadratic Pell-Unit Geometric Orbit Isomorphism & Mutual Exclusion on `(√2, √3)` -/

/-- Integer coordinate sequence `(X_r, Y_r)` of powers `(x₁ + y₁ √d)^r = X_r + Y_r √d` of a
quadratic Pell unit `x₁ + y₁ √d ∈ ℤ[√d]×`. -/
def pellUnitCoord (x₁ y₁ d : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1, 0)
  | r + 1 =>
      (x₁ * (pellUnitCoord x₁ y₁ d r).1 + d * y₁ * (pellUnitCoord x₁ y₁ d r).2,
        y₁ * (pellUnitCoord x₁ y₁ d r).1 + x₁ * (pellUnitCoord x₁ y₁ d r).2)

/-- **Pell-Unit Geometric Orbit ↔ Coprime Integer-Multiple Ostrowski Digit Isomorphism**:
for **every** Pell unit `(x₁, y₁)` satisfying `x₁² - d y₁² = 1` (`x₁, y₁ ≥ 1`), every partial-quotient
sequence `b : ℕ → ℕ`, and every exponent `r : ℕ`, setting `(X_r, Y_r) = pellUnitCoord x₁ y₁ d r`:
1. `(X_r : ℝ) + (Y_r : ℝ) * √d = (x₁ + y₁ √d)^r`, `X_r² - d Y_r² = 1`, `Nat.Coprime X_r Y_r`,
   and when `y₁ = 1`, `Nat.Coprime Y_r Y_{r + 1}`,
2. **Exact Base-`b` Digit Isomorphism**: for every `m : ℕ`,
   - `d_m^{(b)}((x₁ + y₁ √d)^r) = d_m^{(b)}(Y_r √d)` and
     `d_m^{(b)}(-(x₁ + y₁ √d)^r) = d_m^{(b)}(-(Y_r √d))`,
   - `d_m^{(b)}((x₁ + y₁ √d)^r √d) = d_m^{(b)}(X_r √d)` and
     `d_m^{(b)}(-((x₁ + y₁ √d)^r √d)) = d_m^{(b)}(-(X_r √d))`. -/
theorem pellUnitOrbit_ostrowski_digit_isomorphism {x₁ y₁ d : ℕ}
    (hx₁ : 1 ≤ x₁) (hy₁ : 1 ≤ y₁)
    (hpell : (x₁ : ℤ) ^ 2 - (d : ℤ) * (y₁ : ℤ) ^ 2 = 1)
    (b : ℕ → ℕ) (r : ℕ) :
    let X_r := (pellUnitCoord x₁ y₁ d r).1
    let Y_r := (pellUnitCoord x₁ y₁ d r).2
    let Y_next := (pellUnitCoord x₁ y₁ d (r + 1)).2
    let ε_d : ℝ := (x₁ : ℝ) + (y₁ : ℝ) * Real.sqrt (d : ℝ)
    ((X_r : ℝ) + (Y_r : ℝ) * Real.sqrt (d : ℝ) = ε_d ^ r ∧
      (X_r : ℤ) ^ 2 - (d : ℤ) * (Y_r : ℤ) ^ 2 = 1 ∧
      1 ≤ X_r ∧ (1 ≤ r → 1 ≤ Y_r) ∧
      Nat.Coprime X_r Y_r ∧ (y₁ = 1 → Nat.Coprime Y_r Y_next)) ∧
      (∀ m : ℕ,
        inhomOstrowskiDigit b (ε_d ^ r) m =
            inhomOstrowskiDigit b ((Y_r : ℝ) * Real.sqrt (d : ℝ)) m ∧
          inhomOstrowskiDigit b (-(ε_d ^ r)) m =
            inhomOstrowskiDigit b (-((Y_r : ℝ) * Real.sqrt (d : ℝ))) m ∧
          inhomOstrowskiDigit b (ε_d ^ r * Real.sqrt (d : ℝ)) m =
            inhomOstrowskiDigit b ((X_r : ℝ) * Real.sqrt (d : ℝ)) m ∧
          inhomOstrowskiDigit b (-(ε_d ^ r * Real.sqrt (d : ℝ))) m =
            inhomOstrowskiDigit b (-((X_r : ℝ) * Real.sqrt (d : ℝ))) m) := by
  intro X_r Y_r Y_next ε_d
  have hreal_and_norm :
      ∀ k : ℕ,
        ((pellUnitCoord x₁ y₁ d k).1 : ℝ) +
            ((pellUnitCoord x₁ y₁ d k).2 : ℝ) * Real.sqrt (d : ℝ) = ε_d ^ k ∧
          ((pellUnitCoord x₁ y₁ d k).1 : ℤ) ^ 2 -
            (d : ℤ) * ((pellUnitCoord x₁ y₁ d k).2 : ℤ) ^ 2 = 1 ∧
          1 ≤ (pellUnitCoord x₁ y₁ d k).1 ∧
          (1 ≤ k → 1 ≤ (pellUnitCoord x₁ y₁ d k).2) := by
    intro k
    induction k with
    | zero =>
        dsimp [pellUnitCoord]
        exact ⟨by simp, by norm_num, le_rfl, fun h => by omega⟩
    | succ t ih =>
        dsimp [pellUnitCoord]
        refine ⟨?_, ?_, ?_, ?_⟩
        · push_cast
          rw [pow_succ, ← ih.1]
          dsimp [ε_d]
          calc ((x₁ : ℝ) * ((pellUnitCoord x₁ y₁ d t).1 : ℝ) +
                  (d : ℝ) * (y₁ : ℝ) * ((pellUnitCoord x₁ y₁ d t).2 : ℝ)) +
                ((y₁ : ℝ) * ((pellUnitCoord x₁ y₁ d t).1 : ℝ) +
                  (x₁ : ℝ) * ((pellUnitCoord x₁ y₁ d t).2 : ℝ)) * Real.sqrt (d : ℝ)
              = (((pellUnitCoord x₁ y₁ d t).1 : ℝ) +
                  ((pellUnitCoord x₁ y₁ d t).2 : ℝ) * Real.sqrt (d : ℝ)) *
                ((x₁ : ℝ) + (y₁ : ℝ) * Real.sqrt (d : ℝ)) +
                (y₁ : ℝ) * ((pellUnitCoord x₁ y₁ d t).2 : ℝ) *
                  ((d : ℝ) - Real.sqrt (d : ℝ) ^ 2) := by ring
            _ = (((pellUnitCoord x₁ y₁ d t).1 : ℝ) +
                  ((pellUnitCoord x₁ y₁ d t).2 : ℝ) * Real.sqrt (d : ℝ)) *
                ((x₁ : ℝ) + (y₁ : ℝ) * Real.sqrt (d : ℝ)) := by
                  rw [Real.sq_sqrt (Nat.cast_nonneg d)]; ring
        · calc ((x₁ : ℤ) * ((pellUnitCoord x₁ y₁ d t).1 : ℤ) +
                  (d : ℤ) * (y₁ : ℤ) * ((pellUnitCoord x₁ y₁ d t).2 : ℤ)) ^ 2 -
                (d : ℤ) * ((y₁ : ℤ) * ((pellUnitCoord x₁ y₁ d t).1 : ℤ) +
                  (x₁ : ℤ) * ((pellUnitCoord x₁ y₁ d t).2 : ℤ)) ^ 2
              = ((x₁ : ℤ) ^ 2 - (d : ℤ) * (y₁ : ℤ) ^ 2) *
                  (((pellUnitCoord x₁ y₁ d t).1 : ℤ) ^ 2 -
                    (d : ℤ) * ((pellUnitCoord x₁ y₁ d t).2 : ℤ) ^ 2) := by ring
            _ = 1 := by rw [hpell, ih.2.1]; norm_num
        · have : 1 ≤ x₁ * (pellUnitCoord x₁ y₁ d t).1 := Nat.mul_pos hx₁ ih.2.2.1
          omega
        · intro _
          have : 1 ≤ y₁ * (pellUnitCoord x₁ y₁ d t).1 := Nat.mul_pos hy₁ ih.2.2.1
          omega
  have hr_spec := hreal_and_norm r
  have hcop_XY : Nat.Coprime X_r Y_r := by
    rw [Nat.coprime_iff_gcd_eq_one]
    let g : ℕ := Nat.gcd X_r Y_r
    have hgX : (g : ℤ) ∣ (X_r : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left X_r Y_r)
    have hgY : (g : ℤ) ∣ (Y_r : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right X_r Y_r)
    have hg1 : (g : ℤ) ∣ 1 := by
      rw [← hr_spec.2.1]
      have hd1 : (g : ℤ) ∣ (X_r : ℤ) ^ 2 := dvd_trans hgX ⟨(X_r : ℤ), by ring⟩
      have hd2 : (g : ℤ) ∣ (d : ℤ) * (Y_r : ℤ) ^ 2 :=
        dvd_trans hgY ⟨(d : ℤ) * (Y_r : ℤ), by ring⟩
      exact dvd_sub hd1 hd2
    have h1 : (g : ℤ) = 1 := Int.eq_one_of_dvd_one (Nat.cast_nonneg g) hg1
    exact_mod_cast h1
  have hcop_YY : y₁ = 1 → Nat.Coprime Y_r Y_next := by
    intro hy1
    rw [Nat.coprime_iff_gcd_eq_one]
    let g : ℕ := Nat.gcd Y_r Y_next
    have hgY : g ∣ Y_r := Nat.gcd_dvd_left Y_r Y_next
    have hgYn : g ∣ Y_next := Nat.gcd_dvd_right Y_r Y_next
    have hYn_eq : Y_next = X_r + x₁ * Y_r := by
      dsimp [Y_next, pellUnitCoord, X_r, Y_r]
      rw [hy1, one_mul]
    have hgX : g ∣ X_r := by
      rw [hYn_eq] at hgYn
      exact (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right hgY x₁)).mpr hgYn
    have hg_dvd_gcd : g ∣ Nat.gcd X_r Y_r := Nat.dvd_gcd hgX hgY
    rw [hcop_XY.gcd_eq_one] at hg_dvd_gcd
    exact Nat.eq_one_of_dvd_one hg_dvd_gcd
  refine ⟨⟨hr_spec.1, hr_spec.2.1, hr_spec.2.2.1, hr_spec.2.2.2, hcop_XY, hcop_YY⟩, ?_⟩
  intro m
  have he1 : ε_d ^ r = (Y_r : ℝ) * Real.sqrt (d : ℝ) + ((X_r : ℤ) : ℝ) := by
    rw [← hr_spec.1]; push_cast; ring
  have he2 : -(ε_d ^ r) = -((Y_r : ℝ) * Real.sqrt (d : ℝ)) + (-(X_r : ℤ) : ℝ) := by
    rw [← hr_spec.1]; push_cast; ring
  have he3 : ε_d ^ r * Real.sqrt (d : ℝ) =
      (X_r : ℝ) * Real.sqrt (d : ℝ) + (((d * Y_r : ℕ) : ℤ) : ℝ) := by
    rw [← hr_spec.1]; push_cast
    calc ((X_r : ℝ) + (Y_r : ℝ) * Real.sqrt (d : ℝ)) * Real.sqrt (d : ℝ)
        = (X_r : ℝ) * Real.sqrt (d : ℝ) + (Y_r : ℝ) * Real.sqrt (d : ℝ) ^ 2 := by ring
      _ = (X_r : ℝ) * Real.sqrt (d : ℝ) + (d : ℝ) * (Y_r : ℝ) := by
          rw [Real.sq_sqrt (Nat.cast_nonneg d)]; ring
  have he4 : -(ε_d ^ r * Real.sqrt (d : ℝ)) =
      -((X_r : ℝ) * Real.sqrt (d : ℝ)) + (-((d * Y_r : ℕ) : ℤ) : ℝ) := by
    rw [he3]; push_cast; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [he1]; exact (inhomOstrowskiDigit_add_int b ((Y_r : ℝ) * Real.sqrt (d : ℝ)) (X_r : ℤ)).2 m
  · have h := (inhomOstrowskiDigit_add_int b (-((Y_r : ℝ) * Real.sqrt (d : ℝ))) (-(X_r : ℤ))).2 m
    have he2' : -(ε_d ^ r) = -((Y_r : ℝ) * Real.sqrt (d : ℝ)) + ((-(X_r : ℤ) : ℤ) : ℝ) := by
      rw [← hr_spec.1]; push_cast; ring
    rw [he2']; exact h
  · rw [he3]; exact (inhomOstrowskiDigit_add_int b ((X_r : ℝ) * Real.sqrt (d : ℝ)) ((d * Y_r : ℕ) : ℤ)).2 m
  · have h := (inhomOstrowskiDigit_add_int b (-((X_r : ℝ) * Real.sqrt (d : ℝ))) (-((d * Y_r : ℕ) : ℤ))).2 m
    have he4' : -(ε_d ^ r * Real.sqrt (d : ℝ)) =
        -((X_r : ℝ) * Real.sqrt (d : ℝ)) + ((-((d * Y_r : ℕ) : ℤ) : ℤ) : ℝ) := by
      rw [he3]; push_cast; ring
    rw [he4']; exact h

/-- **Biquadratic `(2 + √3)^r` Pell-Unit Orbit Subcubic Criterion & Consecutive-Power Mutual
Exclusion on `(√2, √3)`**:
1. **Exact Orbit–Multiple Digit Equality**: for every `r, m : ℕ`, setting `(X_r, Y_r) = pellUnitCoord 2 1 3 r`,
   `d_m^{(√2)}(±(2 + √3)^r) = d_m^{(√2)}(±Y_r √3)` and
   `d_m^{(√2)}(±(2 + √3)^r √3) = d_m^{(√2)}(±X_r √3)` with `X_r² - 3 Y_r² = 1`,
   `Nat.Coprime X_r Y_r`, and `Nat.Coprime Y_r Y_{r+1}`.
2. **Subcubic `3 r` Geometric Orbit Criterion (via `p^{3/2}` Carry Cancellation)**:
   if for every `δ > 0` and `N₀ : ℕ` there exist `r ≥ 1`, `A ≥ max 1 N₀`, and `L ≥ 1` with
   `(2 + √3)^{3 r} < δ * (1 + √2)^L` such that either `±(2 + √3)^r` or `±(2 + √3)^r √3` exhibits a
   base-`√2` zero run of length `L` starting at `A`, then `LittlewoodPair (Real.sqrt 2) (Real.sqrt 3)`
   holds unconditionally!
3. **Consecutive-Power `(2 + √3)^r` / `(2 + √3)^{r + 1}` Zero-Run Mutual Exclusion**:
   under any uniform lower bound `∀ q ≥ N₀, 1 ≤ q → η₀ ≤ q ‖q √2‖ ‖q √3‖` (`η₀ > 0`), for every
   `r ≥ 1`, `L ≥ 1`, and `m` (`N₀ ≤ m + L`) satisfying `4 * (2 + √3)^{r + 1} ≤ η₀ * 2^{⌊L / 2⌋}`,
   consecutive Pell-unit powers `±(2 + √3)^r` and `±(2 + √3)^{r + 1}` **cannot simultaneously**
   exhibit base-`√2` zero runs on `[m, m + 2 L + 2)`! -/
theorem sqrt2_sqrt3_pell3_unit_orbit_subcubic_and_mutual_exclusion :
    (∀ r m : ℕ,
      let X_r := (pellUnitCoord 2 1 3 r).1
      let Y_r := (pellUnitCoord 2 1 3 r).2
      inhomOstrowskiDigitReal (Real.sqrt 2) ((2 + Real.sqrt 3) ^ r) m =
          inhomOstrowskiDigitReal (Real.sqrt 2) ((Y_r : ℝ) * Real.sqrt 3) m ∧
        inhomOstrowskiDigitReal (Real.sqrt 2) ((2 + Real.sqrt 3) ^ r * Real.sqrt 3) m =
          inhomOstrowskiDigitReal (Real.sqrt 2) ((X_r : ℝ) * Real.sqrt 3) m) ∧
    ((∀ δ > (0 : ℝ), ∀ N₀ : ℕ,
        ∃ (r A L : ℕ), 1 ≤ r ∧ 1 ≤ A ∧ N₀ ≤ A ∧ 1 ≤ L ∧
          (2 + Real.sqrt 3) ^ (3 * r) < δ * (1 + Real.sqrt 2) ^ L ∧
          ((∀ j < L, inhomOstrowskiDigitReal (Real.sqrt 2) ((2 + Real.sqrt 3) ^ r) (A + j) = 0) ∨
            (∀ j < L, inhomOstrowskiDigitReal (Real.sqrt 2) (-((2 + Real.sqrt 3) ^ r)) (A + j) = 0) ∨
            (∀ j < L, inhomOstrowskiDigitReal (Real.sqrt 2) ((2 + Real.sqrt 3) ^ r * Real.sqrt 3) (A + j) = 0) ∨
            (∀ j < L, inhomOstrowskiDigitReal (Real.sqrt 2) (-((2 + Real.sqrt 3) ^ r * Real.sqrt 3)) (A + j) = 0))) →
      LittlewoodPair (Real.sqrt 2) (Real.sqrt 3)) ∧
    (∀ {η₀ : ℝ} {N₀ r m L : ℕ},
      0 < η₀ →
      (∀ q : ℕ, N₀ ≤ q → 1 ≤ q →
        η₀ ≤ (q : ℝ) * nearestIntDist ((q : ℝ) * Real.sqrt 2) *
          nearestIntDist ((q : ℝ) * Real.sqrt 3)) →
      1 ≤ r → 1 ≤ L → N₀ ≤ m + L →
      4 * (2 + Real.sqrt 3) ^ (r + 1) ≤ η₀ * (2 : ℝ) ^ (L / 2) →
      ((∀ j < 2 * L + 2, inhomOstrowskiDigitReal (Real.sqrt 2) ((2 + Real.sqrt 3) ^ r) (m + j) = 0) ∨
        (∀ j < 2 * L + 2, inhomOstrowskiDigitReal (Real.sqrt 2) (-((2 + Real.sqrt 3) ^ r)) (m + j) = 0)) →
      ¬ ((∀ j < 2 * L + 2, inhomOstrowskiDigitReal (Real.sqrt 2) ((2 + Real.sqrt 3) ^ (r + 1)) (m + j) = 0) ∨
          (∀ j < 2 * L + 2, inhomOstrowskiDigitReal (Real.sqrt 2) (-((2 + Real.sqrt 3) ^ (r + 1))) (m + j) = 0))) := by
  have hpell3 : (2 : ℤ) ^ 2 - (3 : ℤ) * (1 : ℤ) ^ 2 = 1 := by norm_num
  have hsqrt3_gt1 : (1 : ℝ) < Real.sqrt 3 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by norm_num]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  let b₂ : ℕ → ℕ := gaussPQ (Int.fract (Real.sqrt 2))
  have hε3_eq : ((2 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) * Real.sqrt ((3 : ℕ) : ℝ) = 2 + Real.sqrt 3 := by
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · intro r m
    have hiso := (pellUnitOrbit_ostrowski_digit_isomorphism
      (x₁ := 2) (y₁ := 1) (d := 3) (by norm_num) (by norm_num) hpell3 b₂ r).2 m
    dsimp only at hiso ⊢
    rw [hε3_eq] at hiso
    have hc3 : Real.sqrt ((3 : ℕ) : ℝ) = Real.sqrt 3 := by norm_num
    rw [hc3] at hiso
    exact ⟨hiso.1, hiso.2.2.1⟩
  · intro horb
    apply littlewoodPair_sqrt2_of_subcubic_ostrowski_zero_runs
    intro δ hδ N₀
    obtain ⟨r, A, L, hr1, hA1, hAN₀, hL, hpow_lt, hcases⟩ := horb δ hδ N₀
    have hiso_all := pellUnitOrbit_ostrowski_digit_isomorphism
      (x₁ := 2) (y₁ := 1) (d := 3) (by norm_num) (by norm_num) hpell3 b₂ r
    dsimp only at hiso_all
    have hc3 : Real.sqrt ((3 : ℕ) : ℝ) = Real.sqrt 3 := by norm_num
    rw [hε3_eq, hc3] at hiso_all
    let X_r : ℕ := (pellUnitCoord 2 1 3 r).1
    let Y_r : ℕ := (pellUnitCoord 2 1 3 r).2
    have hX_ge1 : 1 ≤ X_r := hiso_all.1.2.2.1
    have hY_ge1 : 1 ≤ Y_r := hiso_all.1.2.2.2.1 hr1
    have hXY_sum : (X_r : ℝ) + (Y_r : ℝ) * Real.sqrt 3 = (2 + Real.sqrt 3) ^ r := hiso_all.1.1
    have hX_le : (X_r : ℝ) ≤ (2 + Real.sqrt 3) ^ r := by
      have : (0 : ℝ) ≤ (Y_r : ℝ) * Real.sqrt 3 := by positivity
      linarith
    have hY_le : (Y_r : ℝ) ≤ (2 + Real.sqrt 3) ^ r := by
      have hX_nn : (0 : ℝ) ≤ (X_r : ℝ) := Nat.cast_nonneg _
      have hY_nn : (0 : ℝ) ≤ (Y_r : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hX3_lt : (X_r : ℝ) ^ 3 < δ * (1 + Real.sqrt 2) ^ L := by
      have h1 : (X_r : ℝ) ^ 3 ≤ ((2 + Real.sqrt 3) ^ r) ^ 3 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hX_le 3
      rw [← pow_mul, mul_comm r 3] at h1
      exact lt_of_le_of_lt h1 hpow_lt
    have hY3_lt : (Y_r : ℝ) ^ 3 < δ * (1 + Real.sqrt 2) ^ L := by
      have h1 : (Y_r : ℝ) ^ 3 ≤ ((2 + Real.sqrt 3) ^ r) ^ 3 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hY_le 3
      rw [← pow_mul, mul_comm r 3] at h1
      exact lt_of_le_of_lt h1 hpow_lt
    rcases hcases with hz1 | hz2 | hz3 | hz4
    · refine ⟨Y_r, A, L, hY_ge1, hA1, hAN₀, hL, hY3_lt, Or.inl (fun j hj => ?_)⟩
      exact ((hiso_all.2 (A + j)).1).symm.trans (hz1 j hj)
    · refine ⟨Y_r, A, L, hY_ge1, hA1, hAN₀, hL, hY3_lt, Or.inr (fun j hj => ?_)⟩
      exact ((hiso_all.2 (A + j)).2.1).symm.trans (hz2 j hj)
    · refine ⟨X_r, A, L, hX_ge1, hA1, hAN₀, hL, hX3_lt, Or.inl (fun j hj => ?_)⟩
      exact ((hiso_all.2 (A + j)).2.2.1).symm.trans (hz3 j hj)
    · refine ⟨X_r, A, L, hX_ge1, hA1, hAN₀, hL, hX3_lt, Or.inr (fun j hj => ?_)⟩
      exact ((hiso_all.2 (A + j)).2.2.2).symm.trans (hz4 j hj)
  · intro η₀ N₀ r m L hη₀ hlb hr1 hL hmL hsum_le hz_r hz_r1
    have hirr2 : ∀ q : ℚ, (q : ℝ) ≠ Real.sqrt 2 := sqrt2_irrational_cw
    have hiso_r := pellUnitOrbit_ostrowski_digit_isomorphism
      (x₁ := 2) (y₁ := 1) (d := 3) (by norm_num) (by norm_num) hpell3 b₂ r
    have hiso_r1 := pellUnitOrbit_ostrowski_digit_isomorphism
      (x₁ := 2) (y₁ := 1) (d := 3) (by norm_num) (by norm_num) hpell3 b₂ (r + 1)
    dsimp only at hiso_r hiso_r1
    have hc3 : Real.sqrt ((3 : ℕ) : ℝ) = Real.sqrt 3 := by norm_num
    rw [hε3_eq, hc3] at hiso_r hiso_r1
    let Y_r : ℕ := (pellUnitCoord 2 1 3 r).2
    let Y_r1 : ℕ := (pellUnitCoord 2 1 3 (r + 1)).2
    have hYr_ge1 : 1 ≤ Y_r := hiso_r.1.2.2.2.1 hr1
    have hYr1_ge1 : 1 ≤ Y_r1 := hiso_r1.1.2.2.2.1 (by omega)
    have hcop : Nat.Coprime Y_r Y_r1 := hiso_r.1.2.2.2.2.2 rfl
    have hYr_le : (Y_r : ℝ) ≤ (2 + Real.sqrt 3) ^ r := by
      have := hiso_r.1.1
      have hX_nn : (0 : ℝ) ≤ ((pellUnitCoord 2 1 3 r).1 : ℝ) := Nat.cast_nonneg _
      have hY_nn : (0 : ℝ) ≤ (Y_r : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hYr1_le : (Y_r1 : ℝ) ≤ (2 + Real.sqrt 3) ^ (r + 1) := by
      have := hiso_r1.1.1
      have hX_nn : (0 : ℝ) ≤ ((pellUnitCoord 2 1 3 (r + 1)).1 : ℝ) := Nat.cast_nonneg _
      have hY_nn : (0 : ℝ) ≤ (Y_r1 : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hpow_mono : (2 + Real.sqrt 3) ^ r ≤ (2 + Real.sqrt 3) ^ (r + 1) :=
      pow_le_pow_right₀ (by linarith) (Nat.le_succ r)
    have h2sum_le : 2 * ((Y_r : ℝ) + (Y_r1 : ℝ)) ≤ η₀ * (2 : ℝ) ^ (L / 2) := by
      linarith
    have hzero₁ :
        (∀ j < 2 * L + 2, inhomOstrowskiDigitReal (Real.sqrt 2) ((Y_r : ℝ) * Real.sqrt 3) (m + j) = 0) ∨
          (∀ j < 2 * L + 2, inhomOstrowskiDigitReal (Real.sqrt 2) (-((Y_r : ℝ) * Real.sqrt 3)) (m + j) = 0) := by
      rcases hz_r with h1 | h2
      · exact Or.inl (fun j hj => ((hiso_r.2 (m + j)).1).symm.trans (h1 j hj))
      · exact Or.inr (fun j hj => ((hiso_r.2 (m + j)).2.1).symm.trans (h2 j hj))
    have hzero₂ :
        (∀ j < 2 * L + 2, inhomOstrowskiDigitReal (Real.sqrt 2) ((Y_r1 : ℝ) * Real.sqrt 3) (m + j) = 0) ∨
          (∀ j < 2 * L + 2, inhomOstrowskiDigitReal (Real.sqrt 2) (-((Y_r1 : ℝ) * Real.sqrt 3)) (m + j) = 0) := by
      rcases hz_r1 with h1 | h2
      · exact Or.inl (fun j hj => ((hiso_r1.2 (m + j)).1).symm.trans (h1 j hj))
      · exact Or.inr (fun j hj => ((hiso_r1.2 (m + j)).2.1).symm.trans (h2 j hj))
    exact coprime_zero_run_mutual_exclusion_of_lower_bound
      hirr2 hη₀ hlb hYr_ge1 hYr1_ge1 hcop hL hmL h2sum_le hzero₁ hzero₂

end TruthMines.LittlewoodConjecture
