import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Generalized Collatz Dynamics, Cycle-Admissible Patterns, and `2`-Adic Ghost Cycles in `ℤ_[2]`

Foundational module for our pure-kernel investigation of `2`-adic ghost cycles, prefix
non-integrality certificates, and `(2, 3, ∞)` exponent-code barriers for the **Collatz Conjecture
(`collatz-conjecture`)** and generalized `q n + d` maps:

1. **Concrete Collatz and Generalized `q n + d` Maps**:
   Defines `collatzStep`, `collatzShortcut`, `genCollatzStep q d`, and `genShortcutStep q d`,
   and proves the telescoping orbit-to-cycle equation (`oddOrbit_telescope` and
   `oddCycle_satisfies_cycleEquation`) connecting genuine positive-integer periodic orbits of
   `genShortcutStep q d` and `genCollatzStep q d` to the algebraic cycle equation
   `(2 ^ x - q ^ y) * n₀ = d * C_q(y, σ)`.
2. **Exact `2`-Adic Ghost Cycles and Exact Valuation Dynamics in Mathlib's `ℤ_[2]`**:
   Proves that for every odd `q` and every cycle-admissible pattern `P : CyclePattern q`
   (`q ^ P.y < 2 ^ P.x`), `2 ^ P.x - q ^ P.y` is a unit in `ℤ_[2]`, yielding a unique ghost cycle
   `ghostCyclePadic hq d P : ℤ_[2]` paired with a strictly positive rational cycle value
   `ghostCycleRat q d P : ℚ`. By backward `2`-adic valuation induction from `k = P.y`, every
   odd-anchored ghost cycle (`P.IsOddAnchored`) for odd `q, d` satisfies exact `2`-adic divisibility
   `(2 : ℤ_[2]) ^ (P.σ k) ∣ A k` and `¬ ((2 : ℤ_[2]) ^ (P.σ k + 1) ∣ A k)` at every odd step `k`,
   realizing a genuine periodic `2`-adic Syracuse orbit.
3. **Explicit Nontrivial Positive-Integer Cycles for `5 n + 1`**:
   Certifies the two distinct `7`-shortcut-step nontrivial positive-integer cycles through `13` and
   `17` for `5 n + 1` (`2 ^ 7 - 5 ^ 3 = 3`), contrasting with `3 n + 1` while sharing the identical
   `2`-adic ghost-cycle architecture analyzed in `GhostCycleTopologicalClosure.lean`.
-/

namespace TruthMines.CollatzGhostCyclesAndAdicBarriers

instance instFactPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

section ConcreteCollatzDynamics

/-- Standard unaccelerated Collatz map on `ℕ`: `n / 2` if `n` is even, `3 n + 1` if `n` is odd. -/
def collatzStep (n : ℕ) : ℕ :=
  if Even n then n / 2 else 3 * n + 1

/-- Shortcut Collatz map on `ℕ`: `n / 2` if `n` is even, `(3 n + 1) / 2` if `n` is odd. -/
def collatzShortcut (n : ℕ) : ℕ :=
  if Even n then n / 2 else (3 * n + 1) / 2

/-- Generalized unaccelerated `q n + d` Collatz map on `ℕ`. -/
def genCollatzStep (q d n : ℕ) : ℕ :=
  if Even n then n / 2 else q * n + d

/-- Generalized shortcut `(q n + d) / 2` Collatz map on `ℕ`. -/
def genShortcutStep (q d n : ℕ) : ℕ :=
  if Even n then n / 2 else (q * n + d) / 2

theorem genCollatzStep_three_one : genCollatzStep 3 1 = collatzStep := rfl

theorem genShortcutStep_three_one : genShortcutStep 3 1 = collatzShortcut := rfl

theorem genCollatzStep_of_even {q d n : ℕ} (h : Even n) :
    genCollatzStep q d n = n / 2 := by simp [genCollatzStep, h]

theorem genCollatzStep_of_odd {q d n : ℕ} (h : Odd n) :
    genCollatzStep q d n = q * n + d := by simp [genCollatzStep, Nat.not_even_iff_odd.mpr h]

theorem genShortcutStep_of_even {q d n : ℕ} (h : Even n) :
    genShortcutStep q d n = n / 2 := by simp [genShortcutStep, h]

theorem genShortcutStep_of_odd {q d n : ℕ} (h : Odd n) :
    genShortcutStep q d n = (q * n + d) / 2 := by
  simp [genShortcutStep, Nat.not_even_iff_odd.mpr h]

/-- Dividing out `2 ^ s` takes `s` even steps under `genCollatzStep q d`. -/
theorem genCollatzStep_iter_two_pow (q d : ℕ) :
    ∀ (s a : ℕ), (genCollatzStep q d)^[s] (2 ^ s * a) = a
  | 0, a => by simp
  | s + 1, a => by
    rw [Function.iterate_succ_apply]
    have hev : Even (2 ^ (s + 1) * a) := ⟨2 ^ s * a, by ring⟩
    have hdiv : (2 ^ (s + 1) * a) / 2 = 2 ^ s * a := by
      have : 2 ^ (s + 1) * a = 2 * (2 ^ s * a) := by ring
      rw [this, Nat.mul_div_right _ (by decide : 0 < 2)]
    rw [genCollatzStep_of_even hev, hdiv]
    exact genCollatzStep_iter_two_pow q d s a

/-- Dividing out `2 ^ s` takes `s` even steps under `genShortcutStep q d`. -/
theorem genShortcutStep_iter_two_pow (q d : ℕ) :
    ∀ (s a : ℕ), (genShortcutStep q d)^[s] (2 ^ s * a) = a
  | 0, a => by simp
  | s + 1, a => by
    rw [Function.iterate_succ_apply]
    have hev : Even (2 ^ (s + 1) * a) := ⟨2 ^ s * a, by ring⟩
    have hdiv : (2 ^ (s + 1) * a) / 2 = 2 ^ s * a := by
      have : 2 ^ (s + 1) * a = 2 * (2 ^ s * a) := by ring
      rw [this, Nat.mul_div_right _ (by decide : 0 < 2)]
    rw [genShortcutStep_of_even hev, hdiv]
    exact genShortcutStep_iter_two_pow q d s a

/-- One odd Syracuse transition `q * m + d = 2 ^ s * m'` (`s ≥ 1`) executes `s + 1` steps of
`genCollatzStep q d` and `s` steps of `genShortcutStep q d`. -/
theorem oddTransition_iter_steps {q d m m' s : ℕ} (hm : Odd m) (hs : 1 ≤ s)
    (htrans : q * m + d = 2 ^ s * m') :
    (genCollatzStep q d)^[s + 1] m = m' ∧ (genShortcutStep q d)^[s] m = m' := by
  constructor
  · rw [Function.iterate_add_apply, Function.iterate_one,
      genCollatzStep_of_odd hm, htrans, genCollatzStep_iter_two_pow]
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hs
    rw [Function.iterate_add_apply, Function.iterate_one,
      genShortcutStep_of_odd hm, htrans]
    have hdiv : (2 ^ (t + 1) * m') / 2 = 2 ^ t * m' := by
      have : 2 ^ (t + 1) * m' = 2 * (2 ^ t * m') := by ring
      rw [this, Nat.mul_div_right _ (by decide : 0 < 2)]
    rw [hdiv, genShortcutStep_iter_two_pow]

/-- Telescoping identity for `y` consecutive odd Syracuse transitions
`q * m_k + d = 2 ^ (σ_{k+1} - σ_k) * m_{k+1}` (`0 = σ_0 < σ_1 < ... < σ_y`). -/
theorem oddOrbit_telescope (q d : ℕ) :
    ∀ (y : ℕ) (m σ : ℕ → ℕ),
      σ 0 = 0 →
      (∀ k < y, σ k < σ (k + 1)) →
      (∀ k < y, Odd (m k)) →
      (∀ k < y, q * m k + d = 2 ^ (σ (k + 1) - σ k) * m (k + 1)) →
      (genCollatzStep q d)^[σ y + y] (m 0) = m y ∧
        (genShortcutStep q d)^[σ y] (m 0) = m y ∧
        2 ^ (σ y) * m y =
          q ^ y * m 0 + d * ∑ k ∈ Finset.range y, q ^ (y - 1 - k) * 2 ^ (σ k)
  | 0, m, σ, hσ0, _, _, _ => by
    simp [hσ0]
  | y + 1, m, σ, hσ0, hlt, hodd, htr => by
    obtain ⟨hc_y, hs_y, htel_y⟩ :=
      oddOrbit_telescope q d y m σ hσ0
        (fun k hk => hlt k (Nat.lt_succ_of_lt hk))
        (fun k hk => hodd k (Nat.lt_succ_of_lt hk))
        (fun k hk => htr k (Nat.lt_succ_of_lt hk))
    have hlt_last : σ y < σ (y + 1) := hlt y (Nat.lt_succ_self y)
    have hs_pos : 1 ≤ σ (y + 1) - σ y := by omega
    obtain ⟨hc_step, hs_step⟩ :=
      oddTransition_iter_steps (hodd y (Nat.lt_succ_self y)) hs_pos (htr y (Nat.lt_succ_self y))
    refine ⟨?_, ?_, ?_⟩
    · have hdecomp : σ (y + 1) + (y + 1) = (σ (y + 1) - σ y + 1) + (σ y + y) := by omega
      rw [hdecomp, Function.iterate_add_apply, hc_y, hc_step]
    · have hdecomp : σ (y + 1) = (σ (y + 1) - σ y) + σ y := by omega
      rw [hdecomp, Function.iterate_add_apply, hs_y, hs_step]
    · have hpow_split : 2 ^ σ (y + 1) = 2 ^ σ y * 2 ^ (σ (y + 1) - σ y) := by
        rw [← pow_add]
        congr 1
        omega
      calc
        2 ^ σ (y + 1) * m (y + 1)
          = 2 ^ σ y * (2 ^ (σ (y + 1) - σ y) * m (y + 1)) := by rw [hpow_split]; ring
        _ = 2 ^ σ y * (q * m y + d) := by rw [← htr y (Nat.lt_succ_self y)]
        _ = q * (2 ^ σ y * m y) + d * 2 ^ σ y := by ring
        _ = q * (q ^ y * m 0 + d * ∑ k ∈ Finset.range y, q ^ (y - 1 - k) * 2 ^ σ k) +
              d * 2 ^ σ y := by rw [htel_y]
        _ = q ^ (y + 1) * m 0 +
              d * ((q * ∑ k ∈ Finset.range y, q ^ (y - 1 - k) * 2 ^ σ k) + 2 ^ σ y) := by
            ring
        _ = q ^ (y + 1) * m 0 +
              d * ((∑ k ∈ Finset.range y, q * (q ^ (y - 1 - k) * 2 ^ σ k)) + 2 ^ σ y) := by
            rw [Finset.mul_sum]
        _ = q ^ (y + 1) * m 0 +
              d * ∑ k ∈ Finset.range (y + 1), q ^ (y - k) * 2 ^ σ k := by
            rw [Finset.sum_range_succ]
            simp only [Nat.sub_self, pow_zero, one_mul]
            congr 2
            refine congr_arg (· + 2 ^ σ y) ?_
            refine Finset.sum_congr rfl fun k hk => ?_
            have hk_lt : k < y := Finset.mem_range.mp hk
            have hexp : y - k = (y - 1 - k) + 1 := by omega
            rw [hexp, pow_succ']
            ring

end ConcreteCollatzDynamics

section CyclePatternsAndPadicGhostCycles

/-- Cycle-admissible halving pattern `(y, x, σ)` for multiplier `q`:
`y ≥ 1` odd steps, strictly increasing cumulative halving counts
`0 ≤ σ 0 < σ 1 < ... < σ (y - 1) < x`, and logarithmic positivity `q ^ y < 2 ^ x`
(generalizing Dhiman–Pandey `arXiv:2601.12772v1` Definition 3.1 to allow both odd-anchored
`σ 0 = 0` and orbit-shifted `0 ≤ σ 0` patterns). -/
structure CyclePattern (q : ℕ) where
  y : ℕ
  x : ℕ
  σ : Fin y → ℕ
  y_pos : 1 ≤ y
  strictMono_σ : StrictMono σ
  σ_lt_x : ∀ k : Fin y, σ k < x
  pow_lt : q ^ y < 2 ^ x

/-- Odd-anchored cycle-admissible pattern (`σ 0 = 0`), matching Dhiman–Pandey
`arXiv:2601.12772v1` Definition 3.1 verbatim. -/
def CyclePattern.IsOddAnchored {q : ℕ} (P : CyclePattern q) : Prop :=
  P.σ ⟨0, P.y_pos⟩ = 0

theorem CyclePattern.x_pos {q : ℕ} (P : CyclePattern q) : 1 ≤ P.x := by
  have h := P.σ_lt_x ⟨0, P.y_pos⟩
  omega

/-- The kernel cycle sum `C_q(y, σ) = ∑_{k = 0}^{y - 1} q^{y - 1 - k} 2^{σ_k}`. -/
def cycleKernelNat (q : ℕ) (P : CyclePattern q) : ℕ :=
  ∑ k : Fin P.y, q ^ (P.y - 1 - k.1) * 2 ^ (P.σ k)

theorem cycleKernelNat_eq_sum_range (q : ℕ) (P : CyclePattern q) :
    cycleKernelNat q P =
      ∑ k ∈ Finset.range P.y,
        if hk : k < P.y then q ^ (P.y - 1 - k) * 2 ^ (P.σ ⟨k, hk⟩) else 0 := by
  unfold cycleKernelNat
  rw [← Fin.sum_univ_eq_sum_range (fun k =>
    if hk : k < P.y then q ^ (P.y - 1 - k) * 2 ^ (P.σ ⟨k, hk⟩) else 0) P.y]
  exact Finset.sum_congr rfl fun k _ => by simp [k.2]

theorem cycleKernelNat_pos {q : ℕ} (hq : 1 ≤ q) (P : CyclePattern q) :
    0 < cycleKernelNat q P := by
  unfold cycleKernelNat
  let k0 : Fin P.y := ⟨0, P.y_pos⟩
  have hterm : 0 < q ^ (P.y - 1 - k0.1) * 2 ^ (P.σ k0) :=
    Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by decide))
  have hle : q ^ (P.y - 1 - k0.1) * 2 ^ (P.σ k0) ≤
      ∑ k : Fin P.y, q ^ (P.y - 1 - k.1) * 2 ^ (P.σ k) :=
    Finset.single_le_sum (f := fun k : Fin P.y => q ^ (P.y - 1 - k.1) * 2 ^ (P.σ k))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ k0)
  exact lt_of_lt_of_le hterm hle

/-- Positive cycle denominator `2 ^ x - q ^ y : ℤ`. -/
def cycleDenomInt (q : ℕ) (P : CyclePattern q) : ℤ :=
  (2 : ℤ) ^ P.x - (q : ℤ) ^ P.y

theorem cycleDenomInt_pos {q : ℕ} (P : CyclePattern q) : 0 < cycleDenomInt q P := by
  unfold cycleDenomInt
  have h : ((q ^ P.y : ℕ) : ℤ) < ((2 ^ P.x : ℕ) : ℤ) := by exact_mod_cast P.pow_lt
  push_cast at h
  linarith

/-- If an odd positive integer `m₀` closes a `y`-odd-step Syracuse cycle with pattern `P`,
it satisfies the exact integer cycle equation `cycleDenomInt q P * m₀ = d * cycleKernelNat q P`. -/
theorem oddCycle_satisfies_cycleEquation {q d : ℕ} (P : CyclePattern q)
    (m : ℕ → ℕ) (σext : ℕ → ℕ)
    (hσ_match : ∀ k : Fin P.y, σext k.1 = P.σ k)
    (hσ_end : σext P.y = P.x)
    (hσ0 : σext 0 = 0)
    (hodd : ∀ k < P.y, Odd (m k))
    (htr : ∀ k < P.y, q * m k + d = 2 ^ (σext (k + 1) - σext k) * m (k + 1))
    (hclose : m P.y = m 0) :
    (genCollatzStep q d)^[P.x + P.y] (m 0) = m 0 ∧
      (genShortcutStep q d)^[P.x] (m 0) = m 0 ∧
      cycleDenomInt q P * (m 0 : ℤ) = (d : ℤ) * (cycleKernelNat q P : ℤ) := by
  have hlt : ∀ k < P.y, σext k < σext (k + 1) := by
    intro k hk
    by_cases hk1 : k + 1 < P.y
    · rw [hσ_match ⟨k, hk⟩, hσ_match ⟨k + 1, hk1⟩]
      exact P.strictMono_σ (by exact Nat.lt_succ_self k)
    · have heq : k + 1 = P.y := by omega
      rw [hσ_match ⟨k, hk⟩, heq, hσ_end]
      exact P.σ_lt_x ⟨k, hk⟩
  obtain ⟨hc, hs, htel⟩ := oddOrbit_telescope q d P.y m σext hσ0 hlt hodd htr
  rw [hσ_end, hclose] at hc hs htel
  refine ⟨hc, hs, ?_⟩
  have hsum_eq :
      (∑ k ∈ Finset.range P.y, q ^ (P.y - 1 - k) * 2 ^ σext k) = cycleKernelNat q P := by
    rw [cycleKernelNat_eq_sum_range]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k < P.y := Finset.mem_range.mp hk
    simp [hk', hσ_match ⟨k, hk'⟩]
  rw [hsum_eq] at htel
  have hZ : ((2 ^ P.x * m 0 : ℕ) : ℤ) =
      ((q ^ P.y * m 0 + d * cycleKernelNat q P : ℕ) : ℤ) := by exact_mod_cast htel
  push_cast at hZ
  unfold cycleDenomInt
  linarith

/-- Explicit `5 n + 1` nontrivial positive-integer cycles at `13` and `17` (`2 ^ 7 - 5 ^ 3 = 3`). -/
theorem fiveNPlusOne_nontrivial_cycles_13_and_17 :
    (genShortcutStep 5 1)^[7] 13 = 13 ∧
      (genCollatzStep 5 1)^[10] 13 = 13 ∧
      (genShortcutStep 5 1)^[7] 17 = 17 ∧
      (genCollatzStep 5 1)^[10] 17 = 17 := by
  decide

/-- An integer cast `(z : ℤ_[2])` is a unit in `ℤ_[2]` if and only if `z` is odd (`¬ (2 : ℤ) ∣ z`),
proved directly from `PadicInt.isUnit_iff` and `PadicInt.norm_lt_one_iff_dvd`. -/
theorem isUnit_intCast_padicTwo_of_odd {z : ℤ} (hz : Odd z) :
    IsUnit ((z : ℤ) : ℤ_[2]) := by
  rw [PadicInt.isUnit_iff]
  by_contra hne
  have hlt : ‖((z : ℤ) : ℤ_[2])‖ < 1 :=
    lt_of_le_of_ne (PadicInt.norm_le_one _) hne
  have hdvd : (2 : ℤ_[2]) ∣ ((z : ℤ) : ℤ_[2]) :=
    (PadicInt.norm_lt_one_iff_dvd _).mp hlt
  rcases hz with ⟨k, rfl⟩
  have h2k : (2 : ℤ_[2]) ∣ ((2 * k : ℤ) : ℤ_[2]) := ⟨(k : ℤ_[2]), by push_cast; ring⟩
  have h1 : (2 : ℤ_[2]) ∣ (1 : ℤ_[2]) := by
    have hsub := dvd_sub hdvd h2k
    have heq : ((2 * k + 1 : ℤ) : ℤ_[2]) - ((2 * k : ℤ) : ℤ_[2]) = 1 := by push_cast; ring
    rwa [heq] at hsub
  have hnorm1 : ‖(1 : ℤ_[2])‖ < 1 := (PadicInt.norm_lt_one_iff_dvd (1 : ℤ_[2])).mpr h1
  rw [norm_one] at hnorm1
  exact lt_irrefl 1 hnorm1

theorem odd_cycleDenomInt {q : ℕ} (hq : Odd q) (P : CyclePattern q) :
    Odd (cycleDenomInt q P) := by
  unfold cycleDenomInt
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le' P.x_pos
  have hev : Even ((2 : ℤ) ^ P.x) := by
    rw [ht, pow_succ']
    exact ⟨(2 : ℤ) ^ t, by ring⟩
  have hqZ : Odd ((q : ℤ) ^ P.y) := by
    have hq_oddZ : Odd (q : ℤ) := by
      rcases hq with ⟨k, rfl⟩
      exact ⟨(k : ℤ), by push_cast; ring⟩
    exact Odd.pow hq_oddZ
  exact Even.sub_odd hev hqZ

/-- For every odd `q` and cycle-admissible pattern `P`, `(2 ^ x - q ^ y : ℤ_[2])` is invertible in
`ℤ_[2]`. -/
theorem isUnit_cycleDenomPadic {q : ℕ} (hq : Odd q) (P : CyclePattern q) :
    IsUnit ((cycleDenomInt q P : ℤ) : ℤ_[2]) :=
  isUnit_intCast_padicTwo_of_odd (odd_cycleDenomInt hq P)

/-- Unique `2`-adic ghost cycle `(2 ^ x - q ^ y)⁻¹ * (d * C_q(y, σ)) ∈ ℤ_[2]`. -/
noncomputable def ghostCyclePadic {q : ℕ} (hq : Odd q) (d : ℕ) (P : CyclePattern q) : ℤ_[2] :=
  ↑(isUnit_cycleDenomPadic hq P).unit⁻¹ * ((d * cycleKernelNat q P : ℕ) : ℤ_[2])

/-- Rational ghost cycle `(d * C_q(y, σ)) / (2 ^ x - q ^ y) ∈ ℚ`. -/
def ghostCycleRat (q d : ℕ) (P : CyclePattern q) : ℚ :=
  ((d * cycleKernelNat q P : ℕ) : ℚ) / (cycleDenomInt q P : ℚ)

theorem ghostCycleRat_pos {q d : ℕ} (hq : 1 ≤ q) (hd : 1 ≤ d) (P : CyclePattern q) :
    0 < ghostCycleRat q d P := by
  unfold ghostCycleRat
  have hnum : 0 < ((d * cycleKernelNat q P : ℕ) : ℚ) := by
    exact_mod_cast Nat.mul_pos (by omega) (cycleKernelNat_pos hq P)
    -- wait: `hq`!
  have hden : 0 < (cycleDenomInt q P : ℚ) := by exact_mod_cast cycleDenomInt_pos P
  exact div_pos hnum hden

theorem ghostCyclePadic_mul_denom {q : ℕ} (hq : Odd q) (d : ℕ) (P : CyclePattern q) :
    ((cycleDenomInt q P : ℤ) : ℤ_[2]) * ghostCyclePadic hq d P =
      ((d * cycleKernelNat q P : ℕ) : ℤ_[2]) := by
  unfold ghostCyclePadic
  rw [← mul_assoc]
  have hmul : ((cycleDenomInt q P : ℤ) : ℤ_[2]) * ↑(isUnit_cycleDenomPadic hq P).unit⁻¹ = 1 :=
    IsUnit.mul_val_inv (isUnit_cycleDenomPadic hq P)
  rw [hmul, one_mul]

/-- Unique characterization of `ghostCyclePadic hq d P` as the unique solution in `ℤ_[2]` to
`(2 ^ x - q ^ y) * z = d * C_q(y, σ)`. -/
theorem eq_ghostCyclePadic_iff {q : ℕ} (hq : Odd q) (d : ℕ) (P : CyclePattern q) (z : ℤ_[2]) :
    z = ghostCyclePadic hq d P ↔
      ((cycleDenomInt q P : ℤ) : ℤ_[2]) * z = ((d * cycleKernelNat q P : ℕ) : ℤ_[2]) := by
  constructor
  · rintro rfl; exact ghostCyclePadic_mul_denom hq d P
  · intro hz
    unfold ghostCyclePadic
    rw [← hz, ← mul_assoc]
    have hinv : ↑(isUnit_cycleDenomPadic hq P).unit⁻¹ * ((cycleDenomInt q P : ℤ) : ℤ_[2]) = 1 :=
      IsUnit.val_inv_mul (isUnit_cycleDenomPadic hq P)
    rw [hinv, one_mul]

/-- Odd-anchored cycle kernel `cycleKernelNat q P` is always odd when `Odd q` and
`P.IsOddAnchored` (`σ 0 = 0 < σ 1 < ...`). -/
theorem odd_cycleKernelNat_of_isOddAnchored {q : ℕ} (hq : Odd q) {P : CyclePattern q}
    (hanc : P.IsOddAnchored) :
    Odd (cycleKernelNat q P) := by
  unfold cycleKernelNat
  let k0 : Fin P.y := ⟨0, P.y_pos⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k0)]
  have hk0 : Odd (q ^ (P.y - 1 - k0.1) * 2 ^ P.σ k0) := by
    have hσ0 : P.σ k0 = 0 := hanc
    rw [hσ0, pow_zero, mul_one]
    exact Odd.pow hq
  have hrest : Even (∑ k ∈ Finset.univ.erase k0, q ^ (P.y - 1 - k.1) * 2 ^ P.σ k) := by
    refine Finset.even_sum _ fun k hk => ?_
    have hne : k ≠ k0 := Finset.ne_of_mem_erase hk
    have hlt : k0 < k := Fin.lt_def.mpr (lt_of_le_of_ne (Nat.zero_le k.1) (fun h => hne (Fin.ext h.symm)))
    have hσ_pos : 1 ≤ P.σ k := by
      have := P.strictMono_σ hlt
      have h0 : P.σ k0 = 0 := hanc
      omega
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le' hσ_pos
    rw [ht, pow_succ']
    exact ⟨q ^ (P.y - 1 - k.1) * 2 ^ t, by ring⟩
  exact Odd.add_even hk0 hrest

/-- Every odd-anchored ghost cycle (`σ 0 = 0`, `Odd q`, `Odd d`) is a `2`-adic unit in `ℤ_[2]`. -/
theorem isUnit_ghostCyclePadic_of_isOddAnchored {q d : ℕ} (hq : Odd q) (hd : Odd d)
    {P : CyclePattern q} (hanc : P.IsOddAnchored) :
    IsUnit (ghostCyclePadic hq d P) := by
  unfold ghostCyclePadic
  refine IsUnit.mul (Units.isUnit _) ?_
  have hodd_prod : Odd ((d * cycleKernelNat q P : ℕ) : ℤ) := by
    have h1 : Odd (d * cycleKernelNat q P) :=
      Odd.mul hd (odd_cycleKernelNat_of_isOddAnchored hq hanc)
    rcases h1 with ⟨k, hk⟩
    exact ⟨(k : ℤ), by exact_mod_cast hk⟩
  simpa using isUnit_intCast_padicTwo_of_odd hodd_prod

/-- Exact `2`-adic valuation preservation along a ghost cycle (`arXiv:2601.12772v1` §6):
defining the `k`-th scaled `2`-adic iterate
`A_k = q^k n₀ + d ∑_{j < k} q^{k - 1 - j} 2^{σ_j} ∈ ℤ_[2]`, backward ultrametric induction from
`A_y = 2^x n₀` proves `(2 : ℤ_[2]) ^ σ_k ∣ A_k` and `¬ ((2 : ℤ_[2]) ^ (σ_k + 1) ∣ A_k)` for every
`0 ≤ k < y`. -/
theorem ghostCyclePadic_exact_step_valuation {q d : ℕ} (hq : Odd q) (hd : Odd d)
    {P : CyclePattern q} (hanc : P.IsOddAnchored) :
    let n₀ := ghostCyclePadic hq d P
    let A : ℕ → ℤ_[2] := fun k =>
      (q : ℤ_[2]) ^ k * n₀ +
        (d : ℤ_[2]) * ∑ j ∈ Finset.range k,
          if hj : j < P.y then (q : ℤ_[2]) ^ (k - 1 - j) * (2 : ℤ_[2]) ^ (P.σ ⟨j, hj⟩) else 0
    A 0 = n₀ ∧
      A P.y = (2 : ℤ_[2]) ^ P.x * n₀ ∧
      (∀ k : Fin P.y,
        (2 : ℤ_[2]) ^ (P.σ k) ∣ A k.1 ∧ ¬ ((2 : ℤ_[2]) ^ (P.σ k + 1) ∣ A k.1)) := by
  intro n₀ A
  have hA0 : A 0 = n₀ := by simp [A]
  have hAy : A P.y = (2 : ℤ_[2]) ^ P.x * n₀ := by
    dsimp [A]
    have hsum :
        (d : ℤ_[2]) * (∑ j ∈ Finset.range P.y,
          if hj : j < P.y then (q : ℤ_[2]) ^ (P.y - 1 - j) * (2 : ℤ_[2]) ^ (P.σ ⟨j, hj⟩) else 0) =
        ((d * cycleKernelNat q P : ℕ) : ℤ_[2]) := by
      rw [cycleKernelNat_eq_sum_range]
      push_cast
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j < P.y := Finset.mem_range.mp hj
      simp [hj']
    rw [hsum]
    have hmul := ghostCyclePadic_mul_denom hq d P
    dsimp [n₀] at *
    unfold cycleDenomInt at hmul
    push_cast at hmul ⊢
    linear_combination -hmul
  have hstep : ∀ k : Fin P.y,
      A (k.1 + 1) = (q : ℤ_[2]) * A k.1 + (d : ℤ_[2]) * (2 : ℤ_[2]) ^ (P.σ k) := by
    intro k
    dsimp [A]
    rw [Finset.sum_range_succ]
    simp only [k.2, ↓reduceDIte, Nat.sub_self, pow_zero, one_mul]
    have hsum_q :
        (∑ j ∈ Finset.range k.1,
          if hj : j < P.y then (q : ℤ_[2]) ^ (k.1 - j) * (2 : ℤ_[2]) ^ (P.σ ⟨j, hj⟩) else 0) =
        (q : ℤ_[2]) * ∑ j ∈ Finset.range k.1,
          if hj : j < P.y then (q : ℤ_[2]) ^ (k.1 - 1 - j) * (2 : ℤ_[2]) ^ (P.σ ⟨j, hj⟩) else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj_lt_k : j < k.1 := Finset.mem_range.mp hj
      have hj_lt_y : j < P.y := lt_trans hj_lt_k k.2
      simp only [hj_lt_y, ↓reduceDIte]
      have hexp : k.1 - j = (k.1 - 1 - j) + 1 := by omega
      rw [hexp, pow_succ']
      ring
    rw [hsum_q, pow_succ']
    ring
  have hq_unit : IsUnit (q : ℤ_[2]) := by
    have hqZ : Odd (q : ℤ) := by rcases hq with ⟨m, rfl⟩; exact ⟨m, by push_cast; ring⟩
    simpa using isUnit_intCast_padicTwo_of_odd hqZ
  have hd_unit : IsUnit (d : ℤ_[2]) := by
    have hdZ : Odd (d : ℤ) := by rcases hd with ⟨m, rfl⟩; exact ⟨m, by push_cast; ring⟩
    simpa using isUnit_intCast_padicTwo_of_odd hdZ
  have hn₀_unit : IsUnit n₀ := isUnit_ghostCyclePadic_of_isOddAnchored hq hd hanc
  -- Backward induction on `t = P.y - k`: prove `(2 : ℤ_[2]) ^ σ_k ∣ A_k ∧ ¬ (2^(σ_k + 1) ∣ A_k)`
  let σext (k : ℕ) : ℕ := if hk : k < P.y then P.σ ⟨k, hk⟩ else P.x
  have hback : ∀ t ≤ P.y,
      (2 : ℤ_[2]) ^ σext (P.y - t) ∣ A (P.y - t) ∧
        ¬ ((2 : ℤ_[2]) ^ (σext (P.y - t) + 1) ∣ A (P.y - t)) := by
    intro t
    induction t with
    | zero =>
      intro _
      have hσy : σext P.y = P.x := by simp [σext]
      simp only [Nat.sub_zero, hσy, hAy]
      refine ⟨dvd_mul_right _ _, fun hdvd => ?_⟩
      rw [pow_succ] at hdvd
      have h2_nz : (2 : ℤ_[2]) ^ P.x ≠ 0 := pow_ne_zero _ (by norm_num)
      rcases hdvd with ⟨c, hc⟩
      have hcancel : n₀ = (2 : ℤ_[2]) * c :=
        mul_left_cancel₀ h2_nz (by linear_combination hc)
      have h2_dvd_n0 : (2 : ℤ_[2]) ∣ n₀ := ⟨c, hcancel⟩
      have hlt : ‖n₀‖ < 1 := (PadicInt.norm_lt_one_iff_dvd n₀).mpr h2_dvd_n0
      rw [PadicInt.isUnit_iff.mp hn₀_unit] at hlt
      exact lt_irrefl 1 hlt
    | succ t ih =>
      intro ht
      have hk_lt : P.y - (t + 1) < P.y := by omega
      let k : Fin P.y := ⟨P.y - (t + 1), hk_lt⟩
      have hnext_eq : P.y - t = k.1 + 1 := by dsimp [k]; omega
      obtain ⟨hdvd_next, _⟩ := ih (by omega)
      rw [hnext_eq] at hdvd_next
      have hσk : σext k.1 = P.σ k := by simp [σext, k.2]
      have hlt_next : P.σ k < σext (k.1 + 1) := by
        by_cases h1 : k.1 + 1 < P.y
        · simp only [σext, h1, ↓reduceDIte]
          exact P.strictMono_σ (Nat.lt_succ_self k.1)
        · have heq : k.1 + 1 = P.y := by omega
          simp only [σext, h1, ↓reduceDIte]
          exact P.σ_lt_x k
      have hdvd_next_plus1 : (2 : ℤ_[2]) ^ (P.σ k + 1) ∣ A (k.1 + 1) :=
        dvd_trans (pow_dvd_pow (2 : ℤ_[2]) (by omega)) hdvd_next
      have hdvd_next_k : (2 : ℤ_[2]) ^ (P.σ k) ∣ A (k.1 + 1) :=
        dvd_trans (pow_dvd_pow (2 : ℤ_[2]) (Nat.le_succ _)) hdvd_next_plus1
      have hqAk : (q : ℤ_[2]) * A k.1 = A (k.1 + 1) - (d : ℤ_[2]) * (2 : ℤ_[2]) ^ (P.σ k) := by
        linear_combination -(hstep k)
      rw [show P.y - (t + 1) = k.1 from rfl, hσk]
      constructor
      · have hdvd_qAk : (2 : ℤ_[2]) ^ (P.σ k) ∣ (q : ℤ_[2]) * A k.1 := by
          rw [hqAk]
          exact dvd_sub hdvd_next_k (dvd_mul_left _ _)
        rcases hdvd_qAk with ⟨c, hc⟩
        refine ⟨↑hq_unit.unit⁻¹ * c, ?_⟩
        calc
          A k.1 = ↑hq_unit.unit⁻¹ * ((q : ℤ_[2]) * A k.1) := by
            rw [← mul_assoc, IsUnit.val_inv_mul hq_unit, one_mul]
          _ = ↑hq_unit.unit⁻¹ * ((2 : ℤ_[2]) ^ P.σ k * c) := by rw [hc]
          _ = (2 : ℤ_[2]) ^ P.σ k * (↑hq_unit.unit⁻¹ * c) := by ring
      · intro hdvd_plus1
        have hdvd_d : (2 : ℤ_[2]) ^ (P.σ k + 1) ∣ (d : ℤ_[2]) * (2 : ℤ_[2]) ^ (P.σ k) := by
          have heq_d : (d : ℤ_[2]) * (2 : ℤ_[2]) ^ (P.σ k) = A (k.1 + 1) - (q : ℤ_[2]) * A k.1 := by
            rw [hstep k]; ring
          rw [heq_d]
          exact dvd_sub hdvd_next_plus1 (dvd_mul_of_dvd_right hdvd_plus1 _)
        rw [pow_succ] at hdvd_d
        rcases hdvd_d with ⟨c, hc⟩
        have h2_nz : (2 : ℤ_[2]) ^ (P.σ k) ≠ 0 := pow_ne_zero _ (by norm_num)
        have hd_eq : (d : ℤ_[2]) = (2 : ℤ_[2]) * c :=
          mul_left_cancel₀ h2_nz (by linear_combination hc)
        have hlt : ‖(d : ℤ_[2])‖ < 1 :=
          (PadicInt.norm_lt_one_iff_dvd (d : ℤ_[2])).mpr ⟨c, hd_eq⟩
        rw [PadicInt.isUnit_iff.mp hd_unit] at hlt
        exact lt_irrefl 1 hlt
  refine ⟨hA0, hAy, fun k => ?_⟩
  have h := hback (P.y - k.1) (by omega)
  have hsub : P.y - (P.y - k.1) = k.1 := by omega
  rw [hsub] at h
  have hσk : σext k.1 = P.σ k := by simp [σext, k.2]
  rwa [hσk] at h

end CyclePatternsAndPadicGhostCycles

end TruthMines.CollatzGhostCyclesAndAdicBarriers
