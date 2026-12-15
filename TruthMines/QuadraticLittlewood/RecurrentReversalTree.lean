/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TruthMines.QuadraticLittlewood.Foundations
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Analysis.Real.Cardinality

/-!
# Reversed-Prefix Cantor Trees and Affirmative Resolution of Adamczewski–Bugeaud Question 2

Resolves Question 2 of Boris Adamczewski and Yann Bugeaud
(*On the Littlewood conjecture in simultaneous Diophantine approximation*,
J. London Math. Soc. **73** (2006), 355–366, p. 365) affirmatively for **all** non-quadratic
eventually-recurrent badly approximable numbers:

1. **Morse–Hedlund prefix-branching theorem (`recurrent_not_periodic_branching`)**: every
   recurrent, non-ultimately-periodic sequence `w : ℕ → ℤ` admits, for every prefix length
   `L ≥ 1`, two positive occurrences `j₀, j₁ ≥ 1` of its length-`L` prefix whose preceding blocks
   disagree at some lookback offset `t < min j₀ j₁`.
2. **Alphabet-preserving reversed-prefix Cantor embedding (`cantorVal`, `cantorVal_injective`)**:
   embeds Cantor space `ℕ → Bool` injectively into `(0, 1) ∩ Bad` using *only* letters from the
   recurrent tail `w`, preserving the exact tail partial-quotient bound `M`.
3. **Uniform quadratic simultaneous approximation (`cantorVal_quadraticLittlewood_le_one`,
   `cantorVal_quadraticLittlewood_eventuallyRecurrent`)**: proves
   `liminf_{q → ∞} q² · ‖q α‖ · ‖q (f ω)‖ ≤ 1` when `c = 0` and `≤ 8 · q_c(α)²` for general
   tail offset `c ≥ 0`.
4. **Continuum-cardinality non-homographic resolution (`question2_eventuallyRecurrent_continuum`,
   `question2_affirmative_of_eventuallyRecurrentCF`)**: subtracting the countable union of the
   `ℚ`-affine span `span_ℚ{1, α}` and the `PGL₂(ℚ)` orbit yields **`Cardinal.continuum`** many
   `ℚ`-linearly independent, non-homographic witnesses `β ∈ Bad` satisfying
   `liminf_{q → ∞} q² · ‖q α‖ · ‖q β‖ < +∞`.
-/

set_option autoImplicit false

namespace TruthMines.QuadraticLittlewood

open Cardinal Filter Matrix TruthMines.LittlewoodConjecture TruthMines.ContinuedFractions

/-! ## Section 1: Recurrent Continued-Fraction Sequences and Morse–Hedlund Prefix-Branching -/

/-- An integer sequence `w : ℕ → ℤ` is *recurrent* if every finite prefix of `w` reappears at
arbitrarily large indices (equivalently, every finite factor occurs infinitely often). -/
def IsRecurrentSeq (w : ℕ → ℤ) : Prop :=
  ∀ L N : ℕ, ∃ j : ℕ, N ≤ j ∧ ∀ s < L, w (j + s) = w s

/-- A real number `α` has an *eventually recurrent* continued fraction if some suffix
`k ↦ gaussD (α - ⌊α⌋) (c + k)` of its canonical fractional-part continued fraction is recurrent
(encompassing all Sturmian, minimal-subshift, and primitive-morphic continued fractions and
integer/tail shifts thereof). -/
def IsEventuallyRecurrentCF (α : ℝ) : Prop :=
  ∃ c : ℕ, IsRecurrentSeq (fun k => gaussD (α - (⌊α⌋ : ℝ)) (c + k))

theorem not_ultimatelyPeriodic_shift {d : ℕ → ℤ} (hd : ¬ UltimatelyPeriodic d) (c : ℕ) :
    ¬ UltimatelyPeriodic (fun k => d (c + k)) := by
  rintro ⟨i, j, hij, heq⟩
  apply hd
  refine ⟨c + i, c + j, by omega, fun k => ?_⟩
  have h := heq k
  simpa [Nat.add_assoc] using h

/-- **Morse–Hedlund Prefix-Branching Lemma**:
If `w : ℕ → ℤ` is recurrent and not ultimately periodic, then for every prefix length `L ≥ 1`
there exist two positive occurrences `j₀, j₁ ≥ 1` of the length-`L` prefix of `w` whose preceding
letters disagree at some offset `t < min j₀ j₁`. -/
theorem recurrent_not_periodic_branching {w : ℕ → ℤ}
    (hw_rec : IsRecurrentSeq w) (hw_nper : ¬ UltimatelyPeriodic w) (L : ℕ) :
    ∃ j₀ j₁ : ℕ, 1 ≤ j₀ ∧ 1 ≤ j₁ ∧
      (∀ s < L, w (j₀ + s) = w s) ∧
      (∀ s < L, w (j₁ + s) = w s) ∧
      ∃ t < min j₀ j₁, w (j₀ - 1 - t) ≠ w (j₁ - 1 - t) := by
  by_contra hno
  push Not at hno
  let occ : ℕ → Prop := fun j => ∀ s < L, w (j + s) = w s
  have hex_pos : ∃ j : ℕ, 1 ≤ j ∧ occ j := by
    rcases hw_rec L 1 with ⟨j, hj1, hj_occ⟩
    exact ⟨j, hj1, hj_occ⟩
  classical
  let p : ℕ := Nat.find hex_pos
  have hp_spec : 1 ≤ p ∧ occ p := Nat.find_spec hex_pos
  have hp1 : 1 ≤ p := hp_spec.1
  have hp_occ : occ p := hp_spec.2
  have hp_min : ∀ m < p, 1 ≤ m → ¬ occ m := fun m hmp hm1 hocc =>
    Nat.find_min hex_pos hmp ⟨hm1, hocc⟩
  have hback : ∀ j : ℕ, p ≤ j → occ j →
      (∀ u < p, w ((j - p) + u) = w u) ∧ occ (j - p) := by
    intro j hjp hj_occ
    have hcopy : ∀ u < p, w ((j - p) + u) = w u := by
      intro u hup
      have ht_lt : p - 1 - u < min j p := by omega
      have heq := hno j p (by omega) hp1 hj_occ hp_occ (p - 1 - u) ht_lt
      have idx1 : j - 1 - (p - 1 - u) = (j - p) + u := by omega
      have idx2 : p - 1 - (p - 1 - u) = u := by omega
      rw [idx1, idx2] at heq
      exact heq
    refine ⟨hcopy, fun u huL => ?_⟩
    by_cases hup : u < p
    · exact hcopy u hup
    · have hs_lt : u - p < L := by omega
      have idx1 : (j - p) + u = j + (u - p) := by omega
      have idx2 : p + (u - p) = u := by omega
      calc
        w ((j - p) + u) = w (j + (u - p)) := by rw [idx1]
        _ = w (u - p) := hj_occ (u - p) hs_lt
        _ = w (p + (u - p)) := (hp_occ (u - p) hs_lt).symm
        _ = w u := by rw [idx2]
  have hdvd_occ : ∀ j : ℕ, occ j → j % p = 0 := by
    intro j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro hj
      by_cases hj0 : j = 0
      · subst hj0; exact Nat.zero_mod p
      · by_cases hjp : j < p
        · exact (hp_min j hjp (by omega) hj).elim
        · have hsub_lt : j - p < j := by omega
          have hmod0 : (j - p) % p = 0 := ih (j - p) hsub_lt (hback j (by omega) hj).2
          have hjeq : j = (j - p) + p := by omega
          rw [hjeq, Nat.add_mod_right]
          exact hmod0
  have hstep_mult : ∀ d m : ℕ, occ ((m + d) * p) → occ (m * p) := by
    intro d
    induction d with
    | zero => intro m hm; simpa using hm
    | succ d ih =>
      intro m hm
      apply ih
      have hge : p ≤ (m + (d + 1)) * p := by
        have h1 : 1 ≤ m + (d + 1) := by omega
        exact le_mul_of_one_le_left (Nat.zero_le p) h1
      have hadd : (m + (d + 1)) * p = (m + d) * p + p := by ring
      have hsub : (m + (d + 1)) * p - p = (m + d) * p := by
        rw [hadd, Nat.add_sub_cancel]
      rw [← hsub]
      exact (hback _ hge hm).2
  have hblock_mult : ∀ q : ℕ, ∀ u < p, w (q * p + u) = w u := by
    intro q
    rcases hw_rec L ((q + 1) * p) with ⟨j, hj_ge, hj_occ⟩
    have hmod : j % p = 0 := hdvd_occ j hj_occ
    let M : ℕ := j / p
    have hMp : M * p = j := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmod)
    have hq1M : q + 1 ≤ M := Nat.le_of_mul_le_mul_right (by rwa [hMp]) hp1
    obtain ⟨d, hd_eq⟩ := Nat.exists_eq_add_of_le hq1M
    have hocc_M : occ (((q + 1) + d) * p) := by
      have : ((q + 1) + d) * p = j := by rw [← hd_eq, hMp]
      rwa [this]
    have hocc_q1 : occ ((q + 1) * p) := hstep_mult d (q + 1) hocc_M
    have hge : p ≤ (q + 1) * p :=
      le_mul_of_one_le_left (Nat.zero_le p) (by omega : 1 ≤ q + 1)
    have hsub : (q + 1) * p - p = q * p := by
      rw [show (q + 1) * p = q * p + p by ring, Nat.add_sub_cancel]
    intro u hup
    have hcp := (hback ((q + 1) * p) hge hocc_q1).1 u hup
    rwa [hsub] at hcp
  apply hw_nper
  refine ⟨0, p, hp1, fun k => ?_⟩
  rw [zero_add]
  have hk_div : (k / p) * p + k % p = k := by
    rw [mul_comm]; exact Nat.div_add_mod k p
  have hk_mod : k % p < p := Nat.mod_lt k hp1
  have h1 : w k = w (k % p) := by
    conv_lhs => rw [← hk_div]
    exact hblock_mult (k / p) (k % p) hk_mod
  have h2 : w (p + k) = w (k % p) := by
    have hp_div : (k / p + 1) * p + k % p = p + k := by
      calc
        (k / p + 1) * p + k % p = p + ((k / p) * p + k % p) := by ring
        _ = p + k := by rw [hk_div]
    conv_lhs => rw [← hp_div]
    exact hblock_mult (k / p + 1) (k % p) hk_mod
  rw [h1, h2]

/-! ## Section 2: Reversed-Prefix Cantor Embedding `(ℕ → Bool) ↪ (0, 1) ∩ Bad_M` -/

noncomputable def branchJ0 {w : ℕ → ℤ} (hw_rec : IsRecurrentSeq w)
    (hw_nper : ¬ UltimatelyPeriodic w) (L : ℕ) : ℕ :=
  (recurrent_not_periodic_branching hw_rec hw_nper L).choose

noncomputable def branchJ1 {w : ℕ → ℤ} (hw_rec : IsRecurrentSeq w)
    (hw_nper : ¬ UltimatelyPeriodic w) (L : ℕ) : ℕ :=
  (recurrent_not_periodic_branching hw_rec hw_nper L).choose_spec.choose

theorem branchJ_spec {w : ℕ → ℤ} (hw_rec : IsRecurrentSeq w)
    (hw_nper : ¬ UltimatelyPeriodic w) (L : ℕ) :
    1 ≤ branchJ0 hw_rec hw_nper L ∧
      1 ≤ branchJ1 hw_rec hw_nper L ∧
      (∀ s < L, w (branchJ0 hw_rec hw_nper L + s) = w s) ∧
      (∀ s < L, w (branchJ1 hw_rec hw_nper L + s) = w s) ∧
      ∃ t < min (branchJ0 hw_rec hw_nper L) (branchJ1 hw_rec hw_nper L),
        w (branchJ0 hw_rec hw_nper L - 1 - t) ≠ w (branchJ1 hw_rec hw_nper L - 1 - t) :=
  (recurrent_not_periodic_branching hw_rec hw_nper L).choose_spec.choose_spec

noncomputable def cantorStep {w : ℕ → ℤ} (hw_rec : IsRecurrentSeq w)
    (hw_nper : ¬ UltimatelyPeriodic w) (L : ℕ) (b : Bool) : ℕ :=
  (if b then branchJ1 hw_rec hw_nper L else branchJ0 hw_rec hw_nper L) + L

noncomputable def cantorLen {w : ℕ → ℤ} (hw_rec : IsRecurrentSeq w)
    (hw_nper : ¬ UltimatelyPeriodic w) (ω : ℕ → Bool) : ℕ → ℕ
  | 0 => 1
  | k + 1 => cantorStep hw_rec hw_nper (cantorLen hw_rec hw_nper ω k) (ω k)

theorem cantorLen_ge_succ {w : ℕ → ℤ} (hw_rec : IsRecurrentSeq w)
    (hw_nper : ¬ UltimatelyPeriodic w) (ω : ℕ → Bool) :
    ∀ k : ℕ, k + 1 ≤ cantorLen hw_rec hw_nper ω k
  | 0 => le_refl 1
  | k + 1 => by
    have ih := cantorLen_ge_succ hw_rec hw_nper ω k
    rcases branchJ_spec hw_rec hw_nper (cantorLen hw_rec hw_nper ω k) with ⟨hj0, hj1, _⟩
    simp only [cantorLen, cantorStep]
    cases ω k <;> simp <;> omega

theorem cantorLen_step_rev {w : ℕ → ℤ} (hw_rec : IsRecurrentSeq w)
    (hw_nper : ¬ UltimatelyPeriodic w) (ω : ℕ → Bool) (k : ℕ) :
    ∀ i < cantorLen hw_rec hw_nper ω k,
      w (cantorLen hw_rec hw_nper ω (k + 1) - 1 - i) =
        w (cantorLen hw_rec hw_nper ω k - 1 - i) := by
  intro i hi
  set L : ℕ := cantorLen hw_rec hw_nper ω k
  rcases branchJ_spec hw_rec hw_nper L with ⟨_, _, hocc0, hocc1, _⟩
  have hs_lt : L - 1 - i < L := by omega
  change w (cantorStep hw_rec hw_nper L (ω k) - 1 - i) = w (L - 1 - i)
  unfold cantorStep
  cases ω k
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hidx : (branchJ0 hw_rec hw_nper L + L) - 1 - i =
        branchJ0 hw_rec hw_nper L + (L - 1 - i) := by omega
    rw [hidx]
    exact hocc0 (L - 1 - i) hs_lt
  · simp only [↓reduceIte]
    have hidx : (branchJ1 hw_rec hw_nper L + L) - 1 - i =
        branchJ1 hw_rec hw_nper L + (L - 1 - i) := by omega
    rw [hidx]
    exact hocc1 (L - 1 - i) hs_lt

theorem cantorLen_mono {w : ℕ → ℤ} (hw_rec : IsRecurrentSeq w)
    (hw_nper : ¬ UltimatelyPeriodic w) (ω : ℕ → Bool) {k k' : ℕ} (hkk' : k ≤ k') :
    cantorLen hw_rec hw_nper ω k ≤ cantorLen hw_rec hw_nper ω k' := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkk'
  clear hkk'
  induction d with
  | zero => exact le_refl _
  | succ d ih =>
    refine ih.trans ?_
    rw [Nat.add_succ]
    exact Nat.le_add_left _ _

theorem cantorLen_coherent {w : ℕ → ℤ} (hw_rec : IsRecurrentSeq w)
    (hw_nper : ¬ UltimatelyPeriodic w) (ω : ℕ → Bool) {k k' : ℕ} (hkk' : k ≤ k') :
    ∀ i < cantorLen hw_rec hw_nper ω k,
      w (cantorLen hw_rec hw_nper ω k' - 1 - i) =
        w (cantorLen hw_rec hw_nper ω k - 1 - i) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkk'
  clear hkk'
  induction d with
  | zero => intro i _; rfl
  | succ d ih =>
    intro i hi
    have hi' : i < cantorLen hw_rec hw_nper ω (k + d) :=
      lt_of_lt_of_le hi (cantorLen_mono hw_rec hw_nper ω (Nat.le_add_right k d))
    rw [Nat.add_succ, cantorLen_step_rev hw_rec hw_nper ω (k + d) i hi', ih i hi]

/-- Partial-quotient sequence assigned to `ω : ℕ → Bool` by the reversed-prefix Cantor tree. -/
noncomputable def cantorD {w : ℕ → ℤ} (hw_rec : IsRecurrentSeq w)
    (hw_nper : ¬ UltimatelyPeriodic w) (ω : ℕ → Bool) (i : ℕ) : ℤ :=
  w (cantorLen hw_rec hw_nper ω (i + 1) - 1 - i)

theorem cantorD_eq_rev {w : ℕ → ℤ} (hw_rec : IsRecurrentSeq w)
    (hw_nper : ¬ UltimatelyPeriodic w) (ω : ℕ → Bool) (k : ℕ) :
    ∀ i < cantorLen hw_rec hw_nper ω k,
      cantorD hw_rec hw_nper ω i = w (cantorLen hw_rec hw_nper ω k - 1 - i) := by
  intro i hi
  unfold cantorD
  rcases le_total (i + 1) k with hik | hki
  · have hi1 : i < cantorLen hw_rec hw_nper ω (i + 1) :=
      lt_of_lt_of_le (Nat.lt_succ_self i)
        (le_trans (by omega : i + 1 ≤ i + 2) (cantorLen_ge_succ hw_rec hw_nper ω (i + 1)))
    exact (cantorLen_coherent hw_rec hw_nper ω hik i hi1).symm
  · exact cantorLen_coherent hw_rec hw_nper ω hki i hi

theorem cantorD_alphabet {w : ℕ → ℤ} {M : ℕ} (hw_rec : IsRecurrentSeq w)
    (hw_nper : ¬ UltimatelyPeriodic w) (hw_alph : Alphabet w M) (ω : ℕ → Bool) :
    Alphabet (cantorD hw_rec hw_nper ω) M :=
  fun _ => hw_alph _

theorem cantorD_injective {w : ℕ → ℤ} (hw_rec : IsRecurrentSeq w)
    (hw_nper : ¬ UltimatelyPeriodic w) :
    Function.Injective (cantorD hw_rec hw_nper) := by
  intro ω₀ ω₁ h_eq
  by_contra hne
  have hex : ∃ k : ℕ, ω₀ k ≠ ω₁ k := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  classical
  let k : ℕ := Nat.find hex
  have hk_ne : ω₀ k ≠ ω₁ k := Nat.find_spec hex
  have hk_eq : ∀ m < k, ω₀ m = ω₁ m := fun m hm => not_ne_iff.mp (Nat.find_min hex hm)
  have hlen_eq : ∀ m ≤ k, cantorLen hw_rec hw_nper ω₀ m = cantorLen hw_rec hw_nper ω₁ m := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro hmk
      simp only [cantorLen, ih (by omega), hk_eq m (by omega)]
  set L : ℕ := cantorLen hw_rec hw_nper ω₀ k
  have hL_ω₁ : cantorLen hw_rec hw_nper ω₁ k = L := (hlen_eq k (le_refl k)).symm
  have hL1 : 1 ≤ L := le_trans (by omega : 1 ≤ k + 1) (cantorLen_ge_succ hw_rec hw_nper ω₀ k)
  rcases branchJ_spec hw_rec hw_nper _ with ⟨_, _, _, _, t, ht_lt, ht_diff⟩
  have ht0 : t < branchJ0 hw_rec hw_nper L := lt_of_lt_of_le ht_lt (min_le_left _ _)
  have ht1 : t < branchJ1 hw_rec hw_nper L := lt_of_lt_of_le ht_lt (min_le_right _ _)
  let idx : ℕ := L + t
  have h_idx_eq : cantorD hw_rec hw_nper ω₀ idx = cantorD hw_rec hw_nper ω₁ idx :=
    congrFun h_eq idx
  cases hω0 : ω₀ k <;> cases hω1 : ω₁ k
  · exact hk_ne (by rw [hω0, hω1])
  · -- ω₀ k = false, ω₁ k = true
    have hlen0 : cantorLen hw_rec hw_nper ω₀ (k + 1) = branchJ0 hw_rec hw_nper L + L := by
      simp [cantorLen, cantorStep, hω0, L]
    have hlen1 : cantorLen hw_rec hw_nper ω₁ (k + 1) = branchJ1 hw_rec hw_nper L + L := by
      simp [cantorLen, cantorStep, hω1, hL_ω₁]
    have hd0 : cantorD hw_rec hw_nper ω₀ idx = w (branchJ0 hw_rec hw_nper L - 1 - t) := by
      rw [cantorD_eq_rev hw_rec hw_nper ω₀ (k + 1) idx (by rw [hlen0]; dsimp [idx]; omega)]
      rw [hlen0]
      congr 1; dsimp [idx]; omega
    have hd1 : cantorD hw_rec hw_nper ω₁ idx = w (branchJ1 hw_rec hw_nper L - 1 - t) := by
      rw [cantorD_eq_rev hw_rec hw_nper ω₁ (k + 1) idx (by rw [hlen1]; dsimp [idx]; omega)]
      rw [hlen1]
      congr 1; dsimp [idx]; omega
    rw [hd0, hd1] at h_idx_eq
    exact ht_diff h_idx_eq
  · -- ω₀ k = true, ω₁ k = false
    have hlen0 : cantorLen hw_rec hw_nper ω₀ (k + 1) = branchJ1 hw_rec hw_nper L + L := by
      simp [cantorLen, cantorStep, hω0, L]
    have hlen1 : cantorLen hw_rec hw_nper ω₁ (k + 1) = branchJ0 hw_rec hw_nper L + L := by
      simp [cantorLen, cantorStep, hω1, hL_ω₁]
    have hd0 : cantorD hw_rec hw_nper ω₀ idx = w (branchJ1 hw_rec hw_nper L - 1 - t) := by
      rw [cantorD_eq_rev hw_rec hw_nper ω₀ (k + 1) idx (by rw [hlen0]; dsimp [idx]; omega)]
      rw [hlen0]
      congr 1; dsimp [idx]; omega
    have hd1 : cantorD hw_rec hw_nper ω₁ idx = w (branchJ0 hw_rec hw_nper L - 1 - t) := by
      rw [cantorD_eq_rev hw_rec hw_nper ω₁ (k + 1) idx (by rw [hlen1]; dsimp [idx]; omega)]
      rw [hlen1]
      congr 1; dsimp [idx]; omega
    rw [hd0, hd1] at h_idx_eq
    exact ht_diff h_idx_eq.symm
  · exact hk_ne (by rw [hω0, hω1])

/-- Real number in `(0, 1) ∩ Bad` assigned to `ω : ℕ → Bool` by the reversed-prefix Cantor tree. -/
noncomputable def cantorVal {w : ℕ → ℤ} (hw_rec : IsRecurrentSeq w)
    (hw_nper : ¬ UltimatelyPeriodic w) (ω : ℕ → Bool) : ℝ :=
  value (cantorD hw_rec hw_nper ω)

theorem cantorVal_props {w : ℕ → ℤ} {M : ℕ} (hw_rec : IsRecurrentSeq w)
    (hw_nper : ¬ UltimatelyPeriodic w) (hw_alph : Alphabet w M) (ω : ℕ → Bool) :
    0 < cantorVal hw_rec hw_nper ω ∧
      cantorVal hw_rec hw_nper ω < 1 ∧
      ⌊cantorVal hw_rec hw_nper ω⌋ = 0 ∧
      gaussD (cantorVal hw_rec hw_nper ω - (⌊cantorVal hw_rec hw_nper ω⌋ : ℝ)) =
        cantorD hw_rec hw_nper ω ∧
      Alphabet (gaussD (cantorVal hw_rec hw_nper ω - (⌊cantorVal hw_rec hw_nper ω⌋ : ℝ))) M ∧
      IsBadlyApproximable (cantorVal hw_rec hw_nper ω) := by
  have hdω : Alphabet (cantorD hw_rec hw_nper ω) M :=
    cantorD_alphabet hw_rec hw_nper hw_alph ω
  rcases hdω.exists_expansion with ⟨y, hy⟩
  have hval : cantorVal hw_rec hw_nper ω = y 0 := hy.value_eq hdω
  have hpos : 0 < cantorVal hw_rec hw_nper ω := by rw [hval]; exact hy.positive 0
  have hlt1 : cantorVal hw_rec hw_nper ω < 1 := by rw [hval]; exact hy.lt_one hdω 0
  have hfl : ⌊cantorVal hw_rec hw_nper ω⌋ = 0 :=
    Int.floor_eq_iff.mpr ⟨by norm_num; exact hpos.le, by norm_num; exact hlt1⟩
  have hgd : gaussD (cantorVal hw_rec hw_nper ω - (⌊cantorVal hw_rec hw_nper ω⌋ : ℝ)) =
      cantorD hw_rec hw_nper ω := by
    rw [hfl, Int.cast_zero, sub_zero, hval]
    exact (eq_gauss_of_expansion hdω hy).2.symm
  have hbad : IsBadlyApproximable (cantorVal hw_rec hw_nper ω) := by
    refine isBadlyApproximable_of_alphabet hdω ?_
    rw [hfl, Int.cast_zero, sub_zero]
    rfl
  exact ⟨hpos, hlt1, hfl, hgd, hgd ▸ hdω, hbad⟩

theorem cantorVal_injective {w : ℕ → ℤ} {M : ℕ} (hw_rec : IsRecurrentSeq w)
    (hw_nper : ¬ UltimatelyPeriodic w) (hw_alph : Alphabet w M) :
    Function.Injective (cantorVal hw_rec hw_nper) := by
  intro ω₀ ω₁ hval
  have hp0 := cantorVal_props hw_rec hw_nper hw_alph ω₀
  have hp1 := cantorVal_props hw_rec hw_nper hw_alph ω₁
  have hd_eq : cantorD hw_rec hw_nper ω₀ = cantorD hw_rec hw_nper ω₁ := by
    rw [← hp0.2.2.2.1, ← hp1.2.2.2.1, hval]
  exact cantorD_injective hw_rec hw_nper hd_eq

/-! ## Section 3: Uniform Quadratic Simultaneous Approximation Along the Cantor Tree -/

theorem nonquadratic_add_int_iff (α : ℝ) (k : ℤ) :
    Nonquadratic (α + (k : ℝ)) ↔ Nonquadratic α := by
  have hstep : ∀ (x : ℝ) (m : ℤ), Nonquadratic x → Nonquadratic (x + (m : ℝ)) := by
    intro x m hx a b c hpoly
    have hrew : ((a + b * (m : ℚ) + c * (m : ℚ) ^ 2 : ℚ) : ℝ) +
        ((b + 2 * c * (m : ℚ) : ℚ) : ℝ) * x + (c : ℝ) * x ^ 2 = 0 := by
      push_cast; linear_combination hpoly
    rcases hx _ _ _ hrew with ⟨h1, h2, h3⟩
    have hb : b = 0 := by rw [h3] at h2; simpa using h2
    have ha : a = 0 := by rw [h3, hb] at h1; simpa using h1
    exact ⟨ha, hb, h3⟩
  refine ⟨fun h => ?_, fun h => hstep α k h⟩
  have := hstep (α + (k : ℝ)) (-k) h
  simpa [add_assoc] using this

theorem nonquadratic_sub_int_iff (α : ℝ) (k : ℤ) :
    Nonquadratic (α - (k : ℝ)) ↔ Nonquadratic α := by
  simpa [sub_eq_add_neg, Int.cast_neg] using nonquadratic_add_int_iff α (-k)

/-- When `d = gaussD (α - ⌊α⌋)` is itself recurrent (`c = 0`), *every* Cantor branch
`cantorVal hw_rec hw_nper ω` achieves `q² · ‖q α‖ · ‖q β‖ ≤ 1` for infinitely many `q`. -/
theorem cantorVal_quadraticLittlewood_le_one {α : ℝ}
    (hα : IsBadlyApproximable α) (hnonquad : Nonquadratic α)
    (hd_rec : IsRecurrentSeq (gaussD (α - (⌊α⌋ : ℝ)))) :
    ∃ (hd_nper : ¬ UltimatelyPeriodic (gaussD (α - (⌊α⌋ : ℝ)))),
      ∀ ω : ℕ → Bool, ∀ N : ℕ, ∃ q : ℕ, max N 1 ≤ q ∧
        (q : ℝ) ^ 2 * nearestIntDist ((q : ℝ) * α) *
          nearestIntDist ((q : ℝ) * cantorVal hd_rec hd_nper ω) ≤ 1 := by
  set x₀ : ℝ := α - (⌊α⌋ : ℝ)
  set d : ℕ → ℤ := gaussD x₀
  rcases alphabet_gaussD_of_isBadlyApproximable hα with ⟨b, hdb, hx₀_val⟩
  have hx₀_nq : Nonquadratic x₀ := (nonquadratic_sub_int_iff α ⌊α⌋).mpr hnonquad
  have hd_nper : ¬ UltimatelyPeriodic d := by
    rw [← nonquadratic_iff hdb, ← hx₀_val]
    exact hx₀_nq
  refine ⟨hd_nper, fun ω N => ?_⟩
  rcases hdb.exists_expansion with ⟨x, hx⟩
  have hx0_eq : x 0 = x₀ := (hx.value_eq hdb).symm.trans hx₀_val.symm
  have hdω : Alphabet (cantorD hd_rec hd_nper ω) b :=
    cantorD_alphabet hd_rec hd_nper hdb ω
  rcases hdω.exists_expansion with ⟨y, hy⟩
  have hy0_eq : y 0 = cantorVal hd_rec hd_nper ω := (hy.value_eq hdω).symm
  rcases (Filter.tendsto_atTop.mp (Expansion.q_tends hdb 0) ((max N 1 : ℕ) : ℝ)).exists with ⟨K, hK⟩
  let L : ℕ := cantorLen hd_rec hd_nper ω K
  have hKL : K ≤ L := le_trans (Nat.le_succ K) (cantorLen_ge_succ hd_rec hd_nper ω K)
  set qz : ℤ := word d 0 L 0 0
  have hqz_pos : 1 ≤ qz := word_00_one_le_of_one_le (fun i => (hdb i).1) 0 L
  let q : ℕ := qz.toNat
  have hq_cast_z : (q : ℤ) = qz := Int.toNat_of_nonneg (by omega)
  have hq_cast_r : (q : ℝ) = (qz : ℝ) := by exact_mod_cast hq_cast_z
  have hq_ge : max N 1 ≤ q := by
    have h1 : ((max N 1 : ℕ) : ℝ) ≤ (ContinuedFractions.q d 0 K : ℝ) := hK
    have h2 : (ContinuedFractions.q d 0 K : ℝ) = (word d 0 K 0 0 : ℝ) := by
      simp [ContinuedFractions.q, product]
    have h3 : word d 0 K 0 0 ≤ qz := hdb.mono 0 hKL
    have h4 : ((max N 1 : ℕ) : ℝ) ≤ (q : ℝ) := by
      rw [hq_cast_r]
      exact h1.trans (h2.trans_le (by exact_mod_cast h3))
    exact_mod_cast h4
  have hrev : ∀ i < L, cantorD hd_rec hd_nper ω i = d (L - 1 - i) :=
    cantorD_eq_rev hd_rec hd_nper ω K
  have htr := word_rev_eq_transpose hrev
  have h00_ω : word (cantorD hd_rec hd_nper ω) 0 L 0 0 = qz := by
    have h := congrFun (congrFun htr 0) 0
    simpa [qz] using h
  have hdist_α : nearestIntDist ((q : ℝ) * α) ≤ (qz : ℝ)⁻¹ := by
    have hfl : nearestIntDist ((q : ℝ) * α) = nearestIntDist ((q : ℝ) * x₀) := by
      have hα_eq : α = x₀ + (⌊α⌋ : ℝ) := (sub_add_cancel α (⌊α⌋ : ℝ)).symm
      rw [hα_eq, mul_add,
        show (q : ℝ) * (⌊α⌋ : ℝ) = (((q : ℤ) * ⌊α⌋ : ℤ) : ℝ) by push_cast; rfl,
        nearestIntDist_add_int]
    rw [hfl, hq_cast_r, mul_comm]
    have herr := (hx.errors hdb 0 L).1
    have hqc : (ContinuedFractions.q d 0 L : ℝ) = (qz : ℝ) := by
      simp [ContinuedFractions.q, product, qz]
    rw [hx0_eq, hqc] at herr
    exact (nearestIntDist_le_abs_sub_int _ (word d 0 L 1 0)).trans herr
  have hdist_β : nearestIntDist ((q : ℝ) * cantorVal hd_rec hd_nper ω) ≤ (qz : ℝ)⁻¹ := by
    rw [hq_cast_r, ← hy0_eq, mul_comm]
    have herr := (hy.errors hdω 0 L).1
    have hqc : (ContinuedFractions.q (cantorD hd_rec hd_nper ω) 0 L : ℝ) = (qz : ℝ) := by
      simp [ContinuedFractions.q, product, h00_ω]
    rw [hqc, h00_ω] at herr
    exact (nearestIntDist_le_abs_sub_int _ (word (cantorD hd_rec hd_nper ω) 0 L 1 0)).trans herr
  have hqz_pos_r : (0 : ℝ) < (qz : ℝ) := by exact_mod_cast (by omega : 0 < qz)
  refine ⟨q, hq_ge, ?_⟩
  rw [hq_cast_r] at hdist_α hdist_β ⊢
  calc
    (qz : ℝ) ^ 2 * nearestIntDist ((qz : ℝ) * α) *
        nearestIntDist ((qz : ℝ) * cantorVal hd_rec hd_nper ω)
        ≤ (qz : ℝ) ^ 2 * (qz : ℝ)⁻¹ * (qz : ℝ)⁻¹ := by
          have h1 := mul_le_mul_of_nonneg_left hdist_α (sq_nonneg (qz : ℝ))
          exact mul_le_mul h1 hdist_β (nearestIntDist_nonneg _) (by positivity)
    _ = 1 := by field_simp [hqz_pos_r.ne']

/-- General eventually-recurrent bound (`c ≥ 0`): if the shifted tail `w n = d (c + n)` of
`d = gaussD (α - ⌊α⌋)` is recurrent with `Alphabet w M`, *every* Cantor branch
`cantorVal hw_rec hw_nper ω` lies in `Bad_M` and achieves
`q² · ‖q α‖ · ‖q β‖ ≤ 8 · q_c(α)²` for infinitely many `q`. -/
theorem cantorVal_quadraticLittlewood_eventuallyRecurrent {α : ℝ}
    (hα : IsBadlyApproximable α) (hnonquad : Nonquadratic α)
    (c M : ℕ)
    (hw_rec : IsRecurrentSeq (fun n => gaussD (α - (⌊α⌋ : ℝ)) (c + n)))
    (hw_alph : Alphabet (fun n => gaussD (α - (⌊α⌋ : ℝ)) (c + n)) M) :
    ∃ (hw_nper : ¬ UltimatelyPeriodic (fun n => gaussD (α - (⌊α⌋ : ℝ)) (c + n))),
      ∀ ω : ℕ → Bool, ∀ N : ℕ, ∃ q : ℕ, max N 1 ≤ q ∧
        (q : ℝ) ^ 2 * nearestIntDist ((q : ℝ) * α) *
          nearestIntDist ((q : ℝ) * cantorVal hw_rec hw_nper ω) ≤
          8 * ((word (gaussD (α - (⌊α⌋ : ℝ))) 0 c 0 0 : ℝ) ^ 2) := by
  set x₀ : ℝ := α - (⌊α⌋ : ℝ)
  set d : ℕ → ℤ := gaussD x₀
  let w : ℕ → ℤ := fun n => d (c + n)
  rcases alphabet_gaussD_of_isBadlyApproximable hα with ⟨b, hdb, hx₀_val⟩
  have hb1 : 1 ≤ b := by
    have := (hdb 0).1.trans (hdb 0).2; omega
  have hx₀_nq : Nonquadratic x₀ := (nonquadratic_sub_int_iff α ⌊α⌋).mpr hnonquad
  have hd_nper : ¬ UltimatelyPeriodic d := by
    rw [← nonquadratic_iff hdb, ← hx₀_val]
    exact hx₀_nq
  have hw_nper : ¬ UltimatelyPeriodic w := not_ultimatelyPeriodic_shift hd_nper c
  refine ⟨hw_nper, fun ω N => ?_⟩
  rcases hdb.exists_expansion with ⟨x, hx⟩
  have hx0_eq : x 0 = x₀ := (hx.value_eq hdb).symm.trans hx₀_val.symm
  have hdω : Alphabet (cantorD hw_rec hw_nper ω) M :=
    cantorD_alphabet hw_rec hw_nper hw_alph ω
  rcases (Filter.tendsto_atTop.mp (Expansion.q_tends hdb 0) ((max N 1 : ℕ) : ℝ)).exists with ⟨K, hK⟩
  let L : ℕ := cantorLen hw_rec hw_nper ω K
  have hKL : K ≤ L := le_trans (Nat.le_succ K) (cantorLen_ge_succ hw_rec hw_nper ω K)
  let m : ℕ := c + L
  have hKm : K ≤ m := le_trans hKL (Nat.le_add_left L c)
  set qm : ℤ := word d 0 m 0 0
  set qm1 : ℤ := word d 0 m 0 1
  set qc : ℤ := word d 0 c 0 0
  have hqm_pos : 1 ≤ qm := word_00_one_le_of_one_le (fun i => (hdb i).1) 0 m
  have hqm_pos_r : (0 : ℝ) < (qm : ℝ) := by exact_mod_cast (by omega : 0 < qm)
  let q : ℕ := qm.toNat
  have hq_cast_z : (q : ℤ) = qm := Int.toNat_of_nonneg (by omega)
  have hq_cast_r : (q : ℝ) = (qm : ℝ) := by exact_mod_cast hq_cast_z
  have hq_ge : max N 1 ≤ q := by
    have h1 : ((max N 1 : ℕ) : ℝ) ≤ (ContinuedFractions.q d 0 K : ℝ) := hK
    have h2 : (ContinuedFractions.q d 0 K : ℝ) = (word d 0 K 0 0 : ℝ) := by
      simp [ContinuedFractions.q, product]
    have h3 : word d 0 K 0 0 ≤ qm := hdb.mono 0 hKm
    have h4 : ((max N 1 : ℕ) : ℝ) ≤ (q : ℝ) := by
      rw [hq_cast_r]
      exact h1.trans (h2.trans_le (by exact_mod_cast h3))
    exact_mod_cast h4
  -- Reversed full prefix d_rev of length m = c + L
  let d_rev : ℕ → ℤ := fun i => if i < m then d (m - 1 - i) else 1
  have hd_rev_alph : Alphabet d_rev b := by
    intro i
    dsimp [d_rev]
    split_ifs
    · exact hdb _
    · exact ⟨le_refl 1, by exact_mod_cast hb1⟩
  have hrev_m : ∀ i < m, d_rev i = d (m - 1 - i) := fun i hi => by simp [d_rev, hi]
  have hcenter_rev : (center d_rev 0 m : ℝ) = (qm1 : ℝ) / (qm : ℝ) :=
    center_rev_eq_ratio hrev_m
  have hprefix_eq : ∀ i < L, cantorD hw_rec hw_nper ω i = d_rev i := by
    intro i hi
    have him : i < m := by dsimp [m]; omega
    rw [cantorD_eq_rev hw_rec hw_nper ω K i hi]
    simp only [d_rev, him, ↓reduceIte]
    dsimp [w, m]
    congr 1; omega
  set Q : ℤ := word (cantorD hw_rec hw_nper ω) 0 L 0 0
  have hQ_pos : 1 ≤ Q := word_00_one_le_of_one_le (fun i => (hdω i).1) 0 L
  have hQ_pos_r : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  have hQ_eq_tail : Q = word d c L 0 0 := by
    have hrev_w : ∀ i < L, cantorD hw_rec hw_nper ω i = w (L - 1 - i) :=
      cantorD_eq_rev hw_rec hw_nper ω K
    have htr_w := word_rev_eq_transpose hrev_w
    have h00_w : Q = word w 0 L 0 0 := by
      have h := congrFun (congrFun htr_w 0) 0
      simpa [Q] using h
    have hw_shift : word w 0 L = word d c L :=
      word_congr (fun t _ => by dsimp [w]; rw [zero_add])
    rw [h00_w, hw_shift]
  have hqm_le_2qcQ : (qm : ℝ) ≤ 2 * (qc : ℝ) * (Q : ℝ) := by
    have hsub := word_00_add_le_two_mul hdb 0 c L
    rw [zero_add, ← hQ_eq_tail] at hsub
    exact_mod_cast hsub
  have hclose_β : |cantorVal hw_rec hw_nper ω - (qm1 : ℝ) / (qm : ℝ)| ≤ 2 / ((Q : ℝ) ^ 2) := by
    rw [← hcenter_rev]
    exact abs_value_sub_center_le_of_prefix_eq hdω hd_rev_alph (Nat.le_add_left L c) hprefix_eq
  have hdist_β : nearestIntDist ((qm : ℝ) * cantorVal hw_rec hw_nper ω) ≤
      2 * (qm : ℝ) / ((Q : ℝ) ^ 2) := by
    calc
      nearestIntDist ((qm : ℝ) * cantorVal hw_rec hw_nper ω)
          ≤ |(qm : ℝ) * cantorVal hw_rec hw_nper ω - (qm1 : ℝ)| :=
            nearestIntDist_le_abs_sub_int _ qm1
      _ = (qm : ℝ) * |cantorVal hw_rec hw_nper ω - (qm1 : ℝ) / (qm : ℝ)| := by
          have hid : (qm : ℝ) * cantorVal hw_rec hw_nper ω - (qm1 : ℝ) =
              (qm : ℝ) * (cantorVal hw_rec hw_nper ω - (qm1 : ℝ) / (qm : ℝ)) := by
            field_simp [hqm_pos_r.ne']
          rw [hid, abs_mul, abs_of_pos hqm_pos_r]
      _ ≤ (qm : ℝ) * (2 / ((Q : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left hclose_β hqm_pos_r.le
      _ = 2 * (qm : ℝ) / ((Q : ℝ) ^ 2) := by ring
  have hdist_α : nearestIntDist ((qm : ℝ) * α) ≤ (qm : ℝ)⁻¹ := by
    have hfl : nearestIntDist ((qm : ℝ) * α) = nearestIntDist ((qm : ℝ) * x₀) := by
      rw [← hq_cast_r]
      have hα_eq : α = x₀ + (⌊α⌋ : ℝ) := (sub_add_cancel α (⌊α⌋ : ℝ)).symm
      rw [hα_eq, mul_add,
        show (q : ℝ) * (⌊α⌋ : ℝ) = (((q : ℤ) * ⌊α⌋ : ℤ) : ℝ) by push_cast; rfl,
        nearestIntDist_add_int]
    rw [hfl, mul_comm]
    have herr := (hx.errors hdb 0 m).1
    have hqc_m : (ContinuedFractions.q d 0 m : ℝ) = (qm : ℝ) := by
      simp [ContinuedFractions.q, product, qm]
    rw [hx0_eq, hqc_m] at herr
    exact (nearestIntDist_le_abs_sub_int _ (word d 0 m 1 0)).trans herr
  refine ⟨q, hq_ge, ?_⟩
  rw [hq_cast_r]
  have hqm_sq_le : (qm : ℝ) ^ 2 ≤ 4 * ((qc : ℝ) ^ 2) * ((Q : ℝ) ^ 2) := by
    have h1 := mul_le_mul hqm_le_2qcQ hqm_le_2qcQ hqm_pos_r.le
      (by
        have hqc_nn : (0 : ℝ) ≤ (qc : ℝ) := by exact_mod_cast hdb.nonneg 0 c 0 0
        positivity)
    calc
      (qm : ℝ) ^ 2 = (qm : ℝ) * (qm : ℝ) := sq (qm : ℝ)
      _ ≤ (2 * (qc : ℝ) * (Q : ℝ)) * (2 * (qc : ℝ) * (Q : ℝ)) := h1
      _ = 4 * ((qc : ℝ) ^ 2) * ((Q : ℝ) ^ 2) := by ring
  calc
    (qm : ℝ) ^ 2 * nearestIntDist ((qm : ℝ) * α) *
        nearestIntDist ((qm : ℝ) * cantorVal hw_rec hw_nper ω)
        ≤ (qm : ℝ) ^ 2 * (qm : ℝ)⁻¹ * (2 * (qm : ℝ) / ((Q : ℝ) ^ 2)) := by
          have h1 := mul_le_mul_of_nonneg_left hdist_α (sq_nonneg (qm : ℝ))
          exact mul_le_mul h1 hdist_β (nearestIntDist_nonneg _) (by positivity)
    _ = 2 * ((qm : ℝ) ^ 2) / ((Q : ℝ) ^ 2) := by
          field_simp [hqm_pos_r.ne', (sq_pos_of_pos hQ_pos_r).ne']
    _ ≤ 2 * (4 * ((qc : ℝ) ^ 2) * ((Q : ℝ) ^ 2)) / ((Q : ℝ) ^ 2) := by
          refine div_le_div_of_nonneg_right ?_ (sq_nonneg (Q : ℝ))
          exact mul_le_mul_of_nonneg_left hqm_sq_le zero_le_two
    _ = 8 * ((qc : ℝ) ^ 2) := by
          field_simp [(sq_pos_of_pos hQ_pos_r).ne']
          ring

/-! ## Section 4: Continuum-Many Independent Non-Homographic Witnesses -/

/-- For irrational `α`, the set of reals `β` that are either `ℚ`-linearly dependent with `{1, α}`
or lie in the rational-homography orbit `PGL₂(ℚ) · α` is countable. -/
theorem countable_dependent_or_homography {α : ℝ} (hα : Irrational α) :
    {β : ℝ | ¬ LinearIndependent ℚ (![1, α, β] : Fin 3 → ℝ) ∨
      IsRationalHomographyOf α β}.Countable := by
  let E₁ : Set ℝ := Set.range (fun p : ℚ × ℚ => (p.1 : ℝ) + (p.2 : ℝ) * α)
  let E₂ : Set ℝ := Set.range (fun p : (ℚ × ℚ) × (ℚ × ℚ) =>
    ((p.1.1 : ℝ) * α + (p.1.2 : ℝ)) / ((p.2.1 : ℝ) * α + (p.2.2 : ℝ)))
  have hE : (E₁ ∪ E₂).Countable := (Set.countable_range _).union (Set.countable_range _)
  refine hE.mono fun β hβ => ?_
  rcases hβ with hdep | hhom
  · left
    rw [Fintype.linearIndependent_iff] at hdep
    push Not at hdep
    rcases hdep with ⟨g, hsum, i, hgi⟩
    have hv0 : (![1, α, β] : Fin 3 → ℝ) 0 = 1 := rfl
    have hv1 : (![1, α, β] : Fin 3 → ℝ) 1 = α := rfl
    have hv2 : (![1, α, β] : Fin 3 → ℝ) 2 = β := rfl
    rw [Fin.sum_univ_three, hv0, hv1, hv2] at hsum
    simp only [Rat.smul_def] at hsum
    have hg2 : g 2 ≠ 0 := by
      intro hg20
      rw [hg20, Rat.cast_zero, zero_mul, add_zero] at hsum
      by_cases hg10 : g 1 = 0
      · rw [hg10, Rat.cast_zero, zero_mul, add_zero, mul_one] at hsum
        have hg00 : g 0 = 0 := by exact_mod_cast hsum
        fin_cases i
        · exact hgi hg00
        · exact hgi hg10
        · exact hgi hg20
      · apply hα
        refine ⟨-g 0 / g 1, ?_⟩
        have hg1r : (g 1 : ℝ) ≠ 0 := by exact_mod_cast hg10
        push_cast
        rw [div_eq_iff hg1r]
        linarith
    refine ⟨(-g 0 / g 2, -g 1 / g 2), ?_⟩
    have hg2r : (g 2 : ℝ) ≠ 0 := by exact_mod_cast hg2
    dsimp
    push_cast
    field_simp [hg2r]
    linarith
  · right
    rcases hhom with ⟨A, B, C, D, _, _, rfl⟩
    exact ⟨((A, B), (C, D)), rfl⟩

/-- **(Continuum-Cardinality Affirmative Resolution of Adamczewski–Bugeaud
Question 2 for Eventually-Recurrent Non-Quadratic Numbers in `Bad`)**:
For every non-quadratic `α ∈ Bad` whose canonical continued fraction `d = gaussD (α - ⌊α⌋)` is
recurrent from index `c ≥ 0` onward with tail bound `M` (`Alphabet (fun n => d (c + n)) M`),
the set of witnesses `β ∈ (0, 1) ∩ Bad` satisfying:
- partial-quotient bound `Alphabet (gaussD (β - ⌊β⌋)) M`,
- `ℚ`-linear independence `LinearIndependent ℚ ![1, α, β]`,
- non-homography `¬ IsRationalHomographyOf α β`, and
- explicit quadratic-rate simultaneous approximation
  `∀ N, ∃ q ≥ max N 1, q² · ‖q α‖ · ‖q β‖ ≤ 8 · q_c(α)²` (hence `QuadraticLittlewoodBounded α β`)
has exact cardinality **`Cardinal.continuum`**. -/
theorem question2_eventuallyRecurrent_continuum {α : ℝ}
    (hα : IsBadlyApproximable α) (hnonquad : Nonquadratic α)
    (c M : ℕ)
    (hw_rec : IsRecurrentSeq (fun n => gaussD (α - (⌊α⌋ : ℝ)) (c + n)))
    (hw_alph : Alphabet (fun n => gaussD (α - (⌊α⌋ : ℝ)) (c + n)) M) :
    #{β : ℝ | 0 < β ∧ β < 1 ∧ IsBadlyApproximable β ∧
      Alphabet (gaussD (β - (⌊β⌋ : ℝ))) M ∧
      LinearIndependent ℚ (![1, α, β] : Fin 3 → ℝ) ∧
      ¬ IsRationalHomographyOf α β ∧
      QuadraticLittlewoodBounded α β ∧
      (∀ N : ℕ, ∃ q : ℕ, max N 1 ≤ q ∧
        (q : ℝ) ^ 2 * nearestIntDist ((q : ℝ) * α) * nearestIntDist ((q : ℝ) * β) ≤
          8 * ((word (gaussD (α - (⌊α⌋ : ℝ))) 0 c 0 0 : ℝ) ^ 2))} = continuum := by
  rcases cantorVal_quadraticLittlewood_eventuallyRecurrent hα hnonquad c M hw_rec hw_alph
    with ⟨hw_nper, hbound⟩
  let f : (ℕ → Bool) → ℝ := cantorVal hw_rec hw_nper
  have hf_inj : Function.Injective f := cantorVal_injective hw_rec hw_nper hw_alph
  let E : Set ℝ := {β : ℝ | ¬ LinearIndependent ℚ (![1, α, β] : Fin 3 → ℝ) ∨
    IsRationalHomographyOf α β}
  have hE : E.Countable := countable_dependent_or_homography hα.irrational
  set W : Set ℝ := {β : ℝ | 0 < β ∧ β < 1 ∧ IsBadlyApproximable β ∧
    Alphabet (gaussD (β - (⌊β⌋ : ℝ))) M ∧
    LinearIndependent ℚ (![1, α, β] : Fin 3 → ℝ) ∧
    ¬ IsRationalHomographyOf α β ∧
    QuadraticLittlewoodBounded α β ∧
    (∀ N : ℕ, ∃ q : ℕ, max N 1 ≤ q ∧
      (q : ℝ) ^ 2 * nearestIntDist ((q : ℝ) * α) * nearestIntDist ((q : ℝ) * β) ≤
        8 * ((word (gaussD (α - (⌊α⌋ : ℝ))) 0 c 0 0 : ℝ) ^ 2))}
  have hsub : Set.range f \ E ⊆ W := by
    rintro β ⟨⟨ω, rfl⟩, hnotE⟩
    have hp := cantorVal_props hw_rec hw_nper hw_alph ω
    have hli : LinearIndependent ℚ (![1, α, f ω] : Fin 3 → ℝ) := by
      by_contra hdep
      exact hnotE (Or.inl hdep)
    have hnhom : ¬ IsRationalHomographyOf α (f ω) := fun hhom => hnotE (Or.inr hhom)
    exact ⟨hp.1, hp.2.1, hp.2.2.2.2.2, hp.2.2.2.2.1, hli, hnhom,
      ⟨_, hbound ω⟩, hbound ω⟩
  refine le_antisymm (mk_real ▸ mk_set_le W) ?_
  have hrange : #(Set.range f) = continuum := by
    have h1 := Cardinal.mk_range_eq_of_injective hf_inj
    simp only [Cardinal.lift_id, Cardinal.mk_arrow, Cardinal.mk_nat, Cardinal.mk_bool,
      Cardinal.two_power_aleph0] at h1
    exact h1
  by_contra hlt
  push Not at hlt
  have hdiff_lt : #(↑(Set.range f \ E)) < continuum :=
    lt_of_le_of_lt (mk_le_mk_of_subset hsub) hlt
  have hE_lt : #E < continuum := (hE.le_aleph0).trans_lt aleph0_lt_continuum
  have hunion : Set.range f ⊆ (Set.range f \ E) ∪ E := fun x hx => by
    by_cases hxE : x ∈ E
    · exact Or.inr hxE
    · exact Or.inl ⟨hx, hxE⟩
  have hle_add : continuum ≤ #(↑(Set.range f \ E)) + #E := by
    rw [← hrange]
    exact (mk_le_mk_of_subset hunion).trans (mk_union_le _ _)
  have hadd_lt : #(↑(Set.range f \ E)) + #E < continuum :=
    Cardinal.add_lt_of_lt aleph0_lt_continuum.le hdiff_lt hE_lt
  exact not_lt_of_ge hle_add hadd_lt

/-- Clean affirmative resolution of Adamczewski–Bugeaud (2006) Question 2 on all non-quadratic
eventually-recurrent numbers in `Bad` (with continuum-many non-homographic witnesses). -/
theorem question2_affirmative_of_eventuallyRecurrentCF {α : ℝ}
    (hα : IsBadlyApproximable α) (hnonquad : Nonquadratic α)
    (hrec : IsEventuallyRecurrentCF α) :
    #{β : ℝ | IsBadlyApproximable β ∧
      LinearIndependent ℚ (![1, α, β] : Fin 3 → ℝ) ∧
      ¬ IsRationalHomographyOf α β ∧
      QuadraticLittlewoodBounded α β} = continuum := by
  rcases hrec with ⟨c, hw_rec⟩
  rcases alphabet_gaussD_of_isBadlyApproximable hα with ⟨b, hdb, _⟩
  have hw_alph : Alphabet (fun n => gaussD (α - (⌊α⌋ : ℝ)) (c + n)) b := fun n => hdb (c + n)
  have hcard := question2_eventuallyRecurrent_continuum hα hnonquad c b hw_rec hw_alph
  refine le_antisymm (mk_real ▸ mk_set_le _) ?_
  rw [← hcard]
  refine mk_le_mk_of_subset ?_
  rintro β ⟨_, _, hbad, _, hli, hnhom, hql, _⟩
  exact ⟨hbad, hli, hnhom, hql⟩

end TruthMines.QuadraticLittlewood
