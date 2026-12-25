module

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Nat.Log
public import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring

/-!
# Definitions and Claims for the Polynomial Collatz Map over `𝔽_p[X]`

Defines `collatzStep`, `IsPeriodic`, `IsPreperiodic`, `HasStoppingTime`, `stoppingTime`,
`witnessPoly`, `witnessPolyOfDeg`, and all 8 headline claims for Alon, Behajaina, and Paran
(2024, Question 4.3).
-/

@[expose] public section

namespace TruthMines.Results.PolynomialCollatz

open Polynomial

/-- The Behajaina–Paran polynomial Collatz map on `(ZMod p)[X]`:
divide by `X` when `f.coeff 0 = 0`, and send `f` to `(X + 1) * f - C (f.coeff 0)` otherwise. -/
noncomputable def collatzStep {p : ℕ} [Fact (Nat.Prime p)] (f : (ZMod p)[X]) : (ZMod p)[X] :=
  if f.coeff 0 = 0 then f / X else (X + 1) * f - C (f.coeff 0)

/-- A polynomial `f ∈ (ZMod p)[X]` is periodic under `collatzStep` if `T^n(f) = f` for some `n ≥ 1`. -/
def IsPeriodic {p : ℕ} [Fact (Nat.Prime p)] (f : (ZMod p)[X]) : Prop :=
  ∃ n ≥ 1, collatzStep^[n] f = f

/-- A polynomial `f ∈ (ZMod p)[X]` is pre-periodic (eventually periodic) under `collatzStep` if
some iterate `T^k(f)` is periodic. -/
def IsPreperiodic {p : ℕ} [Fact (Nat.Prime p)] (f : (ZMod p)[X]) : Prop :=
  ∃ k, IsPeriodic (collatzStep^[k] f)

/-- `HasStoppingTime f k` means `k` is the minimal `m ≥ 0` such that `T^m(f)` is `T`-periodic. -/
def HasStoppingTime {p : ℕ} [Fact (Nat.Prime p)] (f : (ZMod p)[X]) (k : ℕ) : Prop :=
  IsPeriodic (collatzStep^[k] f) ∧ ∀ j < k, ¬ IsPeriodic (collatzStep^[j] f)

/-- Parity-adjusted degree potential: `deg(f) - 1` when `f(0) = 0`, and `deg(f)` when `f(0) ≠ 0`. -/
def degPotential {R : Type*} [Semiring R] [DecidableEq R] (f : R[X]) : ℕ :=
  if f.coeff 0 = 0 then f.natDegree - 1 else f.natDegree

/-- Every polynomial over `𝔽_p` is pre-periodic under `collatzStep` (used by `stoppingTime`). -/
theorem isPreperiodic_proof {p : ℕ} [Fact (Nat.Prime p)] (f : (ZMod p)[X]) :
    IsPreperiodic f := by
  have hzero : ∀ g : (ZMod p)[X], g.coeff 0 = 0 → X * g.divX = g := fun g hg => by
    have h := X_mul_divX_add g
    simpa [hg] using h
  have hdivX : ∀ g : (ZMod p)[X], g.coeff 0 = 0 → collatzStep g = g.divX := fun g hg => by
    simp only [collatzStep, hg, ↓reduceIte]
    nth_rw 1 [← hzero g hg]
    exact mul_div_cancel_left₀ g.divX X_ne_zero
  have hodd : ∀ g : (ZMod p)[X], (X + 1) * g - C (g.coeff 0) = X * (g + g.divX) := fun g => by
    have h := X_mul_divX_add g
    calc
      (X + 1) * g - C (g.coeff 0) = X * g + g - C (g.coeff 0) := by ring
      _ = X * g + (X * g.divX + C (g.coeff 0)) - C (g.coeff 0) := by nth_rw 2 [← h]
      _ = X * (g + g.divX) := by ring
  have hodd_c0 : ∀ g : (ZMod p)[X], g.coeff 0 ≠ 0 → (collatzStep g).coeff 0 = 0 := fun g hg => by
    simp only [collatzStep, hg, ↓reduceIte, hodd]
    simp
  have hodd_deg : ∀ g : (ZMod p)[X], g.coeff 0 ≠ 0 → (collatzStep g).natDegree = g.natDegree + 1 := by
    intro g hg
    have hgz : g ≠ 0 := fun h0 => hg (by simp [h0])
    simp only [collatzStep, hg, ↓reduceIte]
    have hdegX1 : (X + 1 : (ZMod p)[X]).natDegree = 1 := by simp
    have hlead : (X + 1 : (ZMod p)[X]) ≠ 0 := by
      intro h
      rw [h, natDegree_zero] at hdegX1
      omega
    have hdeg1 : ((X + 1) * g).natDegree = g.natDegree + 1 := by
      rw [natDegree_mul hlead hgz, hdegX1, add_comm]
    have hdegC : (C (g.coeff 0)).natDegree < ((X + 1) * g).natDegree := by
      rw [hdeg1, natDegree_C]
      exact Nat.succ_pos _
    rw [sub_eq_add_neg, natDegree_add_eq_left_of_natDegree_lt (by simpa using hdegC), hdeg1]
  have hstep_ne : ∀ g : (ZMod p)[X], g ≠ 0 → collatzStep g ≠ 0 := by
    intro g hg
    by_cases hc : g.coeff 0 = 0
    · intro h0
      have hmul : X * collatzStep g = g := by rw [hdivX g hc, hzero g hc]
      rw [h0, mul_zero] at hmul
      exact hg hmul.symm
    · intro h0
      have hdeg := hodd_deg g hc
      rw [h0, natDegree_zero] at hdeg
      omega
  have hiter_ne : ∀ g : (ZMod p)[X], g ≠ 0 → ∀ k, collatzStep^[k] g ≠ 0 := by
    intro g hg k
    induction k with
    | zero => simpa using hg
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact hstep_ne _ ih
  have hpot_step : ∀ g : (ZMod p)[X], g ≠ 0 → degPotential (collatzStep g) ≤ degPotential g := by
    intro g hg
    by_cases hc : g.coeff 0 = 0
    · have hdeg_pos : 1 ≤ g.natDegree := by
        by_contra hlt
        have hd0 : g.natDegree = 0 := by omega
        rw [eq_C_of_natDegree_eq_zero hd0, hc, map_zero] at hg
        exact hg rfl
      have hdiv_deg : (collatzStep g).natDegree = g.natDegree - 1 := by
        rw [hdivX g hc, natDegree_divX_eq_natDegree_tsub_one]
      unfold degPotential
      simp only [hc, ↓reduceIte, hdiv_deg]
      split_ifs <;> omega
    · have hc' := hodd_c0 g hc
      have hdeg' := hodd_deg g hc
      unfold degPotential
      simp [hc, hc', hdeg']
  have hpot_iter : ∀ g : (ZMod p)[X], g ≠ 0 → ∀ k, degPotential (collatzStep^[k] g) ≤ degPotential g := by
    intro g hg k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact (hpot_step _ (hiter_ne g hg k)).trans ih
  have hdeg_iter : ∀ k, (collatzStep^[k] f).natDegree ≤ f.natDegree + 1 := by
    intro k
    by_cases hf : f = 0
    · subst hf
      have hz : ∀ m, collatzStep^[m] (0 : (ZMod p)[X]) = 0 := by
        intro m
        induction m with
        | zero => rfl
        | succ m ih => simp [Function.iterate_succ_apply', ih, collatzStep]
      simp [hz k]
    · have h1 : (collatzStep^[k] f).natDegree ≤ degPotential (collatzStep^[k] f) + 1 := by
        unfold degPotential; split_ifs <;> omega
      have h2 := hpot_iter f hf k
      have h3 : degPotential f ≤ f.natDegree := by
        unfold degPotential; split_ifs <;> omega
      omega
  let D := f.natDegree + 1
  let emb : {g : (ZMod p)[X] // g.natDegree ≤ D} → (Fin (D + 1) → ZMod p) :=
    fun g i => g.1.coeff i.1
  have hemb : Function.Injective emb := by
    intro g₁ g₂ h
    apply Subtype.ext
    ext n
    by_cases hn : n ≤ D
    · exact congrFun h ⟨n, Nat.lt_succ_of_le hn⟩
    · have h1 : g₁.1.coeff n = 0 := coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt g₁.2 (by omega))
      have h2 : g₂.1.coeff n = 0 := coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt g₂.2 (by omega))
      rw [h1, h2]
  have : Finite {g : (ZMod p)[X] // g.natDegree ≤ D} := Finite.of_injective emb hemb
  let seq : ℕ → {g : (ZMod p)[X] // g.natDegree ≤ D} :=
    fun k => ⟨collatzStep^[k] f, hdeg_iter k⟩
  obtain ⟨i, j, hij, hseq⟩ := Finite.exists_ne_map_eq_of_infinite seq
  have hval : collatzStep^[i] f = collatzStep^[j] f := congrArg Subtype.val hseq
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · refine ⟨i, j - i, by omega, ?_⟩
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hlt), hval.symm]
  · exact absurd rfl hij
  · refine ⟨j, i - j, by omega, ?_⟩
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hgt), hval]

/-- The stopping time of `f ∈ (ZMod p)[X]` under `collatzStep`:
the minimal `k ≥ 0` such that `T^k(f)` is `T`-periodic (Alon–Behajaina–Paran 2024, §4). -/
noncomputable def stoppingTime {p : ℕ} [Fact (Nat.Prime p)] (f : (ZMod p)[X]) : ℕ :=
  letI := Classical.decPred (fun k => IsPeriodic (collatzStep^[k] f))
  Nat.find (isPreperiodic_proof f)

/-- Explicit monic polynomial family `f_{p, s}(X) = ∑_{i < p^(s - 1)} X^i + X^(2 p^(s - 1) - 1)`
in `(ZMod p)[X]` of degree `2 p^(s - 1) - 1`. -/
noncomputable def witnessPoly (p s : ℕ) : (ZMod p)[X] :=
  (∑ i ∈ Finset.range (p ^ (s - 1)), X ^ i) + X ^ (2 * p ^ (s - 1) - 1)

/-- Explicit monic polynomial of arbitrary degree `d ≥ 1` in `(ZMod p)[X]`, obtained by shifting
`witnessPoly p s` with `s = ⌊log_p ⌊(d + 1) / 2⌋⌋ + 1`. -/
noncomputable def witnessPolyOfDeg (p d : ℕ) : (ZMod p)[X] :=
  let s := Nat.log p ((d + 1) / 2) + 1
  X ^ (d - (2 * p ^ (s - 1) - 1)) * witnessPoly p s

/-! ## Claims -/

/-- Every polynomial over `𝔽_p` is pre-periodic under `collatzStep`. -/
def Claim.isPreperiodic : Prop :=
  ∀ {p : ℕ} [Fact (Nat.Prime p)] (f : (ZMod p)[X]), IsPreperiodic f

/-- `stoppingTime f` satisfies `HasStoppingTime f (stoppingTime f)`. -/
def Claim.hasStoppingTime_stoppingTime : Prop :=
  ∀ {p : ℕ} [Fact (Nat.Prime p)] (f : (ZMod p)[X]), HasStoppingTime f (stoppingTime f)

/-- Power-law stopping-time lower bound `(2 * p)^s - 2 ≤ stoppingTime (witnessPoly p s)` for every
odd prime `p ≥ 3` and every `s ≥ 1`. -/
def Claim.stoppingTime_witnessPoly_ge : Prop :=
  ∀ {p : ℕ} [Fact (Nat.Prime p)], p ≠ 2 → ∀ {s : ℕ}, 1 ≤ s →
    (2 * p) ^ s - 2 ≤ stoppingTime (witnessPoly p s)

/-- Stopping-time lower bound for the degree-`d` shifted witness family `witnessPolyOfDeg p d`. -/
def Claim.stoppingTime_witnessPolyOfDeg_ge : Prop :=
  ∀ {p : ℕ} [Fact (Nat.Prime p)], p ≠ 2 → ∀ (d : ℕ),
    let k := Nat.log p ((d + 1) / 2)
    (2 * p) ^ (k + 1) - 2 + (d - (2 * p ^ k - 1)) ≤ stoppingTime (witnessPolyOfDeg p d)

/-- Superlinear growth of maximal Collatz stopping times over `𝔽_p[X]` for every odd prime `p ≥ 3`. -/
def Claim.eventually_stoppingTime_gt_linear : Prop :=
  ∀ {p : ℕ} [Fact (Nat.Prime p)], p ≠ 2 → ∀ (M : ℕ),
    ∃ D₀ : ℕ, ∀ d ≥ D₀, ∃ g : (ZMod p)[X],
      g.Monic ∧ g.natDegree = d ∧ M * d < stoppingTime g

/-- Exact closed-form orbit and stopping time `6^s - 2` over `𝔽_3[X]` for every `s ≥ 1`. -/
def Claim.stoppingTime_witnessPoly_three_eq : Prop :=
  ∀ [Fact (Nat.Prime 3)] {s : ℕ}, 1 ≤ s →
    collatzStep^[6 ^ s - 3] (witnessPoly 3 s) = (X ^ 2 : (ZMod 3)[X]) ∧
      collatzStep^[6 ^ s - 2] (witnessPoly 3 s) = (X : (ZMod 3)[X]) ∧
      HasStoppingTime (witnessPoly 3 s) (6 ^ s - 2) ∧
      stoppingTime (witnessPoly 3 s) = 6 ^ s - 2

/-- Integer-polynomial separation above `O(d^{3/2})` over `𝔽_3[X]`. -/
def Claim.eventually_three_stoppingTime_sq_gt_cube : Prop :=
  ∀ [Fact (Nat.Prime 3)] (M : ℕ),
    ∃ D₀ : ℕ, ∀ d ≥ D₀, ∃ g : (ZMod 3)[X],
      g.Monic ∧ g.natDegree = d ∧ M * d ^ 3 < (stoppingTime g) ^ 2

/-- Qualitative exponent separation between `𝔽_2[X]` (`O(d^{3/2})`) and `𝔽_3[X]`. -/
def Claim.eventually_three_stoppingTime_gt_three_halves : Prop :=
  ∀ [Fact (Nat.Prime 3)] (C : ℝ),
    ∃ D₀ : ℕ, ∀ d ≥ D₀, ∃ g : (ZMod 3)[X],
      g.Monic ∧ g.natDegree = d ∧
        C * (d : ℝ) ^ ((3 : ℝ) / 2) < (stoppingTime g : ℝ)

end TruthMines.Results.PolynomialCollatz
