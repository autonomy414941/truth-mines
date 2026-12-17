import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring

/-!
# Polynomial Collatz Map over `𝔽_p[X]` and Stopping Time

This file formalizes the polynomial Collatz map $T : \mathbb{F}_p[x] \to \mathbb{F}_p[x]$ studied by
Behajaina and Paran (*Finite Fields Appl.* 91 (2023) 102265; *Discrete Math.* 348 (2025) 114273)
and Alon, Behajaina, and Paran (*Finite Fields Appl.* 99 (2024) 102473, Section 4, Question 4.3):

$$T(f) = \begin{cases} f / x & \text{if } f(0) = 0, \\ (x + 1) f - f(0) & \text{if } f(0) \neq 0. \end{cases}$$

We prove the monotonicity of the parity-adjusted degree potential
$\Phi_{\deg}(f) = \deg(f) - \mathbf{1}_{f(0)=0}$ along every nonzero step, establish unconditional
pre-periodicity of every polynomial $f \in \mathbb{F}_p[x]$, and develop the exact `HasStoppingTime`
and `stoppingTime` interface together with the $x^r$-shift stopping-time identity.
-/

namespace TruthMines.PolynomialCollatz

open Polynomial

/-- The Behajaina–Paran polynomial Collatz map on `(ZMod p)[X]`:
divide by `X` when `f.coeff 0 = 0`, and send `f` to `(X + 1) * f - C (f.coeff 0)` otherwise. -/
noncomputable def collatzStep {p : ℕ} [Fact (Nat.Prime p)] (f : (ZMod p)[X]) : (ZMod p)[X] :=
  if f.coeff 0 = 0 then f / X else (X + 1) * f - C (f.coeff 0)

theorem collatzStep_of_coeff_zero {p : ℕ} [Fact (Nat.Prime p)] {f : (ZMod p)[X]}
    (h : f.coeff 0 = 0) : collatzStep f = f / X := by
  simp [collatzStep, h]

theorem collatzStep_of_coeff_ne_zero {p : ℕ} [Fact (Nat.Prime p)] {f : (ZMod p)[X]}
    (h : f.coeff 0 ≠ 0) : collatzStep f = (X + 1) * f - C (f.coeff 0) := by
  simp [collatzStep, h]

theorem X_mul_of_coeff_zero {R : Type*} [Semiring R] {f : R[X]} (hf : f.coeff 0 = 0) :
    X * f.divX = f := by
  have h := X_mul_divX_add f
  simpa [hf] using h

theorem collatzStep_eq_divX {p : ℕ} [Fact (Nat.Prime p)] {f : (ZMod p)[X]}
    (hf : f.coeff 0 = 0) : collatzStep f = f.divX := by
  rw [collatzStep_of_coeff_zero hf]
  nth_rw 1 [← X_mul_of_coeff_zero hf]
  exact mul_div_cancel_left₀ f.divX X_ne_zero

theorem X_mul_collatzStep_of_coeff_zero {p : ℕ} [Fact (Nat.Prime p)] {f : (ZMod p)[X]}
    (hf : f.coeff 0 = 0) : X * collatzStep f = f := by
  rw [collatzStep_eq_divX hf, X_mul_of_coeff_zero hf]

@[simp]
theorem collatzStep_zero {p : ℕ} [Fact (Nat.Prime p)] :
    collatzStep (0 : (ZMod p)[X]) = 0 := by
  simp [collatzStep]

@[simp]
theorem collatzStep_X_mul {p : ℕ} [Fact (Nat.Prime p)] (g : (ZMod p)[X]) :
    collatzStep (X * g) = g := by
  have h0 : (X * g).coeff 0 = 0 := by simp
  rw [collatzStep_of_coeff_zero h0]
  exact mul_div_cancel_left₀ g X_ne_zero

theorem collatzStep_iterate_X_pow_mul {p : ℕ} [Fact (Nat.Prime p)] (r : ℕ) (g : (ZMod p)[X]) :
    collatzStep^[r] (X ^ r * g) = g := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hpow : X ^ (r + 1) * g = X * (X ^ r * g) := by ring
    rw [Function.iterate_succ_apply, hpow, collatzStep_X_mul, ih]

theorem collatzStep_iterate_X_pow_mul_le {p : ℕ} [Fact (Nat.Prime p)] {i r : ℕ} (hir : i ≤ r)
    (g : (ZMod p)[X]) :
    collatzStep^[i] (X ^ r * g) = X ^ (r - i) * g := by
  have hpow : X ^ r * g = X ^ i * (X ^ (r - i) * g) := by
    rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hir]
  rw [hpow, collatzStep_iterate_X_pow_mul]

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

theorem IsPeriodic.step {p : ℕ} [Fact (Nat.Prime p)] {f : (ZMod p)[X]} (h : IsPeriodic f) :
    IsPeriodic (collatzStep f) := by
  rcases h with ⟨n, hn, hfn⟩
  refine ⟨n, hn, ?_⟩
  rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', hfn]

theorem IsPeriodic.iterate {p : ℕ} [Fact (Nat.Prime p)] {f : (ZMod p)[X]} (h : IsPeriodic f)
    (k : ℕ) : IsPeriodic (collatzStep^[k] f) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih.step

theorem isPeriodic_zero {p : ℕ} [Fact (Nat.Prime p)] :
    IsPeriodic (0 : (ZMod p)[X]) :=
  ⟨1, le_rfl, by simp⟩

theorem isPeriodic_C {p : ℕ} [Fact (Nat.Prime p)] (a : ZMod p) :
    IsPeriodic (C a) := by
  by_cases ha : a = 0
  · subst ha
    simpa using isPeriodic_zero (p := p)
  · refine ⟨2, by omega, ?_⟩
    have h1 : collatzStep (C a) = X * C a := by
      have hc0 : (C a).coeff 0 ≠ 0 := by simpa using ha
      rw [collatzStep_of_coeff_ne_zero hc0, coeff_C_zero]
      ring
    rw [Function.iterate_succ_apply', Function.iterate_one, h1, collatzStep_X_mul]

theorem isPeriodic_X_mul_C {p : ℕ} [Fact (Nat.Prime p)] (a : ZMod p) :
    IsPeriodic (X * C a) := by
  by_cases ha : a = 0
  · subst ha
    simpa using isPeriodic_zero (p := p)
  · have h1 : collatzStep (C a) = X * C a := by
      have hc0 : (C a).coeff 0 ≠ 0 := by simpa using ha
      rw [collatzStep_of_coeff_ne_zero hc0, coeff_C_zero]
      ring
    rw [← h1]
    exact (isPeriodic_C a).step

theorem isPeriodic_one {p : ℕ} [Fact (Nat.Prime p)] :
    IsPeriodic (1 : (ZMod p)[X]) := by
  simpa using isPeriodic_C (1 : ZMod p)

theorem isPeriodic_X {p : ℕ} [Fact (Nat.Prime p)] :
    IsPeriodic (X : (ZMod p)[X]) := by
  simpa using isPeriodic_X_mul_C (1 : ZMod p)

/-- Parity-adjusted degree potential: `deg(f) - 1` when `f(0) = 0`, and `deg(f)` when `f(0) ≠ 0`.
Monotone non-increasing along every step of `collatzStep` on nonzero polynomials. -/
def degPotential {R : Type*} [Semiring R] [DecidableEq R] (f : R[X]) : ℕ :=
  if f.coeff 0 = 0 then f.natDegree - 1 else f.natDegree

theorem odd_step_eq_X_mul_divX {R : Type*} [CommRing R] (f : R[X]) :
    (X + 1) * f - C (f.coeff 0) = X * (f + f.divX) := by
  have h := X_mul_divX_add f
  calc
    (X + 1) * f - C (f.coeff 0) = X * f + f - C (f.coeff 0) := by ring
    _ = X * f + (X * f.divX + C (f.coeff 0)) - C (f.coeff 0) := by nth_rw 2 [← h]
    _ = X * (f + f.divX) := by ring

theorem coeff_zero_collatzStep_of_coeff_ne_zero {p : ℕ} [Fact (Nat.Prime p)] {f : (ZMod p)[X]}
    (hf : f.coeff 0 ≠ 0) : (collatzStep f).coeff 0 = 0 := by
  rw [collatzStep_of_coeff_ne_zero hf, odd_step_eq_X_mul_divX]
  simp

theorem natDegree_collatzStep_of_coeff_ne_zero {p : ℕ} [Fact (Nat.Prime p)] {f : (ZMod p)[X]}
    (hf : f.coeff 0 ≠ 0) : (collatzStep f).natDegree = f.natDegree + 1 := by
  have hfz : f ≠ 0 := by
    intro h0
    exact hf (by simp [h0])
  rw [collatzStep_of_coeff_ne_zero hf]
  have hdegX1 : (X + 1 : (ZMod p)[X]).natDegree = 1 := by
    simp
  have hlead : (X + 1 : (ZMod p)[X]) ≠ 0 := by
    intro h
    rw [h, natDegree_zero] at hdegX1
    omega
  have hdeg1 : ((X + 1) * f).natDegree = f.natDegree + 1 := by
    rw [natDegree_mul hlead hfz, hdegX1, add_comm]
  have hdegC : (C (f.coeff 0)).natDegree < ((X + 1) * f).natDegree := by
    rw [hdeg1, natDegree_C]
    exact Nat.succ_pos _
  rw [sub_eq_add_neg, natDegree_add_eq_left_of_natDegree_lt (by simpa using hdegC), hdeg1]

theorem collatzStep_ne_zero {p : ℕ} [Fact (Nat.Prime p)] {f : (ZMod p)[X]} (hf : f ≠ 0) :
    collatzStep f ≠ 0 := by
  by_cases hc : f.coeff 0 = 0
  · intro h0
    have hmul := X_mul_collatzStep_of_coeff_zero hc
    rw [h0, mul_zero] at hmul
    exact hf hmul.symm
  · intro h0
    have hdeg := natDegree_collatzStep_of_coeff_ne_zero hc
    rw [h0, natDegree_zero] at hdeg
    omega

theorem iterate_collatzStep_ne_zero {p : ℕ} [Fact (Nat.Prime p)] {f : (ZMod p)[X]} (hf : f ≠ 0)
    (k : ℕ) : collatzStep^[k] f ≠ 0 := by
  induction k with
  | zero => simpa using hf
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact collatzStep_ne_zero ih

theorem degPotential_collatzStep_le {p : ℕ} [Fact (Nat.Prime p)] {f : (ZMod p)[X]} (hf : f ≠ 0) :
    degPotential (collatzStep f) ≤ degPotential f := by
  by_cases hc : f.coeff 0 = 0
  · have hstep : collatzStep f = f.divX := collatzStep_eq_divX hc
    have hdeg_pos : 1 ≤ f.natDegree := by
      by_contra hlt
      have hd0 : f.natDegree = 0 := by omega
      rw [eq_C_of_natDegree_eq_zero hd0, hc, map_zero] at hf
      exact hf rfl
    have hdiv_deg : (collatzStep f).natDegree = f.natDegree - 1 := by
      rw [hstep, natDegree_divX_eq_natDegree_tsub_one]
    unfold degPotential
    simp only [hc, ↓reduceIte, hdiv_deg]
    split_ifs <;> omega
  · have hc' : (collatzStep f).coeff 0 = 0 := coeff_zero_collatzStep_of_coeff_ne_zero hc
    have hdeg' : (collatzStep f).natDegree = f.natDegree + 1 :=
      natDegree_collatzStep_of_coeff_ne_zero hc
    unfold degPotential
    simp [hc, hc', hdeg']

theorem degPotential_iterate_le {p : ℕ} [Fact (Nat.Prime p)] {f : (ZMod p)[X]} (hf : f ≠ 0)
    (k : ℕ) : degPotential (collatzStep^[k] f) ≤ degPotential f := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (degPotential_collatzStep_le (iterate_collatzStep_ne_zero hf k)).trans ih

theorem natDegree_le_degPotential_add_one {R : Type*} [Semiring R] [DecidableEq R] (f : R[X]) :
    f.natDegree ≤ degPotential f + 1 := by
  unfold degPotential
  split_ifs <;> omega

theorem natDegree_iterate_le {p : ℕ} [Fact (Nat.Prime p)] (f : (ZMod p)[X]) (k : ℕ) :
    (collatzStep^[k] f).natDegree ≤ f.natDegree + 1 := by
  by_cases hf : f = 0
  · subst hf
    have hz : ∀ m, collatzStep^[m] (0 : (ZMod p)[X]) = 0 := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih => simp [Function.iterate_succ_apply', ih]
    simp [hz k]
  · have h1 := natDegree_le_degPotential_add_one (collatzStep^[k] f)
    have h2 := degPotential_iterate_le hf k
    have h3 : degPotential f ≤ f.natDegree := by
      unfold degPotential
      split_ifs <;> omega
    omega

theorem not_isPeriodic_of_degPotential_lt {p : ℕ} [Fact (Nat.Prime p)] {f : (ZMod p)[X]}
    (hf : f ≠ 0) {k : ℕ} (hlt : degPotential (collatzStep^[k] f) < degPotential f) :
    ¬ IsPeriodic f := by
  rintro ⟨n, hn, hfn⟩
  have hkn : k ≤ k * n := Nat.le_mul_of_pos_right k hn
  have hfix : collatzStep^[k * n] f = f := by
    clear hlt hkn
    induction k with
    | zero => simp
    | succ k ih =>
      have hmul : (k + 1) * n = n + k * n := by ring
      rw [hmul, Function.iterate_add_apply, ih, hfn]
  have hle : degPotential (collatzStep^[k * n] f) ≤ degPotential (collatzStep^[k] f) := by
    have hsplit : k * n = (k * n - k) + k := (Nat.sub_add_cancel hkn).symm
    rw [hsplit, Function.iterate_add_apply]
    exact degPotential_iterate_le (iterate_collatzStep_ne_zero hf k) (k * n - k)
  rw [hfix] at hle
  omega

theorem not_isPeriodic_X_sq {p : ℕ} [Fact (Nat.Prime p)] :
    ¬ IsPeriodic (X ^ 2 : (ZMod p)[X]) := by
  have hne : (X ^ 2 : (ZMod p)[X]) ≠ 0 := pow_ne_zero 2 X_ne_zero
  apply not_isPeriodic_of_degPotential_lt hne (k := 1)
  have hstep : collatzStep (X ^ 2 : (ZMod p)[X]) = X := by
    simp [sq]
  have hp2 : degPotential (X ^ 2 : (ZMod p)[X]) = 1 := by
    unfold degPotential
    simp
  have hp1 : degPotential (X : (ZMod p)[X]) = 0 := by
    unfold degPotential
    simp
  simp [hstep, hp2, hp1]

/-- Every polynomial over `𝔽_p` is pre-periodic under `collatzStep`. -/
theorem isPreperiodic {p : ℕ} [Fact (Nat.Prime p)] (f : (ZMod p)[X]) :
    IsPreperiodic f := by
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
    fun k => ⟨collatzStep^[k] f, natDegree_iterate_le f k⟩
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
  Nat.find (isPreperiodic f)

theorem hasStoppingTime_stoppingTime {p : ℕ} [Fact (Nat.Prime p)] (f : (ZMod p)[X]) :
    HasStoppingTime f (stoppingTime f) := by
  classical
  refine ⟨Nat.find_spec (isPreperiodic f), ?_⟩
  intro j hj
  exact Nat.find_min (isPreperiodic f) hj

theorem HasStoppingTime.stoppingTime_eq {p : ℕ} [Fact (Nat.Prime p)] {f : (ZMod p)[X]} {k : ℕ}
    (h : HasStoppingTime f k) : stoppingTime f = k := by
  have hs := hasStoppingTime_stoppingTime f
  rcases lt_trichotomy (stoppingTime f) k with hlt | heq | hgt
  · exact absurd hs.1 (h.2 _ hlt)
  · exact heq
  · exact absurd h.1 (hs.2 _ hgt)

theorem stoppingTime_ge_of_not_isPeriodic {p : ℕ} [Fact (Nat.Prime p)] {f : (ZMod p)[X]} {k : ℕ}
    (h : ∀ j < k, ¬ IsPeriodic (collatzStep^[j] f)) : k ≤ stoppingTime f := by
  by_contra hlt
  exact h (stoppingTime f) (by omega) (hasStoppingTime_stoppingTime f).1

theorem hasStoppingTime_X_pow_mul {p : ℕ} [Fact (Nat.Prime p)] {f : (ZMod p)[X]} {k : ℕ}
    (hf : HasStoppingTime f k) (hk : 0 < k) (r : ℕ) :
    HasStoppingTime (X ^ r * f) (r + k) := by
  refine ⟨?_, ?_⟩
  · rw [add_comm, Function.iterate_add_apply, collatzStep_iterate_X_pow_mul]
    exact hf.1
  · intro j hj hper
    by_cases hjr : j < r
    · have hsub : collatzStep^[r - j] (collatzStep^[j] (X ^ r * f)) = f := by
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hjr),
          collatzStep_iterate_X_pow_mul]
      have hfper : IsPeriodic f := hsub ▸ hper.iterate (r - j)
      exact hf.2 0 hk (by simpa using hfper)
    · have hsplit : j = (j - r) + r := (Nat.sub_add_cancel (by omega)).symm
      rw [hsplit, Function.iterate_add_apply, collatzStep_iterate_X_pow_mul] at hper
      exact hf.2 (j - r) (by omega) hper

theorem stoppingTime_X_pow_mul {p : ℕ} [Fact (Nat.Prime p)] {f : (ZMod p)[X]}
    (hf : ¬ IsPeriodic f) (r : ℕ) :
    stoppingTime (X ^ r * f) = r + stoppingTime f := by
  have hs := hasStoppingTime_stoppingTime f
  have hk : 0 < stoppingTime f := by
    by_contra h0
    have heq : stoppingTime f = 0 := by omega
    exact hf (by simpa [heq] using hs.1)
  exact (hasStoppingTime_X_pow_mul hs hk r).stoppingTime_eq

end TruthMines.PolynomialCollatz
