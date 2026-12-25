module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Polynomial.Coeff
public import TruthMines.Results.PolynomialCollatz.Defs

/-!
# Coefficient-Reversal Conjugacy for `𝔽_p[X]` Collatz Orbits

Generalizing the $\mathbb{F}_2[x]$ reversal reduction of Alon, Behajaina, and Paran
(*Finite Fields Appl.* 99 (2024) 102473, Section 2) to arbitrary prime characteristic $p$, we define
degree-$d$ truncation `truncLe`, degree-$d$ coefficient reversal `revAtDeg`, and the leading-term
annihilation map `s3Step` ($S_3(F) = ((1 + X) F)|_{\le \deg F}$).

We prove that:
1. $S_3^k(F) = ((1 + X)^k F)|_{\le \deg(S_3^k(F))}$ and
   $S_3^{k+1}(F) = ((1 + X)^{k+1} F)|_{\le \deg(S_3^k(F))}$ over any commutative semiring.
2. Whenever $F \in \mathbb{F}_p[X]$ satisfies $F(0) \neq 0$, each step of `s3Step` corresponds to
   one odd `collatzStep` followed by $1 + (\deg F - \deg(S_3 F))$ divisions by $X$ on the reversed
   polynomial $f = \operatorname{rev}_{\deg F}(F)$.
3. Whenever $F(0) = 1$, $\deg(S_3^{J-1}(F)) \ge 1$, and $S_3^J(F) = 1$, the Collatz orbit of $f$
   satisfies $T^{2J + \deg F - 2}(f) = X^2$ and $T^{2J + \deg F - 1}(f) = X$, so the exact stopping
   time of $f$ is $2J + \deg F - 1$.
-/

@[expose] public section

namespace TruthMines.Results.PolynomialCollatz

open Polynomial

/-- Truncate a polynomial `F` to terms of degree at most `n`. -/
noncomputable def truncLe {R : Type*} [Semiring R] (n : ℕ) (F : R[X]) : R[X] :=
  ∑ i ∈ Finset.range (n + 1), monomial i (F.coeff i)

@[simp]
theorem coeff_truncLe {R : Type*} [Semiring R] (n : ℕ) (F : R[X]) (i : ℕ) :
    (truncLe n F).coeff i = if i ≤ n then F.coeff i else 0 := by
  unfold truncLe
  rw [finsetSum_coeff]
  by_cases hi : i ≤ n
  · have hmem : i ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hi)
    rw [Finset.sum_eq_single i]
    · simp [hi]
    · intro b _ hbi
      simp [coeff_monomial, hbi]
    · intro hnot
      exact absurd hmem hnot
  · simp only [hi, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro b hb
    have hbn : b ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
    have hbi : b ≠ i := by omega
    simp [coeff_monomial, hbi]

theorem natDegree_truncLe_le {R : Type*} [Semiring R] (n : ℕ) (F : R[X]) :
    (truncLe n F).natDegree ≤ n := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro m hm
  have hnot : ¬ m ≤ n := by omega
  simp [hnot]

theorem truncLe_eq_self_of_natDegree_le {R : Type*} [Semiring R] {n : ℕ} {F : R[X]}
    (h : F.natDegree ≤ n) : truncLe n F = F := by
  ext i
  rw [coeff_truncLe]
  split_ifs with hi
  · rfl
  · exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm

theorem truncLe_truncLe_of_le {R : Type*} [Semiring R] {m n : ℕ} (h : m ≤ n) (F : R[X]) :
    truncLe m (truncLe n F) = truncLe m F := by
  ext i
  simp only [coeff_truncLe]
  split_ifs with him hin
  · rfl
  · omega
  · rfl

theorem truncLe_mul_left_truncLe {R : Type*} [Semiring R] {m n : ℕ} (h : m ≤ n) (A F : R[X]) :
    truncLe m (A * truncLe n F) = truncLe m (A * F) := by
  ext i
  simp only [coeff_truncLe]
  split_ifs with hi
  · rw [coeff_mul, coeff_mul]
    apply Finset.sum_congr rfl
    intro ab hab
    have hb : ab.2 ≤ n := by
      have hsum : ab.1 + ab.2 = i := Finset.mem_antidiagonal.mp hab
      omega
    simp [coeff_truncLe, hb]
  · rfl

/-- Reverse the coefficients of `F` with respect to degree `d`:
`[X^i] (revAtDeg d F) = [X^{d - i}] F` for `i ≤ d`, and `0` for `i > d`. -/
noncomputable def revAtDeg {R : Type*} [Semiring R] (d : ℕ) (F : R[X]) : R[X] :=
  ∑ i ∈ Finset.range (d + 1), monomial i (F.coeff (d - i))

@[simp]
theorem coeff_revAtDeg {R : Type*} [Semiring R] (d : ℕ) (F : R[X]) (i : ℕ) :
    (revAtDeg d F).coeff i = if i ≤ d then F.coeff (d - i) else 0 := by
  unfold revAtDeg
  rw [finsetSum_coeff]
  by_cases hi : i ≤ d
  · have hmem : i ∈ Finset.range (d + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hi)
    rw [Finset.sum_eq_single i]
    · simp [hi]
    · intro b _ hbi
      simp [coeff_monomial, hbi]
    · intro hnot
      exact absurd hmem hnot
  · simp only [hi, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro b hb
    have hbd : b ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
    have hbi : b ≠ i := by omega
    simp [coeff_monomial, hbi]

theorem natDegree_revAtDeg_le {R : Type*} [Semiring R] (d : ℕ) (F : R[X]) :
    (revAtDeg d F).natDegree ≤ d := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro m hm
  have hnot : ¬ m ≤ d := by omega
  simp [hnot]

theorem natDegree_revAtDeg_eq {R : Type*} [Semiring R] {F : R[X]} (h0 : F.coeff 0 ≠ 0) (d : ℕ) :
    (revAtDeg d F).natDegree = d := by
  apply le_antisymm (natDegree_revAtDeg_le d F)
  apply le_natDegree_of_ne_zero
  simpa using h0

theorem monic_revAtDeg {R : Type*} [Semiring R] [Nontrivial R] {F : R[X]} (h0 : F.coeff 0 = 1)
    (d : ℕ) : (revAtDeg d F).Monic := by
  have hne : F.coeff 0 ≠ 0 := by rw [h0]; exact one_ne_zero
  rw [Monic, leadingCoeff, natDegree_revAtDeg_eq hne d]
  simp [h0]

theorem revAtDeg_zero_eq_C {R : Type*} [Semiring R] (F : R[X]) :
    revAtDeg 0 F = C (F.coeff 0) := by
  ext i
  rw [coeff_revAtDeg, coeff_C]
  split_ifs with h1 h2 <;> try omega
  · subst h2; simp
  · rfl

/-- The Alon–Behajaina–Paran `S₃` operator: multiply `F` by `1 + X` and remove the `X^(deg F + 1)`
term by truncating back to degree `≤ F.natDegree`. -/
noncomputable def s3Step {R : Type*} [Semiring R] (F : R[X]) : R[X] :=
  truncLe F.natDegree ((1 + X) * F)

@[simp]
theorem coeff_zero_s3Step {R : Type*} [Semiring R] (F : R[X]) :
    (s3Step F).coeff 0 = F.coeff 0 := by
  simp [s3Step, add_mul]

@[simp]
theorem coeff_zero_s3Step_iterate {R : Type*} [Semiring R] (F : R[X]) (k : ℕ) :
    (s3Step^[k] F).coeff 0 = F.coeff 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [Function.iterate_succ_apply', ih]

theorem s3Step_iterate_ne_zero {R : Type*} [Semiring R] {F : R[X]} (h0 : F.coeff 0 ≠ 0) (k : ℕ) :
    s3Step^[k] F ≠ 0 := by
  intro hz
  have hc := coeff_zero_s3Step_iterate F k
  rw [hz, coeff_zero] at hc
  exact h0 hc.symm

theorem natDegree_s3Step_le {R : Type*} [Semiring R] (F : R[X]) :
    (s3Step F).natDegree ≤ F.natDegree :=
  natDegree_truncLe_le F.natDegree ((1 + X) * F)

theorem natDegree_s3Step_iterate_mono {R : Type*} [Semiring R] (F : R[X]) {j k : ℕ} (hjk : j ≤ k) :
    (s3Step^[k] F).natDegree ≤ (s3Step^[j] F).natDegree := by
  induction k, hjk using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    rw [Function.iterate_succ_apply']
    exact (natDegree_s3Step_le _).trans ih

theorem s3Step_iterate_eq_truncLe {R : Type*} [CommSemiring R] (F : R[X]) (k : ℕ) :
    s3Step^[k] F = truncLe (s3Step^[k] F).natDegree ((1 + X) ^ k * F) := by
  induction k with
  | zero =>
    simp [truncLe_eq_self_of_natDegree_le le_rfl]
  | succ k ih =>
    let Fk := s3Step^[k] F
    have hFk : s3Step^[k] F = Fk := rfl
    have hstep : s3Step^[k + 1] F = s3Step Fk := Function.iterate_succ_apply' s3Step k F
    have hdeg : (s3Step Fk).natDegree ≤ Fk.natDegree := natDegree_s3Step_le Fk
    have hih : Fk = truncLe Fk.natDegree ((1 + X) ^ k * F) := by simpa [hFk] using ih
    rw [hstep]
    calc
      s3Step Fk = truncLe (s3Step Fk).natDegree (s3Step Fk) :=
        (truncLe_eq_self_of_natDegree_le le_rfl).symm
      _ = truncLe (s3Step Fk).natDegree ((1 + X) * Fk) := by
        dsimp [s3Step]
        exact truncLe_truncLe_of_le hdeg ((1 + X) * Fk)
      _ = truncLe (s3Step Fk).natDegree ((1 + X) * truncLe Fk.natDegree ((1 + X) ^ k * F)) := by
        exact congrArg (fun P => truncLe (s3Step Fk).natDegree ((1 + X) * P)) hih
      _ = truncLe (s3Step Fk).natDegree ((1 + X) ^ (k + 1) * F) := by
        rw [truncLe_mul_left_truncLe hdeg, pow_succ', mul_assoc]

theorem s3Step_iterate_succ_eq_truncLe_prev {R : Type*} [CommSemiring R] (F : R[X]) (k : ℕ) :
    s3Step^[k + 1] F = truncLe (s3Step^[k] F).natDegree ((1 + X) ^ (k + 1) * F) := by
  let Fk := s3Step^[k] F
  have hFk : s3Step^[k] F = Fk := rfl
  have hstep : s3Step^[k + 1] F = s3Step Fk := Function.iterate_succ_apply' s3Step k F
  have hih : Fk = truncLe Fk.natDegree ((1 + X) ^ k * F) := s3Step_iterate_eq_truncLe F k
  rw [hstep, hFk]
  calc
    s3Step Fk = truncLe Fk.natDegree ((1 + X) * Fk) := rfl
    _ = truncLe Fk.natDegree ((1 + X) * truncLe Fk.natDegree ((1 + X) ^ k * F)) :=
      congrArg (fun P => truncLe Fk.natDegree ((1 + X) * P)) hih
    _ = truncLe Fk.natDegree ((1 + X) ^ (k + 1) * F) := by
      rw [truncLe_mul_left_truncLe le_rfl, pow_succ', mul_assoc]

theorem odd_step_revAtDeg {p : ℕ} [Fact (Nat.Prime p)] {F : (ZMod p)[X]} (h0 : F.coeff 0 ≠ 0) :
    collatzStep (revAtDeg F.natDegree F) =
      X ^ (F.natDegree + 1 - (s3Step F).natDegree) *
        revAtDeg (s3Step F).natDegree (s3Step F) := by
  let d := F.natDegree
  let F' := s3Step F
  let d' := F'.natDegree
  have hd : F.natDegree = d := rfl
  have hd'_le : d' ≤ d := natDegree_s3Step_le F
  have hF_ne : F ≠ 0 := by
    intro hz
    exact h0 (by simp [hz])
  have hFd : F.coeff d ≠ 0 := leadingCoeff_ne_zero.mpr hF_ne
  have hf0 : (revAtDeg d F).coeff 0 ≠ 0 := by simpa using hFd
  rw [hd, collatzStep_of_coeff_ne_zero hf0]
  change (X + 1) * revAtDeg d F - C ((revAtDeg d F).coeff 0) =
    X ^ (d + 1 - d') * revAtDeg d' F'
  ext i
  rw [coeff_sub, coeff_C, coeff_X_pow_mul']
  let r := d + 1 - d'
  change (((X + 1) * revAtDeg d F).coeff i - if i = 0 then (revAtDeg d F).coeff 0 else 0) =
    if r ≤ i then (revAtDeg d' F').coeff (i - r) else 0
  have hr_pos : 1 ≤ r := by omega
  cases i with
  | zero =>
    have hnot : ¬ r ≤ 0 := by omega
    simp [add_mul, hnot]
  | succ j =>
    have hX : ((X + 1) * revAtDeg d F).coeff (j + 1) =
        (revAtDeg d F).coeff j + (revAtDeg d F).coeff (j + 1) := by
      rw [add_mul, one_mul, coeff_add, coeff_X_mul]
    rw [hX]
    simp only [Nat.succ_ne_zero, ↓reduceIte, sub_zero]
    by_cases hjd : j + 1 ≤ d
    · have hj_le : j ≤ d := by omega
      simp only [coeff_revAtDeg, hj_le, hjd, ↓reduceIte]
      have h1X : F.coeff (d - j) + F.coeff (d - (j + 1)) = F'.coeff (d - j) := by
        have hle_dj : d - j ≤ F.natDegree := by omega
        have hsucc : d - j = (d - (j + 1)) + 1 := by omega
        have hmul : ((1 + X) * F).coeff (d - j) = F.coeff (d - j) + F.coeff (d - (j + 1)) := by
          rw [hsucc, add_mul, one_mul, coeff_add, coeff_X_mul]
        change F.coeff (d - j) + F.coeff (d - (j + 1)) = (truncLe F.natDegree ((1 + X) * F)).coeff (d - j)
        rw [coeff_truncLe, ← hmul]
        simp [hle_dj]
      rw [h1X]
      by_cases hir : r ≤ j + 1
      · have hsub_le : j + 1 - r ≤ d' := by omega
        have hidx : d' - (j + 1 - r) = d - j := by omega
        simp [hir, hsub_le, hidx]
      · simp only [hir, ↓reduceIte]
        have hgt : d' < d - j := by omega
        exact coeff_eq_zero_of_natDegree_lt hgt
    · by_cases hjeq : j + 1 = d + 1
      · have hj : j = d := by omega
        have hir : r ≤ d + 1 := by omega
        have hsub : d + 1 - r = d' := by omega
        rw [hj]
        simp only [coeff_revAtDeg, le_rfl, Nat.not_succ_le_self, ↓reduceIte, Nat.sub_self, add_zero,
          hir, hsub]
        exact (coeff_zero_s3Step F).symm
      · have hj_not : ¬ j ≤ d := by omega
        have hir : r ≤ j + 1 := by omega
        have hsub_not : ¬ j + 1 - r ≤ d' := by omega
        simp [coeff_revAtDeg, hj_not, hjd, hir, hsub_not]

theorem collatzStep_iterate_revAtDeg_step {p : ℕ} [Fact (Nat.Prime p)] {F : (ZMod p)[X]}
    (h0 : F.coeff 0 ≠ 0) :
    collatzStep^[2 + (F.natDegree - (s3Step F).natDegree)] (revAtDeg F.natDegree F) =
      revAtDeg (s3Step F).natDegree (s3Step F) := by
  have hd : (s3Step F).natDegree ≤ F.natDegree := natDegree_s3Step_le F
  have hcnt : 2 + (F.natDegree - (s3Step F).natDegree) =
      (F.natDegree + 1 - (s3Step F).natDegree) + 1 := by omega
  rw [hcnt, Function.iterate_succ_apply, odd_step_revAtDeg h0, collatzStep_iterate_X_pow_mul]

theorem collatzStep_iterate_revAtDeg {p : ℕ} [Fact (Nat.Prime p)] {F : (ZMod p)[X]}
    (h0 : F.coeff 0 ≠ 0) (k : ℕ) :
    collatzStep^[2 * k + (F.natDegree - (s3Step^[k] F).natDegree)] (revAtDeg F.natDegree F) =
      revAtDeg (s3Step^[k] F).natDegree (s3Step^[k] F) := by
  induction k with
  | zero => simp
  | succ k ih =>
    set Fk := s3Step^[k] F
    have hk0 : Fk.coeff 0 ≠ 0 := by simpa [Fk] using h0
    have hdeg1 : (s3Step Fk).natDegree ≤ Fk.natDegree := natDegree_s3Step_le Fk
    have hdeg2 : Fk.natDegree ≤ F.natDegree := natDegree_s3Step_iterate_mono F (Nat.zero_le k)
    have hstep : s3Step^[k + 1] F = s3Step Fk := Function.iterate_succ_apply' s3Step k F
    rw [hstep]
    have hsum : 2 * (k + 1) + (F.natDegree - (s3Step Fk).natDegree) =
        (2 + (Fk.natDegree - (s3Step Fk).natDegree)) +
          (2 * k + (F.natDegree - Fk.natDegree)) := by omega
    rw [hsum, Function.iterate_add_apply, ih, collatzStep_iterate_revAtDeg_step hk0]

/-- If `F(0) = 1`, `deg(S₃^(J - 1)(F)) ≥ 1`, and `S₃^J(F) = 1`, then the reversed polynomial
`f = revAtDeg (deg F) F` hits `X^2` at step `2J + deg F - 2` and `X` at step `2J + deg F - 1`,
and has exact stopping time `2J + deg F - 1`. -/
theorem hasStoppingTime_revAtDeg_of_s3Step_eq_one {p : ℕ} [Fact (Nat.Prime p)]
    {F : (ZMod p)[X]} (h0 : F.coeff 0 = 1) {J : ℕ} (hJ : 1 ≤ J)
    (hprev : 1 ≤ (s3Step^[J - 1] F).natDegree) (hend : s3Step^[J] F = 1) :
    collatzStep^[2 * J + F.natDegree - 2] (revAtDeg F.natDegree F) = X ^ 2 ∧
      collatzStep^[2 * J + F.natDegree - 1] (revAtDeg F.natDegree F) = X ∧
      HasStoppingTime (revAtDeg F.natDegree F) (2 * J + F.natDegree - 1) := by
  have h0_ne : F.coeff 0 ≠ 0 := by rw [h0]; exact one_ne_zero
  set G := s3Step^[J - 1] F
  have hG0 : G.coeff 0 ≠ 0 := by simpa [G] using h0_ne
  have hSG : s3Step G = 1 := by
    have : s3Step^[J] F = s3Step G := by
      conv_lhs => rw [← Nat.sub_add_cancel hJ]
      exact Function.iterate_succ_apply' s3Step (J - 1) F
    rw [← this, hend]
  have hG_le : G.natDegree ≤ F.natDegree :=
    natDegree_s3Step_iterate_mono F (Nat.zero_le (J - 1))
  have ht_prev : collatzStep^[2 * (J - 1) + (F.natDegree - G.natDegree)]
      (revAtDeg F.natDegree F) = revAtDeg G.natDegree G :=
    collatzStep_iterate_revAtDeg h0_ne (J - 1)
  have hodd : collatzStep (revAtDeg G.natDegree G) = X ^ (G.natDegree + 1) := by
    have h := odd_step_revAtDeg hG0
    rw [hSG, natDegree_one, Nat.sub_zero, revAtDeg_zero_eq_C, coeff_one_zero, map_one,
      mul_one] at h
    exact h
  have hit_X2 : collatzStep^[2 * J + F.natDegree - 2] (revAtDeg F.natDegree F) = X ^ 2 := by
    have hsplit : 2 * J + F.natDegree - 2 =
        (G.natDegree - 1) + (1 + (2 * (J - 1) + (F.natDegree - G.natDegree))) := by omega
    rw [hsplit, Function.iterate_add_apply, Function.iterate_add_apply, ht_prev,
      Function.iterate_one, hodd]
    have hmul : (X ^ (G.natDegree + 1) : (ZMod p)[X]) = X ^ (G.natDegree + 1) * 1 :=
      (mul_one _).symm
    rw [hmul, collatzStep_iterate_X_pow_mul_le (by omega)]
    have hexp : G.natDegree + 1 - (G.natDegree - 1) = 2 := by omega
    rw [hexp, mul_one]
  have hit_X : collatzStep^[2 * J + F.natDegree - 1] (revAtDeg F.natDegree F) = X := by
    have hsplit : 2 * J + F.natDegree - 1 = 1 + (2 * J + F.natDegree - 2) := by omega
    rw [hsplit, Function.iterate_add_apply, hit_X2, Function.iterate_one]
    simp [sq]
  refine ⟨hit_X2, hit_X, ?_⟩
  refine ⟨hit_X ▸ isPeriodic_X, ?_⟩
  intro j hj hper
  have hle : j ≤ 2 * J + F.natDegree - 2 := by omega
  have hpush : collatzStep^[(2 * J + F.natDegree - 2) - j]
      (collatzStep^[j] (revAtDeg F.natDegree F)) = X ^ 2 := by
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hle, hit_X2]
  exact not_isPeriodic_X_sq (hpush ▸ hper.iterate ((2 * J + F.natDegree - 2) - j))

end TruthMines.Results.PolynomialCollatz
