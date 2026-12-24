module

public import TruthMines.Results.SymmetricCompositeDegree.MahlerDegree
public import Mathlib.Algebra.Field.ZMod

/-!
# Coprime-Characteristic Period–Degree Lower Bound (`deg_p(f) + π_q(f) ≥ n + 2`)

Proves the asymmetric period–degree inequality between a prime modulus `p` and a coprime prime-power
period `q^t`: if `F : ℕ → Bool` is `q^t`-periodic and non-constant on `{0, …, n}` (`p ≠ q` primes)
and `(Δ^{D + 1} (boolVal p ∘ F))(r) = 0` whenever `r + (D + 1) ≤ n`, then

`n + 2 ≤ D + q ^ t`.

Rather than passing through base-`p` periodization (which loses a factor `p / (p - 1)`), the proof
extends `boolVal p ∘ F` `q^t`-periodically to `Gext : ℕ → ZMod p`, forces the final period entry of
`Δ^{D + 1} Gext` to vanish via the zero period-sum of a difference of a `q^t`-periodic sequence, and
descends from `Δ^{D + 1} Gext = 0` to `Δ Gext = 0` using invertibility of `q^t` in `ZMod p`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.SymmetricCompositeDegree

open Finset

/-- A profile `F : ℕ → α` is `N`-periodic on `{0, …, n}` if `F (x + N) = F x` whenever
`x + N ≤ n`. -/
def IsPeriodOn {α : Type*} (n : ℕ) (F : ℕ → α) (N : ℕ) : Prop :=
  ∀ x : ℕ, x + N ≤ n → F (x + N) = F x

/-- Over `ℤ/pℤ` for a prime `p`, `boolVal p` is injective on `Bool`. -/
lemma boolVal_injective_of_prime {p : ℕ} (hp : Nat.Prime p) {b₁ b₂ : Bool}
    (h : boolVal p b₁ = boolVal p b₂) : b₁ = b₂ := by
  have : Fact p.Prime := ⟨hp⟩
  cases b₁ <;> cases b₂ <;> simp [boolVal] at h ⊢

private lemma periodic_apply_mod {α : Type*} {S : ℕ → α} {N : ℕ}
    (hper : ∀ r : ℕ, S (r + N) = S r) :
    ∀ r : ℕ, S r = S (r % N) := by
  have hmul : ∀ m u : ℕ, S (u + N * m) = S u := by
    intro m
    induction m with
    | zero =>
      intro u
      simp
    | succ m ih =>
      intro u
      have hEq : u + N * (m + 1) = (u + N * m) + N := by ring
      rw [hEq, hper, ih]
  intro r
  conv_lhs => rw [← Nat.mod_add_div r N]
  exact hmul (r / N) (r % N)

private lemma fwdDiff_periodic {R : Type*} [CommRing R] {S : ℕ → R} {N : ℕ}
    (hper : ∀ r : ℕ, S (r + N) = S r) (k : ℕ) :
    ∀ r : ℕ, fwdDiff k S (r + N) = fwdDiff k S r := by
  induction k with
  | zero =>
    intro r
    exact hper r
  | succ k ih =>
    intro r
    simp only [fwdDiff]
    have h1 : r + N + 1 = (r + 1) + N := by omega
    rw [h1, ih (r + 1), ih r]

private lemma fwdDiff_congr_on_le {R : Type*} [CommRing R] {S₁ S₂ : ℕ → R} {n : ℕ}
    (hEq : ∀ s : ℕ, s ≤ n → S₁ s = S₂ s) (k : ℕ) :
    ∀ r : ℕ, r + k ≤ n → fwdDiff k S₁ r = fwdDiff k S₂ r := by
  induction k with
  | zero =>
    intro r hr
    exact hEq r (by omega)
  | succ k ih =>
    intro r hr
    simp only [fwdDiff]
    rw [ih (r + 1) (by omega), ih r (by omega)]

private lemma sum_range_fwdDiff_succ {R : Type*} [CommRing R] (U : ℕ → R) (r : ℕ) :
    ∀ M : ℕ, (∑ j ∈ range M, (U (r + j + 1) - U (r + j))) = U (r + M) - U r := by
  intro M
  induction M with
  | zero =>
    simp
  | succ M ih =>
    rw [sum_range_succ, ih]
    have h1 : r + (M + 1) = r + M + 1 := by omega
    rw [h1]
    ring

private lemma period_sum_fwdDiff_succ_eq_zero {R : Type*} [CommRing R] {S : ℕ → R} {N : ℕ}
    (hper : ∀ r : ℕ, S (r + N) = S r) (m r : ℕ) :
    (∑ j ∈ range N, fwdDiff (m + 1) S (r + j)) = 0 := by
  have htele :
      (∑ j ∈ range N, fwdDiff (m + 1) S (r + j)) =
        fwdDiff m S (r + N) - fwdDiff m S r :=
    sum_range_fwdDiff_succ (fwdDiff m S) r N
  rw [htele, fwdDiff_periodic hper m r, sub_self]

/-- Coprime-characteristic period–degree lower bound: for distinct primes `p ≠ q`, if `F : ℕ → Bool`
is `q^t`-periodic and non-constant on `{0, …, n}` and `(Δ^{D + 1} (boolVal p ∘ F))(r) = 0` for all
`r + D + 1 ≤ n`, then `n + 2 ≤ D + q ^ t`. -/
theorem period_degree_lower {p q n D t : ℕ} {F : ℕ → Bool}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p ≠ q)
    (hper : IsPeriodOn n F (q ^ t))
    (hnc : ∃ a ≤ n, ∃ b ≤ n, F a ≠ F b)
    (hfwd : ∀ r : ℕ, r + (D + 1) ≤ n → fwdDiff (D + 1) (fun u => boolVal p (F u)) r = 0) :
    n + 2 ≤ D + q ^ t := by
  have : Fact p.Prime := ⟨hp⟩
  let G : ℕ → ZMod p := fun u => boolVal p (F u)
  let N : ℕ := q ^ t
  have hN_pos : 0 < N := pow_pos hq.pos t
  have hD_pos : 1 ≤ D := by
    by_contra! hD0
    have hDz : D = 0 := by omega
    have hconstG : ∀ s : ℕ, s ≤ n → G s = G 0 := by
      intro s
      induction s with
      | zero =>
        intro _
        rfl
      | succ s ih =>
        intro hs
        have hstep := hfwd s (by omega)
        rw [hDz] at hstep
        dsimp [fwdDiff] at hstep
        have hEq : G (s + 1) = G s := sub_eq_zero.mp hstep
        rw [hEq, ih (by omega)]
    rcases hnc with ⟨a, ha, b, hb, hab⟩
    have hGab : G a = G b := (hconstG a ha).trans (hconstG b hb).symm
    exact hab (boolVal_injective_of_prime hp hGab)
  have ht_pos : 1 ≤ t := by
    by_contra! ht0
    have htz : t = 0 := by omega
    have hN1 : q ^ t = 1 := by simp [htz]
    have hconstF : ∀ s : ℕ, s ≤ n → F s = F 0 := by
      intro s
      induction s with
      | zero =>
        intro _
        rfl
      | succ s ih =>
        intro hs
        have hstep := hper s (by rw [hN1]; omega)
        rw [hN1] at hstep
        rw [hstep, ih (by omega)]
    rcases hnc with ⟨a, ha, b, hb, hab⟩
    exact hab ((hconstF a ha).trans (hconstF b hb).symm)
  have hN_ge2 : 2 ≤ N := by
    calc
      2 ≤ q ^ 1 := by simpa using hq.two_le
      _ ≤ q ^ t := Nat.pow_le_pow_right hq.pos ht_pos
  rcases le_or_gt (n + 1) N with hlarge | hsmall
  · change n + 2 ≤ D + N
    omega
  · change n + 2 ≤ D + N
    by_contra! hlt
    let Gext : ℕ → ZMod p := fun r => G (r % N)
    have hGext_per : ∀ r : ℕ, Gext (r + N) = Gext r := by
      intro r
      dsimp [Gext]
      rw [Nat.add_mod_right]
    have hGext_eq : ∀ s : ℕ, s ≤ n → Gext s = G s := by
      intro s
      refine Nat.strong_induction_on s fun s ih hs => ?_
      rcases lt_or_ge s N with hsN | hNs
      · dsimp [Gext]
        rw [Nat.mod_eq_of_lt hsN]
      · have hsub_lt : s - N < s := Nat.sub_lt (by omega) hN_pos
        have hsub_le : s - N ≤ n := by omega
        have hper_s : F s = F (s - N) := by
          have hEq : s - N + q ^ t = s := Nat.sub_add_cancel hNs
          have hstep := hper (s - N) (by omega)
          rw [hEq] at hstep
          exact hstep
        have hGs : G s = G (s - N) := congrArg (boolVal p) hper_s
        have hmod : s % N = (s - N) % N := by
          conv_lhs => rw [← Nat.sub_add_cancel hNs]
          exact Nat.add_mod_right (s - N) N
        dsimp [Gext]
        rw [hmod]
        exact (ih (s - N) hsub_lt hsub_le).trans hGs.symm
    have hW_prefix : ∀ r : ℕ, r < N - 1 → fwdDiff (D + 1) Gext r = 0 := by
      intro r hr
      have hrn : r + (D + 1) ≤ n := by omega
      rw [fwdDiff_congr_on_le hGext_eq (D + 1) r hrn]
      exact hfwd r hrn
    have hW_last : fwdDiff (D + 1) Gext (N - 1) = 0 := by
      have hsum0 : (∑ j ∈ range N, fwdDiff (D + 1) Gext j) = 0 := by
        simpa using period_sum_fwdDiff_succ_eq_zero hGext_per D 0
      have hNsplit : N = (N - 1) + 1 := (Nat.sub_add_cancel (by omega : 1 ≤ N)).symm
      rw [hNsplit, sum_range_succ] at hsum0
      have hpref0 : (∑ j ∈ range (N - 1), fwdDiff (D + 1) Gext j) = 0 := by
        refine sum_eq_zero fun j hj => hW_prefix j (mem_range.mp hj)
      rw [hpref0, zero_add] at hsum0
      exact hsum0
    have hW_all : ∀ r : ℕ, fwdDiff (D + 1) Gext r = 0 := by
      intro r
      rw [periodic_apply_mod (fwdDiff_periodic hGext_per (D + 1)) r]
      have hmod_lt : r % N < N := Nat.mod_lt r hN_pos
      rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt hmod_lt) with hlt1 | heq1
      · exact hW_prefix (r % N) hlt1
      · rw [heq1, hW_last]
    have hq_ne_zero : (q : ZMod p) ≠ 0 := by
      intro hqz
      have hdvd : p ∣ q := (ZMod.natCast_eq_zero_iff q p).mp hqz
      rcases (Nat.dvd_prime hq).mp hdvd with hp1 | hpq_eq
      · exact hp.ne_one hp1
      · exact hpq hpq_eq
    have hN_ne_zero : (N : ZMod p) ≠ 0 := by
      dsimp [N]
      rw [Nat.cast_pow]
      exact pow_ne_zero t hq_ne_zero
    have hdescent : ∀ k : ℕ, k ≤ D → ∀ r : ℕ, fwdDiff (D + 1 - k) Gext r = 0 := by
      intro k
      induction k with
      | zero =>
        intro _ r
        exact hW_all r
      | succ k ih =>
        intro hkD r
        let m : ℕ := D - (k + 1)
        have hm2 : D + 1 - k = m + 2 := by omega
        have hm1 : D + 1 - (k + 1) = m + 1 := by omega
        rw [hm1]
        have hstep0 : ∀ u : ℕ, fwdDiff (m + 2) Gext u = 0 := by
          intro u
          rw [← hm2]
          exact ih (by omega) u
        have hconst_shift : ∀ j : ℕ, fwdDiff (m + 1) Gext (r + j) = fwdDiff (m + 1) Gext r := by
          intro j
          induction j with
          | zero => simp
          | succ j ihj =>
            have hz := hstep0 (r + j)
            dsimp [fwdDiff] at hz
            have hEq : fwdDiff (m + 1) Gext (r + j + 1) = fwdDiff (m + 1) Gext (r + j) :=
              sub_eq_zero.mp hz
            have hadd : r + (j + 1) = r + j + 1 := by omega
            rw [hadd, hEq, ihj]
        have hsum0 := period_sum_fwdDiff_succ_eq_zero hGext_per m r
        have hsum_eq :
            (∑ j ∈ range N, fwdDiff (m + 1) Gext (r + j)) =
              (N : ZMod p) * fwdDiff (m + 1) Gext r := by
          calc
            (∑ j ∈ range N, fwdDiff (m + 1) Gext (r + j))
              = ∑ _j ∈ range N, fwdDiff (m + 1) Gext r :=
                sum_congr rfl fun j _ => hconst_shift j
            _ = (N : ZMod p) * fwdDiff (m + 1) Gext r := by
                rw [sum_const, card_range, nsmul_eq_mul]
        rw [hsum_eq] at hsum0
        exact (mul_eq_zero.mp hsum0).resolve_left hN_ne_zero
    have hdiff1 : ∀ r : ℕ, fwdDiff 1 Gext r = 0 := by
      simpa using hdescent D (le_refl D)
    have hGext_const : ∀ s : ℕ, Gext s = Gext 0 := by
      intro s
      induction s with
      | zero => rfl
      | succ s ih =>
        have hz := hdiff1 s
        dsimp [fwdDiff] at hz
        exact (sub_eq_zero.mp hz).trans ih
    rcases hnc with ⟨a, ha, b, hb, hab⟩
    have hGab : G a = G b := by
      rw [← hGext_eq a ha, ← hGext_eq b hb, hGext_const a, hGext_const b]
    exact hab (boolVal_injective_of_prime hp hGab)

end TruthMines.Results.SymmetricCompositeDegree
