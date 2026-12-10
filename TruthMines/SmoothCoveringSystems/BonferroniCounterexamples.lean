import TruthMines.SmoothCoveringSystems.Basic
import Mathlib.Tactic.NormNum

/-!
# Triangle-Free Covering Counterexamples to Unrestricted Theorem 1.9

In `arXiv:2605.18644v1` (May 18, 2026), Theorem 1.9 of Harrington, Klein, Lowrance, and Trifonov
proves that if the least common multiple `L` of a finite distinct congruence system `S` has the
form `L = 2^a * 3^b * 5^c` (or is divisible by at most three distinct primes), then its covered
density is bounded above by the three-term coprime inclusion-exclusion functional
`coprimeBonferroniBound S`, and Open Problem 4 (Section 2) asks first whether Theorem 1.9 holds
without the restriction `L = 2^a * 3^b * 5^c`.

Filip Majchrzak (`doi:10.5281/zenodo.24408596`, November 21, 2026, Sections 1–3) resolved that
first question negatively by constructing complete distinct covering systems of `ℤ` with a
triangle-free coprime graph whose three-term Bonferroni expression tends to `-∞`.

This module provides an independent pure-kernel Lean 4 formalization of that phenomenon:
combining an explicit six-modulus even Davenport covering system on `{2, 4, 6, 8, 12, 24}`
(`CoversAllInt`, reciprocal sum `7 / 6`) with a constructive dyadic family of `5`-divisible moduli
`5 * (6 * k + 1)` coprime to `24`, we verify that for every rational threshold `K : ℚ`, there
exists a finite distinct covering system `S` of `ℤ` (`coveredDensity S = 1`) with a complete
bipartite (hence triangle-free, `coprimeTripleSum S = 0`) coprime graph satisfying
`coprimeBonferroniBound S < K`.
-/

set_option autoImplicit false

namespace TruthMines.SmoothCoveringSystems

/-- Explicit six-modulus distinct even covering system on `{2, 4, 6, 8, 12, 24}` obtained by
combining `x ≡ 1 (mod 2)` with twice Davenport's five-modulus covering system. -/
def evenDavenportSystem : Finset Congruence :=
  { ⟨1, 2⟩, ⟨2, 4⟩, ⟨0, 6⟩, ⟨4, 8⟩, ⟨8, 12⟩, ⟨16, 24⟩ }

theorem validModuli_evenDavenportSystem : ValidModuli evenDavenportSystem := by
  decide

theorem isDistinctModuli_evenDavenportSystem : IsDistinctModuli evenDavenportSystem := by
  decide

theorem moduliDivide_24_evenDavenportSystem : ModuliDivide evenDavenportSystem 24 := by
  decide

theorem modulus_le_24_of_mem_evenDavenportSystem {c : Congruence}
    (hc : c ∈ evenDavenportSystem) : c.modulus ≤ 24 := by
  revert c
  decide

theorem uncoveredCount_24_evenDavenportSystem :
    uncoveredCount 24 evenDavenportSystem = 0 := by
  decide

theorem coversAllInt_evenDavenportSystem : CoversAllInt evenDavenportSystem :=
  (coversAllInt_iff_uncoveredCount_eq_zero
    moduliDivide_24_evenDavenportSystem (by omega)).mpr
    uncoveredCount_24_evenDavenportSystem

theorem coveredDensity_evenDavenportSystem : coveredDensity evenDavenportSystem = 1 :=
  (coversAllInt_iff_coveredDensity_eq_one validModuli_evenDavenportSystem).mp
    coversAllInt_evenDavenportSystem

theorem no_coprime_evenDavenportSystem :
    ∀ c₁ ∈ evenDavenportSystem, ∀ c₂ ∈ evenDavenportSystem,
      c₁ ≠ c₂ → ¬ Nat.Coprime c₁.modulus c₂.modulus := by
  decide

theorem coprimePairSum_evenDavenportSystem :
    coprimePairSum evenDavenportSystem = 0 :=
  coprimeCliqueSum_eq_zero_of_no_coprime (by omega) no_coprime_evenDavenportSystem

theorem coprimeTripleSum_evenDavenportSystem :
    coprimeTripleSum evenDavenportSystem = 0 :=
  coprimeCliqueSum_eq_zero_of_no_coprime (by omega) no_coprime_evenDavenportSystem

theorem reciprocalSum_evenDavenportSystem :
    reciprocalSum evenDavenportSystem = 7 / 6 := by
  unfold reciprocalSum evenDavenportSystem
  have h1 : (⟨1, 2⟩ : Congruence) ∉
      ({⟨2, 4⟩, ⟨0, 6⟩, ⟨4, 8⟩, ⟨8, 12⟩, ⟨16, 24⟩} : Finset Congruence) := by decide
  have h2 : (⟨2, 4⟩ : Congruence) ∉
      ({⟨0, 6⟩, ⟨4, 8⟩, ⟨8, 12⟩, ⟨16, 24⟩} : Finset Congruence) := by decide
  have h3 : (⟨0, 6⟩ : Congruence) ∉
      ({⟨4, 8⟩, ⟨8, 12⟩, ⟨16, 24⟩} : Finset Congruence) := by decide
  have h4 : (⟨4, 8⟩ : Congruence) ∉
      ({⟨8, 12⟩, ⟨16, 24⟩} : Finset Congruence) := by decide
  have h5 : (⟨8, 12⟩ : Congruence) ∉ ({⟨16, 24⟩} : Finset Congruence) := by decide
  rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3,
    Finset.sum_insert h4, Finset.sum_insert h5, Finset.sum_singleton]
  norm_num

/-- Auxiliary congruence `x ≡ 0 (mod 5 * (6 * k + 1))`, whose modulus is divisible by `5`
and coprime to `24`. -/
def tailCongruence (k : ℕ) : Congruence :=
  ⟨0, 5 * (6 * k + 1)⟩

theorem tailCongruence_injective : Function.Injective tailCongruence := by
  intro k₁ k₂ h
  simp only [tailCongruence, Congruence.mk.injEq, true_and] at h
  omega

/-- Explicit finite cluster of pairwise non-coprime moduli `5 * (6 * k + 1)` (`2 ≤ k < 2^(m + 1)`),
all coprime to `24`. -/
def fiveCoprimeSixTail (m : ℕ) : Finset Congruence :=
  (Finset.Ico 2 (2 ^ (m + 1))).image tailCongruence

theorem modulus_ge_65_of_mem_fiveCoprimeSixTail {m : ℕ} {c : Congruence}
    (hc : c ∈ fiveCoprimeSixTail m) : 65 ≤ c.modulus := by
  rcases Finset.mem_image.mp hc with ⟨k, hk, rfl⟩
  have hk2 : 2 ≤ k := (Finset.mem_Ico.mp hk).1
  simp only [tailCongruence]
  omega

theorem validModuli_fiveCoprimeSixTail (m : ℕ) : ValidModuli (fiveCoprimeSixTail m) := by
  intro c hc
  have h65 := modulus_ge_65_of_mem_fiveCoprimeSixTail hc
  omega

theorem five_dvd_of_mem_fiveCoprimeSixTail {m : ℕ} {c : Congruence}
    (hc : c ∈ fiveCoprimeSixTail m) : 5 ∣ c.modulus := by
  rcases Finset.mem_image.mp hc with ⟨k, _, rfl⟩
  exact ⟨6 * k + 1, rfl⟩

theorem no_coprime_fiveCoprimeSixTail (m : ℕ) :
    ∀ c₁ ∈ fiveCoprimeSixTail m, ∀ c₂ ∈ fiveCoprimeSixTail m,
      c₁ ≠ c₂ → ¬ Nat.Coprime c₁.modulus c₂.modulus := by
  intro c₁ hc₁ c₂ hc₂ _ hcop
  have hd₁ : 5 ∣ c₁.modulus := five_dvd_of_mem_fiveCoprimeSixTail hc₁
  have hd₂ : 5 ∣ c₂.modulus := five_dvd_of_mem_fiveCoprimeSixTail hc₂
  have hd : 5 ∣ Nat.gcd c₁.modulus c₂.modulus := Nat.dvd_gcd hd₁ hd₂
  rw [hcop.gcd_eq_one] at hd
  omega

theorem coprimePairSum_fiveCoprimeSixTail (m : ℕ) :
    coprimePairSum (fiveCoprimeSixTail m) = 0 :=
  coprimeCliqueSum_eq_zero_of_no_coprime (by omega) (no_coprime_fiveCoprimeSixTail m)

theorem coprimeTripleSum_fiveCoprimeSixTail (m : ℕ) :
    coprimeTripleSum (fiveCoprimeSixTail m) = 0 :=
  coprimeCliqueSum_eq_zero_of_no_coprime (by omega) (no_coprime_fiveCoprimeSixTail m)

theorem coprime_24_tailModulus (k : ℕ) : Nat.Coprime 24 (5 * (6 * k + 1)) := by
  have h6 : Nat.Coprime 6 (6 * k + 1) := by
    rw [Nat.Coprime, Nat.gcd_rec]
    have hmod : (6 * k + 1) % 6 = 1 := by omega
    rw [hmod]
    decide
  have h2 : Nat.Coprime 2 (6 * k + 1) := h6.coprime_dvd_left (by decide : 2 ∣ 6)
  have h3 : Nat.Coprime 3 (6 * k + 1) := h6.coprime_dvd_left (by decide : 3 ∣ 6)
  have h8 : Nat.Coprime 8 (6 * k + 1) := by
    have h4 : Nat.Coprime 4 (6 * k + 1) := h2.mul_left h2
    exact h2.mul_left h4
  have h24 : Nat.Coprime 24 (6 * k + 1) := h8.mul_left h3
  exact (by decide : Nat.Coprime 24 5).mul_right h24

theorem cross_coprime_evenDavenport_tail (m : ℕ) :
    ∀ c₁ ∈ evenDavenportSystem, ∀ c₂ ∈ fiveCoprimeSixTail m,
      Nat.Coprime c₁.modulus c₂.modulus := by
  intro c₁ hc₁ c₂ hc₂
  rcases Finset.mem_image.mp hc₂ with ⟨k, _, rfl⟩
  exact (coprime_24_tailModulus k).coprime_dvd_left
    (moduliDivide_24_evenDavenportSystem c₁ hc₁)

theorem disjoint_evenDavenport_tail (m : ℕ) :
    Disjoint evenDavenportSystem (fiveCoprimeSixTail m) := by
  rw [Finset.disjoint_left]
  intro c hc₁ hc₂
  have hle := modulus_le_24_of_mem_evenDavenportSystem hc₁
  have hge := modulus_ge_65_of_mem_fiveCoprimeSixTail hc₂
  omega

/-- Bipartite distinct covering system `evenDavenportSystem ∪ fiveCoprimeSixTail m`. -/
def counterexampleSystem (m : ℕ) : Finset Congruence :=
  evenDavenportSystem ∪ fiveCoprimeSixTail m

theorem validModuli_counterexampleSystem (m : ℕ) :
    ValidModuli (counterexampleSystem m) :=
  validModuli_evenDavenportSystem.union (validModuli_fiveCoprimeSixTail m)

theorem isDistinctModuli_counterexampleSystem (m : ℕ) :
    IsDistinctModuli (counterexampleSystem m) := by
  intro c₁ hc₁ c₂ hc₂ hmod
  rcases Finset.mem_union.mp hc₁ with h₁ | h₁ <;> rcases Finset.mem_union.mp hc₂ with h₂ | h₂
  · exact isDistinctModuli_evenDavenportSystem c₁ h₁ c₂ h₂ hmod
  · exfalso
    have hle := modulus_le_24_of_mem_evenDavenportSystem h₁
    have hge := modulus_ge_65_of_mem_fiveCoprimeSixTail h₂
    omega
  · exfalso
    have hle := modulus_le_24_of_mem_evenDavenportSystem h₂
    have hge := modulus_ge_65_of_mem_fiveCoprimeSixTail h₁
    omega
  · rcases Finset.mem_image.mp h₁ with ⟨k₁, _, rfl⟩
    rcases Finset.mem_image.mp h₂ with ⟨k₂, _, rfl⟩
    have hk : k₁ = k₂ := by
      simp only [tailCongruence] at hmod
      omega
    rw [hk]

theorem coversAllInt_counterexampleSystem (m : ℕ) :
    CoversAllInt (counterexampleSystem m) := by
  intro x
  rcases coversAllInt_evenDavenportSystem x with ⟨c, hc, hcov⟩
  exact ⟨c, Finset.mem_union_left _ hc, hcov⟩

theorem coveredDensity_counterexampleSystem (m : ℕ) :
    coveredDensity (counterexampleSystem m) = 1 :=
  (coversAllInt_iff_coveredDensity_eq_one (validModuli_counterexampleSystem m)).mp
    (coversAllInt_counterexampleSystem m)

theorem coprimeTripleSum_counterexampleSystem (m : ℕ) :
    coprimeTripleSum (counterexampleSystem m) = 0 := by
  unfold counterexampleSystem coprimeTripleSum
  have h3 := coprimeCliqueSum_union_of_coprime
    (disjoint_evenDavenport_tail m) (cross_coprime_evenDavenport_tail m) 3
  have ha3 : natAntidiag 3 = {(0, 3), (1, 2), (2, 1), (3, 0)} := by decide
  rw [h3, ha3]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
    OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat, Nat.succ_ne_self, false_and, and_false, or_self,
    not_false_eq_true, Finset.sum_singleton]
  have he2 : coprimeCliqueSum 2 evenDavenportSystem = 0 := coprimePairSum_evenDavenportSystem
  have he3 : coprimeCliqueSum 3 evenDavenportSystem = 0 := coprimeTripleSum_evenDavenportSystem
  have ht2 : coprimeCliqueSum 2 (fiveCoprimeSixTail m) = 0 := coprimePairSum_fiveCoprimeSixTail m
  have ht3 : coprimeCliqueSum 3 (fiveCoprimeSixTail m) = 0 := coprimeTripleSum_fiveCoprimeSixTail m
  rw [he2, he3, ht2, ht3]
  ring

theorem coprimeBonferroniBound_counterexampleSystem (m : ℕ) :
    coprimeBonferroniBound (counterexampleSystem m) =
      1 - (1 / 6 : ℚ) * (reciprocalSum (fiveCoprimeSixTail m) - 1) := by
  unfold counterexampleSystem
  rw [coprimeBonferroniBound_union_of_coprime
    (disjoint_evenDavenport_tail m) (cross_coprime_evenDavenport_tail m)]
  rw [reciprocalSum_evenDavenportSystem, coprimePairSum_evenDavenportSystem,
    coprimeTripleSum_evenDavenportSystem, coprimePairSum_fiveCoprimeSixTail,
    coprimeTripleSum_fiveCoprimeSixTail]
  ring

/-- Dyadic Cauchy condensation lower bound on a single block `2^j ≤ k < 2^(j + 1)` (`j ≥ 1`). -/
theorem dyadicBlock_tail_lower_bound (j : ℕ) :
    (1 / 60 : ℚ) ≤ ∑ k ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)),
      ((1 : ℚ) / ((5 * (6 * k + 1) : ℕ) : ℚ)) := by
  have hpow_pos : 0 < 2 ^ j := Nat.pos_of_ne_zero (by positivity)
  have hle : ∀ k ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)),
      (1 : ℚ) / (60 * (2 ^ j : ℚ)) ≤ (1 : ℚ) / ((5 * (6 * k + 1) : ℕ) : ℚ) := by
    intro k hk
    have hklt : k < 2 ^ (j + 1) := (Finset.mem_Ico.mp hk).2
    have hpow2 : 2 ^ (j + 1) = 2 * 2 ^ j := by ring
    have hnat : 5 * (6 * k + 1) ≤ 60 * 2 ^ j := by omega
    have hpos : (0 : ℚ) < ((5 * (6 * k + 1) : ℕ) : ℚ) := by positivity
    exact one_div_le_one_div_of_le hpos (by exact_mod_cast hnat)
  have hsum := Finset.card_nsmul_le_sum (Finset.Ico (2 ^ j) (2 ^ (j + 1)))
    (fun k => (1 : ℚ) / ((5 * (6 * k + 1) : ℕ) : ℚ))
    ((1 : ℚ) / (60 * (2 ^ j : ℚ))) hle
  have hcard : (Finset.Ico (2 ^ j) (2 ^ (j + 1))).card = 2 ^ j := by
    rw [Nat.card_Ico]
    have hpow2 : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by ring
    omega
  rw [hcard, nsmul_eq_mul] at hsum
  have hcancel : ((2 ^ j : ℕ) : ℚ) * ((1 : ℚ) / (60 * (2 ^ j : ℚ))) = 1 / 60 := by
    have hne : (2 ^ j : ℚ) ≠ 0 := by positivity
    push_cast
    field_simp
  linarith

theorem reciprocalSum_fiveCoprimeSixTail_ge (m : ℕ) :
    (m : ℚ) / 60 ≤ reciprocalSum (fiveCoprimeSixTail m) := by
  unfold reciprocalSum fiveCoprimeSixTail
  rw [Finset.sum_image (fun a _ b _ h => tailCongruence_injective h)]
  induction m with
  | zero =>
    simp
  | succ n ih =>
    have h2le : 2 ≤ 2 ^ (n + 1) := by
      have h1 : 2 ^ 1 ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      simpa using h1
    have hpowle : 2 ^ (n + 1) ≤ 2 ^ (n + 2) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hunion : Finset.Ico 2 (2 ^ (n + 2)) =
        Finset.Ico 2 (2 ^ (n + 1)) ∪ Finset.Ico (2 ^ (n + 1)) (2 ^ (n + 2)) :=
      (Finset.Ico_union_Ico_eq_Ico h2le hpowle).symm
    have hdisj : Disjoint (Finset.Ico 2 (2 ^ (n + 1)))
        (Finset.Ico (2 ^ (n + 1)) (2 ^ (n + 2))) :=
      Finset.Ico_disjoint_Ico_consecutive 2 (2 ^ (n + 1)) (2 ^ (n + 2))
    rw [hunion, Finset.sum_union hdisj]
    have hblock : (1 / 60 : ℚ) ≤ ∑ k ∈ Finset.Ico (2 ^ (n + 1)) (2 ^ (n + 2)),
        (1 : ℚ) / ((tailCongruence k).modulus : ℚ) := by
      simpa [tailCongruence] using dyadicBlock_tail_lower_bound (n + 1)
    push_cast
    linarith

/-- **Independent Formalization of Majchrzak's Triangle-Free Divergence (`doi:10.5281/zenodo.24408596`, §§1–3)**:
for every rational threshold `K : ℚ`, there exists a finite distinct covering system `S` of `ℤ`
(`ValidModuli S`, `IsDistinctModuli S`, `CoversAllInt S`, hence `coveredDensity S = 1`) whose
coprime graph is triangle-free (`coprimeTripleSum S = 0`) and yet satisfies
`coprimeBonferroniBound S < K`. -/
theorem exists_distinct_covering_bonferroni_lt_any (K : ℚ) :
    ∃ S : Finset Congruence,
      ValidModuli S ∧ IsDistinctModuli S ∧ CoversAllInt S ∧
        coveredDensity S = 1 ∧ coprimeTripleSum S = 0 ∧
        coprimeBonferroniBound S < K := by
  set q : ℚ := 7 - 6 * K
  set t : ℕ := q.num.toNat + 1
  set m : ℕ := 60 * t
  refine ⟨counterexampleSystem m, validModuli_counterexampleSystem m,
    isDistinctModuli_counterexampleSystem m, coversAllInt_counterexampleSystem m,
    coveredDensity_counterexampleSystem m, coprimeTripleSum_counterexampleSystem m, ?_⟩
  have hrec := reciprocalSum_fiveCoprimeSixTail_ge m
  have hm : (m : ℚ) / 60 = (t : ℚ) := by
    dsimp [m]
    push_cast
    ring
  rw [hm] at hrec
  have ht : 7 - 6 * K < (t : ℚ) := by
    have hq_eq : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
    have hden1 : (1 : ℚ) ≤ (q.den : ℚ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr q.den_nz
    have hnum_le : (q.num : ℚ) ≤ (q.num.toNat : ℚ) := by
      exact_mod_cast Int.self_le_toNat q.num
    have hdiv1 : (q.num : ℚ) / (q.den : ℚ) ≤ (q.num.toNat : ℚ) / (q.den : ℚ) :=
      div_le_div_of_nonneg_right hnum_le (by linarith)
    have hdiv2 : (q.num.toNat : ℚ) / (q.den : ℚ) ≤ (q.num.toNat : ℚ) :=
      div_le_self (by positivity) hden1
    have ht_cast : (t : ℚ) = (q.num.toNat : ℚ) + 1 := by
      dsimp [t]; push_cast; ring
    change q < (t : ℚ)
    linarith
  rw [coprimeBonferroniBound_counterexampleSystem m]
  linarith

/-- Concrete instantiation refuting both the unrestricted density bound and the covering
nonexistence criterion of Theorem 1.9 (`arXiv:2605.18644`): there exists a finite triangle-free
distinct covering system `S` of `ℤ` with `coprimeBonferroniBound S < 1 = coveredDensity S`
(and in fact `coprimeBonferroniBound S < 0`). -/
theorem exists_distinct_covering_bonferroni_neg :
    ∃ S : Finset Congruence,
      ValidModuli S ∧ IsDistinctModuli S ∧ CoversAllInt S ∧
        coveredDensity S = 1 ∧ coprimeTripleSum S = 0 ∧
        coprimeBonferroniBound S < 0 ∧ coprimeBonferroniBound S < coveredDensity S := by
  rcases exists_distinct_covering_bonferroni_lt_any 0 with
    ⟨S, hval, hdist, hcov, hdens, htri, hneg⟩
  exact ⟨S, hval, hdist, hcov, hdens, htri, hneg, by linarith⟩

end TruthMines.SmoothCoveringSystems
