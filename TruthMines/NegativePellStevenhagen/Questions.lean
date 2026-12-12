import TruthMines.Frontier
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TruthMines.NegativePellStevenhagen.PellNormAndParityCore
import TruthMines.NegativePellStevenhagen.RedeiMatrixAndFourRankObstruction
import TruthMines.NegativePellStevenhagen.SymmetricBinaryMatrixDensity

/-!
# Named Questions and Frontier for the Negative Pell Equation and Stevenhagen's Conjecture

Stevenhagen's conjecture (1993) predicts that among positive squarefree integers `d > 1`
with no prime factor `p ≡ 3 [MOD 4]`, the asymptotic proportion for which the negative Pell
equation `x^2 - d * y^2 = -1` is solvable in integers equals

`α_Stev = 1 - ∏_{m=0}^{∞} (1 - 2^{-(2m+1)}) = 1 - ∏_{j=1}^{∞} (1 + 2^{-j})^{-1} ≈ 0.5805775582`.

Following Fouvry–Klüners (2010, `≥ 5/4 · α_FK ≈ 0.524`) and Chan–Koymans–Milovic–Pagano
(2019, `≥ 0.538`), Koymans–Pagano (2022, arXiv:2201.13424) established the asymptotic density
`α_Stev`. Effective power-saving error bounds and thin-family densities remain open.

This module registers our formally verified components and the frontier statements:
- `StevenhagenNegativePellDensity`: the exact asymptotic density statement (`α_Stev`).
- `NegativePellPowerSavingError`: open effective power-saving error term `O(X^{1 - δ})`.
- `NegativePellThinTwoPrimeDensity`: open quantitative density for two-prime
  admissible products `d = p * q` with `(p / q) = 1`.
-/

namespace TruthMines.NegativePellStevenhagen

open Filter

/-- Finite set of admissible squarefree bases `d ∈ [2, X]` with no prime `p ≡ 3 [MOD 4]`. -/
noncomputable def admissiblePellSet (X : ℕ) : Finset ℕ :=
  letI := Classical.propDecidable
  (Finset.Icc 2 X).filter IsAdmissiblePellBase

/-- Subset of `admissiblePellSet X` where `x^2 - d * y^2 = -1` is solvable in `ℤ`. -/
noncomputable def negativePellSolvableSet (X : ℕ) : Finset ℕ :=
  letI := Classical.propDecidable
  (admissiblePellSet X).filter HasNegativePellSolution

/-- Stevenhagen's constant `α_Stev = sup_n (1 - ∏_{m=0}^{n-1} (1 - 2^{-(2m+1)}))`. -/
noncomputable def stevenhagenLimit : ℝ :=
  ⨆ n : ℕ, (stevenhagenPartial n : ℝ)

theorem stevenhagenPartial_mono {n m : ℕ} (hnm : n ≤ m) :
    stevenhagenPartial n ≤ stevenhagenPartial m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
  have hs := (oddMinusPartial_sandwich n k).2
  unfold stevenhagenPartial
  linarith

theorem stevenhagenPartial_lt_one (n : ℕ) : stevenhagenPartial n < 1 := by
  have hpos : 0 < oddMinusPartial n (1 / 2) := by
    unfold oddMinusPartial
    refine Finset.prod_pos fun i _ => ?_
    have : (1 / 2 : ℚ) ^ (2 * i + 1) < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
    linarith
  unfold stevenhagenPartial
  linarith

theorem stevenhagenLimit_bounds :
    (58057 / 100000 : ℝ) < stevenhagenLimit ∧ stevenhagenLimit < (58058 / 100000 : ℝ) := by
  have hbdd : BddAbove (Set.range (fun n : ℕ => (stevenhagenPartial n : ℝ))) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨n, rfl⟩
    simpa using (Rat.cast_le (K := ℝ)).mpr (stevenhagenPartial_lt_one n).le
  have hlo : (58057 / 100000 : ℝ) < (stevenhagenPartial 9 : ℝ) := by
    have hq : (58057 / 100000 : ℚ) < stevenhagenPartial 9 := (stevenhagenPartial_bounds 0).1
    simpa using (Rat.cast_lt (K := ℝ)).mpr hq
  have hle : (stevenhagenPartial 9 : ℝ) ≤ stevenhagenLimit :=
    le_ciSup hbdd 9
  have hsup : ∀ n : ℕ, (stevenhagenPartial n : ℝ) ≤
      ((1 - oddMinusPartial 9 (1 / 2) * (1 - (4 / 3 : ℚ) * (1 / 2 : ℚ) ^ (2 * 9 + 1)) : ℚ) : ℝ) := by
    intro n
    apply (Rat.cast_le (K := ℝ)).mpr
    rcases le_or_gt 9 n with h | h
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
      unfold stevenhagenPartial
      linarith [(oddMinusPartial_sandwich 9 k).1]
    · have hm := stevenhagenPartial_mono h.le
      refine le_trans hm ?_
      unfold stevenhagenPartial
      linarith [(oddMinusPartial_sandwich 9 0).1]
  have hle_tight : stevenhagenLimit ≤
      ((1 - oddMinusPartial 9 (1 / 2) * (1 - (4 / 3 : ℚ) * (1 / 2 : ℚ) ^ (2 * 9 + 1)) : ℚ) : ℝ) :=
    ciSup_le hsup
  have hlt_q : (1 - oddMinusPartial 9 (1 / 2) * (1 - (4 / 3 : ℚ) * (1 / 2 : ℚ) ^ (2 * 9 + 1)) : ℚ) <
      (58058 / 100000 : ℚ) := by
    have hval : oddMinusPartial 9 (1 / 2) =
        (1 - (1 / 2 : ℚ) ^ 1) * (1 - (1 / 2 : ℚ) ^ 3) * (1 - (1 / 2 : ℚ) ^ 5) *
        (1 - (1 / 2 : ℚ) ^ 7) * (1 - (1 / 2 : ℚ) ^ 9) * (1 - (1 / 2 : ℚ) ^ 11) *
        (1 - (1 / 2 : ℚ) ^ 13) * (1 - (1 / 2 : ℚ) ^ 15) * (1 - (1 / 2 : ℚ) ^ 17) := by
      simp only [oddMinusPartial, Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
    rw [hval]
    norm_num
  have hlt_r : ((1 - oddMinusPartial 9 (1 / 2) * (1 - (4 / 3 : ℚ) * (1 / 2 : ℚ) ^ (2 * 9 + 1)) : ℚ) : ℝ) <
      (58058 / 100000 : ℝ) := by
    simpa using (Rat.cast_lt (K := ℝ)).mpr hlt_q
  exact ⟨lt_of_lt_of_le hlo hle, lt_of_le_of_lt hle_tight hlt_r⟩

/-- Stevenhagen's negative Pell density conjecture (proved by Koymans–Pagano 2022). -/
def StevenhagenDensityStatement : Prop :=
  Tendsto (fun X : ℕ => ((negativePellSolvableSet X).card : ℝ) / ((admissiblePellSet X).card : ℝ))
    atTop (nhds stevenhagenLimit)

/-- Open problem: effective power-saving error bound for the negative Pell density. -/
def PowerSavingErrorStatement : Prop :=
  ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧
    ∀ X : ℕ, 2 ≤ X →
      |((negativePellSolvableSet X).card : ℝ) -
        stevenhagenLimit * ((admissiblePellSet X).card : ℝ)| ≤ C * (X : ℝ) ^ (1 - δ)

/-- Open problem: thin quadratic two-prime density when `(p / q) = 1` (quadratic residue mod `q`). -/
def ThinTwoPrimeSplitDensityStatement : Prop :=
  ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧
    Tendsto (fun X : ℕ =>
      letI := Classical.propDecidable
      let S := (Finset.Icc 2 X).filter (fun d =>
        ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p % 4 = 1 ∧ q % 4 = 1 ∧
          d = p * q ∧ ∃ z : ℤ, (z ^ 2 - (p : ℤ)) % (q : ℤ) = 0)
      ((S.filter HasNegativePellSolution).card : ℝ) / (S.card : ℝ))
      atTop (nhds θ)

@[open_question, search_keys "negative Pell equation" "Stevenhagen conjecture" "narrow class group"]
def StevenhagenNegativePellDensity : Prop := StevenhagenDensityStatement

@[open_question, search_keys "negative Pell equation" "power-saving error term" "effective density"]
def NegativePellPowerSavingError : Prop := PowerSavingErrorStatement

@[open_question, search_keys "negative Pell equation" "two-prime products" "Scholz reciprocity"]
def NegativePellThinTwoPrimeDensity : Prop := ThinTwoPrimeSplitDensityStatement

end TruthMines.NegativePellStevenhagen
