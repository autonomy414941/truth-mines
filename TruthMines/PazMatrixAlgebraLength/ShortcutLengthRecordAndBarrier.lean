import TruthMines.PazMatrixAlgebraLength.JordanAndSquareZeroDescent
import TruthMines.PazMatrixAlgebraLength.ShortcutAnalyticalBounds

/-!
# Candidate-B Direct-Finish Shortcut Bounds and Two-Branch Descent Game Barriers

This module establishes:

1. **Uniform All-`n` Matrix-Algebra Length Bound (`n ≥ 2`, arbitrary field `F`)**
   (`subsetLength_le_uniformShortcutLengthBound`):
   $$\ell(S) \le 2n \log_2 n - 2n \log_2 \log_2 n + 3n,$$
   strictly improving Florian Ito Sprung's July 2026 Theorem A (`+ 5n`, `arXiv:2607.16679v2`)
   for every `n ≥ 2` and breaking below the `+ 4n + o(n)` threshold noted in Sprung's Remark 3.2
   and Footnote 8.
2. **Asymptotic Matrix-Algebra Length Bound (`n ≥ 16`, arbitrary field `F`)**
   (`subsetLength_le_asymptoticShortcutLengthBound`):
   $$\ell(S) \le 2n \log_2 n - 2n \log_2 \log_2 n + \frac{3}{2}n +
     6 \frac{n \log_2 \log_2 n}{\log_2 n}.$$
3. **Adversarial Lower-Bound Barriers for Two-Branch Rank-Descent Games**
   (`exists_adversary_gt_three_halves_n_unsharpened`, `exists_adversary_gt_one_n_sharpened`,
   and `exists_adversary_shitov_cutoff_gt_three_n`):
   on every dimension `n = 2 ^ (2 ^ u)` (`u ≥ 3`), there exists a valid transition adversary
   forcing **every** adaptive finite-depth strategy tree `t : DescentTree` to pay strictly more
   than `2 n log₂ n - 2 n log₂ log₂ n + (3 / 2) n` from the unsharpened Claim-11 state `(n / 2, 4)`
   and strictly more than `2 n log₂ n - 2 n log₂ log₂ n + n` even from the sharpened state
   `(n / 2, 3)` (within `n / 2` of our `+ (3 / 2) n + o(n)` upper bound), while forcing **every**
   Shitov–Sprung fixed `4n / ρ`-cutoff strategy (`evalShitovCutoff`, for any adaptive stopping rule
   `shouldStop : ℕ → ℕ → Bool`) strictly above `2 n log₂ n - 2 n log₂ log₂ n + 3 n`.
-/

set_option autoImplicit false

open scoped Matrix BigOperators

namespace TruthMines.PazMatrixAlgebraLength

section IrreducibleAndAllDimensionBounds

/-- Unified rank-descent engine over an algebraically closed field `K`: given stopping threshold
`R > 1`, normalized target bound `target ≥ 4`, and shortcut threshold schedule `tauFn : ℝ → ℝ`
satisfying the four shortcut branch inequalities, every irreducible subset `S ⊆ Mat_n(K)` (`n ≥ 6`)
satisfies `(subsetLength K S : ℝ) ≤ (n : ℝ) * target`. -/
theorem irreducible_shortcut_bound_of_branches {K : Type*} [Field K] [IsAlgClosed K]
    {n : ℕ} (hn : 6 ≤ n) {S : Set (Matrix (Fin n) (Fin n) K)}
    (hIrr : IsIrreducibleMatrixSet K S)
    {R target : ℝ} (tauFn : ℝ → ℝ)
    (hTargetFour : 4 ≤ target) (hRgtOne : 1 < R)
    (hRfinish : 1 ≤ (R - 1) * (target - R - 1))
    (hBranchZero : ∀ rNat : ℕ, 2 ≤ rNat → (rNat : ℝ) ≤ R →
      (rNat : ℝ) + 1 +
        (2 * binLog (n : ℝ) - (1 / 2 : ℝ) - 2 * binLog (rNat : ℝ)) / (rNat : ℝ) ≤ target)
    (hBranchesOne : ∀ rNat : ℕ, R < (rNat : ℝ) → 2 * rNat ≤ n →
      let r := (rNat : ℝ)
      let lam := (2 * binLog (n : ℝ) - (1 / 2 : ℝ) - 2 * binLog r) / r
      let tau := tauFn r
      2 < tau ∧
        4 + 2 * lam ≤ target ∧
        tau + 2 / tau + 1 + 2 * lam ≤ target ∧
        2 * binLog (n : ℝ) + (3 / 2 : ℝ) - 2 * binLog r +
          (r - 1) * min (4 / r) (2 / tau) ≤ target) :
    (subsetLength K S : ℝ) ≤ (n : ℝ) * target := by
  have hGenTop : generatedSubalgebra K S = ⊤ :=
    burnside_generatedSubalgebra_eq_top (by omega) hIrr
  have hnRealPos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  set L : ℝ := binLog (n : ℝ) with hLdef
  obtain ⟨lamInit, HInit, hHInitSpan, hHInitSq, hHInitRankPos, hInitCases⟩ :=
    exists_initial_squareZero_sharpened (by omega : 2 ≤ n) hIrr
  rcases hInitCases with ⟨hRankOne, hLamInitLe⟩ | ⟨hRankTwo, hTwoRankLe, hInvInit⟩
  · have hPap := pappacena_finishing_le hGenTop hHInitSpan hHInitRankPos
    rw [hRankOne] at hPap
    have hNatBound : subsetLength K S ≤ 4 * n := by omega
    have hRealBound : (subsetLength K S : ℝ) ≤ 4 * (n : ℝ) := by exact_mod_cast hNatBound
    nlinarith only [hRealBound, hTargetFour, hnRealPos]
  · -- Strong induction on `m = H.rank`:
    suffices hInd : ∀ m : ℕ, ∀ (lam : ℕ) (H : Matrix (Fin n) (Fin n) K),
        H.rank = m → H ∈ wordSpan K S lam → H * H = 0 →
        2 ≤ m → 2 * m ≤ n →
        (lam : ℝ) * (m : ℝ) + 2 * (n : ℝ) * binLog (m : ℝ) ≤
          2 * (n : ℝ) * L - (n : ℝ) / 2 →
        (subsetLength K S : ℝ) ≤ (n : ℝ) * target by
      exact hInd HInit.rank lamInit HInit rfl hHInitSpan hHInitSq hRankTwo hTwoRankLe
        (by simpa [← hLdef] using hInvInit)
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro lam H hHm hHspan hHsq hmTwo hTwoMLe hInv
      have hmPosReal : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      have hLamUpper : (lam : ℝ) ≤
          (n : ℝ) * ((2 * L - (1 / 2 : ℝ) - 2 * binLog (m : ℝ)) / (m : ℝ)) := by
        rw [mul_div_assoc', le_div_iff₀ hmPosReal]
        linarith
      by_cases hmLeR : (m : ℝ) ≤ R
      · have hPap := pappacena_finishing_le hGenTop hHspan (by omega)
        rw [hHm] at hPap
        have hPapNat : subsetLength K S ≤ m * n + n + lam := by omega
        have hPapReal : (subsetLength K S : ℝ) ≤ (m : ℝ) * (n : ℝ) + (n : ℝ) + (lam : ℝ) := by
          exact_mod_cast hPapNat
        have hBZero := hBranchZero m hmTwo hmLeR
        have hMulN := mul_le_mul_of_nonneg_left hBZero (le_of_lt hnRealPos)
        linarith
      · push Not at hmLeR
        have hHalfLog : 2 * binLog (m : ℝ) ≤ 2 * L - 2 := by
          have hTwoMR : 2 * (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hTwoMLe
          have hMono := binLog_mono (by positivity) hTwoMR
          rw [binLog_mul (by norm_num) hmPosReal, binLog_two, ← hLdef] at hMono
          linarith
        obtain ⟨hTauGtTwo, hOneC, hOneB, hOneA⟩ := hBranchesOne m hmLeR hTwoMLe
        set r : ℝ := (m : ℝ) with hrDef
        set lamNorm : ℝ := (2 * L - (1 / 2 : ℝ) - 2 * binLog r) / r with hLamNormDef
        set tau : ℝ := tauFn r with hTauDef
        have hrPos : 0 < r := hmPosReal
        have hTauPos : 0 < tau := by linarith
        obtain ⟨k, δ, HA, HB, hkPos, hkSuccLe, hδGeTwo,
          hHAspan, hHAsq, hHArankPos, hHArankMul,
          hHBspan, hHBsq, hHBrankPos, hHBrankMul⟩ :=
          exists_two_branch_squareZero_step hIrr hHspan hHsq (hHm.symm ▸ hmTwo)
        rw [hHm] at hHArankMul
        by_cases hkGtFour : (4 * (n : ℝ)) / r < ((k + 1 : ℕ) : ℝ)
        · -- Candidate B halves rank and preserves `InvI` (or finishes immediately if `HB.rank = 1`):
          have hTwoHBLt : 2 * HB.rank < m := by
            by_contra hNotLt
            have hGe : r ≤ 2 * (HB.rank : ℝ) := by
              rw [hrDef]; exact_mod_cast (Nat.le_of_not_lt hNotLt)
            have hHBRealPos : (0 : ℝ) < (HB.rank : ℝ) := by exact_mod_cast hHBrankPos
            have hProdLt : ((4 * (n : ℝ)) / r) * (HB.rank : ℝ) <
                ((k + 1 : ℕ) : ℝ) * (HB.rank : ℝ) :=
              mul_lt_mul_of_pos_right hkGtFour hHBRealPos
            have hProdLe : ((k + 1 : ℕ) : ℝ) * (HB.rank : ℝ) ≤ 2 * (n : ℝ) := by
              exact_mod_cast hHBrankMul
            have hLeftGe : 2 * (n : ℝ) ≤ ((4 * (n : ℝ)) / r) * (HB.rank : ℝ) := by
              rw [div_mul_eq_mul_div, le_div_iff₀ hrPos]
              nlinarith only [hGe, hnRealPos]
            linarith
          rcases eq_or_lt_of_le hHBrankPos with hHBOne | hHBGtOne
          · have hPap := pappacena_finishing_le hGenTop hHBspan hHBrankPos
            have hPapNat : subsetLength K S ≤ 3 * n + 2 * lam := by
              have : HB.rank = 1 := hHBOne.symm
              rw [this] at hPap
              omega
            have hPapReal : (subsetLength K S : ℝ) ≤ 3 * (n : ℝ) + 2 * (lam : ℝ) := by
              exact_mod_cast hPapNat
            have hMulN := mul_le_mul_of_nonneg_left hOneC (le_of_lt hnRealPos)
            linarith
          · have hHBTwo : 2 ≤ HB.rank := Nat.succ_le_of_lt hHBGtOne
            have hHBLtM : HB.rank < m := by omega
            have hTwoHBLeN : 2 * HB.rank ≤ n := by omega
            have hHBPosReal : (0 : ℝ) < (HB.rank : ℝ) := by exact_mod_cast hHBrankPos
            have hTwoHBReal : 2 * (HB.rank : ℝ) ≤ r := by
              rw [hrDef]; exact_mod_cast (le_of_lt hTwoHBLt)
            have hLogHB : binLog (HB.rank : ℝ) ≤ binLog r - 1 := by
              have hM := binLog_mono (by positivity) hTwoHBReal
              rw [binLog_mul (by norm_num) hHBPosReal, binLog_two] at hM
              linarith
            have hkHBLe : (k : ℝ) * (HB.rank : ℝ) ≤ 2 * (n : ℝ) := by
              have hCast : ((k : ℝ) + 1) * (HB.rank : ℝ) ≤ 2 * (n : ℝ) := by
                exact_mod_cast hHBrankMul
              nlinarith only [hCast, hHBPosReal]
            have hLamNonneg : (0 : ℝ) ≤ (lam : ℝ) := Nat.cast_nonneg lam
            have hInvHB : ((2 * lam + k : ℕ) : ℝ) * (HB.rank : ℝ) +
                2 * (n : ℝ) * binLog (HB.rank : ℝ) ≤
                2 * (n : ℝ) * L - (n : ℝ) / 2 := by
              push_cast
              have hLamTerm : (lam : ℝ) * (2 * (HB.rank : ℝ)) ≤ (lam : ℝ) * r :=
                mul_le_mul_of_nonneg_left hTwoHBReal hLamNonneg
              have hLogTerm : 2 * (n : ℝ) * binLog (HB.rank : ℝ) ≤
                  2 * (n : ℝ) * binLog r - 2 * (n : ℝ) := by
                nlinarith only [hLogHB, hnRealPos]
              linarith [hInv]
            exact ih HB.rank hHBLtM (2 * lam + k) HB rfl hHBspan hHBsq hHBTwo hTwoHBLeN hInvHB
        · push Not at hkGtFour
          have hHALtM : HA.rank < m := by
            have : HA.rank * 2 ≤ HA.rank * δ := Nat.mul_le_mul_left HA.rank hδGeTwo
            omega
          have _ := hRgtOne
          have _ := hRfinish
          by_cases hHATwo : 2 ≤ HA.rank
          · -- Whenever `2 ≤ HA.rank`, Candidate A preserves `InvI` (even if `HA.rank ≤ R`!):
            have hTwoHALeN : 2 * HA.rank ≤ n := by omega
            have hHAPosReal : (0 : ℝ) < (HA.rank : ℝ) := by exact_mod_cast hHArankPos
            have hδPosReal : (0 : ℝ) < (δ : ℝ) := by exact_mod_cast (by omega : 0 < δ)
            have hHAMulReal : (HA.rank : ℝ) * (δ : ℝ) ≤ r := by
              rw [hrDef]; exact_mod_cast hHArankMul
            have hLogHA : binLog (HA.rank : ℝ) + binLog (δ : ℝ) ≤ binLog r := by
              rw [← binLog_mul hHAPosReal hδPosReal]
              exact binLog_mono (mul_pos hHAPosReal hδPosReal) hHAMulReal
            have hkRealLe : (k : ℝ) ≤ (4 * (n : ℝ)) / r := by
              have hSuccCast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
              linarith
            have hLamNonneg : (0 : ℝ) ≤ (lam : ℝ) := Nat.cast_nonneg lam
            have hTermOne : (δ : ℝ) * (lam : ℝ) * (HA.rank : ℝ) ≤ (lam : ℝ) * r := by
              have : (δ : ℝ) * (HA.rank : ℝ) ≤ r := by linarith
              nlinarith only [this, hLamNonneg]
            have hTermTwo : ((δ : ℝ) - 1) * (k : ℝ) * (HA.rank : ℝ) ≤
                (n : ℝ) * (4 * (1 - 1 / (δ : ℝ))) := by
              have hδSubNonneg : (0 : ℝ) ≤ (δ : ℝ) - 1 := by
                have : (2 : ℝ) ≤ (δ : ℝ) := by exact_mod_cast hδGeTwo
                linarith
              have hStepK : ((δ : ℝ) - 1) * (k : ℝ) * (HA.rank : ℝ) ≤
                  ((δ : ℝ) - 1) * ((4 * (n : ℝ)) / r) * (r / (δ : ℝ)) := by
                have hHALeDiv : (HA.rank : ℝ) ≤ r / (δ : ℝ) :=
                  (le_div_iff₀ hδPosReal).mpr hHAMulReal
                have hFirst : (k : ℝ) * (HA.rank : ℝ) ≤ ((4 * (n : ℝ)) / r) * (r / (δ : ℝ)) :=
                  mul_le_mul hkRealLe hHALeDiv (le_of_lt hHAPosReal) (by positivity)
                calc
                  ((δ : ℝ) - 1) * (k : ℝ) * (HA.rank : ℝ) =
                      ((δ : ℝ) - 1) * ((k : ℝ) * (HA.rank : ℝ)) := by ring
                  _ ≤ ((δ : ℝ) - 1) * (((4 * (n : ℝ)) / r) * (r / (δ : ℝ))) :=
                      mul_le_mul_of_nonneg_left hFirst hδSubNonneg
                  _ = ((δ : ℝ) - 1) * ((4 * (n : ℝ)) / r) * (r / (δ : ℝ)) := by ring
              have hSimp : ((δ : ℝ) - 1) * ((4 * (n : ℝ)) / r) * (r / (δ : ℝ)) =
                  (n : ℝ) * (4 * (1 - 1 / (δ : ℝ))) := by
                field_simp [ne_of_gt hrPos, ne_of_gt hδPosReal]
              linarith
            have hFourSub := four_mul_one_sub_inv_sub_two_binLog_nonpos hδGeTwo
            have hInvHA : ((δ * lam + (δ - 1) * k : ℕ) : ℝ) * (HA.rank : ℝ) +
                2 * (n : ℝ) * binLog (HA.rank : ℝ) ≤
                2 * (n : ℝ) * L - (n : ℝ) / 2 := by
              have hSubCast : ((δ - 1 : ℕ) : ℝ) = (δ : ℝ) - 1 := by
                rw [Nat.cast_sub (by omega : 1 ≤ δ), Nat.cast_one]
              push_cast [hSubCast]
              nlinarith only [hTermOne, hTermTwo, hLogHA, hFourSub, hnRealPos, hInv]
            exact ih HA.rank hHALtM (δ * lam + (δ - 1) * k) HA rfl hHAspan hHAsq
              hHATwo hTwoHALeN hInvHA
          · -- `HA.rank = 1`: compare `k + 1` against `(2 * n) / tau`!
            have hHAOne : HA.rank = 1 := by omega
            by_cases hkGtTau : (2 * (n : ℝ)) / tau < ((k + 1 : ℕ) : ℝ)
            · -- Candidate-B direct-finish shortcut (`Branch 1b` / `Branch 1c`):
              have hPap := pappacena_finishing_le hGenTop hHBspan hHBrankPos
              have hPapNat : subsetLength K S ≤ HB.rank * n + (k + 1) + n + 2 * lam := by omega
              have hPapReal : (subsetLength K S : ℝ) ≤
                  (HB.rank : ℝ) * (n : ℝ) + ((k + 1 : ℕ) : ℝ) + (n : ℝ) + 2 * (lam : ℝ) := by
                exact_mod_cast hPapNat
              set t : ℝ := ((k + 1 : ℕ) : ℝ) with htDef
              have htPos : 0 < t := by rw [htDef]; exact_mod_cast (by omega : 0 < k + 1)
              have htHigh : t ≤ (n : ℝ) := by rw [htDef]; exact_mod_cast hkSuccLe
              have hHBnLe : (HB.rank : ℝ) * (n : ℝ) ≤ (2 * (n : ℝ) ^ 2) / t := by
                rw [le_div_iff₀ htPos]
                have hCast : ((k + 1 : ℕ) : ℝ) * (HB.rank : ℝ) ≤ 2 * (n : ℝ) := by
                  exact_mod_cast hHBrankMul
                rw [← htDef] at hCast
                nlinarith only [hCast, hnRealPos]
              have hConv := convex_linear_add_inv (a := 1) (b := 2 * (n : ℝ) ^ 2)
                (tLow := (2 * (n : ℝ)) / tau) (tHigh := (n : ℝ)) (t := t)
                (by positivity) (by positivity) (le_of_lt hkGtTau) htHigh
              have hLeftEnd : 1 * ((2 * (n : ℝ)) / tau) +
                  (2 * (n : ℝ) ^ 2) / ((2 * (n : ℝ)) / tau) =
                  (n : ℝ) * (tau + 2 / tau) := by
                field_simp [ne_of_gt hnRealPos, ne_of_gt hTauPos]
                ring
              have hRightEnd : 1 * (n : ℝ) + (2 * (n : ℝ) ^ 2) / (n : ℝ) = 3 * (n : ℝ) := by
                field_simp [ne_of_gt hnRealPos]
                ring
              rw [hLeftEnd, hRightEnd] at hConv
              rcases max_choice ((n : ℝ) * (tau + 2 / tau)) (3 * (n : ℝ)) with hML | hMR
              · rw [hML] at hConv
                have hMulN := mul_le_mul_of_nonneg_left hOneB (le_of_lt hnRealPos)
                linarith
              · rw [hMR] at hConv
                have hMulN := mul_le_mul_of_nonneg_left hOneC (le_of_lt hnRealPos)
                linarith
            · push Not at hkGtTau
              -- Direct Pappacena finish on `HA` (`HA.rank = 1`, `Branch 1a`):
              have hPap := pappacena_finishing_le hGenTop hHAspan hHArankPos
              rw [hHAOne] at hPap
              have hPapNat : subsetLength K S ≤ 2 * n + δ * lam + (δ - 1) * k := by
                omega
              have hPapReal : (subsetLength K S : ℝ) ≤
                  2 * (n : ℝ) + (δ : ℝ) * (lam : ℝ) + ((δ : ℝ) - 1) * (k : ℝ) := by
                have hSubCast : ((δ - 1 : ℕ) : ℝ) = (δ : ℝ) - 1 := by
                  rw [Nat.cast_sub (by omega : 1 ≤ δ), Nat.cast_one]
                have hCast : (subsetLength K S : ℝ) ≤
                    ((2 * n + δ * lam + (δ - 1) * k : ℕ) : ℝ) := by
                  exact_mod_cast hPapNat
                push_cast [hSubCast] at hCast
                exact hCast
              have hδLeR : (δ : ℝ) ≤ r := by
                rw [hHAOne, one_mul] at hHArankMul
                rw [hrDef]; exact_mod_cast hHArankMul
              have hkMinLe : (k : ℝ) ≤ (n : ℝ) * min (4 / r) (2 / tau) := by
                have hSuccCast : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
                  push_cast; linarith
                rw [mul_min_of_nonneg _ _ (le_of_lt hnRealPos)]
                refine le_min ?_ ?_
                · have hEq : (n : ℝ) * (4 / r) = (4 * (n : ℝ)) / r := by ring
                  linarith
                · have hEq : (n : ℝ) * (2 / tau) = (2 * (n : ℝ)) / tau := by ring
                  linarith
              have hLamNonneg : 0 ≤ (lam : ℝ) := Nat.cast_nonneg lam
              have hkNonneg : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
              have hFirstBound : (δ : ℝ) * (lam : ℝ) ≤
                  (n : ℝ) * (2 * L - (1 / 2 : ℝ) - 2 * binLog r) := by
                have hStep : (δ : ℝ) * (lam : ℝ) ≤ r * ((n : ℝ) * lamNorm) :=
                  mul_le_mul hδLeR hLamUpper hLamNonneg (le_of_lt hrPos)
                have hEq : r * ((n : ℝ) * lamNorm) =
                    (n : ℝ) * (2 * L - (1 / 2 : ℝ) - 2 * binLog r) := by
                  rw [hLamNormDef]
                  field_simp [ne_of_gt hrPos]
                linarith
              have hSecondBound : ((δ : ℝ) - 1) * (k : ℝ) ≤
                  (n : ℝ) * ((r - 1) * min (4 / r) (2 / tau)) := by
                have hSub : (δ : ℝ) - 1 ≤ r - 1 := by linarith
                have hStep := mul_le_mul hSub hkMinLe hkNonneg (by linarith)
                linarith
              have hMulN := mul_le_mul_of_nonneg_left hOneA (le_of_lt hnRealPos)
              linarith

/-- Irreducible asymptotic length bound over `[IsAlgClosed K]` when `16 ≤ binLog (n : ℝ)`. -/
theorem subsetLength_irreducible_algClosed_le_asymptotic {K : Type*} [Field K] [IsAlgClosed K]
    {n : ℕ} (hn : 6 ≤ n) (hLogSixteen : 16 ≤ binLog (n : ℝ))
    {S : Set (Matrix (Fin n) (Fin n) K)} (hIrr : IsIrreducibleMatrixSet K S) :
    (subsetLength K S : ℝ) ≤ asymptoticShortcutLengthBound n := by
  set L : ℝ := binLog (n : ℝ) with hLdef
  set B : ℝ := 2 * L - 2 * binLog L with hBdef
  set R : ℝ := B - (3 / 2 : ℝ) with hRdef
  set target : ℝ := B + (3 / 2 : ℝ) + 6 * binLog L / L with hTargetDef
  have hFourLogLeL : 4 * binLog L ≤ L := four_mul_binLog_le_of_sixteen_le hLogSixteen
  have hLogLNonneg : 0 ≤ binLog L := by
    have : 4 ≤ binLog L := by rw [← binLog_sixteen]; exact binLog_mono (by norm_num) hLogSixteen
    linarith
  have hBge : 24 ≤ B := by linarith [hBdef]
  have hPosTerm : 0 ≤ 6 * binLog L / L := div_nonneg (by linarith) (by linarith)
  obtain ⟨hAZero, hAOne⟩ := asymptotic_all_branches_le hLogSixteen
  dsimp only at hAZero hAOne
  have hMain := irreducible_shortcut_bound_of_branches hn hIrr
    (R := R) (target := target)
    (tauFn := fun r => B + (1 / 2 : ℝ) - 2 * ((2 * L - (1 / 2 : ℝ) - 2 * binLog r) / r))
    (by linarith [hTargetDef]) (by linarith [hRdef])
    (by
      have hOne : (43 / 2 : ℝ) ≤ R - 1 := by linarith [hRdef]
      have hTwo : (2 : ℝ) ≤ target - R - 1 := by linarith [hTargetDef, hRdef]
      nlinarith only [hOne, hTwo])
    (fun rNat hrTwo hrLeR => by
      have h := hAZero rNat hrTwo (by linarith [hrLeR, hRdef, hBdef])
      linarith [h, hTargetDef, hBdef])
    (fun rNat hrGtR hTwoRLe => by
      have hrPos : (0 : ℝ) < (rNat : ℝ) := by
        have : 1 < R := by linarith [hRdef]
        linarith
      have hHalf : 2 * binLog (rNat : ℝ) ≤ 2 * L - 2 := by
        have hCast : 2 * (rNat : ℝ) ≤ (n : ℝ) := by exact_mod_cast hTwoRLe
        have hM := binLog_mono (by positivity) hCast
        rw [binLog_mul (by norm_num) hrPos, binLog_two, ← hLdef] at hM
        linarith
      obtain ⟨hC, hB', hA⟩ := hAOne (rNat : ℝ) (by linarith [hrGtR, hRdef, hBdef]) hHalf
      have hTauGtTwo : 2 < B + (1 / 2 : ℝ) -
          2 * ((2 * L - (1 / 2 : ℝ) - 2 * binLog (rNat : ℝ)) / (rNat : ℝ)) := by
        have hLogGeL : 2 * binLog L ≤ 2 * binLog (rNat : ℝ) := by
          have : L ≤ (rNat : ℝ) := by linarith [hRdef, hBdef]
          have hM := binLog_mono (by linarith) this
          linarith
        have hOne : (2 * L - (1 / 2 : ℝ) - 2 * binLog (rNat : ℝ)) / (rNat : ℝ) ≤
            (B - (1 / 2 : ℝ)) / R :=
          le_trans (div_le_div_of_nonneg_right (by linarith [hBdef]) (le_of_lt hrPos))
            (div_le_div_of_nonneg_left (by linarith) (by linarith) (le_of_lt hrGtR))
        have hTwo : (B - (1 / 2 : ℝ)) / R ≤ 2 := by
          rw [div_le_iff₀ (by linarith)]
          linarith [hRdef]
        linarith
      exact ⟨hTauGtTwo,
        by linarith [hC, hTargetDef, hBdef],
        by linarith [hB', hTargetDef, hBdef],
        by linarith [hA, hTargetDef, hBdef]⟩)
  have hTargetEq : (n : ℝ) * target = asymptoticShortcutLengthBound n := by
    unfold asymptoticShortcutLengthBound
    rw [hTargetDef, hBdef, hLdef]
    ring
  rwa [hTargetEq] at hMain

/-- Irreducible uniform length bound over `[IsAlgClosed K]` for all `n ≥ 6`. -/
theorem subsetLength_irreducible_algClosed_le_uniform {K : Type*} [Field K] [IsAlgClosed K]
    {n : ℕ} (hn : 6 ≤ n) {S : Set (Matrix (Fin n) (Fin n) K)}
    (hIrr : IsIrreducibleMatrixSet K S) :
    (subsetLength K S : ℝ) ≤ uniformShortcutLengthBound n := by
  set L : ℝ := binLog (n : ℝ) with hLdef
  by_cases hLgtSixteen : 16 ≤ L
  · have hAsymp := subsetLength_irreducible_algClosed_le_asymptotic hn hLgtSixteen hIrr
    have hFourLog := four_mul_binLog_le_of_sixteen_le hLgtSixteen
    have hnNonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hLpos : 0 < L := by linarith
    have hCompare : asymptoticShortcutLengthBound n ≤ uniformShortcutLengthBound n := by
      unfold asymptoticShortcutLengthBound uniformShortcutLengthBound
      rw [← hLdef]
      have hDivLe : 6 * (n : ℝ) * binLog L / L ≤ (3 / 2 : ℝ) * (n : ℝ) := by
        rw [div_le_iff₀ hLpos]
        nlinarith only [hFourLog, hnNonneg]
      linarith
    exact le_trans hAsymp hCompare
  · push Not at hLgtSixteen
    have hLgeFiveHalves : (5 / 2 : ℝ) ≤ L := by
      have hSixLe : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      exact le_trans binLog_six_ge (binLog_mono (by norm_num) hSixLe)
    set B : ℝ := 2 * L - 2 * binLog L with hBdef
    set R : ℝ := max ((4 / 3 : ℝ) * L) (B - (3 / 2 : ℝ)) with hRdef
    set target : ℝ := B + 3 with hTargetDef
    have hBge : L - (3 / 10 : ℝ) ≤ B := by
      linarith [hBdef, two_mul_binLog_le_add_three_tenths hLgeFiveHalves]
    have hRgeTenThirds : (10 / 3 : ℝ) ≤ R :=
      le_trans (by linarith : (10 / 3 : ℝ) ≤ (4 / 3 : ℝ) * L) (le_max_left _ _)
    have hRfinish : 1 ≤ (R - 1) * (target - R - 1) := by
      rcases max_choice ((4 / 3 : ℝ) * L) (B - (3 / 2 : ℝ)) with hRL | hRR
      · have hReq : R = (4 / 3 : ℝ) * L := hRdef.trans hRL
        have hGapGe : (11 / 25 : ℝ) ≤ target - R - 1 := by
          rw [hTargetDef, hReq]
          rcases B_four_piece_lower hLgeFiveHalves with
            ⟨hHi, hBlow⟩ | ⟨hLo, hHi, hBlow⟩ | ⟨hLo, hHi, hBlow⟩ | ⟨hLo, hHi, hBlow⟩ | ⟨hLo, hBlow⟩ <;>
            linarith [hBdef]
        have hRsubGe : (7 / 3 : ℝ) ≤ R - 1 := by linarith
        nlinarith only [hRsubGe, hGapGe]
      · have hReq : R = B - (3 / 2 : ℝ) := hRdef.trans hRR
        have hRsubGe : (7 / 3 : ℝ) ≤ R - 1 := by linarith
        have hGapEq : target - R - 1 = (7 / 2 : ℝ) := by linarith [hTargetDef, hReq]
        nlinarith only [hRsubGe, hGapEq]
    have hMain := irreducible_shortcut_bound_of_branches hn hIrr
      (R := R) (target := target)
      (tauFn := fun r => max ((11 / 10 : ℝ) * L)
        (B + (1 / 2 : ℝ) - 2 * ((2 * L - (1 / 2 : ℝ) - 2 * binLog r) / r)))
      (by linarith [hTargetDef]) (by linarith)
      hRfinish
      (fun rNat hrTwo hrLeR => by
        simpa [← hLdef, ← hBdef, ← hRdef, ← hTargetDef] using
          uniform_branch_zero_le hLgeFiveHalves hrTwo hrLeR)
      (fun rNat hrGtR hTwoRLe => by
        by_cases hnNine : n ≤ 9
        · exfalso
          by_cases hnSeven : n ≤ 7
          · have hrThree : rNat ≤ 3 := by omega
            have hrRealThree : (rNat : ℝ) ≤ 3 := by exact_mod_cast hrThree
            linarith
          · have hnEight : (8 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 8 ≤ n)
            have hLgeThree : 3 ≤ L := by
              rw [← binLog_eight, hLdef]
              exact binLog_mono (by norm_num) hnEight
            have hRgeFour : 4 ≤ R :=
              le_trans (by linarith : (4 : ℝ) ≤ (4 / 3 : ℝ) * L) (le_max_left _ _)
            have hrFour : rNat ≤ 4 := by omega
            have hrRealFour : (rNat : ℝ) ≤ 4 := by exact_mod_cast hrFour
            linarith
        · have hnTen : (10 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 10 ≤ n)
          have hLgeThirtyThree : (33 / 10 : ℝ) ≤ L :=
            le_trans binLog_ten_ge (binLog_mono (by norm_num) hnTen)
          have hrPos : (0 : ℝ) < (rNat : ℝ) := by linarith
          have hHalf : 2 * binLog (rNat : ℝ) ≤ 2 * L - 2 := by
            have hCast : 2 * (rNat : ℝ) ≤ (n : ℝ) := by exact_mod_cast hTwoRLe
            have hM := binLog_mono (by positivity) hCast
            rw [binLog_mul (by norm_num) hrPos, binLog_two, ← hLdef] at hM
            linarith
          have hTauGtTwo : 2 < max ((11 / 10 : ℝ) * L)
              (B + (1 / 2 : ℝ) -
                2 * ((2 * L - (1 / 2 : ℝ) - 2 * binLog (rNat : ℝ)) / (rNat : ℝ))) :=
            lt_of_lt_of_le (by linarith : (2 : ℝ) < (11 / 10 : ℝ) * L) (le_max_left _ _)
          exact ⟨hTauGtTwo,
            by simpa [← hLdef, ← hBdef, ← hTargetDef] using
              uniform_branch_one_c_le hLgeThirtyThree hrGtR,
            by simpa [← hLdef, ← hBdef, ← hTargetDef] using
              uniform_branch_one_b_le hLgeThirtyThree hrGtR,
            by simpa [← hLdef, ← hBdef, ← hTargetDef] using
              uniform_branch_one_a_le hLgeThirtyThree (le_of_lt hLgtSixteen) hrGtR hHalf⟩)
    have hTargetEq : (n : ℝ) * target = uniformShortcutLengthBound n := by
      unfold uniformShortcutLengthBound
      rw [hTargetDef, hBdef, hLdef]
      ring
    rwa [hTargetEq] at hMain

/-- Auxiliary inductive bound for block-triangular superadditivity in all dimensions `m ≥ 1`. -/
noncomputable def inductiveUniformBound (m : ℕ) : ℝ :=
  if m ≤ 1 then 0 else if m = 2 then 3 else uniformShortcutLengthBound m

theorem sq_pred_le_uniformShortcutLengthBound_small {m : ℕ} (hmLow : 2 ≤ m) (hmHigh : m ≤ 5) :
    ((m * m - 1 : ℕ) : ℝ) ≤ uniformShortcutLengthBound m := by
  have hmCases : m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 := by omega
  rcases hmCases with rfl | rfl | rfl | rfl
  · norm_num [uniformShortcutLengthBound, binLog_two, binLog_one]
  · unfold uniformShortcutLengthBound
    push_cast
    have hThreeGe := two_mul_binLog_three_ge
    have hThreeLeTwo : binLog (3 : ℝ) ≤ 2 := by
      have := two_mul_binLog_three_le; linarith
    have hLogLog : binLog (binLog (3 : ℝ)) ≤ 1 := by
      rw [← binLog_two]
      exact binLog_mono (by linarith) hThreeLeTwo
    linarith
  · norm_num [uniformShortcutLengthBound, binLog_four, binLog_two]
  · unfold uniformShortcutLengthBound
    push_cast
    have hFiveGe := binLog_five_ge
    have hFiveLe : binLog (5 : ℝ) ≤ (7 / 3 : ℝ) := by
      have := two_mul_binLog_five_le; linarith
    have hSevenThirdsLog : binLog (7 / 3 : ℝ) ≤ (5 / 4 : ℝ) := by
      unfold binLog
      have hPow : ((7 / 3 : ℝ) ^ (4 : ℕ)) ≤ (2 : ℝ) ^ (5 : ℕ) := by norm_num
      have hLe := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) hPow
      rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at hLe
      push_cast at hLe
      linarith
    have hLogLog : binLog (binLog (5 : ℝ)) ≤ (5 / 4 : ℝ) :=
      le_trans (binLog_mono (by linarith) hFiveLe) hSevenThirdsLog
    linarith

theorem inductiveUniformBound_le_uniformShortcutLengthBound {m : ℕ} (hm : 2 ≤ m) :
    inductiveUniformBound m ≤ uniformShortcutLengthBound m := by
  unfold inductiveUniformBound
  split_ifs with hOne hTwo
  · omega
  · subst hTwo
    norm_num [uniformShortcutLengthBound, binLog_two, binLog_one]
  · exact le_rfl

theorem inductiveUniformBound_superadditive_of_le {p q : ℕ}
    (hpPos : 1 ≤ p) (hpq : p ≤ q) (hSumGeSix : 6 ≤ p + q) :
    inductiveUniformBound p + inductiveUniformBound q + 1 ≤ inductiveUniformBound (p + q) := by
  have hmGeThree : ¬ (p + q ≤ 1) ∧ ¬ (p + q = 2) := by omega
  have hRHS : inductiveUniformBound (p + q) = uniformShortcutLengthBound (p + q) := by
    simp only [inductiveUniformBound, hmGeThree.1, hmGeThree.2, ↓reduceIte]
  rw [hRHS]
  set LM : ℝ := binLog ((p + q : ℕ) : ℝ) with hLMdef
  set LQ : ℝ := binLog (q : ℝ) with hLQdef
  have hqGeThree : 3 ≤ q := by omega
  have hRHSform : uniformShortcutLengthBound (p + q) =
      ((p : ℝ) + (q : ℝ)) * (2 * LM - 2 * binLog LM + 3) := by
    unfold uniformShortcutLengthBound
    rw [← hLMdef]
    push_cast
    ring
  have hQform : inductiveUniformBound q = (q : ℝ) * (2 * LQ - 2 * binLog LQ + 3) := by
    have hqNotOne : ¬ (q ≤ 1) := by omega
    have hqNotTwo : ¬ (q = 2) := by omega
    simp only [inductiveUniformBound, hqNotOne, hqNotTwo, ↓reduceIte]
    unfold uniformShortcutLengthBound
    rw [← hLQdef]
    ring
  have hLQge : (19 / 12 : ℝ) ≤ LQ := by
    have hThreeLeQ : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqGeThree
    have hM := binLog_mono (by norm_num) hThreeLeQ
    linarith [two_mul_binLog_three_ge]
  have hLQleLM : LQ ≤ LM := by
    refine binLog_mono (by exact_mod_cast (by omega : 0 < q)) ?_
    exact_mod_cast (by omega : q ≤ p + q)
  have hBmonoQ : 2 * LQ - 2 * binLog LQ ≤ 2 * LM - 2 * binLog LM := by
    have hDiff := two_sub_two_binLog_diff_ge (by linarith : (3 / 2 : ℝ) ≤ LQ) hLQleLM
    have hSlopePos : 0 ≤ 2 - (289 / 100 : ℝ) / LQ := by
      have : (289 / 100 : ℝ) / LQ ≤ (289 / 100 : ℝ) / (3 / 2 : ℝ) :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
      linarith
    have : 0 ≤ (2 - (289 / 100 : ℝ) / LQ) * (LM - LQ) :=
      mul_nonneg hSlopePos (by linarith)
    linarith
  by_cases hpOne : p = 1
  · subst hpOne
    have hqGeFive : (4 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 4 ≤ q)
    have hLQgeTwo : 2 ≤ LQ := by
      rw [← binLog_four, hLQdef]; exact binLog_mono (by norm_num) hqGeFive
    have hBgeTwo : 2 ≤ 2 * LQ - 2 * binLog LQ := by
      have hDiff := two_sub_two_binLog_diff_ge (LA := 2) (LB := LQ) (by norm_num) hLQgeTwo
      rw [binLog_two] at hDiff
      have : 0 ≤ (2 - (289 / 100 : ℝ) / 2) * (LQ - 2) :=
        mul_nonneg (by norm_num) (by linarith)
      linarith
    have hPzero : inductiveUniformBound 1 = 0 := by simp [inductiveUniformBound]
    rw [hPzero, hQform, hRHSform]
    push_cast
    have hqNonneg : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
    nlinarith only [hBmonoQ, hBgeTwo, hqNonneg]
  · by_cases hpTwo : p = 2
    · subst hpTwo
      have hqGeFour : (4 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 4 ≤ q)
      have hLQgeTwo : 2 ≤ LQ := by
        rw [← binLog_four, hLQdef]; exact binLog_mono (by norm_num) hqGeFour
      have hBgeTwo : 2 ≤ 2 * LQ - 2 * binLog LQ := by
        have hDiff := two_sub_two_binLog_diff_ge (LA := 2) (LB := LQ) (by norm_num) hLQgeTwo
        rw [binLog_two] at hDiff
        have : 0 ≤ (2 - (289 / 100 : ℝ) / 2) * (LQ - 2) :=
          mul_nonneg (by norm_num) (by linarith)
        linarith
      have hPthree : inductiveUniformBound 2 = 3 := by simp [inductiveUniformBound]
      rw [hPthree, hQform, hRHSform]
      push_cast
      have hqNonneg : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
      nlinarith only [hBmonoQ, hBgeTwo, hqNonneg]
    · have hpGeThree : 3 ≤ p := by omega
      set LP : ℝ := binLog (p : ℝ) with hLPdef
      have hPform : inductiveUniformBound p = (p : ℝ) * (2 * LP - 2 * binLog LP + 3) := by
        have hpNotOne : ¬ (p ≤ 1) := by omega
        have hpNotTwo : ¬ (p = 2) := by omega
        simp only [inductiveUniformBound, hpNotOne, hpNotTwo, ↓reduceIte]
        unfold uniformShortcutLengthBound
        rw [← hLPdef]
        ring
      rw [hPform, hQform, hRHSform]
      have hpPosReal : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
      have hqNonneg : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
      have hLMgeLPplusOne : LP + 1 ≤ LM := by
        have hTwoP : 2 * (p : ℝ) ≤ ((p + q : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 * p ≤ p + q)
        have hM := binLog_mono (by positivity) hTwoP
        rw [binLog_mul (by norm_num) hpPosReal, binLog_two, ← hLPdef, ← hLMdef] at hM
        linarith
      by_cases hpFour : 4 ≤ p
      · have hFourLeP : (4 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpFour
        have hLPgeTwo : 2 ≤ LP := by
          rw [← binLog_four, hLPdef]; exact binLog_mono (by norm_num) hFourLeP
        have hDiffP := two_sub_two_binLog_diff_ge (by linarith : (3 / 2 : ℝ) ≤ LP)
          (by linarith : LP ≤ LM)
        have hSlopeP : (111 / 200 : ℝ) ≤ 2 - (289 / 100 : ℝ) / LP := by
          have : (289 / 100 : ℝ) / LP ≤ (289 / 100 : ℝ) / 2 :=
            div_le_div_of_nonneg_left (by norm_num) (by norm_num) hLPgeTwo
          linarith
        have hGainP : (111 / 200 : ℝ) ≤ (2 * LM - 2 * binLog LM) - (2 * LP - 2 * binLog LP) := by
          have := mul_le_mul hSlopeP (by linarith : (1 : ℝ) ≤ LM - LP) (by norm_num) (by linarith)
          linarith
        nlinarith only [hFourLeP, hGainP, hBmonoQ, hqNonneg]
      · have hpEqThree : p = 3 := by omega
        subst hpEqThree
        push_cast at hLPdef ⊢
        have hLPge : (19 / 12 : ℝ) ≤ LP := by rw [hLPdef]; linarith [two_mul_binLog_three_ge]
        have hSlopeThree : (83 / 475 : ℝ) ≤ 2 - (289 / 100 : ℝ) / LP := by
          have : (289 / 100 : ℝ) / LP ≤ (289 / 100 : ℝ) / (19 / 12 : ℝ) :=
            div_le_div_of_nonneg_left (by norm_num) (by norm_num) hLPge
          linarith
        by_cases hqThree : q = 3
        · subst hqThree
          push_cast at hLQdef ⊢
          have hEqPQ : LQ = LP := by rw [hLQdef, hLPdef]
          have hDiffP := two_sub_two_binLog_diff_ge (by linarith : (3 / 2 : ℝ) ≤ LP)
            (by linarith : LP ≤ LM)
          have hGainP : (83 / 475 : ℝ) ≤ (2 * LM - 2 * binLog LM) - (2 * LP - 2 * binLog LP) := by
            have := mul_le_mul hSlopeThree (by linarith : (1 : ℝ) ≤ LM - LP) (by norm_num) (by linarith)
            linarith
          rw [hEqPQ]
          linarith
        · have hqGeFour : 4 ≤ q := by omega
          have hSevenLeSum : (7 : ℝ) ≤ ((3 + q : ℕ) : ℝ) := by exact_mod_cast (by omega : 7 ≤ 3 + q)
          have hLMgeSeven : (11 / 4 : ℝ) ≤ LM :=
            le_trans binLog_seven_ge (binLog_mono (by norm_num) hSevenLeSum)
          have hLPleTwo : LP ≤ (13 / 8 : ℝ) := by rw [hLPdef]; linarith [two_mul_binLog_three_le]
          have hDiffOne := two_sub_two_binLog_diff_ge (LA := LP) (LB := 2)
            (by linarith) (by linarith)
          rw [binLog_two] at hDiffOne
          have hGainOne : (249 / 3800 : ℝ) ≤ (2 * (2 : ℝ) - 2 * 1) - (2 * LP - 2 * binLog LP) := by
            have := mul_le_mul hSlopeThree (by linarith : (3 / 8 : ℝ) ≤ 2 - LP)
              (by norm_num) (by linarith)
            linarith
          have hDiffTwo := two_sub_two_binLog_diff_ge (LA := 2) (LB := LM)
            (by norm_num) (by linarith)
          rw [binLog_two] at hDiffTwo
          have hGainTwo : (333 / 800 : ℝ) ≤ (2 * LM - 2 * binLog LM) - (2 * (2 : ℝ) - 2 * 1) := by
            linarith
          nlinarith only [hGainOne, hGainTwo, hBmonoQ, hqNonneg]

theorem inductiveUniformBound_superadditive {p q : ℕ}
    (hpPos : 1 ≤ p) (hqPos : 1 ≤ q) (hSumGeSix : 6 ≤ p + q) :
    inductiveUniformBound p + inductiveUniformBound q + 1 ≤ inductiveUniformBound (p + q) := by
  rcases le_total p q with hpq | hqp
  · exact inductiveUniformBound_superadditive_of_le hpPos hpq hSumGeSix
  · rw [add_comm (inductiveUniformBound p) (inductiveUniformBound q), Nat.add_comm p q]
    exact inductiveUniformBound_superadditive_of_le hqPos hqp (by omega)

theorem subsetLength_algClosed_le_inductiveUniformBound {K : Type*} [Field K] [IsAlgClosed K] :
    ∀ (m : ℕ) (S : Set (Matrix (Fin m) (Fin m) K)),
      (subsetLength K S : ℝ) ≤ inductiveUniformBound m := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro S
    by_cases hmOne : m ≤ 1
    · have hSq := subsetLength_le_sq_pred K S
      have hZero : subsetLength K S = 0 := by
        have : m * m - 1 = 0 := by
          rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl <;> norm_num
        omega
      simp [inductiveUniformBound, hmOne, hZero]
    · by_cases hmTwo : m = 2
      · subst hmTwo
        have hSq := subsetLength_le_sq_pred K S
        have hLeThree : subsetLength K S ≤ 3 := by omega
        have : inductiveUniformBound 2 = 3 := by simp [inductiveUniformBound]
        rw [this]
        exact_mod_cast hLeThree
      · by_cases hmFive : m ≤ 5
        · have hIndEq : inductiveUniformBound m = uniformShortcutLengthBound m := by
            simp only [inductiveUniformBound, hmOne, hmTwo, ↓reduceIte]
          rw [hIndEq]
          have hSq : (subsetLength K S : ℝ) ≤ ((m * m - 1 : ℕ) : ℝ) := by
            exact_mod_cast subsetLength_le_sq_pred K S
          exact le_trans hSq (sq_pred_le_uniformShortcutLengthBound_small (by omega) hmFive)
        · have hmSix : 6 ≤ m := by omega
          have hIndEq : inductiveUniformBound m = uniformShortcutLengthBound m := by
            simp only [inductiveUniformBound, hmOne, hmTwo, ↓reduceIte]
          by_cases hIrr : IsIrreducibleMatrixSet K S
          · rw [hIndEq]
            exact subsetLength_irreducible_algClosed_le_uniform hmSix hIrr
          · obtain ⟨p, q, Stop, Sbot, hpPos, hqPos, hSum, hRed⟩ :=
              subsetLength_reducible_le S hIrr
            have hRedReal : (subsetLength K S : ℝ) ≤
                (subsetLength K Stop : ℝ) + (subsetLength K Sbot : ℝ) + 1 := by
              exact_mod_cast hRed
            have hIHp := ih p (by omega) Stop
            have hIHq := ih q (by omega) Sbot
            have hSuper := inductiveUniformBound_superadditive hpPos hqPos (by omega : 6 ≤ p + q)
            rw [hSum] at hSuper
            linarith

/-- **Main Theorem 1 (Uniform All-`n` Matrix-Algebra Length Bound, `n ≥ 2`, arbitrary field `F`)**:
for every field `F`, every integer `n ≥ 2`, and every subset `S ⊆ Mat_n(F)`,
`ℓ(S) ≤ 2 n log₂ n - 2 n log₂ log₂ n + 3 n`. -/
theorem subsetLength_le_uniformShortcutLengthBound (F : Type*) [Field F]
    {n : ℕ} (hn : 2 ≤ n) (S : Set (Matrix (Fin n) (Fin n) F)) :
    (subsetLength F S : ℝ) ≤ uniformShortcutLengthBound n := by
  rw [← subsetLength_algebraicClosure S]
  exact le_trans
    (subsetLength_algClosed_le_inductiveUniformBound n
      (scalarExtendSet F (AlgebraicClosure F) S))
    (inductiveUniformBound_le_uniformShortcutLengthBound hn)

/-- Monotonicity slope bound for `S_asymp(L) = 2 * L - 2 * binLog L + 3 / 2 + 6 * binLog L / L`
on `4 ≤ LA ≤ LB`: `S_asymp(LB) - S_asymp(LA) ≥ (211 / 400) * (LB - LA)`. -/
theorem asymptotic_slope_diff_ge {LA LB : ℝ} (hLA : 4 ≤ LA) (hLe : LA ≤ LB) :
    (211 / 400 : ℝ) * (LB - LA) ≤
      (2 * LB - 2 * binLog LB + (3 / 2 : ℝ) + 6 * binLog LB / LB) -
        (2 * LA - 2 * binLog LA + (3 / 2 : ℝ) + 6 * binLog LA / LA) := by
  have hPosA : 0 < LA := by linarith
  have hPosB : 0 < LB := by linarith
  have hDiffMain := two_sub_two_binLog_diff_ge (by linarith : (3 / 2 : ℝ) ≤ LA) hLe
  have hSlopeMain : (511 / 400 : ℝ) ≤ 2 - (289 / 100 : ℝ) / LA := by
    have : (289 / 100 : ℝ) / LA ≤ (289 / 100 : ℝ) / 4 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hLA
    linarith
  have hPartOne : (511 / 400 : ℝ) * (LB - LA) ≤
      (2 * LB - 2 * binLog LB) - (2 * LA - 2 * binLog LA) := by
    have := mul_le_mul_of_nonneg_right hSlopeMain (by linarith : 0 ≤ LB - LA)
    linarith
  have hMonoLog : binLog LA ≤ binLog LB := binLog_mono hPosA hLe
  have hTwoLogA : 2 * binLog LA ≤ LA := two_mul_binLog_le_of_four_le hLA
  have hPartTwo : -((3 / 4 : ℝ) * (LB - LA)) ≤ 6 * binLog LB / LB - 6 * binLog LA / LA := by
    rw [div_sub_div _ _ (ne_of_gt hPosB) (ne_of_gt hPosA), le_div_iff₀ (mul_pos hPosB hPosA)]
    have hId : (6 * binLog LB * LA - LB * (6 * binLog LA)) -
        (-((3 / 4 : ℝ) * (LB - LA))) * (LB * LA) =
        6 * LA * (binLog LB - binLog LA) +
          (LB - LA) * LA * ((3 / 4 : ℝ) * LB - 6 * (binLog LA / LA)) := by
      field_simp [ne_of_gt hPosA]
      ring
    have hTermA : 0 ≤ 6 * LA * (binLog LB - binLog LA) :=
      mul_nonneg (by linarith) (by linarith)
    have hSixDiv : 6 * (binLog LA / LA) ≤ 3 := by
      rw [← mul_div_assoc, div_le_iff₀ hPosA]; linarith
    have hTermB : 0 ≤ (LB - LA) * LA * ((3 / 4 : ℝ) * LB - 6 * (binLog LA / LA)) :=
      mul_nonneg (mul_nonneg (by linarith) (le_of_lt hPosA)) (by linarith)
    linarith
  linarith

/-- Auxiliary inductive bound for asymptotic (`m ≥ 16`) block-triangular superadditivity. -/
noncomputable def inductiveAsymptoticBound (m : ℕ) : ℝ :=
  if m < 65536 then inductiveUniformBound m else asymptoticShortcutLengthBound m

theorem binLog_two_pow_sixteen : binLog (65536 : ℝ) = 16 := by
  unfold binLog
  have hPowEq : (65536 : ℝ) = (2 : ℝ) ^ (16 : ℕ) := by norm_num
  rw [hPowEq, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
  norm_num

theorem uniform_le_asymptotic_on_sixteen_to_threshold {m : ℕ}
    (hmLow : 16 ≤ m) (hmHigh : m ≤ 65536) :
    uniformShortcutLengthBound m ≤ asymptoticShortcutLengthBound m := by
  set L : ℝ := binLog (m : ℝ) with hLdef
  have hLgeFour : 4 ≤ L := by
    rw [← binLog_sixteen, hLdef]
    exact binLog_mono (by norm_num) (by exact_mod_cast hmLow)
  have hLleSixteen : L ≤ 16 := by
    rw [← binLog_two_pow_sixteen, hLdef]
    exact binLog_mono (by exact_mod_cast (by omega : 0 < m)) (by exact_mod_cast hmHigh)
  have hFourMul := self_le_four_mul_binLog_on_four_sixteen hLgeFour hLleSixteen
  have hLpos : 0 < L := by linarith
  have hmNonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  unfold uniformShortcutLengthBound asymptoticShortcutLengthBound
  rw [← hLdef]
  have hDivGe : (3 / 2 : ℝ) * (m : ℝ) ≤ 6 * (m : ℝ) * binLog L / L := by
    rw [le_div_iff₀ hLpos]
    nlinarith only [hFourMul, hmNonneg]
  linarith

theorem inductiveAsymptoticBound_le_asymptotic_of_sixteen {m : ℕ} (hm : 16 ≤ m) :
    inductiveAsymptoticBound m ≤ asymptoticShortcutLengthBound m := by
  unfold inductiveAsymptoticBound
  split_ifs with hLt
  · have hmNotOne : ¬ (m ≤ 1) := by omega
    have hmNotTwo : ¬ (m = 2) := by omega
    have hIndEq : inductiveUniformBound m = uniformShortcutLengthBound m := by
      simp only [inductiveUniformBound, hmNotOne, hmNotTwo, ↓reduceIte]
    rw [hIndEq]
    exact uniform_le_asymptotic_on_sixteen_to_threshold hm (le_of_lt hLt)
  · exact le_rfl

theorem inductiveAsymptoticBound_superadditive_of_le {p q : ℕ}
    (hpPos : 1 ≤ p) (hpq : p ≤ q) (hSumGe : 65536 ≤ p + q) :
    inductiveAsymptoticBound p + inductiveAsymptoticBound q + 1 ≤
      inductiveAsymptoticBound (p + q) := by
  have hqGe : 16 ≤ q := by omega
  have hQle : inductiveAsymptoticBound q ≤ asymptoticShortcutLengthBound q :=
    inductiveAsymptoticBound_le_asymptotic_of_sixteen hqGe
  have hSumNotLt : ¬ (p + q < 65536) := by omega
  have hRHS : inductiveAsymptoticBound (p + q) = asymptoticShortcutLengthBound (p + q) := by
    simp only [inductiveAsymptoticBound, hSumNotLt, ↓reduceIte]
  rw [hRHS]
  set LM : ℝ := binLog ((p + q : ℕ) : ℝ) with hLMdef
  set LQ : ℝ := binLog (q : ℝ) with hLQdef
  have hLMgeSixteen : 16 ≤ LM := by
    rw [← binLog_two_pow_sixteen, hLMdef]
    exact binLog_mono (by norm_num) (by exact_mod_cast hSumGe)
  have hLQgeFour : 4 ≤ LQ := by
    rw [← binLog_sixteen, hLQdef]
    exact binLog_mono (by norm_num) (by exact_mod_cast hqGe)
  have hLQleLM : LQ ≤ LM :=
    binLog_mono (by exact_mod_cast (by omega : 0 < q)) (by exact_mod_cast (by omega : q ≤ p + q))
  set SM : ℝ := 2 * LM - 2 * binLog LM + (3 / 2 : ℝ) + 6 * binLog LM / LM with hSMdef
  set SQ : ℝ := 2 * LQ - 2 * binLog LQ + (3 / 2 : ℝ) + 6 * binLog LQ / LQ with hSQdef
  have hRHSform : asymptoticShortcutLengthBound (p + q) = ((p : ℝ) + (q : ℝ)) * SM := by
    unfold asymptoticShortcutLengthBound
    rw [← hLMdef, hSMdef]
    push_cast
    ring
  have hQform : asymptoticShortcutLengthBound q = (q : ℝ) * SQ := by
    unfold asymptoticShortcutLengthBound
    rw [← hLQdef, hSQdef]
    ring
  have hSQleSM : SQ ≤ SM := by
    have hDiff := asymptotic_slope_diff_ge hLQgeFour hLQleLM
    have : 0 ≤ (211 / 400 : ℝ) * (LM - LQ) := mul_nonneg (by norm_num) (by linarith)
    linarith [hSMdef, hSQdef]
  have hSMgeTwentyFive : 25 ≤ SM := by
    have hFourLog := four_mul_binLog_le_of_sixteen_le hLMgeSixteen
    have hPos : 0 ≤ 6 * binLog LM / LM := by
      have : 4 ≤ binLog LM := by rw [← binLog_sixteen]; exact binLog_mono (by norm_num) hLMgeSixteen
      exact div_nonneg (by linarith) (by linarith)
    linarith [hSMdef]
  have hqNonneg : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
  rw [hRHSform]
  by_cases hpSmall : p < 16
  · have hpLtBig : p < 65536 := by omega
    have hPLt : inductiveAsymptoticBound p = inductiveUniformBound p := by
      simp only [inductiveAsymptoticBound, hpLtBig, ↓reduceIte]
    rw [hPLt]
    by_cases hpOne : p = 1
    · subst hpOne
      have : inductiveUniformBound 1 = 0 := by simp [inductiveUniformBound]
      rw [this]; push_cast
      nlinarith only [hQle, hQform, hSQleSM, hSMgeTwentyFive, hqNonneg]
    · by_cases hpTwo : p = 2
      · subst hpTwo
        have : inductiveUniformBound 2 = 3 := by simp [inductiveUniformBound]
        rw [this]; push_cast
        nlinarith only [hQle, hQform, hSQleSM, hSMgeTwentyFive, hqNonneg]
      · have hpThree : 3 ≤ p := by omega
        have hpNotOne : ¬ (p ≤ 1) := by omega
        have hpNotTwo : ¬ (p = 2) := by omega
        have hPeq : inductiveUniformBound p = uniformShortcutLengthBound p := by
          simp only [inductiveUniformBound, hpNotOne, hpNotTwo, ↓reduceIte]
        rw [hPeq]
        have hLPleFour : binLog (p : ℝ) ≤ 4 := by
          rw [← binLog_sixteen]
          exact binLog_mono (by exact_mod_cast (by omega : 0 < p))
            (by exact_mod_cast (by omega : p ≤ 16))
        have hLPgeOne : 1 ≤ binLog (p : ℝ) := by
          rw [← binLog_two]
          exact binLog_mono (by norm_num) (by exact_mod_cast (by omega : 2 ≤ p))
        have hLogLogNonneg : 0 ≤ binLog (binLog (p : ℝ)) := by
          rw [← binLog_one]; exact binLog_mono (by norm_num) hLPgeOne
        have hpRealGe : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpThree
        have hPunifUpper : uniformShortcutLengthBound p ≤ 11 * (p : ℝ) := by
          unfold uniformShortcutLengthBound
          nlinarith only [hLPleFour, hLogLogNonneg, hpRealGe]
        nlinarith only [hPunifUpper, hpRealGe, hQle, hQform, hSQleSM, hSMgeTwentyFive, hqNonneg]
  · have hpGeSixteen : 16 ≤ p := by omega
    have hPle : inductiveAsymptoticBound p ≤ asymptoticShortcutLengthBound p :=
      inductiveAsymptoticBound_le_asymptotic_of_sixteen hpGeSixteen
    set LP : ℝ := binLog (p : ℝ) with hLPdef
    set SP : ℝ := 2 * LP - 2 * binLog LP + (3 / 2 : ℝ) + 6 * binLog LP / LP with hSPdef
    have hPform : asymptoticShortcutLengthBound p = (p : ℝ) * SP := by
      unfold asymptoticShortcutLengthBound
      rw [← hLPdef, hSPdef]
      ring
    have hLPgeFour : 4 ≤ LP := by
      rw [← binLog_sixteen, hLPdef]
      exact binLog_mono (by norm_num) (by exact_mod_cast hpGeSixteen)
    have hpPosReal : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
    have hLMgeLPplusOne : LP + 1 ≤ LM := by
      have hTwoP : 2 * (p : ℝ) ≤ ((p + q : ℕ) : ℝ) :=
        by exact_mod_cast (by omega : 2 * p ≤ p + q)
      have hM := binLog_mono (by positivity) hTwoP
      rw [binLog_mul (by norm_num) hpPosReal, binLog_two, ← hLPdef, ← hLMdef] at hM
      linarith
    have hDiffP := asymptotic_slope_diff_ge hLPgeFour (by linarith : LP ≤ LM)
    have hGainP : (211 / 400 : ℝ) ≤ SM - SP := by
      have := mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) ≤ LM - LP)
        (by norm_num : (0 : ℝ) ≤ 211 / 400)
      linarith [hSMdef, hSPdef]
    have hpSixteenReal : (16 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpGeSixteen
    nlinarith only [hPle, hPform, hpSixteenReal, hGainP, hQle, hQform, hSQleSM, hqNonneg]

theorem inductiveAsymptoticBound_superadditive {p q : ℕ}
    (hpPos : 1 ≤ p) (hqPos : 1 ≤ q) (hSumGe : 65536 ≤ p + q) :
    inductiveAsymptoticBound p + inductiveAsymptoticBound q + 1 ≤
      inductiveAsymptoticBound (p + q) := by
  rcases le_total p q with hpq | hqp
  · exact inductiveAsymptoticBound_superadditive_of_le hpPos hpq hSumGe
  · rw [add_comm (inductiveAsymptoticBound p) (inductiveAsymptoticBound q), Nat.add_comm p q]
    exact inductiveAsymptoticBound_superadditive_of_le hqPos hqp (by omega)

theorem subsetLength_algClosed_le_inductiveAsymptoticBound {K : Type*} [Field K] [IsAlgClosed K] :
    ∀ (m : ℕ) (S : Set (Matrix (Fin m) (Fin m) K)),
      (subsetLength K S : ℝ) ≤ inductiveAsymptoticBound m := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro S
    by_cases hmSmall : m < 65536
    · have hEq : inductiveAsymptoticBound m = inductiveUniformBound m := by
        simp only [inductiveAsymptoticBound, hmSmall, ↓reduceIte]
      rw [hEq]
      exact subsetLength_algClosed_le_inductiveUniformBound m S
    · have hmGe : 65536 ≤ m := by omega
      have hEq : inductiveAsymptoticBound m = asymptoticShortcutLengthBound m := by
        simp only [inductiveAsymptoticBound, hmSmall, ↓reduceIte]
      by_cases hIrr : IsIrreducibleMatrixSet K S
      · rw [hEq]
        have hLogSixteen : 16 ≤ binLog (m : ℝ) := by
          rw [← binLog_two_pow_sixteen]
          exact binLog_mono (by norm_num) (by exact_mod_cast hmGe)
        exact subsetLength_irreducible_algClosed_le_asymptotic (by omega) hLogSixteen hIrr
      · obtain ⟨p, q, Stop, Sbot, hpPos, hqPos, hSum, hRed⟩ :=
          subsetLength_reducible_le S hIrr
        have hRedReal : (subsetLength K S : ℝ) ≤
            (subsetLength K Stop : ℝ) + (subsetLength K Sbot : ℝ) + 1 := by
          exact_mod_cast hRed
        have hIHp := ih p (by omega) Stop
        have hIHq := ih q (by omega) Sbot
        have hSuper := inductiveAsymptoticBound_superadditive hpPos hqPos
          (by omega : 65536 ≤ p + q)
        rw [hSum] at hSuper
        linarith

/-- **Main Theorem 2 (Asymptotic Matrix-Algebra Length Bound, `n ≥ 16`, arbitrary field `F`)**:
for every field `F`, every integer `n ≥ 16`, and every subset `S ⊆ Mat_n(F)`,
`ℓ(S) ≤ 2 n log₂ n - 2 n log₂ log₂ n + (3 / 2) n + 6 n log₂ log₂ n / log₂ n`. -/
theorem subsetLength_le_asymptoticShortcutLengthBound (F : Type*) [Field F]
    {n : ℕ} (hn : 16 ≤ n) (S : Set (Matrix (Fin n) (Fin n) F)) :
    (subsetLength F S : ℝ) ≤ asymptoticShortcutLengthBound n := by
  rw [← subsetLength_algebraicClosure S]
  exact le_trans
    (subsetLength_algClosed_le_inductiveAsymptoticBound n
      (scalarExtendSet F (AlgebraicClosure F) S))
    (inductiveAsymptoticBound_le_asymptotic_of_sixteen hn)

/-- Strict improvement of our uniform bound (`+ 3n`) over Sprung's July 2026 Theorem A (`+ 5n`)
for every `n ≥ 2`. -/
theorem uniformShortcutLengthBound_lt_sprungLengthBound {n : ℕ} (hn : 2 ≤ n) :
    uniformShortcutLengthBound n < sprungLengthBound n := by
  unfold uniformShortcutLengthBound sprungLengthBound
  have hnPos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  linarith

/-- Strict improvement of our asymptotic bound (`+ (3 / 2) n + 6 n log₂ log₂ n / log₂ n`) over
Sprung's July 2026 Theorem A (`+ 5n`) for every `n ≥ 16`. -/
theorem asymptoticShortcutLengthBound_lt_sprungLengthBound {n : ℕ} (hn : 16 ≤ n) :
    asymptoticShortcutLengthBound n < sprungLengthBound n := by
  unfold asymptoticShortcutLengthBound sprungLengthBound
  have hnPos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hLgeFour : 4 ≤ binLog (n : ℝ) := by
    rw [← binLog_sixteen]
    exact binLog_mono (by norm_num) (by exact_mod_cast hn)
  have hLpos : 0 < binLog (n : ℝ) := by linarith
  have hTwoLogL : 2 * binLog (binLog (n : ℝ)) ≤ binLog (n : ℝ) :=
    two_mul_binLog_le_of_four_le hLgeFour
  have hDivLe : 6 * (n : ℝ) * binLog (binLog (n : ℝ)) / binLog (n : ℝ) ≤ 3 * (n : ℝ) := by
    rw [div_le_iff₀ hLpos]
    nlinarith only [hTwoLogL, hnPos]
  linarith

end IrreducibleAndAllDimensionBounds

section TwoBranchDescentGameBarriers

/-- Adaptive finite-depth decision tree for the two-branch square-zero rank-descent game:
at each state `(ρ, lam)`, the player either terminates immediately via Pappacena finishing
(`.stop`) or branches on Candidate A (`.branchA`) or Candidate B (`.branchB`). -/
inductive DescentTree : Type
  | stop : DescentTree
  | branchA : DescentTree → DescentTree
  | branchB : DescentTree → DescentTree

/-- Adversarial transition parameters `(stepLen, degA, rankA, rankB)` returned at a square-zero
state `(ρ, lam)` (`2 ≤ ρ`, `2 * ρ ≤ n`), matching the exact postconditions `(k, δ, HA.rank, HB.rank)`
of `exists_two_branch_squareZero_step`. -/
structure StepOutcome where
  stepLen : ℕ
  degA : ℕ
  rankA : ℕ
  rankB : ℕ

/-- Exact validity predicate matching `exists_two_branch_squareZero_step`. -/
def IsValidStepOutcome (n ρ : ℕ) (o : StepOutcome) : Prop :=
  1 ≤ o.stepLen ∧ o.stepLen + 1 ≤ n ∧ 2 ≤ o.degA ∧
    1 ≤ o.rankA ∧ o.rankA * o.degA ≤ ρ ∧
    1 ≤ o.rankB ∧ (o.stepLen + 1) * o.rankB ≤ 2 * n

/-- An adversary `adv : ℕ → ℕ → StepOutcome` is valid in dimension `n` if `adv ρ lam` satisfies
`IsValidStepOutcome n ρ` at every square-zero state `(ρ, lam)` with `2 ≤ ρ` and `2 * ρ ≤ n`. -/
def IsValidAdversary (n : ℕ) (adv : ℕ → ℕ → StepOutcome) : Prop :=
  ∀ ρ lam : ℕ, 2 ≤ ρ → 2 * ρ ≤ n → IsValidStepOutcome n ρ (adv ρ lam)

/-- Cost paid by an adaptive strategy tree `t : DescentTree` against `adv` starting from state
`(ρ, lam)` in dimension `n`, terminating via Pappacena's bound `ρ * n + n - ρ + lam - 1`. -/
def evalDescentTree (n : ℕ) (adv : ℕ → ℕ → StepOutcome) :
    DescentTree → ℕ → ℕ → ℕ
  | .stop, ρ, lam => ρ * n + n - ρ + lam - 1
  | .branchA tA, ρ, lam =>
      if 2 ≤ ρ ∧ 2 * ρ ≤ n then
        let o := adv ρ lam
        evalDescentTree n adv tA o.rankA (o.degA * lam + (o.degA - 1) * o.stepLen)
      else
        ρ * n + n - ρ + lam - 1
  | .branchB tB, ρ, lam =>
      if 2 ≤ ρ ∧ 2 * ρ ≤ n then
        let o := adv ρ lam
        evalDescentTree n adv tB o.rankB (2 * lam + o.stepLen)
      else
        ρ * n + n - ρ + lam - 1

/-- Evaluation of any Shitov–Sprung fixed `4n / ρ`-cutoff strategy parameterized by an arbitrary
adaptive stopping predicate `shouldStop : ℕ → ℕ → Bool` and explicit recursion fuel `fuel : ℕ`. -/
def evalShitovCutoff (n : ℕ) (adv : ℕ → ℕ → StepOutcome)
    (shouldStop : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → ℕ
  | 0, ρ, lam => ρ * n + n - ρ + lam - 1
  | fuel + 1, ρ, lam =>
      if shouldStop ρ lam || !(decide (2 ≤ ρ ∧ 2 * ρ ≤ n)) then
        ρ * n + n - ρ + lam - 1
      else
        let o := adv ρ lam
        if (o.stepLen + 1) * ρ ≤ 4 * n then
          evalShitovCutoff n adv shouldStop fuel o.rankA
            (o.degA * lam + (o.degA - 1) * o.stepLen)
        else
          evalShitovCutoff n adv shouldStop fuel o.rankB (2 * lam + o.stepLen)

theorem binLog_two_pow_nat (k : ℕ) : binLog ((2 ^ k : ℕ) : ℝ) = (k : ℝ) := by
  push_cast
  unfold binLog
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]

theorem two_mul_add_two_le_two_pow {u : ℕ} (hu : 3 ≤ u) : 2 * u + 2 ≤ 2 ^ u := by
  induction u with
  | zero => omega
  | succ u ih =>
      rcases eq_or_lt_of_le hu with hEq | hGt
      · have huTwo : u = 2 := by omega
        subst huTwo; norm_num
      · have hPrev := ih (by omega : 3 ≤ u)
        have hStep : 2 ^ (u + 1) = 2 * 2 ^ u := Nat.pow_succ'
        omega

theorem four_mul_sq_le_two_pow {m : ℕ} (hm : 8 ≤ m) : 4 * m * m ≤ 2 ^ m := by
  induction m with
  | zero => omega
  | succ m ih =>
      rcases eq_or_lt_of_le hm with hEq | hGt
      · have hmSeven : m = 7 := by omega
        subst hmSeven; norm_num
      · have hPrev := ih (by omega : 8 ≤ m)
        have hStep : 2 ^ (m + 1) = 2 * 2 ^ m := Nat.pow_succ'
        nlinarith only [hm, hPrev, hStep]

/-- Lower bound in the panic region (`ρ < ρStar`, `adv ρ lam = ⟨1, ρ, 1, ρ⟩`): every subtree `t`
pays at least `min (ρ * n + n - ρ + lam - 1) (2 * n + ρ * lam + ρ - 3)`. -/
theorem evalDescentTree_panic_ge {n ρStar : ℕ} (hn : 4 ≤ n)
    {adv : ℕ → ℕ → StepOutcome}
    (hPanic : ∀ ρ lam : ℕ, ρ < ρStar → adv ρ lam = ⟨1, ρ, 1, ρ⟩)
    (t : DescentTree) {ρ : ℕ} (hρTwo : 2 ≤ ρ) (hρHalf : 2 * ρ ≤ n) (hρLt : ρ < ρStar)
    (lam : ℕ) :
    min (ρ * n + n - ρ + lam - 1) (2 * n + ρ * lam + ρ - 3) ≤
      evalDescentTree n adv t ρ lam := by
  induction t generalizing lam with
  | stop =>
      simp only [evalDescentTree]
      exact min_le_left _ _
  | branchA tA _ =>
      have hCond : 2 ≤ ρ ∧ 2 * ρ ≤ n := ⟨hρTwo, hρHalf⟩
      simp only [evalDescentTree, hCond, and_self, ↓reduceIte, hPanic ρ lam hρLt]
      have hNotTwo : ¬ (2 ≤ 1 ∧ 2 * 1 ≤ n) := by omega
      cases tA <;> simp only [evalDescentTree, hNotTwo, ↓reduceIte] <;>
        exact le_trans (min_le_right _ _) (by omega)
  | branchB tB ihB =>
      have hCond : 2 ≤ ρ ∧ 2 * ρ ≤ n := ⟨hρTwo, hρHalf⟩
      simp only [evalDescentTree, hCond, and_self, ↓reduceIte, hPanic ρ lam hρLt]
      refine le_trans ?_ (ihB (2 * lam + 1))
      refine min_le_min (by omega) ?_
      have : ρ * lam ≤ ρ * (2 * lam + 1) := Nat.mul_le_mul_left ρ (by omega)
      omega

/-- Stateless two-phase adversary on `n = 2 ^ m` (`m = 2 ^ u`, `u ≥ 3`) parameterized by
Phase-2 Branch-B rank `rB`:
* `ρ > 2 * m`: symmetric halving `⟨(4 * n) / ρ - 1, 2, ρ / 2, ρ / 2⟩`
* `ρ = 2 * m`: asymmetric split `⟨(2 * n) / rB - 1, 2 * m, 1, rB⟩`
* `ρ < 2 * m`: panic move `⟨1, ρ, 1, ρ⟩`. -/
def twoPhaseAdversary (n m rB : ℕ) (ρ _ : ℕ) : StepOutcome :=
  if 2 * m < ρ then
    ⟨(4 * n) / ρ - 1, 2, ρ / 2, ρ / 2⟩
  else if ρ = 2 * m then
    ⟨(2 * n) / rB - 1, 2 * m, 1, rB⟩
  else
    ⟨1, ρ, 1, ρ⟩

theorem twoPhaseAdversary_valid {u rB : ℕ} (hu : 3 ≤ u)
    (hrBLow : 4 ≤ rB) (hrBHigh : rB ≤ 2 * 2 ^ u) :
    let m := 2 ^ u
    let n := 2 ^ m
    IsValidAdversary n (twoPhaseAdversary n m rB) := by
  dsimp only
  set m : ℕ := 2 ^ u
  set n : ℕ := 2 ^ m
  intro ρ lam hρTwo hρHalf
  have hmEight : 8 ≤ m := by
    have := two_mul_add_two_le_two_pow hu; omega
  have hnSq : 4 * m * m ≤ n := four_mul_sq_le_two_pow hmEight
  have hnBig : 256 ≤ n := by nlinarith only [hmEight, hnSq]
  unfold twoPhaseAdversary IsValidStepOutcome
  split_ifs with hGt hEq
  all_goals dsimp only
  · have hFourDivGe : 8 ≤ (4 * n) / ρ := by
      rw [Nat.le_div_iff_mul_le (by omega : 0 < ρ)]
      omega
    have hFourDivLe : (4 * n) / ρ ≤ n := by
      rw [Nat.div_le_iff_le_mul_add_pred (by omega : 0 < ρ)]
      have : 4 ≤ ρ := by omega
      nlinarith only [this, hnBig]
    have hHalfMul : ((4 * n) / ρ) * (ρ / 2) ≤ 2 * n := by
      have hTwo : 2 * (((4 * n) / ρ) * (ρ / 2)) ≤ 4 * n := by
        calc
          2 * (((4 * n) / ρ) * (ρ / 2)) = ((4 * n) / ρ) * (2 * (ρ / 2)) := by ring
          _ ≤ ((4 * n) / ρ) * ρ := Nat.mul_le_mul_left _ (Nat.mul_div_le ρ 2)
          _ ≤ 4 * n := Nat.div_mul_le_self (4 * n) ρ
      omega
    refine ⟨by omega, by omega, by omega, by omega, ?_, by omega, ?_⟩
    · simpa [Nat.mul_comm] using Nat.mul_div_le ρ 2
    · rwa [Nat.sub_add_cancel (by omega : 1 ≤ (4 * n) / ρ)]
  · have hrBLeHalf : 2 * rB ≤ n := by nlinarith only [hrBHigh, hmEight, hnSq]
    have hDivGe : 4 ≤ (2 * n) / rB := by
      rw [Nat.le_div_iff_mul_le (by omega : 0 < rB)]
      omega
    have hDivLe : (2 * n) / rB ≤ n := by
      rw [Nat.div_le_iff_le_mul_add_pred (by omega : 0 < rB)]
      nlinarith only [hrBLow, hnBig]
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, ?_⟩
    rw [Nat.sub_add_cancel (by omega : 1 ≤ (2 * n) / rB)]
    exact Nat.div_mul_le_self (2 * n) rB
  · exact ⟨by omega, by omega, hρTwo, by omega, by omega, by omega, by omega⟩

/-- Phase-1 spine descent lemma for `evalDescentTree`: starting from `(2 ^ j * (2 * m), lam)`
(`j ≤ m - u - 2`), either the player stops early during Phase 1 (paying `≥ 4 * m * n`), or reaches
`(2 * m, lamStar)` with exact potential `(2 * m) * lamStar + 2 ^ j * (2 * m) =
(2 ^ j * (2 * m)) * lam + 2 * j * n + 2 * m`. -/
theorem evalDescentTree_phase_one_spine {u rB : ℕ} (hu : 3 ≤ u) :
    let m := 2 ^ u
    let n := 2 ^ m
    let adv := twoPhaseAdversary n m rB
    ∀ (j : ℕ), j ≤ m - u - 2 → ∀ (t : DescentTree) (lam : ℕ),
      4 * m * n ≤ evalDescentTree n adv t (2 ^ j * (2 * m)) lam ∨
        ∃ (tStar : DescentTree) (lamStar : ℕ),
          evalDescentTree n adv t (2 ^ j * (2 * m)) lam =
            evalDescentTree n adv tStar (2 * m) lamStar ∧
          (2 * m) * lamStar + 2 ^ j * (2 * m) =
            (2 ^ j * (2 * m)) * lam + 2 * j * n + 2 * m := by
  intro m n adv j
  have hmGe : 2 * u + 2 ≤ m := two_mul_add_two_le_two_pow hu
  have hmEight : 8 ≤ m := by omega
  have hnSq : 4 * m * m ≤ n := four_mul_sq_le_two_pow hmEight
  induction j with
  | zero =>
      intro _ t lam
      right
      exact ⟨t, lam, by simp, by ring⟩
  | succ j ih =>
      intro hjLe t lam
      set ρPrev : ℕ := 2 ^ j * (2 * m) with hρPrevDef
      set ρCur : ℕ := 2 ^ (j + 1) * (2 * m) with hρCurDef
      have hCurEqTwo : ρCur = 2 * ρPrev := by
        rw [hρCurDef, hρPrevDef, Nat.pow_succ']
        ring
      have hPrevPos : 2 * m ≤ ρPrev := by
        have : 1 ≤ 2 ^ j := Nat.one_le_two_pow
        nlinarith only [this, hmEight, hρPrevDef]
      have hCurGt : 2 * m < ρCur := by omega
      -- `n = 2 ^ (m - u - 1 - (j + 1)) * ρCur`:
      have hTwoCurLeN : 2 * ρCur ≤ n := by
        have hExp : (j + 1) + (u + 1) + 1 ≤ m := by omega
        calc
          2 * ρCur = 2 ^ ((j + 1) + (u + 1) + 1) := by
            dsimp [ρCur, m]
            rw [show 2 * 2 ^ u = 2 ^ (u + 1) from (Nat.pow_succ').symm, ← Nat.pow_add]
            rw [Nat.pow_succ']
          _ ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hExp
          _ = n := rfl
      have hFourNExact : ((4 * n) / ρCur) * ρPrev = 2 * n := by
        have hExp : (j + 1) + (u + 1) ≤ m := by omega
        have hDivides : ρCur ∣ n := by
          have hCurPow : ρCur = 2 ^ ((j + 1) + (u + 1)) := by
            dsimp [ρCur, m]
            rw [show 2 * 2 ^ u = 2 ^ (u + 1) from (Nat.pow_succ').symm, ← Nat.pow_add]
          rw [hCurPow]
          exact Nat.pow_dvd_pow 2 hExp
        rcases hDivides with ⟨q, hq⟩
        have hFourEq : 4 * n = ρCur * (4 * q) := by rw [hq]; ring
        have hCurPos : 0 < ρCur := by omega
        rw [hFourEq, Nat.mul_div_right _ hCurPos, hq, hCurEqTwo]
        ring
      have hFourDivGe : 2 ≤ (4 * n) / ρCur := by
        rw [Nat.le_div_iff_mul_le (by omega : 0 < ρCur)]
        omega
      have hAdvCur : adv ρCur lam = ⟨(4 * n) / ρCur - 1, 2, ρPrev, ρPrev⟩ := by
        dsimp [adv]
        unfold twoPhaseAdversary
        simp only [hCurGt, ↓reduceIte]
        rw [hCurEqTwo, Nat.mul_div_right _ (by omega : 0 < 2)]
      set lamNext : ℕ := 2 * lam + ((4 * n) / ρCur - 1) with hLamNextDef
      have hStepId : ρPrev * lamNext + ρPrev = ρCur * lam + 2 * n := by
        have hOneLe : 1 ≤ (4 * n) / ρCur := by omega
        have hSub : ρPrev * ((4 * n) / ρCur - 1) + ρPrev = ((4 * n) / ρCur) * ρPrev := by
          zify [hOneLe]; ring
        calc
          ρPrev * lamNext + ρPrev = (2 * ρPrev) * lam + (ρPrev * ((4 * n) / ρCur - 1) + ρPrev) := by
            rw [hLamNextDef]; ring
          _ = ρCur * lam + 2 * n := by rw [← hCurEqTwo, hSub, hFourNExact]
      cases t with
      | stop =>
          left
          change 4 * m * n ≤ ρCur * n + n - ρCur + lam - 1
          have hCurGeFourM : 4 * m ≤ ρCur := by omega
          have hMulGe : (4 * m) * n ≤ ρCur * n := Nat.mul_le_mul_right n hCurGeFourM
          have hCurLtN : ρCur + 1 ≤ n := by omega
          omega
      | branchA tA =>
          have hCond : 2 ≤ ρCur ∧ 2 * ρCur ≤ n := ⟨by omega, hTwoCurLeN⟩
          have hEvalEq : evalDescentTree n adv (.branchA tA) ρCur lam =
              evalDescentTree n adv tA ρPrev lamNext := by
            simp only [evalDescentTree, hCond, and_self, ↓reduceIte, hAdvCur]
            congr 1
            dsimp [lamNext]; omega
          rw [hEvalEq]
          rcases ih (by omega) tA lamNext with hLeft | ⟨tStar, lamStar, hEvalStar, hPotStar⟩
          · exact Or.inl hLeft
          · right
            refine ⟨tStar, lamStar, hEvalStar, ?_⟩
            rw [hCurEqTwo] at hStepId ⊢
            linarith [hPotStar, hStepId]
      | branchB tB =>
          have hCond : 2 ≤ ρCur ∧ 2 * ρCur ≤ n := ⟨by omega, hTwoCurLeN⟩
          have hEvalEq : evalDescentTree n adv (.branchB tB) ρCur lam =
              evalDescentTree n adv tB ρPrev lamNext := by
            simp only [evalDescentTree, hCond, and_self, ↓reduceIte, hAdvCur]
            rfl
          rw [hEvalEq]
          rcases ih (by omega) tB lamNext with hLeft | ⟨tStar, lamStar, hEvalStar, hPotStar⟩
          · exact Or.inl hLeft
          · right
            refine ⟨tStar, lamStar, hEvalStar, ?_⟩
            rw [hCurEqTwo] at hStepId ⊢
            linarith [hPotStar, hStepId]

/-- Unified core lower bound at `(n / 2, lamInit)` against `twoPhaseAdversary n m (2 * m - 2 * u)`
for `lamInit ∈ {3, 4}`:
`2 * evalDescentTree n adv t (n / 2) lamInit > (4 * m - 4 * u + lamInit - 1) * n`. -/
theorem two_mul_evalDescentTree_gt_core {u : ℕ} (hu : 3 ≤ u)
    {lamInit : ℕ} (hLamLow : 3 ≤ lamInit) (hLamHigh : lamInit ≤ 4)
    (t : DescentTree) :
    let m := 2 ^ u
    let n := 2 ^ m
    let rB := 2 * m - 2 * u
    (4 * m - 4 * u + lamInit - 1) * n <
      2 * evalDescentTree n (twoPhaseAdversary n m rB) t (n / 2) lamInit := by
  dsimp only
  set m : ℕ := 2 ^ u
  set n : ℕ := 2 ^ m
  set rB : ℕ := 2 * m - 2 * u
  set adv := twoPhaseAdversary n m rB with hAdvDef
  have hmGe : 2 * u + 2 ≤ m := two_mul_add_two_le_two_pow hu
  have hmEight : 8 ≤ m := by omega
  have hnSq : 4 * m * m ≤ n := four_mul_sq_le_two_pow hmEight
  have hnBig : 256 ≤ n := by nlinarith only [hmEight, hnSq]
  have hrBGeTen : 10 ≤ rB := by dsimp [rB]; omega
  have hrBLtTwoM : rB < 2 * m := by dsimp [rB]; omega
  have hRBadd : rB + 2 * u = 2 * m := by dsimp [rB]; omega
  have hTwoMPrelim : 4 * u + 4 ≤ 2 * m := by omega
  set s : ℕ := m - u - 2
  have hFourS : 4 * s + 4 * u + 8 = 4 * m := by dsimp [s]; omega
  have hTopEqHalf : 2 ^ s * (2 * m) = n / 2 := by
    have hPowEq : 2 ^ s * (2 * m) = 2 ^ (m - 1) := by
      dsimp [m]
      rw [show 2 * 2 ^ u = 2 ^ (u + 1) from (Nat.pow_succ').symm, ← Nat.pow_add]
      congr 1; omega
    have hHalfEq : n / 2 = 2 ^ (m - 1) := by
      dsimp [n]
      have hmSucc : m = (m - 1) + 1 := by omega
      conv_lhs => rw [hmSucc, Nat.pow_succ, Nat.mul_div_cancel _ (by omega : 0 < 2)]
    exact hPowEq.trans hHalfEq.symm
  have hTwoHalfN : 2 * (n / 2) = n := by
    rw [← hTopEqHalf]
    dsimp [n, m]
    rw [show 2 * (2 ^ s * (2 * 2 ^ u)) = 2 ^ s * 2 ^ (u + 2) by
      rw [Nat.pow_succ', Nat.pow_succ']; ring, ← Nat.pow_add]
    congr 1; omega
  have hSpine := evalDescentTree_phase_one_spine (rB := rB) hu s le_rfl t lamInit
  change 4 * m * n ≤ evalDescentTree n adv t (2 ^ s * (2 * m)) lamInit ∨
    ∃ tStar lamStar,
      evalDescentTree n adv t (2 ^ s * (2 * m)) lamInit =
        evalDescentTree n adv tStar (2 * m) lamStar ∧
      (2 * m) * lamStar + 2 ^ s * (2 * m) =
        (2 ^ s * (2 * m)) * lamInit + 2 * s * n + 2 * m at hSpine
  rw [hTopEqHalf] at hSpine
  clear hTopEqHalf
  clear_value adv s rB n m
  rcases hSpine with hEarly | ⟨tStar, lamStar, hEvalEq, hPot⟩
  · have hTargetLt : (4 * m - 4 * u + lamInit - 1) * n < (8 * m) * n :=
      Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    have hEightEq : (8 * m) * n = 2 * (4 * m * n) := by ring
    linarith
  · rw [hEvalEq]
    have hTwoPotPure : 2 * ((2 * m) * lamStar) + (4 * u + 9) * n =
        (4 * m + lamInit) * n + 4 * m := by
      have hDouble : 2 * ((2 * m) * lamStar) + 2 * (n / 2) =
          (2 * (n / 2)) * lamInit + 4 * s * n + 4 * m := by linarith [hPot]
      rw [hTwoHalfN] at hDouble
      have hMulS : 4 * s * n + (4 * u + 8) * n = 4 * m * n := by
        have hEqFourM : 4 * s + (4 * u + 8) = 4 * m := by omega
        rw [← add_mul, hEqFourM]
      have hMulLam : (4 * m + lamInit) * n = 4 * m * n + n * lamInit := by ring
      linarith
    have hTwoPot : 2 * ((2 * m) * lamStar) =
        (4 * m - 4 * u + lamInit - 9) * n + 4 * m := by
      have hSplit : (4 * m - 4 * u + lamInit - 9) + (4 * u + 9) = 4 * m + lamInit := by omega
      have hMulSplit : (4 * m - 4 * u + lamInit - 9) * n + (4 * u + 9) * n =
          (4 * m + lamInit) * n := by rw [← add_mul, hSplit]
      omega
    set kStar : ℕ := (2 * n) / rB - 1 with hkStarDef
    have hDivGeFour : 4 ≤ (2 * n) / rB := by
      rw [Nat.le_div_iff_mul_le (by omega : 0 < rB)]
      nlinarith only [hrBLtTwoM, hmEight, hnSq]
    have hkStarRem : 2 * n < (kStar + 2) * rB := by
      have hSucc : kStar + 2 = (2 * n) / rB + 1 := by omega
      have hDivLt := Nat.lt_mul_div_succ (2 * n) (by omega : 0 < rB)
      rw [hSucc]
      nlinarith only [hDivLt]
    cases tStar with
    | stop =>
        simp only [evalDescentTree]
        have hTwoMLeN : 2 * m + 1 ≤ n := by nlinarith only [hmEight, hnSq]
        have hStopGe : 2 * m * n ≤ (2 * m) * n + n - 2 * m + lamStar - 1 := by omega
        have hTargetLt : (4 * m - 4 * u + lamInit - 1) * n < 4 * m * n :=
          Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
        linarith
    | branchA tA =>
        have hCond : 2 ≤ 2 * m ∧ 2 * (2 * m) ≤ n := ⟨by omega, by nlinarith only [hmEight, hnSq]⟩
        have hNotGt : ¬ (2 * m < 2 * m) := by omega
        have hAdvEq : adv (2 * m) lamStar = ⟨kStar, 2 * m, 1, rB⟩ := by
          rw [hAdvDef]; unfold twoPhaseAdversary
          simp only [hNotGt, ↓reduceIte, ← hkStarDef]
        have hNotTwo : ¬ (2 ≤ 1 ∧ 2 * 1 ≤ n) := by omega
        have hCostA : evalDescentTree n adv (.branchA tA) (2 * m) lamStar =
            2 * n + ((2 * m) * lamStar + (2 * m - 1) * kStar) - 2 := by
          simp only [evalDescentTree, hCond, and_self, ↓reduceIte, hAdvEq]
          cases tA <;> simp only [evalDescentTree, hNotTwo, ↓reduceIte] <;> omega
        rw [hCostA]
        have hkStarLower : 2 * n + 2 < (2 * m - 1) * kStar := by
          by_contra hNotGtK
          have hLe : (2 * m - 1) * kStar ≤ 2 * n + 2 := Nat.le_of_not_lt hNotGtK
          have hMulRB : rB * ((2 * m - 1) * kStar) ≤ rB * (2 * n + 2) :=
            Nat.mul_le_mul_left rB hLe
          have hLowerRB : (2 * m - 1) * (2 * n) <
              rB * ((2 * m - 1) * kStar) + 2 * rB * (2 * m - 1) := by
            have hM := Nat.mul_lt_mul_of_pos_left hkStarRem (by omega : 0 < 2 * m - 1)
            nlinarith only [hM]
          have hSplitTwoM : 2 * m - 1 = rB + (2 * u - 1) := by omega
          have hGainU : 10 * n ≤ (2 * u - 1) * (2 * n) := by
            have : 5 ≤ 2 * u - 1 := by omega
            nlinarith only [this]
          have hErrSmall : 2 * rB * (2 * m - 1) + 2 * rB < 10 * n := by
            have hLeM : 2 * m - 1 ≤ 2 * m := Nat.sub_le _ _
            have hOne : 2 * rB * (2 * m - 1) ≤ 2 * rB * (2 * m) := Nat.mul_le_mul_left _ hLeM
            nlinarith only [hOne, hrBLtTwoM, hmEight, hnSq, hnBig]
          nlinarith only [hMulRB, hLowerRB, hSplitTwoM, hGainU, hErrSmall]
        have hEightAdd : (4 * m - 4 * u + lamInit - 9) * n + 8 * n =
            (4 * m - 4 * u + lamInit - 1) * n := by
          rw [← add_mul]
          congr 1; omega
        omega
    | branchB tB =>
        have hCond : 2 ≤ 2 * m ∧ 2 * (2 * m) ≤ n := ⟨by omega, by nlinarith only [hmEight, hnSq]⟩
        have hNotGt : ¬ (2 * m < 2 * m) := by omega
        have hAdvEq : adv (2 * m) lamStar = ⟨kStar, 2 * m, 1, rB⟩ := by
          rw [hAdvDef]; unfold twoPhaseAdversary
          simp only [hNotGt, ↓reduceIte, ← hkStarDef]
        have hEvalB : evalDescentTree n adv (.branchB tB) (2 * m) lamStar =
            evalDescentTree n adv tB rB (2 * lamStar + kStar) := by
          simp only [evalDescentTree, hCond, and_self, ↓reduceIte, hAdvEq]
        rw [hEvalB]
        have hPanicRegion : ∀ ρ lam : ℕ, ρ < 2 * m → adv ρ lam = ⟨1, ρ, 1, ρ⟩ := by
          intro ρ lam hLt
          have hNotGtP : ¬ (2 * m < ρ) := by omega
          have hNotEqP : ¬ (ρ = 2 * m) := by omega
          rw [hAdvDef]; unfold twoPhaseAdversary
          simp only [hNotGtP, hNotEqP, ↓reduceIte]
        have hMinGe := evalDescentTree_panic_ge (by omega : 4 ≤ n) hPanicRegion tB
          (by omega : 2 ≤ rB) (by nlinarith only [hrBLtTwoM, hmEight, hnSq] : 2 * rB ≤ n)
          hrBLtTwoM (2 * lamStar + kStar)
        have hLHSadd : (4 * m - 4 * u + lamInit - 1) + (4 * u + 1) = 4 * m + lamInit := by omega
        rcases min_choice
            (rB * n + n - rB + (2 * lamStar + kStar) - 1)
            (2 * n + rB * (2 * lamStar + kStar) + rB - 3) with hMinL | hMinR
        · rw [hMinL] at hMinGe
          refine lt_of_lt_of_le ?_ (Nat.mul_le_mul_left 2 hMinGe)
          suffices hMulM : (2 * m) * ((4 * m - 4 * u + lamInit - 1) * n) <
              (2 * m) * (2 * (rB * n + n - rB + (2 * lamStar + kStar) - 1)) by
            exact Nat.lt_of_mul_lt_mul_left hMulM
          have hSubCancel : rB + 1 ≤ n := by nlinarith only [hrBLtTwoM, hmEight, hnSq]
          have hStopSimple : 2 * (rB * n) + 2 * n + 4 * lamStar ≤
              2 * (rB * n + n - rB + (2 * lamStar + kStar) - 1) + 2 * rB + 2 := by omega
          have hMulStop := Nat.mul_le_mul_left (2 * m) hStopSimple
          have hRingL : (2 * m) * (2 * (rB * n) + 2 * n + 4 * lamStar) =
              4 * (m * rB * n) + 4 * (m * n) + 2 * (2 * ((2 * m) * lamStar)) := by ring
          have hRingRB : 4 * (m * rB * n) + 8 * (m * u * n) = 8 * (m * m * n) := by
            calc
              4 * (m * rB * n) + 8 * (m * u * n) = 4 * m * (rB + 2 * u) * n := by ring
              _ = 8 * (m * m * n) := by rw [hRBadd]; ring
          have hRingLHS : (2 * m) * ((4 * m - 4 * u + lamInit - 1) * n) +
              8 * (m * u * n) + 2 * (m * n) =
              8 * (m * m * n) + 2 * (m * lamInit * n) := by
            calc
              (2 * m) * ((4 * m - 4 * u + lamInit - 1) * n) + 8 * (m * u * n) + 2 * (m * n) =
                  (2 * m) * ((4 * m - 4 * u + lamInit - 1) + (4 * u + 1)) * n := by ring
              _ = 8 * (m * m * n) + 2 * (m * lamInit * n) := by rw [hLHSadd]; ring
          have hRingPot : 2 * (2 * ((2 * m) * lamStar)) + 8 * (u * n) + 18 * n =
              8 * (m * n) + 2 * (lamInit * n) + 8 * m := by
            calc
              2 * (2 * ((2 * m) * lamStar)) + 8 * (u * n) + 18 * n =
                  2 * (2 * ((2 * m) * lamStar) + (4 * u + 9) * n) := by ring
              _ = 8 * (m * n) + 2 * (lamInit * n) + 8 * m := by rw [hTwoPotPure]; ring
          have hLamUpperN : 2 * (m * lamInit * n) ≤ 8 * (m * n) := by
            calc
              2 * (m * lamInit * n) = (2 * (m * n)) * lamInit := by ring
              _ ≤ (2 * (m * n)) * 4 := Nat.mul_le_mul_left _ hLamHigh
              _ = 8 * (m * n) := by ring
          have hFourUN : 8 * (u * n) + 8 * n ≤ 4 * (m * n) := by
            have hM := Nat.mul_le_mul_right n hmGe
            linarith [show (2 * u + 2) * n = 2 * (u * n) + 2 * n by ring]
          have hEightN : 8 * n ≤ m * n := Nat.mul_le_mul_right n hmEight
          have hLamLowN : 3 * n ≤ lamInit * n := Nat.mul_le_mul_right n hLamLow
          have hErrSmallL : 4 * (m * rB) + 4 * m < 3 * n := by
            nlinarith only [hrBLtTwoM, hmEight, hnSq, hnBig]
          have hRingErr : (2 * m) * (2 * (rB * n + n - rB + (2 * lamStar + kStar) - 1) + 2 * rB + 2) =
              (2 * m) * (2 * (rB * n + n - rB + (2 * lamStar + kStar) - 1)) + 4 * (m * rB) + 4 * m := by
            ring
          linarith [hMulStop, hRingL, hRingRB, hRingLHS, hRingPot, hLamUpperN, hFourUN, hEightN,
            hLamLowN, hErrSmallL, hRingErr]
        · rw [hMinR] at hMinGe
          refine lt_of_lt_of_le ?_ (Nat.mul_le_mul_left 2 hMinGe)
          suffices hMulM : (2 * m) * ((4 * m - 4 * u + lamInit - 1) * n) <
              (2 * m) * (2 * (2 * n + rB * (2 * lamStar + kStar) + rB - 3)) by
            exact Nat.lt_of_mul_lt_mul_left hMulM
          have hKTerm : 8 * (m * n) < 4 * m * (rB * kStar) + 8 * (m * rB) := by
            have hM := Nat.mul_lt_mul_of_pos_left hkStarRem (by omega : 0 < 4 * m)
            have hL : 4 * m * (2 * n) = 8 * (m * n) := by ring
            have hR : 4 * m * ((kStar + 2) * rB) = 4 * m * (rB * kStar) + 8 * (m * rB) := by ring
            omega
          have hTwoRBGe : 2 * m + 4 ≤ 2 * rB := by omega
          have hPanicSimple : 4 * n + 2 * (rB * (2 * lamStar)) + 2 * (rB * kStar) ≤
              2 * (2 * n + rB * (2 * lamStar + kStar) + rB - 3) + 6 := by
            have : 3 ≤ rB := by omega
            rw [mul_add]; omega
          have hMulPanic := Nat.mul_le_mul_left (2 * m) hPanicSimple
          have hRingP : (2 * m) * (4 * n + 2 * (rB * (2 * lamStar)) + 2 * (rB * kStar)) =
              8 * (m * n) + (2 * rB) * (2 * ((2 * m) * lamStar)) + 4 * m * (rB * kStar) := by ring
          have hRingPErr : (2 * m) * (2 * (2 * n + rB * (2 * lamStar + kStar) + rB - 3) + 6) =
              (2 * m) * (2 * (2 * n + rB * (2 * lamStar + kStar) + rB - 3)) + 12 * m := by ring
          have hLamProd : (2 * m + 4) * ((4 * m - 4 * u + lamInit - 9) * n) ≤
              (2 * rB) * (2 * ((2 * m) * lamStar)) := by
            calc
              (2 * m + 4) * ((4 * m - 4 * u + lamInit - 9) * n) ≤
                  (2 * rB) * ((4 * m - 4 * u + lamInit - 9) * n) :=
                Nat.mul_le_mul_right _ hTwoRBGe
              _ ≤ (2 * rB) * (2 * ((2 * m) * lamStar)) :=
                Nat.mul_le_mul_left _ (by omega)
          have hLHSnine : (4 * m - 4 * u + lamInit - 9) + 8 = 4 * m - 4 * u + lamInit - 1 := by
            omega
          have hExpandProd : (2 * m + 4) * ((4 * m - 4 * u + lamInit - 9) * n) +
              16 * (m * n) + 32 * n =
              (2 * m) * ((4 * m - 4 * u + lamInit - 1) * n) +
                4 * (4 * m - 4 * u + lamInit - 1) * n := by
            calc
              (2 * m + 4) * ((4 * m - 4 * u + lamInit - 9) * n) + 16 * (m * n) + 32 * n =
                  (2 * m + 4) * ((4 * m - 4 * u + lamInit - 9) + 8) * n := by ring
              _ = (2 * m) * ((4 * m - 4 * u + lamInit - 1) * n) +
                    4 * (4 * m - 4 * u + lamInit - 1) * n := by rw [hLHSnine]; ring
          have hFortyN : 40 * n ≤ 4 * (4 * m - 4 * u + lamInit - 1) * n :=
            Nat.mul_le_mul_right n (by omega)
          have hErrSmallR : 8 * (m * rB) + 12 * m < 8 * n := by
            nlinarith only [hrBLtTwoM, hmEight, hnSq, hnBig]
          linarith [hMulPanic, hRingP, hRingPErr, hLamProd, hExpandProd, hKTerm, hFortyN,
            hErrSmallR]

/-- **Barrier Theorem 1 (Unrestricted Adaptive `DescentTree` Lower Bound, Unsharpened Game)**:
for every `u ≥ 3` (`n = 2 ^ (2 ^ u)`), there exists a valid adversary `adv` forcing **every**
adaptive decision tree `t : DescentTree` starting from the unsharpened Claim-11 state `(n / 2, 4)`
to pay strictly more than `2 n log₂ n - 2 n log₂ log₂ n + (3 / 2) n`. -/
theorem exists_adversary_gt_three_halves_n_unsharpened :
    ∀ u : ℕ, 3 ≤ u →
      let n := 2 ^ (2 ^ u)
      ∃ adv : ℕ → ℕ → StepOutcome,
        IsValidAdversary n adv ∧
        ∀ t : DescentTree,
          2 * (n : ℝ) * binLog (n : ℝ) - 2 * (n : ℝ) * binLog (binLog (n : ℝ)) +
            (3 / 2 : ℝ) * (n : ℝ) <
          (evalDescentTree n adv t (n / 2) 4 : ℝ) := by
  intro u hu
  set m : ℕ := 2 ^ u
  set n : ℕ := 2 ^ m
  have hmGe : 2 * u + 2 ≤ m := two_mul_add_two_le_two_pow hu
  refine ⟨twoPhaseAdversary n m (2 * m - 2 * u),
    twoPhaseAdversary_valid hu (by omega) (by omega), fun t => ?_⟩
  have hCore := two_mul_evalDescentTree_gt_core hu (lamInit := 4) (by omega) (by omega) t
  dsimp only at hCore
  have hCoreReal : (((4 * m - 4 * u + 4 - 1) * n : ℕ) : ℝ) <
      2 * (evalDescentTree n (twoPhaseAdversary n m (2 * m - 2 * u)) t (n / 2) 4 : ℝ) := by
    exact_mod_cast hCore
  have hSubCast : ((4 * m - 4 * u + 4 - 1 : ℕ) : ℝ) = 4 * (m : ℝ) - 4 * (u : ℝ) + 3 := by
    have hEq : 4 * m - 4 * u + 4 - 1 = (4 * m + 3) - 4 * u := by omega
    rw [hEq, Nat.cast_sub (by omega : 4 * u ≤ 4 * m + 3)]
    push_cast; ring
  rw [Nat.cast_mul, hSubCast] at hCoreReal
  have hLogN : binLog (n : ℝ) = (m : ℝ) := binLog_two_pow_nat m
  rw [hLogN, binLog_two_pow_nat u]
  linarith

/-- **Barrier Theorem 2 (Unrestricted Adaptive `DescentTree` Lower Bound, Sharpened Game)**:
for every `u ≥ 3` (`n = 2 ^ (2 ^ u)`), there exists a valid adversary `adv` forcing **every**
adaptive decision tree `t : DescentTree` — even starting from our sharpened Claim-11 state
`(n / 2, 3)` and even allowing the Candidate-B direct-finish shortcut — to pay strictly more than
`2 n log₂ n - 2 n log₂ log₂ n + n` (within `n / 2` of our `+ (3 / 2) n + o(n)` upper bound). -/
theorem exists_adversary_gt_one_n_sharpened :
    ∀ u : ℕ, 3 ≤ u →
      let n := 2 ^ (2 ^ u)
      ∃ adv : ℕ → ℕ → StepOutcome,
        IsValidAdversary n adv ∧
        ∀ t : DescentTree,
          2 * (n : ℝ) * binLog (n : ℝ) - 2 * (n : ℝ) * binLog (binLog (n : ℝ)) + (n : ℝ) <
          (evalDescentTree n adv t (n / 2) 3 : ℝ) := by
  intro u hu
  set m : ℕ := 2 ^ u
  set n : ℕ := 2 ^ m
  have hmGe : 2 * u + 2 ≤ m := two_mul_add_two_le_two_pow hu
  refine ⟨twoPhaseAdversary n m (2 * m - 2 * u),
    twoPhaseAdversary_valid hu (by omega) (by omega), fun t => ?_⟩
  have hCore := two_mul_evalDescentTree_gt_core hu (lamInit := 3) (by omega) (by omega) t
  dsimp only at hCore
  have hCoreReal : (((4 * m - 4 * u + 3 - 1) * n : ℕ) : ℝ) <
      2 * (evalDescentTree n (twoPhaseAdversary n m (2 * m - 2 * u)) t (n / 2) 3 : ℝ) := by
    exact_mod_cast hCore
  have hSubCast : ((4 * m - 4 * u + 3 - 1 : ℕ) : ℝ) = 4 * (m : ℝ) - 4 * (u : ℝ) + 2 := by
    have hEq : 4 * m - 4 * u + 3 - 1 = (4 * m + 2) - 4 * u := by omega
    rw [hEq, Nat.cast_sub (by omega : 4 * u ≤ 4 * m + 2)]
    push_cast; ring
  rw [Nat.cast_mul, hSubCast] at hCoreReal
  have hLogN : binLog (n : ℝ) = (m : ℝ) := binLog_two_pow_nat m
  rw [hLogN, binLog_two_pow_nat u]
  linarith

/-- Phase-1 spine descent lemma for `evalShitovCutoff` against `twoPhaseAdversary n m m`:
for any stopping predicate `shouldStop` and adequate fuel `j + 2 ≤ fuel`, starting from
`(2 ^ j * (2 * m), lam)` (`j ≤ m - u - 2`), either `shouldStop` stops early (paying `≥ 4 * m * n`)
or it reaches `(2 * m, lamStar)` with fuel `fuel - j ≥ 2` and the exact Phase-1 potential. -/
theorem evalShitovCutoff_phase_one_spine {u : ℕ} (hu : 3 ≤ u)
    (shouldStop : ℕ → ℕ → Bool) :
    let m := 2 ^ u
    let n := 2 ^ m
    let adv := twoPhaseAdversary n m m
    ∀ (j : ℕ), j ≤ m - u - 2 → ∀ (fuel lam : ℕ), j + 2 ≤ fuel →
      4 * m * n ≤ evalShitovCutoff n adv shouldStop fuel (2 ^ j * (2 * m)) lam ∨
        ∃ (fuelStar lamStar : ℕ),
          2 ≤ fuelStar ∧
          evalShitovCutoff n adv shouldStop fuel (2 ^ j * (2 * m)) lam =
            evalShitovCutoff n adv shouldStop fuelStar (2 * m) lamStar ∧
          (2 * m) * lamStar + 2 ^ j * (2 * m) =
            (2 ^ j * (2 * m)) * lam + 2 * j * n + 2 * m := by
  intro m n adv j
  have hmGe : 2 * u + 2 ≤ m := two_mul_add_two_le_two_pow hu
  have hmEight : 8 ≤ m := by omega
  induction j with
  | zero =>
      intro _ fuel lam hFuel
      right
      exact ⟨fuel, lam, by omega, by simp, by ring⟩
  | succ j ih =>
      intro hjLe fuel lam hFuel
      rcases fuel with _ | fuelPrev
      · omega
      set ρPrev : ℕ := 2 ^ j * (2 * m) with hρPrevDef
      set ρCur : ℕ := 2 ^ (j + 1) * (2 * m) with hρCurDef
      have hCurEqTwo : ρCur = 2 * ρPrev := by
        rw [hρCurDef, hρPrevDef, Nat.pow_succ']; ring
      have hPrevPos : 2 * m ≤ ρPrev := by
        have : 1 ≤ 2 ^ j := Nat.one_le_two_pow
        nlinarith only [this, hmEight, hρPrevDef]
      have hCurGt : 2 * m < ρCur := by omega
      have hTwoCurLeN : 2 * ρCur ≤ n := by
        have hExp : (j + 1) + (u + 1) + 1 ≤ m := by omega
        calc
          2 * ρCur = 2 ^ ((j + 1) + (u + 1) + 1) := by
            dsimp [ρCur, m]
            rw [show 2 * 2 ^ u = 2 ^ (u + 1) from (Nat.pow_succ').symm, ← Nat.pow_add,
              Nat.pow_succ']
          _ ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hExp
          _ = n := rfl
      have hFourNExact : ((4 * n) / ρCur) * ρPrev = 2 * n := by
        have hExp : (j + 1) + (u + 1) ≤ m := by omega
        have hDivides : ρCur ∣ n := by
          have hCurPow : ρCur = 2 ^ ((j + 1) + (u + 1)) := by
            dsimp [ρCur, m]
            rw [show 2 * 2 ^ u = 2 ^ (u + 1) from (Nat.pow_succ').symm, ← Nat.pow_add]
          rw [hCurPow]; exact Nat.pow_dvd_pow 2 hExp
        rcases hDivides with ⟨q, hq⟩
        have hFourEq : 4 * n = ρCur * (4 * q) := by rw [hq]; ring
        rw [hFourEq, Nat.mul_div_right _ (by omega : 0 < ρCur), hq, hCurEqTwo]
        ring
      have hFourDivGe : 2 ≤ (4 * n) / ρCur := by
        rw [Nat.le_div_iff_mul_le (by omega : 0 < ρCur)]; omega
      have hAdvCur : adv ρCur lam = ⟨(4 * n) / ρCur - 1, 2, ρPrev, ρPrev⟩ := by
        dsimp [adv]; unfold twoPhaseAdversary
        simp only [hCurGt, ↓reduceIte]
        rw [hCurEqTwo, Nat.mul_div_right _ (by omega : 0 < 2)]
      set lamNext : ℕ := 2 * lam + ((4 * n) / ρCur - 1) with hLamNextDef
      have hStepId : ρPrev * lamNext + ρPrev = ρCur * lam + 2 * n := by
        have hOneLe : 1 ≤ (4 * n) / ρCur := by omega
        have hSub : ρPrev * ((4 * n) / ρCur - 1) + ρPrev = ((4 * n) / ρCur) * ρPrev := by
          zify [hOneLe]; ring
        calc
          ρPrev * lamNext + ρPrev = (2 * ρPrev) * lam + (ρPrev * ((4 * n) / ρCur - 1) + ρPrev) := by
            rw [hLamNextDef]; ring
          _ = ρCur * lam + 2 * n := by rw [← hCurEqTwo, hSub, hFourNExact]
      have hCond : decide (2 ≤ ρCur ∧ 2 * ρCur ≤ n) = true :=
        decide_eq_true ⟨by omega, hTwoCurLeN⟩
      cases hStop : shouldStop ρCur lam
      · -- `shouldStop = false`:
        have hNextEq : evalShitovCutoff n adv shouldStop (fuelPrev + 1) ρCur lam =
            evalShitovCutoff n adv shouldStop fuelPrev ρPrev lamNext := by
          simp only [evalShitovCutoff, hStop, hCond, Bool.not_true, Bool.or_self,
            Bool.false_eq_true, ↓reduceIte, hAdvCur]
          split_ifs
          · congr 1; dsimp [lamNext]; omega
          · rfl
        rw [hNextEq]
        rcases ih (by omega) fuelPrev lamNext (by omega) with
          hLeft | ⟨fuelStar, lamStar, hFuelStar, hEvalStar, hPotStar⟩
        · exact Or.inl hLeft
        · right
          refine ⟨fuelStar, lamStar, hFuelStar, hEvalStar, ?_⟩
          rw [hCurEqTwo] at hStepId ⊢
          linarith [hPotStar, hStepId]
      · -- `shouldStop = true`:
        left
        simp only [evalShitovCutoff, hStop, Bool.true_or, ↓reduceIte]
        have hCurGeFourM : 4 * m ≤ ρCur := by omega
        have hMulGe : (4 * m) * n ≤ ρCur * n := Nat.mul_le_mul_right n hCurGeFourM
        omega

/-- **Barrier Theorem 3 (Shitov–Sprung Fixed `4n / ρ`-Cutoff Barrier Exceeding `+ 3n`)**:
for every `u ≥ 3` (`n = 2 ^ (2 ^ u)`), there exists a valid adversary `adv` forcing **every**
fixed `4n / ρ`-cutoff strategy `evalShitovCutoff n adv shouldStop (n / 2) (n / 2) 4` — for **any**
adaptive stopping rule `shouldStop : ℕ → ℕ → Bool` whatsoever — to pay strictly more than
`uniformShortcutLengthBound n = 2 n log₂ n - 2 n log₂ log₂ n + 3 n`. -/
theorem exists_adversary_shitov_cutoff_gt_three_n :
    ∀ u : ℕ, 3 ≤ u →
      let n := 2 ^ (2 ^ u)
      ∃ adv : ℕ → ℕ → StepOutcome,
        IsValidAdversary n adv ∧
        ∀ shouldStop : ℕ → ℕ → Bool,
          uniformShortcutLengthBound n <
            (evalShitovCutoff n adv shouldStop (n / 2) (n / 2) 4 : ℝ) := by
  intro u hu
  set m : ℕ := 2 ^ u
  set n : ℕ := 2 ^ m
  have hmGe : 2 * u + 2 ≤ m := two_mul_add_two_le_two_pow hu
  have hmEight : 8 ≤ m := by omega
  have hnSq : 4 * m * m ≤ n := four_mul_sq_le_two_pow hmEight
  have hnBig : 256 ≤ n := by nlinarith only [hmEight, hnSq]
  set adv := twoPhaseAdversary n m m
  refine ⟨adv, twoPhaseAdversary_valid hu (by omega) (by omega), fun shouldStop => ?_⟩
  set s : ℕ := m - u - 2
  have hTopEqHalf : 2 ^ s * (2 * m) = n / 2 := by
    have hPowEq : 2 ^ s * (2 * m) = 2 ^ (m - 1) := by
      dsimp [m]
      rw [show 2 * 2 ^ u = 2 ^ (u + 1) from (Nat.pow_succ').symm, ← Nat.pow_add]
      congr 1; omega
    have hHalfEq : n / 2 = 2 ^ (m - 1) := by
      dsimp [n]
      have hmSucc : m = (m - 1) + 1 := by omega
      conv_lhs => rw [hmSucc, Nat.pow_succ, Nat.mul_div_cancel _ (by omega : 0 < 2)]
    exact hPowEq.trans hHalfEq.symm
  have hTwoHalfN : 2 * (n / 2) = n := by
    rw [← hTopEqHalf]
    dsimp [n, m]
    rw [show 2 * (2 ^ s * (2 * 2 ^ u)) = 2 ^ s * 2 ^ (u + 2) by
      rw [Nat.pow_succ', Nat.pow_succ']; ring, ← Nat.pow_add]
    congr 1; omega
  have hFuelEnough : s + 2 ≤ n / 2 := by
    have : s + 2 ≤ m := by dsimp [s]; omega
    nlinarith only [this, hmEight, hnSq, hTwoHalfN]
  suffices hNatGt : (2 * m - 2 * u + 3) * n <
      evalShitovCutoff n adv shouldStop (n / 2) (n / 2) 4 by
    have hRealGt : (((2 * m - 2 * u + 3) * n : ℕ) : ℝ) <
        (evalShitovCutoff n adv shouldStop (n / 2) (n / 2) 4 : ℝ) := by
      exact_mod_cast hNatGt
    have hSubCast : ((2 * m - 2 * u + 3 : ℕ) : ℝ) = 2 * (m : ℝ) - 2 * (u : ℝ) + 3 := by
      have hEq : 2 * m - 2 * u + 3 = (2 * m + 3) - 2 * u := by omega
      rw [hEq, Nat.cast_sub (by omega : 2 * u ≤ 2 * m + 3)]
      push_cast; ring
    rw [Nat.cast_mul, hSubCast] at hRealGt
    unfold uniformShortcutLengthBound
    rw [binLog_two_pow_nat m, binLog_two_pow_nat u]
    linarith
  have hSpine := evalShitovCutoff_phase_one_spine hu shouldStop s le_rfl (n / 2) 4 hFuelEnough
  change 4 * m * n ≤ evalShitovCutoff n adv shouldStop (n / 2) (2 ^ s * (2 * m)) 4 ∨
    ∃ fuelStar lamStar,
      2 ≤ fuelStar ∧
      evalShitovCutoff n adv shouldStop (n / 2) (2 ^ s * (2 * m)) 4 =
        evalShitovCutoff n adv shouldStop fuelStar (2 * m) lamStar ∧
      (2 * m) * lamStar + 2 ^ s * (2 * m) =
        (2 ^ s * (2 * m)) * 4 + 2 * s * n + 2 * m at hSpine
  rw [hTopEqHalf] at hSpine
  rcases hSpine with hEarly | ⟨fuelStar, lamStar, hFuelTwo, hEvalEq, hPot⟩
  · have hLt : (2 * m - 2 * u + 3) * n < 4 * m * n :=
      Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    linarith
  · rw [hEvalEq]
    -- Multiply `hPot` by `2`: `2 * ((2 * m) * lamStar) = (4 * m - 4 * u - 5) * n + 4 * m`:
    have hTwoPot : 2 * ((2 * m) * lamStar) = (4 * m - 4 * u - 5) * n + 4 * m := by
      have hDouble : 2 * ((2 * m) * lamStar) + 2 * (n / 2) =
          (2 * (n / 2)) * 4 + 4 * s * n + 4 * m := by linarith [hPot]
      rw [hTwoHalfN] at hDouble
      have hSdef : 4 * s = 4 * m - 4 * u - 8 := by dsimp [s]; omega
      rw [hSdef] at hDouble
      zify [show 8 ≤ 4 * m - 4 * u by omega,
            show 5 ≤ 4 * m - 4 * u by omega] at hDouble ⊢
      linarith
    rcases fuelStar with _ | _ | fuelRest
    · omega
    · omega
    have hCondTwoM : decide (2 ≤ 2 * m ∧ 2 * (2 * m) ≤ n) = true :=
      decide_eq_true ⟨by omega, by nlinarith only [hmEight, hnSq]⟩
    cases hStopTwoM : shouldStop (2 * m) lamStar
    · -- `shouldStop (2 * m) lamStar = false`: `adv` plays `⟨(2 * n) / m - 1, 2 * m, 1, m⟩`:
      have hmDivTwoN : ((2 * n) / m) * m = 2 * n := by
        have hmDvdN : m ∣ n := by
          dsimp [n, m]; exact Nat.pow_dvd_pow 2 (by omega : u ≤ 2 ^ u)
        rcases hmDvdN with ⟨q, hq⟩
        have hTwoNEq : 2 * n = m * (2 * q) := by rw [hq]; ring
        rw [hTwoNEq, Nat.mul_div_right _ (by omega : 0 < m)]
        ring
      have hDivGe : 2 ≤ (2 * n) / m := by
        rw [Nat.le_div_iff_mul_le (by omega : 0 < m)]
        nlinarith only [hmEight, hnSq]
      have hNotGtTwoM : ¬ (2 * m < 2 * m) := by omega
      have hAdvTwoM : adv (2 * m) lamStar = ⟨(2 * n) / m - 1, 2 * m, 1, m⟩ := by
        dsimp [adv]; unfold twoPhaseAdversary
        simp only [hNotGtTwoM, ↓reduceIte]
      have hCutoffHolds : (((2 * n) / m - 1) + 1) * (2 * m) ≤ 4 * n := by
        rw [Nat.sub_add_cancel (by omega : 1 ≤ (2 * n) / m)]
        linarith [hmDivTwoN]
      have hCondOne : decide (2 ≤ 1 ∧ 2 * 1 ≤ n) = false :=
        decide_eq_false (by omega)
      have hEvalA : evalShitovCutoff n adv shouldStop (fuelRest + 2) (2 * m) lamStar =
          2 * n + ((2 * m) * lamStar + (2 * m - 1) * ((2 * n) / m - 1)) - 2 := by
        simp only [evalShitovCutoff, hStopTwoM, hCondTwoM, Bool.not_true, Bool.or_self,
          Bool.false_eq_true, ↓reduceIte, hAdvTwoM, hCutoffHolds, hCondOne, Bool.not_false,
          Bool.or_true]
        omega
      rw [hEvalA]
      -- Multiply by `2 * m` for exact integer comparison:
      suffices hMulTwoM : (2 * m) * ((2 * m - 2 * u + 3) * n) <
          (2 * m) * (2 * n + ((2 * m) * lamStar + (2 * m - 1) * ((2 * n) / m - 1)) - 2) by
        exact Nat.lt_of_mul_lt_mul_left hMulTwoM
      have hExpandK : m * ((2 * m - 1) * ((2 * n) / m - 1)) + m * (2 * m - 1) =
          (2 * m - 1) * (2 * n) := by
        calc
          m * ((2 * m - 1) * ((2 * n) / m - 1)) + m * (2 * m - 1) =
              (2 * m - 1) * ((((2 * n) / m - 1) + 1) * m) := by ring
          _ = (2 * m - 1) * (2 * n) := by
              rw [Nat.sub_add_cancel (by omega : 1 ≤ (2 * n) / m), hmDivTwoN]
      have hTwoPotPure : 2 * ((2 * m) * lamStar) + (4 * u + 5) * n = 4 * m * n + 4 * m := by
        have hFourS : 4 * s + 4 * u + 8 = 4 * m := by dsimp [s]; omega
        nlinarith only [hPot, hTwoHalfN, hFourS]
      have hLHSadd : (2 * m - 2 * u + 3) + 2 * u = 2 * m + 3 := by omega
      have hTwoMSub : (2 * m - 1) + 1 = 2 * m := by omega
      have hEvalSimple : 2 * n + ((2 * m) * lamStar + (2 * m - 1) * ((2 * n) / m - 1)) ≤
          (2 * n + ((2 * m) * lamStar + (2 * m - 1) * ((2 * n) / m - 1)) - 2) + 2 := by omega
      have hMulEval := Nat.mul_le_mul_left (2 * m) hEvalSimple
      have hRingE : (2 * m) * (2 * n + ((2 * m) * lamStar + (2 * m - 1) * ((2 * n) / m - 1))) +
          2 * (m * (2 * m - 1)) =
          4 * m * n + m * (2 * ((2 * m) * lamStar)) +
            2 * (m * ((2 * m - 1) * ((2 * n) / m - 1)) + m * (2 * m - 1)) := by ring
      rw [hExpandK] at hRingE
      have hRingTwoN : 2 * ((2 * m - 1) * (2 * n)) + 4 * n = 8 * m * n := by
        calc
          2 * ((2 * m - 1) * (2 * n)) + 4 * n = 4 * ((2 * m - 1) + 1) * n := by ring
          _ = 8 * m * n := by rw [hTwoMSub]; ring
      have hRingLHS : (2 * m) * ((2 * m - 2 * u + 3) * n) + 4 * m * u * n =
          4 * m * m * n + 6 * m * n := by
        calc
          (2 * m) * ((2 * m - 2 * u + 3) * n) + 4 * m * u * n =
              (2 * m) * ((2 * m - 2 * u + 3) + 2 * u) * n := by ring
          _ = 4 * m * m * n + 6 * m * n := by rw [hLHSadd]; ring
      have hRingErr : (2 * m) * ((2 * n + ((2 * m) * lamStar + (2 * m - 1) * ((2 * n) / m - 1)) - 2) + 2) =
          (2 * m) * (2 * n + ((2 * m) * lamStar + (2 * m - 1) * ((2 * n) / m - 1)) - 2) + 4 * m := by
        ring
      have hPotExp : m * (2 * ((2 * m) * lamStar)) + 4 * m * u * n + 5 * m * n =
          4 * m * m * n + 4 * m * m := by
        calc
          m * (2 * ((2 * m) * lamStar)) + 4 * m * u * n + 5 * m * n =
              m * (2 * ((2 * m) * lamStar) + (4 * u + 5) * n) := by ring
          _ = 4 * m * m * n + 4 * m * m := by rw [hTwoPotPure]; ring
      have hSubSqLe : 2 * (m * (2 * m - 1)) ≤ 4 * m * m := by
        have hLe : 2 * m - 1 ≤ 2 * m := Nat.sub_le _ _
        have hM := Nat.mul_le_mul_left m hLe
        linarith [show m * (2 * m) = 2 * m * m by ring]
      have hEightN : 8 * n ≤ m * n := Nat.mul_le_mul_right n hmEight
      have hFourMLt : 4 * m < n := by nlinarith only [hmEight, hnSq]
      linarith [hMulEval, hRingE, hRingTwoN, hRingLHS, hRingErr, hPotExp, hSubSqLe, hEightN,
        hFourMLt]
    · -- `shouldStop (2 * m) lamStar = true`: pays `(2 * m) * n + ... > (2 * m - 2 * u + 3) * n`:
      simp only [evalShitovCutoff, hStopTwoM, Bool.true_or, ↓reduceIte]
      have hTwoMLeN : 2 * m + 1 ≤ n := by nlinarith only [hmEight, hnSq]
      have hLt : (2 * m - 2 * u + 3) * n < (2 * m) * n :=
        Nat.mul_lt_mul_of_pos_right (by omega : 2 * m - 2 * u + 3 < 2 * m) (by omega)
      omega

end TwoBranchDescentGameBarriers

end TruthMines.PazMatrixAlgebraLength
