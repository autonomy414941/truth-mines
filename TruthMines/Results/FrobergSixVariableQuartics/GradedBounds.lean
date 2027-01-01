module

public import TruthMines.Core.Algebra.ArtinianMinorEngine.MacaulaySpecialization
public import TruthMines.Results.FrobergSixVariableQuartics.Statement

/-! # Fixed-degree Fröberg lexicographic lower bound

The shared graded Hilbert and Koszul framework lives in
`TruthMines.Core.Algebra.ArtinianMinorEngine.GradedHilbert`.
This module treats the numerical cutoff and lexicographic lower bound for
`6` variables, generator degree `4`, and `r ≥ 7`. The second Koszul
differential suffices up to degree `10`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.FrobergSixVariableQuartics

open TruthMines.Core.Algebra.ArtinianMinorEngine

open MvPolynomial Module
open scoped BigOperators

theorem frobergPredictedHilbert_of_lt_four (r : ℕ) {j : ℕ} (hj : j < 4) :
    frobergPredictedHilbert 6 4 r j = Nat.choose (j + 5) 5 :=
  frobergPredictedHilbert_of_lt_degree 6 4 r hj

private def checkNonposAtOrBefore11 : Bool :=
  (List.range' 7 119).all fun r =>
    (List.range 12).any fun m => decide (frobergUntruncatedCoeff 6 4 r m ≤ 0)

private theorem checkNonposAtOrBefore11_ok : checkNonposAtOrBefore11 = true := by decide

/-- For every `r ≥ 7` and every `j ≥ 11`, `frobergPredictedHilbert 6 4 r j = 0`. -/
theorem frobergPredictedHilbert_six_quartic_eq_zero_of_ge_11 {r j : ℕ}
    (hr : 7 ≤ r) (hj : 11 ≤ j) :
    frobergPredictedHilbert 6 4 r j = 0 := by
  unfold frobergPredictedHilbert
  split_ifs with hall
  · exfalso
    by_cases hbig : 126 ≤ r
    · have h4 := hall 4 (by omega)
      have hc4 : frobergUntruncatedCoeff 6 4 r 4 = 126 - (r : ℤ) := by
        unfold frobergUntruncatedCoeff
        have hdiv : 4 / 4 = 1 := rfl
        have hc9 : Nat.choose 9 5 = 126 := by decide
        rw [hdiv, Finset.sum_range_succ, Finset.sum_range_one]
        simp [Nat.choose_one_right, hc9]
        ring
      omega
    · have hmem : r ∈ List.range' 7 119 := by
        rw [List.mem_range']
        exact ⟨r - 7, by omega, by omega⟩
      have hany :
          ((List.range 12).any fun m => decide (frobergUntruncatedCoeff 6 4 r m ≤ 0)) = true :=
        (List.all_eq_true.mp checkNonposAtOrBefore11_ok) r hmem
      rw [List.any_eq_true] at hany
      rcases hany with ⟨m, hm_mem, hm_le⟩
      rw [List.mem_range] at hm_mem
      have hm_nonpos : frobergUntruncatedCoeff 6 4 r m ≤ 0 := of_decide_eq_true hm_le
      have hm_pos := hall m (by omega)
      omega
  · rfl

noncomputable section


/-! ## Fixed-degree dimension formulas -/

theorem finrank_homogSpace (K : Type*) [Field K] (j : ℕ) :
    Module.finrank K (Piece 6 K j) = Nat.choose (j + 5) 5 :=
  finrank_piece (n := 6) (by decide) K j

theorem quotientHilbertFunc_add_finrank {K : Type*} [Field K] {r : ℕ}
    (F : Fin r → MvPolynomial (Fin 6) K) (j : ℕ) :
    hilbert F j + Module.finrank K (part F j) =
      Nat.choose (j + 5) 5 :=
  hilbert_add_finrank (n := 6) (by decide) F j

theorem quotientHilbertFunc_of_lt_four {K : Type*} [Field K] {r : ℕ}
    (F : Fin r → MvPolynomial (Fin 6) K) (hF : ∀ i, (F i).IsHomogeneous 4)
    {j : ℕ} (hj : j < 4) :
    hilbert F j = Nat.choose (j + 5) 5 :=
  hilbert_of_lt_degree (n := 6) (by decide) F hF hj

theorem finrank_pi_homogSpace (K : Type*) [Field K] (r k : ℕ) :
    Module.finrank K (Fin r → Piece 6 K k) = r * Nat.choose (k + 5) 5 :=
  finrank_pi_piece (n := 6) (by decide) K r k

theorem macaulayMap_injective_iff_quotientHilbertFunc_eq {K : Type*} [Field K] {r j : ℕ}
    (F : Fin r → MvPolynomial (Fin 6) K) (hF : ∀ i, (F i).IsHomogeneous 4)
    (hj : 4 ≤ j) (hcap : r * Nat.choose (j - 4 + 5) 5 ≤ Nat.choose (j + 5) 5) :
    Function.Injective (macaulayMap F hF j hj) ↔
      hilbert F j = Nat.choose (j + 5) 5 - r * Nat.choose (j - 4 + 5) 5 :=
  macaulayMap_injective_iff_hilbert_eq (n := 6) (by decide) F hF hj hcap

/-- **Unconditional Fröberg Lexicographic Lower Bound for Quartics in Six Variables (`r ≥ 7`)**:
over any field `K` of arbitrary characteristic `char(K) ≥ 0`, for every `r ≥ 7` and every `r`-tuple
`F` of homogeneous degree-`4` forms in `K[X_0, ..., X_5]`, if `hilbert F m` matches
`frobergPredictedHilbert 6 4 r m` for all `m < j`, then
`frobergPredictedHilbert 6 4 r j ≤ hilbert F j`. -/
theorem froberg_lex_lower_bound_six_quartics {K : Type*} [Field K] {r : ℕ} (hr : 7 ≤ r)
    (F : Fin r → MvPolynomial (Fin 6) K) (hF : ∀ i, (F i).IsHomogeneous 4)
    {j : ℕ} (hprev : ∀ m < j, hilbert F m = frobergPredictedHilbert 6 4 r m) :
    frobergPredictedHilbert 6 4 r j ≤ hilbert F j := by
  by_cases hj4 : j < 4
  · rw [quotientHilbertFunc_of_lt_four F hF hj4, frobergPredictedHilbert_of_lt_four r hj4]
  have hj4' : 4 ≤ j := Nat.not_lt.mp hj4
  by_cases hj11 : 11 ≤ j
  · rw [frobergPredictedHilbert_six_quartic_eq_zero_of_ge_11 hr hj11]
    exact Nat.zero_le _
  have hj11' : j < 11 := Nat.not_le.mp hj11
  by_cases hpos : ∀ m ≤ j, 0 < frobergUntruncatedCoeff 6 4 r m
  · have hpred : frobergPredictedHilbert 6 4 r j = (frobergUntruncatedCoeff 6 4 r j).toNat :=
      ite_eq_left_of_eq_true _ _ (eq_true hpos)
    rw [hpred]
    by_cases hj8 : j < 8
    · have hc : frobergUntruncatedCoeff 6 4 r j =
          (Nat.choose (j + 5) 5 : ℤ) - (r : ℤ) * (Nat.choose (j - 4 + 5) 5 : ℤ) := by
        unfold frobergUntruncatedCoeff
        have hdiv : j / 4 = 1 := by omega
        rw [hdiv, Finset.sum_range_succ, Finset.sum_range_one]
        simp [Nat.choose_one_right]
        ring
      have hq := quotientHilbertFunc_add_finrank F j
      rw [part_eq_range_macaulayMap F hF j hj4'] at hq
      have hrn := LinearMap.finrank_range_add_finrank_ker (macaulayMap F hF j hj4')
      rw [finrank_pi_homogSpace] at hrn
      have hjpos := hpos j (le_refl j)
      rw [hc] at hjpos ⊢
      omega
    · have hj8' : 8 ≤ j := Nat.not_lt.mp hj8
      have hc : frobergUntruncatedCoeff 6 4 r j =
          (Nat.choose (j + 5) 5 : ℤ) - (r : ℤ) * (Nat.choose (j - 4 + 5) 5 : ℤ) +
            (Nat.choose r 2 : ℤ) * (Nat.choose (j - 8 + 5) 5 : ℤ) := by
        unfold frobergUntruncatedCoeff
        have hdiv : j / 4 = 2 := by omega
        rw [hdiv, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
        have hmul2 : 2 * 4 = 8 := rfl
        simp [Nat.choose_one_right, hmul2]
        ring
      have hjm4_ge : 4 ≤ j - 4 := by omega
      have hc_prev : frobergUntruncatedCoeff 6 4 r (j - 4) =
          (Nat.choose (j - 4 + 5) 5 : ℤ) - (r : ℤ) * (Nat.choose (j - 8 + 5) 5 : ℤ) := by
        unfold frobergUntruncatedCoeff
        have hdiv : (j - 4) / 4 = 1 := by omega
        rw [hdiv, Finset.sum_range_succ, Finset.sum_range_one]
        have hsub : j - 4 - 1 * 4 = j - 8 := by omega
        simp [Nat.choose_one_right, hsub]
        ring
      have hprev_pos : ∀ m ≤ j - 4, 0 < frobergUntruncatedCoeff 6 4 r m :=
        fun m hm => hpos m (by omega)
      have hprev_eq := hprev (j - 4) (by omega)
      have hfp_prev : frobergPredictedHilbert 6 4 r (j - 4) =
          (frobergUntruncatedCoeff 6 4 r (j - 4)).toNat :=
        ite_eq_left_of_eq_true _ _ (eq_true hprev_pos)
      rw [hfp_prev, hc_prev] at hprev_eq
      have hp4 := hpos (j - 4) (by omega)
      rw [hc_prev] at hp4
      have hcap : r * Nat.choose (j - 4 - 4 + 5) 5 ≤ Nat.choose (j - 4 + 5) 5 := by
        have hsub : j - 4 - 4 = j - 8 := by omega
        rw [hsub]
        omega
      have hinj_prev : Function.Injective (macaulayMap F hF (j - 4) hjm4_ge) := by
        rw [macaulayMap_injective_iff_quotientHilbertFunc_eq F hF hjm4_ge hcap]
        have hsub : j - 4 - 4 = j - 8 := by omega
        rw [hsub]
        omega
      have hkosz_inj : Function.Injective (koszulSecondMap F hF j hj8') :=
        koszulSecondMap_injective F hF j hj8' hinj_prev
      have hrange_le :
          LinearMap.range (koszulSecondMap F hF j hj8') ≤
            LinearMap.ker (macaulayMap F hF j hj4') := by
        rintro _ ⟨g, rfl⟩
        rw [LinearMap.mem_ker]
        exact macaulayMap_comp_koszulSecondMap F hF j hj8' g
      have hker_ge :
          Nat.choose r 2 * Nat.choose (j - 8 + 5) 5 ≤
            Module.finrank K (LinearMap.ker (macaulayMap F hF j hj4')) := by
        have hdom :
            Module.finrank K (↥(koszulPairs r) → Piece 6 K (j - 4 - 4)) =
              Nat.choose r 2 * Nat.choose (j - 8 + 5) 5 := by
          rw [show j - 4 - 4 = j - 8 by omega, Module.finrank_pi_fintype]
          simp [finrank_homogSpace, card_koszulPairs]
        have hrn_k := LinearMap.finrank_range_add_finrank_ker (koszulSecondMap F hF j hj8')
        have hker0 : Module.finrank K (LinearMap.ker (koszulSecondMap F hF j hj8')) = 0 :=
          Submodule.finrank_eq_zero.mpr (LinearMap.ker_eq_bot.mpr hkosz_inj)
        rw [hker0, add_zero, hdom] at hrn_k
        have hmono := Submodule.finrank_mono hrange_le
        omega
      have hq := quotientHilbertFunc_add_finrank F j
      rw [part_eq_range_macaulayMap F hF j hj4'] at hq
      have hrn := LinearMap.finrank_range_add_finrank_ker (macaulayMap F hF j hj4')
      rw [finrank_pi_homogSpace] at hrn
      have hjpos := hpos j (le_refl j)
      rw [hc] at hjpos ⊢
      omega
  · have hpred : frobergPredictedHilbert 6 4 r j = 0 :=
      ite_eq_right_of_eq_false _ _ (eq_false hpos)
    rw [hpred]
    exact Nat.zero_le _

/-- **Upper-Bound-to-Exact-Equality Criterion (`r ≥ 7`)**: if `hilbert F j` is bounded
above by `frobergPredictedHilbert 6 4 r j` on `4 ≤ j ≤ q` and vanishes at `q + 1` where
`frobergUntruncatedCoeff 6 4 r (q + 1) ≤ 0`, then `hilbert F` equals
`frobergPredictedHilbert 6 4 r` in **every** degree `j : ℕ`. -/
theorem quotientHilbertFunc_eq_froberg_of_upper_bounds {K : Type*} [Field K] {r q : ℕ}
    (hr : 7 ≤ r) (F : Fin r → MvPolynomial (Fin 6) K) (hF : ∀ i, (F i).IsHomogeneous 4)
    (hnonpos : frobergUntruncatedCoeff 6 4 r (q + 1) ≤ 0)
    (hvanish : hilbert F (q + 1) = 0)
    (hub : ∀ j, 4 ≤ j → j ≤ q → hilbert F j ≤ frobergPredictedHilbert 6 4 r j) :
    ∀ j : ℕ, hilbert F j = frobergPredictedHilbert 6 4 r j :=
  hilbert_eq_froberg_of_nonpositive_cut (by decide) F hF
    (fun j hprev => froberg_lex_lower_bound_six_quartics hr F hF hprev) hnonpos hvanish hub

end

end TruthMines.Results.FrobergSixVariableQuartics
