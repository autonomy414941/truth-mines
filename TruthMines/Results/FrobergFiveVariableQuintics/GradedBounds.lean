module

public import TruthMines.Results.FrobergFiveVariableQuintics.Statement
public import TruthMines.Core.Algebra.ArtinianMinorEngine.MacaulaySpecialization

/-! # Fixed-degree Fröberg lexicographic lower bound

The shared graded Hilbert and Koszul framework lives in
`TruthMines.Core.Algebra.ArtinianMinorEngine.GradedHilbert`.
This module treats the numerical cutoff and lexicographic lower bound for
`5` variables, generator degree `5`, and `r ≥ 6`. The second Koszul
differential suffices up to degree `12`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.FrobergFiveVariableQuintics

open TruthMines.Core.Algebra.ArtinianMinorEngine

open MvPolynomial Module
open scoped BigOperators

theorem frobergPredictedHilbert_of_lt_five (r : ℕ) {j : ℕ} (hj : j < 5) :
    frobergPredictedHilbert 5 5 r j = Nat.choose (j + 4) 4 :=
  frobergPredictedHilbert_of_lt_degree 5 5 r hj

private def checkNonposAtOrBefore13 : Bool :=
  (List.range' 6 120).all fun r =>
    (List.range 14).any fun m => decide (frobergUntruncatedCoeff 5 5 r m ≤ 0)

private theorem checkNonposAtOrBefore13_ok : checkNonposAtOrBefore13 = true := by decide

/-- For every `r ≥ 6` and every `j ≥ 13`, `frobergPredictedHilbert 5 5 r j = 0`. -/
theorem frobergPredictedHilbert_five_eq_zero_of_ge_13 {r j : ℕ} (hr : 6 ≤ r) (hj : 13 ≤ j) :
    frobergPredictedHilbert 5 5 r j = 0 := by
  unfold frobergPredictedHilbert
  split_ifs with hall
  · exfalso
    by_cases hbig : 126 ≤ r
    · have h5 := hall 5 (by omega)
      have hc5 : frobergUntruncatedCoeff 5 5 r 5 = 126 - (r : ℤ) := by
        unfold frobergUntruncatedCoeff
        have hdiv : 5 / 5 = 1 := rfl
        have hc9 : Nat.choose 9 4 = 126 := by decide
        rw [hdiv, Finset.sum_range_succ, Finset.sum_range_one]
        simp [Nat.choose_one_right, hc9]
        ring
      omega
    · have hmem : r ∈ List.range' 6 120 := by
        rw [List.mem_range']
        exact ⟨r - 6, by omega, by omega⟩
      have hany : ((List.range 14).any fun m => decide (frobergUntruncatedCoeff 5 5 r m ≤ 0)) = true :=
        (List.all_eq_true.mp checkNonposAtOrBefore13_ok) r hmem
      rw [List.any_eq_true] at hany
      rcases hany with ⟨m, hm_mem, hm_le⟩
      rw [List.mem_range] at hm_mem
      have hm_nonpos : frobergUntruncatedCoeff 5 5 r m ≤ 0 := of_decide_eq_true hm_le
      have hm_pos := hall m (by omega)
      omega
  · rfl

noncomputable section

/-! ## Fixed-degree dimension formulas -/

theorem finrank_homogSpace (K : Type*) [Field K] (j : ℕ) :
    Module.finrank K (Piece 5 K j) = Nat.choose (j + 4) 4 :=
  finrank_piece (n := 5) (by decide) K j

theorem quotientHilbertFunc_add_finrank {K : Type*} [Field K] {r : ℕ}
    (F : Fin r → MvPolynomial (Fin 5) K) (j : ℕ) :
    hilbert F j + Module.finrank K (part F j) =
      Nat.choose (j + 4) 4 :=
  hilbert_add_finrank (n := 5) (by decide) F j

theorem quotientHilbertFunc_of_lt_five {K : Type*} [Field K] {r : ℕ}
    (F : Fin r → MvPolynomial (Fin 5) K) (hF : ∀ i, (F i).IsHomogeneous 5)
    {j : ℕ} (hj : j < 5) :
    hilbert F j = Nat.choose (j + 4) 4 :=
  hilbert_of_lt_degree (n := 5) (by decide) F hF hj

theorem finrank_pi_homogSpace (K : Type*) [Field K] (r k : ℕ) :
    Module.finrank K (Fin r → Piece 5 K k) = r * Nat.choose (k + 4) 4 :=
  finrank_pi_piece (n := 5) (by decide) K r k

theorem macaulayMap_injective_iff_quotientHilbertFunc_eq {K : Type*} [Field K] {r j : ℕ}
    (F : Fin r → MvPolynomial (Fin 5) K) (hF : ∀ i, (F i).IsHomogeneous 5)
    (hj : 5 ≤ j) (hcap : r * Nat.choose (j - 5 + 4) 4 ≤ Nat.choose (j + 4) 4) :
    Function.Injective (macaulayMap F hF j hj) ↔
      hilbert F j = Nat.choose (j + 4) 4 - r * Nat.choose (j - 5 + 4) 4 :=
  macaulayMap_injective_iff_hilbert_eq (n := 5) (by decide) F hF hj hcap

/-- **Unconditional Fröberg Lexicographic Lower Bound for Quintics in Five Variables (`r ≥ 6`)**:
over any field `K` of arbitrary characteristic `char(K) ≥ 0`, for every `r ≥ 6` and every `r`-tuple
`F` of homogeneous degree-`5` forms in `K[x_1, ..., x_5]`, if `hilbert F m` matches
`frobergPredictedHilbert 5 5 r m` for all `m < j`, then
`frobergPredictedHilbert 5 5 r j ≤ hilbert F j`. -/
theorem froberg_lex_lower_bound_five_quintics {K : Type*} [Field K] {r : ℕ} (hr : 6 ≤ r)
    (F : Fin r → MvPolynomial (Fin 5) K) (hF : ∀ i, (F i).IsHomogeneous 5)
    {j : ℕ} (hprev : ∀ m < j, hilbert F m = frobergPredictedHilbert 5 5 r m) :
    frobergPredictedHilbert 5 5 r j ≤ hilbert F j := by
  by_cases hj5 : j < 5
  · rw [quotientHilbertFunc_of_lt_five F hF hj5, frobergPredictedHilbert_of_lt_five r hj5]
  have hj5' : 5 ≤ j := Nat.not_lt.mp hj5
  by_cases hj13 : 13 ≤ j
  · rw [frobergPredictedHilbert_five_eq_zero_of_ge_13 hr hj13]
    exact Nat.zero_le _
  have hj13' : j < 13 := Nat.not_le.mp hj13
  by_cases hpos : ∀ m ≤ j, 0 < frobergUntruncatedCoeff 5 5 r m
  · have hpred : frobergPredictedHilbert 5 5 r j = (frobergUntruncatedCoeff 5 5 r j).toNat :=
      ite_eq_left_of_eq_true _ _ (eq_true hpos)
    rw [hpred]
    by_cases hj10 : j < 10
    · have hc : frobergUntruncatedCoeff 5 5 r j =
          (Nat.choose (j + 4) 4 : ℤ) - (r : ℤ) * (Nat.choose (j - 5 + 4) 4 : ℤ) := by
        unfold frobergUntruncatedCoeff
        have hdiv : j / 5 = 1 := by omega
        rw [hdiv, Finset.sum_range_succ, Finset.sum_range_one]
        simp [Nat.choose_one_right]
        ring
      have hq := quotientHilbertFunc_add_finrank F j
      rw [part_eq_range_macaulayMap F hF j hj5'] at hq
      have hrn := LinearMap.finrank_range_add_finrank_ker (macaulayMap F hF j hj5')
      rw [finrank_pi_homogSpace] at hrn
      have hjpos := hpos j (le_refl j)
      rw [hc] at hjpos ⊢
      omega
    · have hj10' : 10 ≤ j := Nat.not_lt.mp hj10
      have hc : frobergUntruncatedCoeff 5 5 r j =
          (Nat.choose (j + 4) 4 : ℤ) - (r : ℤ) * (Nat.choose (j - 5 + 4) 4 : ℤ) +
            (Nat.choose r 2 : ℤ) * (Nat.choose (j - 10 + 4) 4 : ℤ) := by
        unfold frobergUntruncatedCoeff
        have hdiv : j / 5 = 2 := by omega
        rw [hdiv, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
        have hmul2 : 2 * 5 = 10 := rfl
        simp [Nat.choose_one_right, hmul2]
        ring
      have hjm5_ge : 5 ≤ j - 5 := by omega
      have hc_prev : frobergUntruncatedCoeff 5 5 r (j - 5) =
          (Nat.choose (j - 5 + 4) 4 : ℤ) - (r : ℤ) * (Nat.choose (j - 10 + 4) 4 : ℤ) := by
        unfold frobergUntruncatedCoeff
        have hdiv : (j - 5) / 5 = 1 := by omega
        rw [hdiv, Finset.sum_range_succ, Finset.sum_range_one]
        have hsub : j - 5 - 1 * 5 = j - 10 := by omega
        simp [Nat.choose_one_right, hsub]
        ring
      have hprev_pos : ∀ m ≤ j - 5, 0 < frobergUntruncatedCoeff 5 5 r m :=
        fun m hm => hpos m (by omega)
      have hprev_eq := hprev (j - 5) (by omega)
      have hfp_prev : frobergPredictedHilbert 5 5 r (j - 5) =
          (frobergUntruncatedCoeff 5 5 r (j - 5)).toNat :=
        ite_eq_left_of_eq_true _ _ (eq_true hprev_pos)
      rw [hfp_prev, hc_prev] at hprev_eq
      have hp5 := hpos (j - 5) (by omega)
      rw [hc_prev] at hp5
      have hcap : r * Nat.choose (j - 5 - 5 + 4) 4 ≤ Nat.choose (j - 5 + 4) 4 := by
        have hsub : j - 5 - 5 = j - 10 := by omega
        rw [hsub]
        omega
      have hinj_prev : Function.Injective (macaulayMap F hF (j - 5) hjm5_ge) := by
        rw [macaulayMap_injective_iff_quotientHilbertFunc_eq F hF hjm5_ge hcap]
        have hsub : j - 5 - 5 = j - 10 := by omega
        rw [hsub]
        omega
      have hkosz_inj : Function.Injective (koszulSecondMap F hF j hj10') :=
        koszulSecondMap_injective F hF j hj10' hinj_prev
      have hrange_le :
          LinearMap.range (koszulSecondMap F hF j hj10') ≤
            LinearMap.ker (macaulayMap F hF j hj5') := by
        rintro _ ⟨g, rfl⟩
        rw [LinearMap.mem_ker]
        exact macaulayMap_comp_koszulSecondMap F hF j hj10' g
      have hker_ge :
          Nat.choose r 2 * Nat.choose (j - 10 + 4) 4 ≤
            Module.finrank K (LinearMap.ker (macaulayMap F hF j hj5')) := by
        have hdom :
            Module.finrank K (↥(koszulPairs r) → Piece 5 K (j - 5 - 5)) =
              Nat.choose r 2 * Nat.choose (j - 10 + 4) 4 := by
          rw [show j - 5 - 5 = j - 10 by omega, Module.finrank_pi_fintype]
          simp [finrank_homogSpace, card_koszulPairs]
        have hrn_k := LinearMap.finrank_range_add_finrank_ker (koszulSecondMap F hF j hj10')
        have hker0 : Module.finrank K (LinearMap.ker (koszulSecondMap F hF j hj10')) = 0 :=
          Submodule.finrank_eq_zero.mpr (LinearMap.ker_eq_bot.mpr hkosz_inj)
        rw [hker0, add_zero, hdom] at hrn_k
        have hmono := Submodule.finrank_mono hrange_le
        omega
      have hq := quotientHilbertFunc_add_finrank F j
      rw [part_eq_range_macaulayMap F hF j hj5'] at hq
      have hrn := LinearMap.finrank_range_add_finrank_ker (macaulayMap F hF j hj5')
      rw [finrank_pi_homogSpace] at hrn
      have hjpos := hpos j (le_refl j)
      rw [hc] at hjpos ⊢
      omega
  · have hpred : frobergPredictedHilbert 5 5 r j = 0 :=
      ite_eq_right_of_eq_false _ _ (eq_false hpos)
    rw [hpred]
    exact Nat.zero_le _

/-- **Upper-Bound-to-Exact-Equality Criterion (`r ≥ 6`)**: if `hilbert F j` is bounded
above by `frobergPredictedHilbert 5 5 r j` on `5 ≤ j ≤ q` and vanishes at `q + 1` where
`frobergUntruncatedCoeff 5 5 r (q + 1) ≤ 0`, then `hilbert F` equals
`frobergPredictedHilbert 5 5 r` in **every** degree `j : ℕ`. -/
theorem quotientHilbertFunc_eq_froberg_of_upper_bounds {K : Type*} [Field K] {r q : ℕ}
    (hr : 6 ≤ r) (F : Fin r → MvPolynomial (Fin 5) K) (hF : ∀ i, (F i).IsHomogeneous 5)
    (hnonpos : frobergUntruncatedCoeff 5 5 r (q + 1) ≤ 0)
    (hvanish : hilbert F (q + 1) = 0)
    (hub : ∀ j, 5 ≤ j → j ≤ q → hilbert F j ≤ frobergPredictedHilbert 5 5 r j) :
    ∀ j : ℕ, hilbert F j = frobergPredictedHilbert 5 5 r j :=
  hilbert_eq_froberg_of_nonpositive_cut (by decide) F hF
    (fun j hprev => froberg_lex_lower_bound_five_quintics hr F hF hprev) hnonpos hvanish hub

end

end TruthMines.FrobergFiveVariableQuintics
