module

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
public import TruthMines.Results.QuarticCMHochschildRank.Statement.WitnessDefs
public import TruthMines.Results.QuarticCMHochschildRank.TwoPlaceBridge

/-!
# Explicit `ℚ(√6)` Witness Verification

Re-exports the `QSqrt6` field and witness definitions from `Statement/WitnessDefs.lean` and proves
the Chern-recursion, Hankel-minor, and contraction-number identities.
-/

@[expose] public section

namespace TruthMines.QuarticCMHochschildRank

namespace QSqrt6

@[simp] lemma zero_re : (0 : QSqrt6).re = 0 := rfl
@[simp] lemma zero_im : (0 : QSqrt6).im = 0 := rfl
@[simp] lemma one_re : (1 : QSqrt6).re = 1 := rfl
@[simp] lemma one_im : (1 : QSqrt6).im = 0 := rfl
@[simp] lemma add_re (x y : QSqrt6) : (x + y).re = x.re + y.re := rfl
@[simp] lemma add_im (x y : QSqrt6) : (x + y).im = x.im + y.im := rfl
@[simp] lemma neg_re (x : QSqrt6) : (-x).re = -x.re := rfl
@[simp] lemma neg_im (x : QSqrt6) : (-x).im = -x.im := rfl
@[simp] lemma sub_re (x y : QSqrt6) : (x - y).re = x.re - y.re := rfl
@[simp] lemma sub_im (x y : QSqrt6) : (x - y).im = x.im - y.im := rfl
@[simp] lemma mul_re (x y : QSqrt6) : (x * y).re = x.re * y.re + 6 * x.im * y.im := rfl
@[simp] lemma mul_im (x y : QSqrt6) : (x * y).im = x.re * y.im + x.im * y.re := rfl
@[simp] lemma natCast_re (n : ℕ) : (n : QSqrt6).re = (n : ℚ) := rfl
@[simp] lemma natCast_im (n : ℕ) : (n : QSqrt6).im = 0 := rfl
@[simp] lemma intCast_re (z : ℤ) : (z : QSqrt6).re = (z : ℚ) := rfl
@[simp] lemma intCast_im (z : ℤ) : (z : QSqrt6).im = 0 := rfl
@[simp] lemma nnratCast_re (q : ℚ≥0) : (q : QSqrt6).re = (q : ℚ) := rfl
@[simp] lemma nnratCast_im (q : ℚ≥0) : (q : QSqrt6).im = 0 := rfl
@[simp] lemma ratCast_re (q : ℚ) : (q : QSqrt6).re = q := rfl
@[simp] lemma ratCast_im (q : ℚ) : (q : QSqrt6).im = 0 := rfl

@[simp] lemma inv_re (x : QSqrt6) :
    (x⁻¹).re = x.re / (x.re ^ 2 - 6 * x.im ^ 2) := rfl

@[simp] lemma inv_im (x : QSqrt6) :
    (x⁻¹).im = -x.im / (x.re ^ 2 - 6 * x.im ^ 2) := rfl

@[simp] lemma ofNat_re (n : ℕ) [n.AtLeastTwo] : (ofNat(n) : QSqrt6).re = (OfNat.ofNat n : ℚ) := rfl
@[simp] lemma ofNat_im (n : ℕ) [n.AtLeastTwo] : (ofNat(n) : QSqrt6).im = 0 := rfl
@[simp] lemma div_re (x y : QSqrt6) : (x / y).re = (x * y⁻¹).re := rfl
@[simp] lemma div_im (x y : QSqrt6) : (x / y).im = (x * y⁻¹).im := rfl

end QSqrt6

lemma qSqrt6Conj_inv (x : QSqrt6) : qSqrt6Conj (qSqrt6Conj x) = x := by
  ext <;> simp [qSqrt6Conj]

lemma qSqrt6Conj_fix (x : QSqrt6) (hx : qSqrt6Conj x = x) : ∃ t : ℚ, (t : QSqrt6) = x := by
  refine ⟨x.re, ?_⟩
  have him : -x.im = x.im := congrArg QSqrt6.im hx
  have him0 : x.im = 0 := by linarith
  ext <;> simp [him0]

lemma qSqrt6ParamU_nonsq (x : QSqrt6) : x ^ 2 + qSqrt6ParamU ≠ 0 := by
  intro h
  have hre : (x ^ 2 + qSqrt6ParamU).re = 0 := by rw [h]; rfl
  rw [sq] at hre
  dsimp [qSqrt6ParamU] at hre
  have hpos : (0 : ℚ) < x.re * x.re + 6 * x.im * x.im + 1 / 12 := by
    have h1 : 0 ≤ x.re * x.re := mul_self_nonneg x.re
    have h2 : 0 ≤ x.im * x.im := mul_self_nonneg x.im
    linarith
  linarith

lemma qSqrt6WitnessEntry_herm (i j : Fin 5) :
    qSqrt6Conj (qSqrt6WitnessEntry i j) = qSqrt6WitnessEntry j i := by
  fin_cases i <;> fin_cases j <;> (ext <;> dsimp [qSqrt6Conj, qSqrt6WitnessEntry] <;> norm_num)

lemma qSqrt6WitnessEntry_zero_zero : qSqrt6WitnessEntry 0 0 = 1 := rfl

private def qSqrt6NewtonRHS (t : ℕ) : TwoPlaceCoh QSqrt6 :=
  ∑ i ∈ Finset.range (t + 1),
    ((-1 : QSqrt6) ^ i * ((i + 1).factorial : QSqrt6)) •
      twoPlaceCupFast qSqrt6ParamU (qSqrt6Conj qSqrt6ParamU)
        (twoPlaceCh qSqrt6WitnessEntry (i + 1)) (qSqrt6TwoPlaceC (t - i))

private lemma qSqrt6_newton_0 : ((1 : ℕ) : QSqrt6) • qSqrt6TwoPlaceC 1 = qSqrt6NewtonRHS 0 := by
  funext a b; fin_cases a <;> fin_cases b <;>
  · dsimp [qSqrt6NewtonRHS]; rw [Finset.sum_singleton]
    dsimp [twoPlaceCupFast, placeConvolve, twoPlaceCh, qSqrt6TwoPlaceC,
      twoPlaceUnit, qSqrt6ParamU, qSqrt6Conj, qSqrt6WitnessEntry, Nat.factorial]
    ext <;> simp

private lemma qSqrt6_newton_1 : ((2 : ℕ) : QSqrt6) • qSqrt6TwoPlaceC 2 = qSqrt6NewtonRHS 1 := by
  funext a b; fin_cases a <;> fin_cases b <;>
  · dsimp [qSqrt6NewtonRHS]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    dsimp [twoPlaceCupFast, placeConvolve, twoPlaceCh, qSqrt6TwoPlaceC, twoPlaceUnit,
      qSqrt6ParamU, qSqrt6Conj, qSqrt6WitnessEntry, Nat.factorial]
    ext <;> first | (simp; done) | (simp; norm_num)

private lemma qSqrt6_newton_2 : ((3 : ℕ) : QSqrt6) • qSqrt6TwoPlaceC 3 = qSqrt6NewtonRHS 2 := by
  funext a b; fin_cases a <;> fin_cases b <;>
  · dsimp [qSqrt6NewtonRHS]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    dsimp [twoPlaceCupFast, placeConvolve, twoPlaceCh, qSqrt6TwoPlaceC, twoPlaceUnit,
      qSqrt6ParamU, qSqrt6Conj, qSqrt6WitnessEntry, Nat.factorial]
    ext <;> simp

private lemma qSqrt6_newton_3 : ((4 : ℕ) : QSqrt6) • qSqrt6TwoPlaceC 4 = qSqrt6NewtonRHS 3 := by
  funext a b; fin_cases a <;> fin_cases b <;>
  · dsimp [qSqrt6NewtonRHS]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    dsimp [twoPlaceCupFast, placeConvolve, twoPlaceCh, qSqrt6TwoPlaceC, twoPlaceUnit,
      qSqrt6ParamU, qSqrt6Conj, qSqrt6WitnessEntry, Nat.factorial]
    ext <;> first | (simp; done) | (simp; norm_num)

private lemma qSqrt6_newton_4 : ((5 : ℕ) : QSqrt6) • qSqrt6TwoPlaceC 5 = qSqrt6NewtonRHS 4 := by
  funext a b; fin_cases a <;> fin_cases b <;>
  · dsimp [qSqrt6NewtonRHS]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    dsimp [twoPlaceCupFast, placeConvolve, twoPlaceCh, qSqrt6TwoPlaceC, twoPlaceUnit,
      qSqrt6ParamU, qSqrt6Conj, qSqrt6WitnessEntry, Nat.factorial]
    ext <;> simp

private lemma qSqrt6_newton_5 : ((6 : ℕ) : QSqrt6) • qSqrt6TwoPlaceC 6 = qSqrt6NewtonRHS 5 := by
  funext a b; fin_cases a <;> fin_cases b <;>
  · dsimp [qSqrt6NewtonRHS]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    dsimp [twoPlaceCupFast, placeConvolve, twoPlaceCh, qSqrt6TwoPlaceC, twoPlaceUnit,
      qSqrt6ParamU, qSqrt6Conj, qSqrt6WitnessEntry, Nat.factorial]
    ext <;> first | (simp; done) | (simp; norm_num)

private lemma qSqrt6_twoPlace_newton_step (k : Fin 6) :
    ((k.val + 1 : ℕ) : QSqrt6) • qSqrt6TwoPlaceC (k.val + 1) = qSqrt6NewtonRHS k.val := by
  fin_cases k
  · exact qSqrt6_newton_0
  · exact qSqrt6_newton_1
  · exact qSqrt6_newton_2
  · exact qSqrt6_newton_3
  · exact qSqrt6_newton_4
  · exact qSqrt6_newton_5

theorem qSqrt6ChernSeries_isChern :
    IsChernSeriesThrough QSqrt6 6
      (quarticCMCharDeg qSqrt6ParamU (qSqrt6Conj qSqrt6ParamU) qSqrt6WitnessEntry)
      qSqrt6ChernSeries := by
  refine ⟨by dsimp [qSqrt6ChernSeries, qSqrt6TwoPlaceC]; exact twoPlaceEmbed_unit _ _, ?_⟩
  intro k hk1 hk6
  let k' : Fin 6 := ⟨k - 1, by omega⟩
  have hk_eq : k = k'.val + 1 := by dsimp [k']; omega
  rw [hk_eq]
  have hstep := congrArg (twoPlaceEmbed qSqrt6ParamU (qSqrt6Conj qSqrt6ParamU))
    (qSqrt6_twoPlace_newton_step k')
  dsimp [qSqrt6NewtonRHS] at hstep
  rw [LinearMap.map_smul, map_sum] at hstep
  dsimp [qSqrt6ChernSeries]
  rw [hstep]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.map_smul, ← twoPlaceCup_eq_fast, twoPlaceEmbed_cup, twoPlaceEmbed_ch]

private lemma qSqrt6_twoPlace_minors :
    twoPlaceCupFast qSqrt6ParamU (qSqrt6Conj qSqrt6ParamU)
      (qSqrt6TwoPlaceC 3) (qSqrt6TwoPlaceC 3) =
    twoPlaceCupFast qSqrt6ParamU (qSqrt6Conj qSqrt6ParamU)
      (qSqrt6TwoPlaceC 2) (qSqrt6TwoPlaceC 4) ∧
    twoPlaceCupFast qSqrt6ParamU (qSqrt6Conj qSqrt6ParamU)
      (qSqrt6TwoPlaceC 3) (qSqrt6TwoPlaceC 4) =
    twoPlaceCupFast qSqrt6ParamU (qSqrt6Conj qSqrt6ParamU)
      (qSqrt6TwoPlaceC 2) (qSqrt6TwoPlaceC 5) ∧
    twoPlaceCupFast qSqrt6ParamU (qSqrt6Conj qSqrt6ParamU)
      (qSqrt6TwoPlaceC 3) (qSqrt6TwoPlaceC 5) =
    twoPlaceCupFast qSqrt6ParamU (qSqrt6Conj qSqrt6ParamU)
      (qSqrt6TwoPlaceC 2) (qSqrt6TwoPlaceC 6) ∧
    twoPlaceCupFast qSqrt6ParamU (qSqrt6Conj qSqrt6ParamU)
      (qSqrt6TwoPlaceC 4) (qSqrt6TwoPlaceC 4) =
    twoPlaceCupFast qSqrt6ParamU (qSqrt6Conj qSqrt6ParamU)
      (qSqrt6TwoPlaceC 3) (qSqrt6TwoPlaceC 5) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · funext a b
    fin_cases a <;> fin_cases b <;>
      dsimp [twoPlaceCupFast, placeConvolve, qSqrt6TwoPlaceC, qSqrt6ParamU, qSqrt6Conj] <;>
      (apply QSqrt6.ext <;> (simp only [QSqrt6.zero_re, QSqrt6.zero_im, QSqrt6.add_re,
        QSqrt6.add_im, QSqrt6.mul_re, QSqrt6.mul_im]; ring))

theorem qSqrt6ChernSeries_minors :
    HasChernMinor qSqrt6ChernSeries 3 3 ∧
    HasChernMinor qSqrt6ChernSeries 3 4 ∧
    HasChernMinor qSqrt6ChernSeries 3 5 ∧
    HasChernMinor qSqrt6ChernSeries 4 4 := by
  rcases qSqrt6_twoPlace_minors with ⟨h33, h34, h35, h44⟩
  have liftMinor : ∀ i j : ℕ,
      twoPlaceCupFast qSqrt6ParamU (qSqrt6Conj qSqrt6ParamU)
        (qSqrt6TwoPlaceC i) (qSqrt6TwoPlaceC j) =
      twoPlaceCupFast qSqrt6ParamU (qSqrt6Conj qSqrt6ParamU)
        (qSqrt6TwoPlaceC (i - 1)) (qSqrt6TwoPlaceC (j + 1)) →
      HasChernMinor qSqrt6ChernSeries i j := by
    intro i j hEq
    dsimp [HasChernMinor, qSqrt6ChernSeries]
    rw [← twoPlaceEmbed_cup, ← twoPlaceEmbed_cup, twoPlaceCup_eq_fast, twoPlaceCup_eq_fast, hEq]
  exact ⟨liftMinor 3 3 h33, liftMinor 3 4 h34, liftMinor 3 5 h35, liftMinor 4 4 h44⟩

theorem qSqrt6_witness_contractionNumber_eq_112 :
    contractionNumber qSqrt6ParamU (qSqrt6Conj qSqrt6ParamU) qSqrt6WitnessEntry = 112 := by
  apply maximal_of_full qSqrt6Conj qSqrt6ParamU qSqrt6WitnessEntry qSqrt6WitnessEntry_herm
  · refine ⟨0, 2, ?_⟩
    intro h
    have him := congrArg QSqrt6.im h
    dsimp [qSqrt6WitnessEntry] at him
    norm_num at him
  · change (hankel qSqrt6WitnessEntry).rank = Fintype.card (Fin 2)
    rw [← Matrix.mulVec_surjective_iff_rank_eq_card]
    intro y
    refine ⟨fun j =>
      if j = ((0 : Fin 3), (0 : Fin 5)) then ⟨-1 / 2, 0⟩ * y 1
      else if j = ((1 : Fin 3), (0 : Fin 5)) then ⟨-1 / 2, 0⟩ * y 0
      else 0, ?_⟩
    funext i
    dsimp [Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_add ((0 : Fin 3), (0 : Fin 5)) ((1 : Fin 3), (0 : Fin 5))]
    · fin_cases i <;>
      · dsimp [hankel, qSqrt6WitnessEntry]
        ext <;> (simp; ring)
    · decide
    · intro x _ hne
      rw [ite_eq_right hne.1, ite_eq_right hne.2, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro h; exact absurd (Finset.mem_univ _) h
  · change (kernelMatrix qSqrt6ParamU qSqrt6WitnessEntry).rank = Fintype.card (Fin 4)
    rw [← Matrix.mulVec_surjective_iff_rank_eq_card]
    intro y
    let v0 : QSqrt6 := ⟨-2 / 3, 0⟩ * y 1 + ⟨1 / 3, 0⟩ * y 3
    let v1 : QSqrt6 := ⟨-8 / 15, 0⟩ * y 0 + ⟨-2 / 15, 0⟩ * y 2
    let v3 : QSqrt6 := ⟨1 / 3, 0⟩ * y 1 + ⟨-2 / 3, 0⟩ * y 3
    let v4 : QSqrt6 := ⟨2 / 15, 0⟩ * y 0 + ⟨8 / 15, 0⟩ * y 2
    let wVec : BlockCol → QSqrt6 := fun j => match j with
      | .inl 0 => v0
      | .inl 1 => v1
      | .inl 3 => v3
      | .inl 4 => v4
      | _ => 0
    refine ⟨wVec, ?_⟩
    funext i
    change ∑ j : BlockCol, kernelMatrix qSqrt6ParamU qSqrt6WitnessEntry i j * wVec j = y i
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    have hzero1 : (∑ x : MixedCol,
        kernelMatrix qSqrt6ParamU qSqrt6WitnessEntry i (.inr (.inl x)) * wVec (.inr (.inl x))) = 0 := by
      simp [wVec]
    have hzero2 : (∑ x : MixedCol,
        kernelMatrix qSqrt6ParamU qSqrt6WitnessEntry i (.inr (.inr x)) * wVec (.inr (.inr x))) = 0 := by
      simp [wVec]
    rw [hzero1, hzero2, add_zero, add_zero]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two]
    fin_cases i <;>
    · dsimp [kernelMatrix, kernelBase, qSqrt6ParamU, qSqrt6WitnessEntry, wVec, v0, v1, v3, v4]
      ext <;> (simp; ring)

/-- Full concrete `ℚ(√6)` algebraic witness theorem once the weight-space bridge equality
`hochschildContractionRank2 = contractionNumber` is supplied. -/
theorem qSqrt6_quartic_cm_lci_rank_112_witness_of_bridge
    (hbridge :
      hochschildContractionRank2
        (quarticCMCharacter qSqrt6ParamU (qSqrt6Conj qSqrt6ParamU) qSqrt6WitnessEntry) =
      contractionNumber qSqrt6ParamU (qSqrt6Conj qSqrt6ParamU) qSqrt6WitnessEntry) :
    (∀ x : QSqrt6, qSqrt6Conj (qSqrt6Conj x) = x) ∧
    (∀ x : QSqrt6, qSqrt6Conj x = x → ∃ t : ℚ, (t : QSqrt6) = x) ∧
    (∀ x : QSqrt6, x ^ 2 + qSqrt6ParamU ≠ 0) ∧
    (∀ i j : Fin 5, qSqrt6Conj (qSqrt6WitnessEntry i j) = qSqrt6WitnessEntry j i) ∧
    qSqrt6WitnessEntry 0 0 = 1 ∧
    IsChernSeriesThrough QSqrt6 6
      (quarticCMCharDeg qSqrt6ParamU (qSqrt6Conj qSqrt6ParamU) qSqrt6WitnessEntry)
      qSqrt6ChernSeries ∧
    HasChernMinor qSqrt6ChernSeries 3 3 ∧
    HasChernMinor qSqrt6ChernSeries 3 4 ∧
    HasChernMinor qSqrt6ChernSeries 3 5 ∧
    HasChernMinor qSqrt6ChernSeries 4 4 ∧
    hochschildContractionRank2
      (quarticCMCharacter qSqrt6ParamU (qSqrt6Conj qSqrt6ParamU) qSqrt6WitnessEntry) = 112 := by
  rcases qSqrt6ChernSeries_minors with ⟨h33, h34, h35, h44⟩
  refine ⟨qSqrt6Conj_inv, qSqrt6Conj_fix, qSqrt6ParamU_nonsq, qSqrt6WitnessEntry_herm,
    qSqrt6WitnessEntry_zero_zero, qSqrt6ChernSeries_isChern, h33, h34, h35, h44, ?_⟩
  rw [hbridge, qSqrt6_witness_contractionNumber_eq_112]

end TruthMines.QuarticCMHochschildRank
