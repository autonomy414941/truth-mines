import Mathlib.Algebra.CharP.Defs
import TruthMines.Frontier
import TruthMines.RotasBasisConjecture.CommonFlagPavingGluing

/-!
# Named Questions and Frontier for Rota's Basis Conjecture

This module registers our four unconditional pure-kernel matroid theorems on Rota's Basis Conjecture
(Rota 1989; Huang–Rota 1994) alongside the sharpest remaining open frontier conjectures:

* **Settled results**:
  - `AllLengthCirculantRank3RotaDecomposition` (`circulant_rank3_rectangular_rota`): every abstract
    matroid `M` and every cyclic length `m = n + 1` satisfy `HasCirculantBandDecomposition M 3 n`
    via the local `2 × 2` splice `rank3_2x2_splice` from Chan's 1995 `m = 3` base case, establishing
    circulant `3`-band indexing across all `m ≥ 3` (`m = 1, 2` being cyclic wrap-around base cases).
  - `OfflineCommonFlagRankIncrementLe3Rota` (`common_flag_rank_increment_le3_rotas_basis`): whenever
    all `n + 1` bases of an arbitrary abstract matroid `M` are adapted to a common flag whose minor
    quotients `(M ↾ F_{s+1}) ／ F_s` have rank increments `r_s ∈ {1, 2, 3}`, offset-shifted
    circulant band gluing yields a full `(n + 1) × (n + 1)` Rota transversal basis decomposition.
  - `AllLengthMultiPavingCirculantBandRota` (`multi_paving_circulant_band_rota`): for every rank
    `r ≥ 3`, every cyclic length `m = n + 1 ≥ 1`, every `n + 1` pairwise disjoint `r`-element rows
    `A`, and every `(n + 1)`-tuple of rank-`r` paving matroids `M` containing all rows in their
    ground sets with `(M i).IsBase (Set.range (A i))`, there exist row permutations making every
    circulant `r`-window an injective base of `M j`. At `m = r` this recovers Geelen and Humphries
    (*SIAM J. Discrete Math.* 20 (2006), 1042–1045, Theorem 1.1) up to row permutation re-indexing
    and restriction to the union of the input rows, while extending their theorem to arbitrary
    non-square cyclic lengths `m = n + 1` (in particular `m > r`) with prescribed circulant `r`-band
    window supports.
  - `OfflineCommonFlagPavingOrLe3Rota` (`common_flag_paving_or_le3_rotas_basis`): lifts
    `OfflineCommonFlagRankIncrementLe3Rota` to arbitrary unbounded positive increments `r_s ≥ 1`
    whenever each step `s` with `r_s ≥ 4` has a paving minor quotient `(M ↾ F_{s+1}) ／ F_s` and
    pairwise disjoint step-`s` row slices (with joint hypothesis satisfiability beyond `IsPaving`
    and increment-`≤ 3` flags checked by `vamosFano_nonPaving_commonFlag_witness`).
* **Open frontier questions**:
  - `GeneralMatroidRotasBasisConjecture` (`MatroidRotasBasisProp M n` for all `n ≥ 4`),
  - `Rank5LinearRotasBasisConjecture` (`LinearRotasBasisProp F 5` for all fields `F` with
    `ringChar F ≠ 5`, complementing Eren Ercan `arXiv:2612.11136` at `ringChar F = 5`), and
  - `CirculantRank4BandConjecture` (`HasCirculantBandDecomposition Q 4 n` for all `n : ℕ`).
-/

set_option autoImplicit false

namespace TruthMines.RotasBasisConjecture

open Matroid

/-! ## Settled matroid Rota decomposition theorems -/

/-- **All-Length Circulant Rank-3 Rectangular Rota Decomposition**:
every abstract matroid `M` and every cyclic length `m = n + 1` admit a circulant `3`-band Rota
decomposition `HasCirculantBandDecomposition M 3 n`. -/
@[open_question, search_keys "Rota's basis conjecture" "rectangular Rota conjecture" "Ponomarenko 2004" "circulant 3-band matroid"]
def AllLengthCirculantRank3RotaDecomposition : Prop :=
  ∀ (M : Matroid ℕ) (n : ℕ), HasCirculantBandDecomposition M 3 n

theorem allLengthCirculantRank3RotaDecomposition_proved :
    AllLengthCirculantRank3RotaDecomposition :=
  fun M n => circulant_rank3_rectangular_rota M n

/-- **Offline Common-Flag Rota Basis Theorem for Quotient Rank Increments `≤ 3`**:
for every abstract matroid `M`, every contiguous block decomposition `D` into increments
`1 ≤ r_s ≤ 3`, and every `n + 1` bases of `M` adapted to a common `k`-step flag, `B` admits a full
`(n + 1) × (n + 1)` Rota transversal basis decomposition in `M`. -/
@[open_question, search_keys "Rota's basis conjecture" "common flag matroid" "Ercan 2026 Theorem 28" "arXiv:2612.11136"]
def OfflineCommonFlagRankIncrementLe3Rota : Prop :=
  ∀ (M : Matroid ℕ) {k n : ℕ} {r : Fin k → ℕ} (D : ContiguousBlockDecomp k r n),
    (∀ s : Fin k, 1 ≤ r s ∧ r s ≤ 3) →
    ∀ {F : Fin (k + 1) → Set ℕ}, F 0 = ∅ →
      (∀ s : Fin k, F s.castSucc ⊆ F s.succ) →
      ∀ (B : Fin (n + 1) → Fin (n + 1) → ℕ),
        M.IsBase (Set.range (B 0)) →
        Set.range (B 0) ⊆ F (Fin.last k) →
        (∀ (i : Fin (n + 1)) (s : Fin k),
          Function.Injective (fun u : Fin (r s) => B i (D.equiv ⟨s, u⟩)) ∧
          ((M ↾ F s.succ) ／ F s.castSucc).IsBase
            (Set.range (fun u : Fin (r s) => B i (D.equiv ⟨s, u⟩)))) →
        ∃ σ : Fin (n + 1) → Equiv.Perm (Fin (n + 1)),
          ∀ j : Fin (n + 1),
            Function.Injective (fun i : Fin (n + 1) => B i (σ i j)) ∧
            M.IsBase (Set.range (fun i : Fin (n + 1) => B i (σ i j)))

theorem offlineCommonFlagRankIncrementLe3Rota_proved :
    OfflineCommonFlagRankIncrementLe3Rota :=
  fun M {_ _ _} D hr {_} hF0 hF_mono B hB0 hB0_sub hAdapt =>
    common_flag_rank_increment_le3_rotas_basis M D hr hF0 hF_mono B hB0 hB0_sub hAdapt

/-- **Multi-Matroid All-Length Circulant Rectangular Rota Theorem for Paving Matroids**:
for every rank `r ≥ 3`, every cyclic length `m = n + 1`, every `n + 1` pairwise disjoint injective
`r`-element row enumerations `A : Fin (n + 1) → Fin r → ℕ`, and every `(n + 1)`-tuple of rank-`r`
paving matroids `M : Fin (n + 1) → Matroid ℕ` containing all rows in their ground sets with
`(M i).IsBase (Set.range (A i))`, there exist row permutations `π : Fin (n + 1) → Equiv.Perm (Fin r)`
making every circulant `r`-window an injective base of `M j`. -/
@[open_question, search_keys "Rota's basis conjecture" "paving matroid" "Geelen Humphries 2006" "circulant rectangular Rota"]
def AllLengthMultiPavingCirculantBandRota : Prop :=
  ∀ {r : ℕ}, 3 ≤ r → ∀ (n : ℕ) (A : Fin (n + 1) → Fin r → ℕ) (M : Fin (n + 1) → Matroid ℕ),
    (∀ i : Fin (n + 1), Function.Injective (A i) ∧ (M i).IsBase (Set.range (A i))) →
    (∀ i : Fin (n + 1), IsPaving (M i)) →
    (∀ i l : Fin (n + 1), Set.range (A l) ⊆ (M i).E) →
    (Pairwise fun i₁ i₂ => Disjoint (Set.range (A i₁)) (Set.range (A i₂))) →
    ∃ π : Fin (n + 1) → Equiv.Perm (Fin r),
      ∀ j : Fin (n + 1),
        Function.Injective (fun s : Fin r => A (cycSub j s.1) (π (cycSub j s.1) s)) ∧
        (M j).IsBase (Set.range (fun s : Fin r => A (cycSub j s.1) (π (cycSub j s.1) s)))

theorem allLengthMultiPavingCirculantBandRota_proved :
    AllLengthMultiPavingCirculantBandRota :=
  fun {_} hr n A M hA hP hGround hDisj =>
    multi_paving_circulant_band_rota hr n A M hA hP hGround hDisj

/-- **Unbounded-Increment Offline Common-Flag Rota Basis Theorem for Paving and Rank-`≤ 3`
Quotients**:
for every abstract matroid `M`, every contiguous block decomposition `D` into positive rank
increments `1 ≤ r_s`, and every `n + 1` bases `B` of `M` adapted to a common `k`-step flag such
that each step `s` either has `r_s ≤ 3` or has a paving minor quotient
`IsPaving ((M ↾ F_{s+1}) ／ F_s)` with pairwise disjoint step-`s` row slices, `B` admits a full
`(n + 1) × (n + 1)` Rota transversal basis decomposition in `M`. -/
@[open_question, search_keys "Rota's basis conjecture" "common flag paving matroid" "unbounded rank increment Rota" "Geelen Humphries common flag"]
def OfflineCommonFlagPavingOrLe3Rota : Prop :=
  ∀ (M : Matroid ℕ) {k n : ℕ} {r : Fin k → ℕ} (D : ContiguousBlockDecomp k r n),
    (∀ s : Fin k, 1 ≤ r s) →
    ∀ {F : Fin (k + 1) → Set ℕ}, F 0 = ∅ →
      (∀ s : Fin k, F s.castSucc ⊆ F s.succ) →
      ∀ (B : Fin (n + 1) → Fin (n + 1) → ℕ),
        M.IsBase (Set.range (B 0)) →
        Set.range (B 0) ⊆ F (Fin.last k) →
        (∀ (i : Fin (n + 1)) (s : Fin k),
          Function.Injective (fun u : Fin (r s) => B i (D.equiv ⟨s, u⟩)) ∧
          ((M ↾ F s.succ) ／ F s.castSucc).IsBase
            (Set.range (fun u : Fin (r s) => B i (D.equiv ⟨s, u⟩)))) →
        (∀ s : Fin k,
          r s ≤ 3 ∨
            (IsPaving ((M ↾ F s.succ) ／ F s.castSucc) ∧
              Pairwise fun i₁ i₂ : Fin (n + 1) =>
                Disjoint (Set.range (fun u : Fin (r s) => B i₁ (D.equiv ⟨s, u⟩)))
                  (Set.range (fun u : Fin (r s) => B i₂ (D.equiv ⟨s, u⟩))))) →
        ∃ σ : Fin (n + 1) → Equiv.Perm (Fin (n + 1)),
          ∀ j : Fin (n + 1),
            Function.Injective (fun i : Fin (n + 1) => B i (σ i j)) ∧
            M.IsBase (Set.range (fun i : Fin (n + 1) => B i (σ i j)))

theorem offlineCommonFlagPavingOrLe3Rota_proved :
    OfflineCommonFlagPavingOrLe3Rota :=
  fun M {_ _ _} D hr {_} hF0 hF_mono B hB0 hB0_sub hAdapt hStep =>
    common_flag_paving_or_le3_rotas_basis M D hr hF0 hF_mono B hB0 hB0_sub hAdapt hStep

/-! ## Open frontier questions -/

/-- **General Matroid Rota's Basis Conjecture for Rank `n ≥ 4`**:
Does every matroid `M` and every rank `n ≥ 4` satisfy `MatroidRotasBasisProp M n`? -/
@[open_question, search_keys "Rota's basis conjecture" "Huang Rota 1994" "disjoint bases matroid" "MatroidRotasBasisProp"]
def GeneralMatroidRotasBasisConjecture : Prop :=
  ∀ (n : ℕ), 4 ≤ n → ∀ (M : Matroid ℕ), MatroidRotasBasisProp M n

/-- **Rank-5 Linear Rota's Basis Conjecture Across All Non-Characteristic-5 Fields**:
Since Eren Ercan (`arXiv:2612.11136`, 2026) proved Linear Rota's Basis Conjecture in prime dimension
`p` over every field of characteristic `p` (settling `ringChar F = 5` at dimension `5`), does
`LinearRotasBasisProp F 5` hold over **every** field `F` with `ringChar F ≠ 5`? -/
@[open_question, search_keys "Rota's basis conjecture rank 5" "LinearRotasBasisProp" "Alon Tarsi rank 5" "Glynn 2010 Rota"]
def Rank5LinearRotasBasisConjecture : Prop :=
  ∀ (F : Type) [Field F], ringChar F ≠ 5 → LinearRotasBasisProp F 5

/-- **Offline Common-Flag Circulant Rank-4 Band Conjecture**:
Does the all-length circulant rectangular Rota decomposition `HasCirculantBandDecomposition Q 4 n`
hold for every rank-4 matroid `Q` and every `n : ℕ`? Note that `paving_disjoint_circulant_band_rota`
settles the pairwise-disjoint-row paving case across all ranks `r ≥ 4`, whereas
`HasCirculantBandDecomposition Q 4 n` permits overlapping rows and therefore remains open even when
`Q` is paving with non-disjoint rows. -/
@[open_question, search_keys "Rota's basis conjecture common flag" "circulant rectangular Rota" "rank 4 rectangular Rota"]
def CirculantRank4BandConjecture : Prop :=
  ∀ (Q : Matroid ℕ) (n : ℕ), HasCirculantBandDecomposition Q 4 n

end TruthMines.RotasBasisConjecture
