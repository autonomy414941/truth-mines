module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import TruthMines.Core.LinearAlgebra.Unitary
public import TruthMines.Results.PazMatrixAlgebraLength.ShortcutLengthRecordAndBarrier

/-!
# Hilbert–Schmidt Isometric Transfer, Specht's Theorem, and New Unitary-Similarity Terseness Bounds

Let `A, B ∈ Mat_n(ℂ)` be complex `n × n` matrices. Wilhelm Specht (1940) proved that `A` and `B`
are unitarily similar (`B = U * A * Uᴴ` for `U ∈ U(n)`) if and only if
`tr w(A, Aᴴ) = tr w(B, Bᴴ)` for every two-letter noncommutative word `w`, and Carl Pearcy (1962)
proved that words of length `≤ 2 n²` suffice. Allen R. Freedman, R. N. Gupta, and Robert M.
Guralnick (1997, Corollary 2.8) proved that any uniform upper bound `ℓ(S) ≤ g` on matrix-algebra
lengths over `ℂ` implies `τ(n) ≤ 2 g + 1`.

This module proves from first principles (zero external axioms):

* **Hilbert–Schmidt Isometric `*-`Algebra Transfer (`2 g + 1`)**
  (`exists_tracePreservingStarAlgIso_of_length_le`): if `ℓ({A, Aᴴ}) ≤ g`, `ℓ({B, Bᴴ}) ≤ g`, and
  `tr w(A, Aᴴ) = tr w(B, Bᴴ)` for all `StarWord`s `w` of length `≤ 2 g + 1`, then evaluation on
  `(A, Aᴴ)` versus `(B, Bᴴ)` induces a trace-preserving `ℂ`-linear `*-`algebra isomorphism
  `Φ : ℂ[A, Aᴴ] ≃ ℂ[B, Bᴴ]` sending `A ↦ B`.
* **Elementary Minimal Self-Adjoint Projection Proof of Specht's Theorem**
  (`specht_unitary_of_tracePreservingStarAlgIso`,
  `specht_unitarilySimilar_iff_allStarTracesAgree`): decomposing `1 ∈ ℂ[A, Aᴴ]` into pairwise
  orthogonal minimal self-adjoint projections `1 = ∑ P_j`, scalar compression `P_i X P_i = c • P_i`,
  and partial-isometry transport `U = ∑ F_j W_{rep(j)} E_jᴴ ∈ U(n)` yield `B = U * A * Uᴴ`.
* **Freedman–Gupta–Guralnick `2 g + 1` Transfer & Pearcy's Bound**
  (`spechtTerseness_le_two_mul_add_one_of_pair`, `spechtTerseness_le_two_mul_add_one`,
  `spechtTerseness_le_pearcy_two_mul_sq`).
* **New All-`n` and Asymptotic Specht Terseness Records**
  (`spechtTerseness_le_uniformShortcutTersenessBound`,
  `spechtTerseness_le_asymptoticShortcutTersenessBound`):
  - For every `n ≥ 2`, `τ(n) ≤ 4 n log₂ n - 4 n log₂ log₂ n + 6 n + 1`
    (improving Florian Ito Sprung's July 2026 bound `+ 10 n + 1`, `arXiv:2607.16679v2`, Theorem B).
  - For every `n ≥ 16`, `τ(n) ≤ 4 n log₂ n - 4 n log₂ log₂ n + 3 n + 12 n log₂ log₂ n / log₂ n + 1`.
-/

set_option autoImplicit false

open scoped Matrix BigOperators

@[expose] public section

namespace TruthMines.Results.PazMatrixAlgebraLength

section StarWordCombinationsAndIsometricTransfer

/-- Evaluation of a formal `ℂ`-linear combination `List (ℂ × StarWord)` on `(M, Mᴴ)`. -/
def evalCombo {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) :
    List (ℂ × StarWord) → Matrix (Fin m) (Fin m) ℂ
  | [] => 0
  | (c, w) :: rest => c • w.eval M + evalCombo M rest

/-- Maximum `StarWord.length` occurring in a formal combination `List (ℂ × StarWord)`. -/
def maxComboLen : List (ℂ × StarWord) → ℕ
  | [] => 0
  | (_, w) :: rest => max w.length (maxComboLen rest)

/-- Scalar multiple of a formal combination. -/
def scaleCombo (a : ℂ) (L : List (ℂ × StarWord)) : List (ℂ × StarWord) :=
  L.map (fun cw => (a * cw.1, cw.2))

/-- Difference `LA - LB` of two formal combinations. -/
def subCombo (LA LB : List (ℂ × StarWord)) : List (ℂ × StarWord) :=
  LA ++ scaleCombo (-1) LB

/-- Formal conjugate-transpose involution on a formal combination. -/
def invCombo (L : List (ℂ × StarWord)) : List (ℂ × StarWord) :=
  L.map (fun cw => (star cw.1, cw.2.inv))

/-- Left multiplication of a formal combination by a single `StarWord`. -/
def mulWordCombo (u : StarWord) (L : List (ℂ × StarWord)) : List (ℂ × StarWord) :=
  L.map (fun cw => (cw.1, u.append cw.2))

theorem evalCombo_append {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ)
    (LA LB : List (ℂ × StarWord)) :
    evalCombo M (LA ++ LB) = evalCombo M LA + evalCombo M LB := by
  induction LA with
  | nil => simp [evalCombo]
  | cons hd tl ih =>
      rcases hd with ⟨c, w⟩
      simp [evalCombo, ih, add_assoc]

theorem maxComboLen_append (LA LB : List (ℂ × StarWord)) :
    maxComboLen (LA ++ LB) = max (maxComboLen LA) (maxComboLen LB) := by
  induction LA with
  | nil => simp [maxComboLen]
  | cons hd tl ih =>
      rcases hd with ⟨c, w⟩
      simp [maxComboLen, ih, max_assoc]

theorem evalCombo_scaleCombo {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ)
    (a : ℂ) (L : List (ℂ × StarWord)) :
    evalCombo M (scaleCombo a L) = a • evalCombo M L := by
  induction L with
  | nil => simp [scaleCombo, evalCombo]
  | cons hd tl ih =>
      rcases hd with ⟨c, w⟩
      simp only [scaleCombo, List.map_cons, evalCombo]
      change (a * c) • w.eval M + evalCombo M (scaleCombo a tl) =
        a • (c • w.eval M + evalCombo M tl)
      rw [ih, smul_add, mul_smul]

theorem maxComboLen_scaleCombo (a : ℂ) (L : List (ℂ × StarWord)) :
    maxComboLen (scaleCombo a L) = maxComboLen L := by
  induction L with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨c, w⟩
      simp only [scaleCombo, List.map_cons, maxComboLen]
      change max w.length (maxComboLen (scaleCombo a tl)) = max w.length (maxComboLen tl)
      rw [ih]

theorem evalCombo_subCombo {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ)
    (LA LB : List (ℂ × StarWord)) :
    evalCombo M (subCombo LA LB) = evalCombo M LA - evalCombo M LB := by
  rw [subCombo, evalCombo_append, evalCombo_scaleCombo, neg_one_smul, sub_eq_add_neg]

theorem maxComboLen_subCombo_le {LA LB : List (ℂ × StarWord)} {k : ℕ}
    (hA : maxComboLen LA ≤ k) (hB : maxComboLen LB ≤ k) :
    maxComboLen (subCombo LA LB) ≤ k := by
  rw [subCombo, maxComboLen_append, maxComboLen_scaleCombo]
  exact max_le hA hB

theorem evalCombo_invCombo {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ)
    (L : List (ℂ × StarWord)) :
    evalCombo M (invCombo L) = (evalCombo M L)ᴴ := by
  induction L with
  | nil => simp [invCombo, evalCombo]
  | cons hd tl ih =>
      rcases hd with ⟨c, w⟩
      simp only [invCombo, List.map_cons, evalCombo]
      change star c • w.inv.eval M + evalCombo M (invCombo tl) =
        (c • w.eval M + evalCombo M tl)ᴴ
      rw [ih, StarWord.eval_inv, Matrix.conjTranspose_add, Matrix.conjTranspose_smul]

theorem maxComboLen_invCombo (L : List (ℂ × StarWord)) :
    maxComboLen (invCombo L) = maxComboLen L := by
  induction L with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨c, w⟩
      simp only [invCombo, List.map_cons, maxComboLen, StarWord.length_inv]
      change max w.length (maxComboLen (invCombo tl)) = max w.length (maxComboLen tl)
      rw [ih]

theorem evalCombo_mulWordCombo {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ)
    (u : StarWord) (L : List (ℂ × StarWord)) :
    evalCombo M (mulWordCombo u L) = u.eval M * evalCombo M L := by
  induction L with
  | nil => simp [mulWordCombo, evalCombo]
  | cons hd tl ih =>
      rcases hd with ⟨c, w⟩
      simp only [mulWordCombo, List.map_cons, evalCombo, StarWord.eval_append]
      change c • (u.eval M * w.eval M) + evalCombo M (mulWordCombo u tl) =
        u.eval M * (c • w.eval M + evalCombo M tl)
      rw [ih, mul_add, mul_smul_comm]

theorem maxComboLen_mulWordCombo_le (u : StarWord) (L : List (ℂ × StarWord)) :
    maxComboLen (mulWordCombo u L) ≤ u.length + maxComboLen L := by
  induction L with
  | nil => simp [mulWordCombo, maxComboLen]
  | cons hd tl ih =>
      rcases hd with ⟨c, w⟩
      simp only [mulWordCombo, List.map_cons, maxComboLen, StarWord.length_append]
      exact max_le (Nat.add_le_add_left (le_max_left _ _) _)
        (le_trans ih (Nat.add_le_add_left (le_max_right _ _) _))

theorem exactWordSet_pair_exists_starWord {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) :
    ∀ (j : ℕ) {X : Matrix (Fin m) (Fin m) ℂ},
      X ∈ exactWordSet ({M, Mᴴ} : Set (Matrix (Fin m) (Fin m) ℂ)) j →
      ∃ w : StarWord, w.length = j ∧ w.eval M = X := by
  intro j
  induction j with
  | zero =>
      rintro X rfl
      exact ⟨.empty, rfl, rfl⟩
  | succ j ih =>
      rintro X ⟨G, hG, W, hW, rfl⟩
      obtain ⟨w, hwLen, rfl⟩ := ih hW
      rcases hG with rfl | rfl
      · exact ⟨.mulSelf w, by simp [StarWord.length, hwLen], rfl⟩
      · exact ⟨.mulStar w, by simp [StarWord.length, hwLen], rfl⟩

theorem mem_wordSpan_pair_iff {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) (k : ℕ)
    (X : Matrix (Fin m) (Fin m) ℂ) :
    X ∈ wordSpan ℂ ({M, Mᴴ} : Set (Matrix (Fin m) (Fin m) ℂ)) k ↔
      ∃ L : List (ℂ × StarWord), maxComboLen L ≤ k ∧ evalCombo M L = X := by
  constructor
  · intro hX
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hX
    · rintro Y ⟨j, hj, hYj⟩
      obtain ⟨w, hwLen, rfl⟩ := exactWordSet_pair_exists_starWord M j hYj
      refine ⟨[(1, w)], ?_, by simp [evalCombo]⟩
      simp [maxComboLen, hwLen, hj]
    · exact ⟨[], Nat.zero_le k, rfl⟩
    · rintro Yleft Yright _ _ ⟨LA, hLA, rfl⟩ ⟨LB, hLB, rfl⟩
      exact ⟨LA ++ LB, by rw [maxComboLen_append]; exact max_le hLA hLB,
        evalCombo_append M LA LB⟩
    · rintro a Y _ ⟨L, hL, rfl⟩
      exact ⟨scaleCombo a L, by rw [maxComboLen_scaleCombo]; exact hL,
        evalCombo_scaleCombo M a L⟩
  · rintro ⟨L, hL, rfl⟩
    induction L with
    | nil => exact Submodule.zero_mem _
    | cons hd tl ih =>
        rcases hd with ⟨c, w⟩
        simp only [maxComboLen, max_le_iff] at hL
        simp only [evalCombo]
        refine Submodule.add_mem _ (Submodule.smul_mem _ c ?_) (ih hL.2)
        exact Submodule.subset_span (wordSet_mono _ hL.1 (StarWord.eval_mem_wordSet M w))

theorem hsInner_eval_starWord_eq {m t : ℕ} {A B : Matrix (Fin m) (Fin m) ℂ}
    (hTr : TracesAgreeUpTo A B t) {u v : StarWord} (huv : u.length + v.length ≤ t) :
    TruthMines.Core.LinearAlgebra.hsInner (u.eval A) (v.eval A) =
      TruthMines.Core.LinearAlgebra.hsInner (u.eval B) (v.eval B) := by
  unfold TruthMines.Core.LinearAlgebra.hsInner
  rw [← StarWord.eval_inv, ← StarWord.eval_append,
    ← StarWord.eval_inv B, ← StarWord.eval_append B]
  apply hTr
  rw [StarWord.length_append, StarWord.length_inv]
  exact huv

theorem hsInner_evalCombo_right_eq {m t : ℕ} {A B : Matrix (Fin m) (Fin m) ℂ}
    (hTr : TracesAgreeUpTo A B t) (u : StarWord) :
    ∀ (LB : List (ℂ × StarWord)), u.length + maxComboLen LB ≤ t →
      TruthMines.Core.LinearAlgebra.hsInner (u.eval A) (evalCombo A LB) =
        TruthMines.Core.LinearAlgebra.hsInner (u.eval B) (evalCombo B LB) := by
  intro LB
  induction LB with
  | nil =>
      intro _
      simp [evalCombo, TruthMines.Core.LinearAlgebra.hsInner]
  | cons hd tl ih =>
      rcases hd with ⟨c, v⟩
      intro hLen
      simp only [maxComboLen] at hLen
      have huv : u.length + v.length ≤ t :=
        le_trans (Nat.add_le_add_left (le_max_left _ _) _) hLen
      have htl : u.length + maxComboLen tl ≤ t :=
        le_trans (Nat.add_le_add_left (le_max_right _ _) _) hLen
      simp only [evalCombo, TruthMines.Core.LinearAlgebra.hsInner_add_right, TruthMines.Core.LinearAlgebra.hsInner_smul_right]
      rw [hsInner_eval_starWord_eq hTr huv, ih htl]

theorem hsInner_evalCombo_eq_of_tracesAgreeUpTo {m t : ℕ} {A B : Matrix (Fin m) (Fin m) ℂ}
    (hTr : TracesAgreeUpTo A B t) :
    ∀ (LA LB : List (ℂ × StarWord)), maxComboLen LA + maxComboLen LB ≤ t →
      TruthMines.Core.LinearAlgebra.hsInner (evalCombo A LA) (evalCombo A LB) =
        TruthMines.Core.LinearAlgebra.hsInner (evalCombo B LA) (evalCombo B LB) := by
  intro LA
  induction LA with
  | nil =>
      intro LB _
      simp [evalCombo, TruthMines.Core.LinearAlgebra.hsInner]
  | cons hd tl ih =>
      rcases hd with ⟨c, u⟩
      intro LB hLen
      simp only [maxComboLen] at hLen
      have hu : u.length + maxComboLen LB ≤ t :=
        le_trans (Nat.add_le_add_right (le_max_left _ _) _) hLen
      have htl : maxComboLen tl + maxComboLen LB ≤ t :=
        le_trans (Nat.add_le_add_right (le_max_right _ _) _) hLen
      simp only [evalCombo, TruthMines.Core.LinearAlgebra.hsInner_add_left, TruthMines.Core.LinearAlgebra.hsInner_smul_left]
      rw [hsInner_evalCombo_right_eq hTr u LB hu, ih LB htl]

theorem hsNormSq_evalCombo_eq_of_tracesAgreeUpTo {m t : ℕ} {A B : Matrix (Fin m) (Fin m) ℂ}
    (hTr : TracesAgreeUpTo A B t) {L : List (ℂ × StarWord)}
    (hLen : maxComboLen L + maxComboLen L ≤ t) :
    TruthMines.Core.LinearAlgebra.hsNormSq (evalCombo A L) = TruthMines.Core.LinearAlgebra.hsNormSq (evalCombo B L) := by
  have h := hsInner_evalCombo_eq_of_tracesAgreeUpTo hTr L L hLen
  rw [TruthMines.Core.LinearAlgebra.hsInner_self_eq_hsNormSq, TruthMines.Core.LinearAlgebra.hsInner_self_eq_hsNormSq] at h
  exact Complex.ofReal_injective h

/-- A trace-preserving `ℂ`-linear `*-`algebra isomorphism between `ᴴ`-closed matrix subalgebras
`𝒜, ℬ ≤ Mat_m(ℂ)` sending `A ↦ B`, represented directly on ambient matrices to avoid subtype
coercion overhead. -/
structure TracePreservingStarAlgIso {m : ℕ}
    (𝒜 ℬ : Subalgebra ℂ (Matrix (Fin m) (Fin m) ℂ))
    (A B : Matrix (Fin m) (Fin m) ℂ) where
  toFun : Matrix (Fin m) (Fin m) ℂ → Matrix (Fin m) (Fin m) ℂ
  invFun : Matrix (Fin m) (Fin m) ℂ → Matrix (Fin m) (Fin m) ℂ
  dom_star : ∀ {X}, X ∈ 𝒜 → Xᴴ ∈ 𝒜
  cod_star : ∀ {Y}, Y ∈ ℬ → Yᴴ ∈ ℬ
  mem_cod : ∀ {X}, X ∈ 𝒜 → toFun X ∈ ℬ
  mem_dom : ∀ {Y}, Y ∈ ℬ → invFun Y ∈ 𝒜
  left_inv : ∀ {X}, X ∈ 𝒜 → invFun (toFun X) = X
  right_inv : ∀ {Y}, Y ∈ ℬ → toFun (invFun Y) = Y
  map_zero : toFun 0 = 0
  map_one : toFun 1 = 1
  map_add : ∀ {X Y}, X ∈ 𝒜 → Y ∈ 𝒜 → toFun (X + Y) = toFun X + toFun Y
  map_smul : ∀ (c : ℂ) {X}, X ∈ 𝒜 → toFun (c • X) = c • toFun X
  map_mul : ∀ {X Y}, X ∈ 𝒜 → Y ∈ 𝒜 → toFun (X * Y) = toFun X * toFun Y
  map_conjTranspose : ∀ {X}, X ∈ 𝒜 → toFun (Xᴴ) = (toFun X)ᴴ
  map_trace : ∀ {X}, X ∈ 𝒜 → (toFun X).trace = X.trace
  map_gen : toFun A = B

/-- **Freedman–Gupta–Guralnick `2 g + 1` Hilbert–Schmidt Isometric `*-`Algebra Transfer**:
if `ℓ({A, Aᴴ}) ≤ g`, `ℓ({B, Bᴴ}) ≤ g`, and `TracesAgreeUpTo A B (2 * g + 1)`, then there exists a
trace-preserving `ℂ`-linear `*-`algebra isomorphism between `ℂ[A, Aᴴ]` and `ℂ[B, Bᴴ]` mapping
`A ↦ B`. -/
theorem exists_tracePreservingStarAlgIso_of_length_le {m g : ℕ}
    {A B : Matrix (Fin m) (Fin m) ℂ}
    (hLenA : subsetLength ℂ ({A, Aᴴ} : Set (Matrix (Fin m) (Fin m) ℂ)) ≤ g)
    (hLenB : subsetLength ℂ ({B, Bᴴ} : Set (Matrix (Fin m) (Fin m) ℂ)) ≤ g)
    (hTr : TracesAgreeUpTo A B (2 * g + 1)) :
    Nonempty (TracePreservingStarAlgIso
      (generatedSubalgebra ℂ ({A, Aᴴ} : Set (Matrix (Fin m) (Fin m) ℂ)))
      (generatedSubalgebra ℂ ({B, Bᴴ} : Set (Matrix (Fin m) (Fin m) ℂ)))
      A B) := by
  classical
  set SA : Set (Matrix (Fin m) (Fin m) ℂ) := {A, Aᴴ}
  set SB : Set (Matrix (Fin m) (Fin m) ℂ) := {B, Bᴴ}
  set 𝒜 := generatedSubalgebra ℂ SA
  set ℬ := generatedSubalgebra ℂ SB
  have hSpanA : wordSpan ℂ SA g = 𝒜.toSubmodule :=
    (subsetLength_le_iff ℂ SA g).mp hLenA
  have hSpanB : wordSpan ℂ SB g = ℬ.toSubmodule :=
    (subsetLength_le_iff ℂ SB g).mp hLenB
  have hTrSymm : TracesAgreeUpTo B A (2 * g + 1) :=
    fun w hw => (hTr w hw).symm
  have hExA : ∀ X ∈ 𝒜, ∃ L : List (ℂ × StarWord), maxComboLen L ≤ g ∧ evalCombo A L = X := by
    intro X hX
    have hMem : X ∈ wordSpan ℂ SA g := by rw [hSpanA]; exact hX
    exact (mem_wordSpan_pair_iff A g X).mp hMem
  have hExB : ∀ Y ∈ ℬ, ∃ L : List (ℂ × StarWord), maxComboLen L ≤ g ∧ evalCombo B L = Y := by
    intro Y hY
    have hMem : Y ∈ wordSpan ℂ SB g := by rw [hSpanB]; exact hY
    exact (mem_wordSpan_pair_iff B g Y).mp hMem
  let phi (X : Matrix (Fin m) (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ :=
    if hX : X ∈ 𝒜 then evalCombo B (Classical.choose (hExA X hX)) else 0
  let psi (Y : Matrix (Fin m) (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ :=
    if hY : Y ∈ ℬ then evalCombo A (Classical.choose (hExB Y hY)) else 0
  have hEqB_of_eqA : ∀ {LA LB : List (ℂ × StarWord)},
      maxComboLen LA ≤ g → maxComboLen LB ≤ g →
      evalCombo A LA = evalCombo A LB →
      evalCombo B LA = evalCombo B LB := by
    intro LA LB hLA hLB hEqA
    have hSubLen : maxComboLen (subCombo LA LB) ≤ g := maxComboLen_subCombo_le hLA hLB
    have hNormEq := hsNormSq_evalCombo_eq_of_tracesAgreeUpTo hTr
      (L := subCombo LA LB) (by omega)
    have hZeroA : evalCombo A (subCombo LA LB) = 0 := by
      rw [evalCombo_subCombo, hEqA, sub_self]
    rw [hZeroA, (TruthMines.Core.LinearAlgebra.hsNormSq_eq_zero_iff 0).mpr rfl] at hNormEq
    have hZeroB : evalCombo B (subCombo LA LB) = 0 :=
      (TruthMines.Core.LinearAlgebra.hsNormSq_eq_zero_iff _).mp hNormEq.symm
    rw [evalCombo_subCombo] at hZeroB
    exact sub_eq_zero.mp hZeroB
  have hEqA_of_eqB : ∀ {LA LB : List (ℂ × StarWord)},
      maxComboLen LA ≤ g → maxComboLen LB ≤ g →
      evalCombo B LA = evalCombo B LB →
      evalCombo A LA = evalCombo A LB := by
    intro LA LB hLA hLB hEqB
    have hSubLen : maxComboLen (subCombo LA LB) ≤ g := maxComboLen_subCombo_le hLA hLB
    have hNormEq := hsNormSq_evalCombo_eq_of_tracesAgreeUpTo hTrSymm
      (L := subCombo LA LB) (by omega)
    have hZeroB : evalCombo B (subCombo LA LB) = 0 := by
      rw [evalCombo_subCombo, hEqB, sub_self]
    rw [hZeroB, (TruthMines.Core.LinearAlgebra.hsNormSq_eq_zero_iff 0).mpr rfl] at hNormEq
    have hZeroA : evalCombo A (subCombo LA LB) = 0 :=
      (TruthMines.Core.LinearAlgebra.hsNormSq_eq_zero_iff _).mp hNormEq.symm
    rw [evalCombo_subCombo] at hZeroA
    exact sub_eq_zero.mp hZeroA
  have hPhiCombo : ∀ (L : List (ℂ × StarWord)), maxComboLen L ≤ g →
      phi (evalCombo A L) = evalCombo B L := by
    intro L hL
    have hMemA : evalCombo A L ∈ 𝒜 := by
      have : evalCombo A L ∈ wordSpan ℂ SA g := (mem_wordSpan_pair_iff A g _).mpr ⟨L, hL, rfl⟩
      rwa [hSpanA] at this
    simp only [phi, hMemA, ↓reduceDIte]
    have hSpec := Classical.choose_spec (hExA (evalCombo A L) hMemA)
    exact hEqB_of_eqA hSpec.1 hL hSpec.2
  have hPsiCombo : ∀ (L : List (ℂ × StarWord)), maxComboLen L ≤ g →
      psi (evalCombo B L) = evalCombo A L := by
    intro L hL
    have hMemB : evalCombo B L ∈ ℬ := by
      have : evalCombo B L ∈ wordSpan ℂ SB g := (mem_wordSpan_pair_iff B g _).mpr ⟨L, hL, rfl⟩
      rwa [hSpanB] at this
    simp only [psi, hMemB, ↓reduceDIte]
    have hSpec := Classical.choose_spec (hExB (evalCombo B L) hMemB)
    exact hEqA_of_eqB hSpec.1 hL hSpec.2
  have hDomStar : ∀ {X}, X ∈ 𝒜 → Xᴴ ∈ 𝒜 := by
    intro X hX
    obtain ⟨L, hL, rfl⟩ := hExA X hX
    rw [← evalCombo_invCombo]
    have hMem : evalCombo A (invCombo L) ∈ wordSpan ℂ SA g :=
      (mem_wordSpan_pair_iff A g _).mpr ⟨invCombo L, by rwa [maxComboLen_invCombo], rfl⟩
    rwa [hSpanA] at hMem
  have hCodStar : ∀ {Y}, Y ∈ ℬ → Yᴴ ∈ ℬ := by
    intro Y hY
    obtain ⟨L, hL, rfl⟩ := hExB Y hY
    rw [← evalCombo_invCombo]
    have hMem : evalCombo B (invCombo L) ∈ wordSpan ℂ SB g :=
      (mem_wordSpan_pair_iff B g _).mpr ⟨invCombo L, by rwa [maxComboLen_invCombo], rfl⟩
    rwa [hSpanB] at hMem
  have hMemCod : ∀ {X}, X ∈ 𝒜 → phi X ∈ ℬ := by
    intro X hX
    obtain ⟨L, hL, rfl⟩ := hExA X hX
    rw [hPhiCombo L hL]
    have hMem : evalCombo B L ∈ wordSpan ℂ SB g :=
      (mem_wordSpan_pair_iff B g _).mpr ⟨L, hL, rfl⟩
    rwa [hSpanB] at hMem
  have hMemDom : ∀ {Y}, Y ∈ ℬ → psi Y ∈ 𝒜 := by
    intro Y hY
    obtain ⟨L, hL, rfl⟩ := hExB Y hY
    rw [hPsiCombo L hL]
    have hMem : evalCombo A L ∈ wordSpan ℂ SA g :=
      (mem_wordSpan_pair_iff A g _).mpr ⟨L, hL, rfl⟩
    rwa [hSpanA] at hMem
  have hLeftInv : ∀ {X}, X ∈ 𝒜 → psi (phi X) = X := by
    intro X hX
    obtain ⟨L, hL, rfl⟩ := hExA X hX
    rw [hPhiCombo L hL, hPsiCombo L hL]
  have hRightInv : ∀ {Y}, Y ∈ ℬ → phi (psi Y) = Y := by
    intro Y hY
    obtain ⟨L, hL, rfl⟩ := hExB Y hY
    rw [hPsiCombo L hL, hPhiCombo L hL]
  have hPhiZero : phi 0 = 0 := by
    simpa [evalCombo] using hPhiCombo [] (Nat.zero_le g)
  have hPhiOne : phi 1 = 1 := by
    simpa [evalCombo, StarWord.eval] using
      hPhiCombo [(1, .empty)] (by simp [maxComboLen, StarWord.length])
  have hPhiAdd : ∀ {X Y}, X ∈ 𝒜 → Y ∈ 𝒜 → phi (X + Y) = phi X + phi Y := by
    intro X Y hX hY
    obtain ⟨LX, hLX, rfl⟩ := hExA X hX
    obtain ⟨LY, hLY, rfl⟩ := hExA Y hY
    rw [← evalCombo_append, hPhiCombo (LX ++ LY) (by rw [maxComboLen_append]; exact max_le hLX hLY),
      evalCombo_append, hPhiCombo LX hLX, hPhiCombo LY hLY]
  have hPhiSmul : ∀ (c : ℂ) {X}, X ∈ 𝒜 → phi (c • X) = c • phi X := by
    intro c X hX
    obtain ⟨L, hL, rfl⟩ := hExA X hX
    rw [← evalCombo_scaleCombo, hPhiCombo (scaleCombo c L) (by rwa [maxComboLen_scaleCombo]),
      evalCombo_scaleCombo, hPhiCombo L hL]
  have hPhiStar : ∀ {X}, X ∈ 𝒜 → phi (Xᴴ) = (phi X)ᴴ := by
    intro X hX
    obtain ⟨L, hL, rfl⟩ := hExA X hX
    rw [← evalCombo_invCombo, hPhiCombo (invCombo L) (by rwa [maxComboLen_invCombo]),
      evalCombo_invCombo, hPhiCombo L hL]
  have hPhiTrace : ∀ {X}, X ∈ 𝒜 → (phi X).trace = X.trace := by
    intro X hX
    obtain ⟨L, hL, rfl⟩ := hExA X hX
    rw [hPhiCombo L hL]
    have hUnitLen : maxComboLen ([(1, StarWord.empty)] : List (ℂ × StarWord)) = 0 := by
      simp [maxComboLen, StarWord.length]
    have hUnitEvalA : evalCombo A [(1, StarWord.empty)] = 1 := by simp [evalCombo, StarWord.eval]
    have hUnitEvalB : evalCombo B [(1, StarWord.empty)] = 1 := by simp [evalCombo, StarWord.eval]
    have hHS := hsInner_evalCombo_eq_of_tracesAgreeUpTo hTr [(1, StarWord.empty)] L (by omega)
    rw [hUnitEvalA, hUnitEvalB] at hHS
    unfold TruthMines.Core.LinearAlgebra.hsInner at hHS
    simpa using hHS.symm
  -- Single-letter left multiplication (`u.length = 1`): uses `g + (g + 1) = 2 * g + 1`!
  have hPhiMulLetter : ∀ (u : StarWord), u.length = 1 → u.eval A ∈ 𝒜 → u.eval B ∈ ℬ →
      ∀ {X}, X ∈ 𝒜 → phi (u.eval A * X) = u.eval B * phi X := by
    intro u huLen huA huB X hX
    obtain ⟨LX, hLX, rfl⟩ := hExA X hX
    have hProdMemA : u.eval A * evalCombo A LX ∈ 𝒜 := 𝒜.mul_mem huA hX
    obtain ⟨LQ, hLQ, hLQeq⟩ := hExA (u.eval A * evalCombo A LX) hProdMemA
    have hPhiProd : phi (u.eval A * evalCombo A LX) = evalCombo B LQ := by
      rw [← hLQeq, hPhiCombo LQ hLQ]
    have hPhiX : phi (evalCombo A LX) = evalCombo B LX := hPhiCombo LX hLX
    have hDiffMemB : u.eval B * evalCombo B LX - evalCombo B LQ ∈ ℬ := by
      refine ℬ.sub_mem (ℬ.mul_mem huB ?_) ?_
      · rw [← hPhiX]; exact hMemCod hX
      · rw [← hPhiProd]; exact hMemCod hProdMemA
    obtain ⟨LR, hLR, hLReq⟩ := hExB (u.eval B * evalCombo B LX - evalCombo B LQ) hDiffMemB
    let LD : List (ℂ × StarWord) := subCombo (mulWordCombo u LX) LQ
    have hLDlen : maxComboLen LD ≤ g + 1 := by
      dsimp [LD]
      rw [subCombo, maxComboLen_append, maxComboLen_scaleCombo]
      refine max_le ?_ (le_trans hLQ (Nat.le_succ g))
      have hMul := maxComboLen_mulWordCombo_le u LX
      omega
    have hEvalDA : evalCombo A LD = 0 := by
      dsimp [LD]
      rw [evalCombo_subCombo, evalCombo_mulWordCombo, hLQeq, sub_self]
    have hEvalDB : evalCombo B LD = evalCombo B LR := by
      dsimp [LD]
      rw [evalCombo_subCombo, evalCombo_mulWordCombo, hLReq]
    have hPair := hsInner_evalCombo_eq_of_tracesAgreeUpTo hTr LR LD (by omega)
    rw [hEvalDA, hEvalDB] at hPair
    have hZeroA : TruthMines.Core.LinearAlgebra.hsInner (evalCombo A LR) 0 = 0 := by
      simp [TruthMines.Core.LinearAlgebra.hsInner]
    rw [hZeroA, TruthMines.Core.LinearAlgebra.hsInner_self_eq_hsNormSq] at hPair
    have hNormZero : TruthMines.Core.LinearAlgebra.hsNormSq (evalCombo B LR) = 0 :=
      Complex.ofReal_injective (by simpa using hPair.symm)
    have hEvalRZero : evalCombo B LR = 0 :=
      (TruthMines.Core.LinearAlgebra.hsNormSq_eq_zero_iff _).mp hNormZero
    have hEqB : u.eval B * evalCombo B LX = evalCombo B LQ :=
      sub_eq_zero.mp (hLReq.symm.trans hEvalRZero)
    rw [hPhiProd, hPhiX, hEqB]
  have hAmem : A ∈ 𝒜 := Algebra.subset_adjoin (Or.inl rfl)
  have hAstarMem : Aᴴ ∈ 𝒜 := Algebra.subset_adjoin (Or.inr rfl)
  have hBmem : B ∈ ℬ := Algebra.subset_adjoin (Or.inl rfl)
  have hBstarMem : Bᴴ ∈ ℬ := Algebra.subset_adjoin (Or.inr rfl)
  have hPhiMulWord : ∀ (w : StarWord) {X}, X ∈ 𝒜 →
      phi (w.eval A * X) = w.eval B * phi X := by
    intro w
    induction w with
    | empty =>
        intro X _
        simp [StarWord.eval]
    | mulSelf w ih =>
        intro X hX
        have hwMemA : w.eval A ∈ 𝒜 := by
          exact wordSpan_le_generatedSubalgebra ℂ SA w.length
            (Submodule.subset_span (StarWord.eval_mem_wordSet A w))
        have hStep := hPhiMulLetter (.mulSelf .empty) rfl
          (by simpa [StarWord.eval] using hAmem)
          (by simpa [StarWord.eval] using hBmem)
          (𝒜.mul_mem hwMemA hX)
        simp only [StarWord.eval, mul_one] at hStep ⊢
        rw [Matrix.mul_assoc, hStep, ih hX, Matrix.mul_assoc]
    | mulStar w ih =>
        intro X hX
        have hwMemA : w.eval A ∈ 𝒜 := by
          exact wordSpan_le_generatedSubalgebra ℂ SA w.length
            (Submodule.subset_span (StarWord.eval_mem_wordSet A w))
        have hStep := hPhiMulLetter (.mulStar .empty) rfl
          (by simpa [StarWord.eval] using hAstarMem)
          (by simpa [StarWord.eval] using hBstarMem)
          (𝒜.mul_mem hwMemA hX)
        simp only [StarWord.eval, mul_one] at hStep ⊢
        rw [Matrix.mul_assoc, hStep, ih hX, Matrix.mul_assoc]
  have hPhiMul : ∀ {X Y}, X ∈ 𝒜 → Y ∈ 𝒜 → phi (X * Y) = phi X * phi Y := by
    intro X Y hX hY
    obtain ⟨LX, hLX, rfl⟩ := hExA X hX
    rw [hPhiCombo LX hLX]
    have hComboMul : ∀ (L : List (ℂ × StarWord)),
        phi (evalCombo A L * Y) = evalCombo B L * phi Y := by
      intro L
      induction L with
      | nil =>
          simp [evalCombo, hPhiZero]
      | cons hd tl ih =>
          rcases hd with ⟨c, w⟩
          have hwMemA : w.eval A ∈ 𝒜 :=
            wordSpan_le_generatedSubalgebra ℂ SA w.length
              (Submodule.subset_span (StarWord.eval_mem_wordSet A w))
          have hTlMemA : evalCombo A tl ∈ 𝒜 := by
            clear hLX ih
            induction tl with
            | nil => exact 𝒜.zero_mem
            | cons hd' tl' ihtl =>
                rcases hd' with ⟨c', w'⟩
                refine 𝒜.add_mem (Subalgebra.smul_mem 𝒜 ?_ c') ihtl
                exact wordSpan_le_generatedSubalgebra ℂ SA w'.length
                  (Submodule.subset_span (StarWord.eval_mem_wordSet A w'))
          simp only [evalCombo, add_mul, smul_mul_assoc]
          rw [hPhiAdd (Subalgebra.smul_mem 𝒜 (𝒜.mul_mem hwMemA hY) c) (𝒜.mul_mem hTlMemA hY),
            hPhiSmul c (𝒜.mul_mem hwMemA hY), hPhiMulWord w hY, ih]
    exact hComboMul LX
  have hPhiGen : phi A = B := by
    have hStep := hPhiMulWord (.mulSelf .empty) 𝒜.one_mem
    simpa [StarWord.eval, hPhiOne] using hStep
  exact ⟨{
    toFun := phi
    invFun := psi
    dom_star := hDomStar
    cod_star := hCodStar
    mem_cod := hMemCod
    mem_dom := hMemDom
    left_inv := hLeftInv
    right_inv := hRightInv
    map_zero := hPhiZero
    map_one := hPhiOne
    map_add := hPhiAdd
    map_smul := hPhiSmul
    map_mul := hPhiMul
    map_conjTranspose := hPhiStar
    map_trace := hPhiTrace
    map_gen := hPhiGen
  }⟩

end StarWordCombinationsAndIsometricTransfer

section VectorInnerAndMinimalProjections

/-- Standard Hermitian inner product `∑ i, star (u i) * v i` on `Fin m → ℂ`. -/
def vecInner {m : ℕ} (u v : Fin m → ℂ) : ℂ :=
  ∑ i : Fin m, star (u i) * v i

/-- Squared Euclidean norm `∑ i, ‖u i‖ ^ 2` on `Fin m → ℂ`. -/
noncomputable def vecNormSq {m : ℕ} (u : Fin m → ℂ) : ℝ :=
  ∑ i : Fin m, ‖u i‖ ^ 2

theorem vecInner_self_eq_vecNormSq {m : ℕ} (u : Fin m → ℂ) :
    vecInner u u = (vecNormSq u : ℂ) := by
  rw [vecInner, vecNormSq]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [TruthMines.Core.LinearAlgebra.complex_star_mul_eq_norm_sq, Complex.ofReal_pow]

theorem vecNormSq_nonneg {m : ℕ} (u : Fin m → ℂ) : 0 ≤ vecNormSq u :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem vecNormSq_eq_zero_iff {m : ℕ} (u : Fin m → ℂ) : vecNormSq u = 0 ↔ u = 0 := by
  constructor
  · intro h
    ext i
    have hi : ‖u i‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp h i (Finset.mem_univ i)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hi)
  · rintro rfl
    simp [vecNormSq]

theorem vecInner_self_eq_zero_iff {m : ℕ} (u : Fin m → ℂ) : vecInner u u = 0 ↔ u = 0 := by
  rw [vecInner_self_eq_vecNormSq]
  constructor
  · intro h
    exact (vecNormSq_eq_zero_iff u).mp (Complex.ofReal_injective (by simpa using h))
  · rintro rfl
    simp [vecNormSq]

theorem vecInner_add_left {m : ℕ} (uA uB v : Fin m → ℂ) :
    vecInner (uA + uB) v = vecInner uA v + vecInner uB v := by
  simp only [vecInner, Pi.add_apply, star_add, add_mul, Finset.sum_add_distrib]

theorem vecInner_add_right {m : ℕ} (u vA vB : Fin m → ℂ) :
    vecInner u (vA + vB) = vecInner u vA + vecInner u vB := by
  simp only [vecInner, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem vecInner_smul_left {m : ℕ} (c : ℂ) (u v : Fin m → ℂ) :
    vecInner (c • u) v = star c * vecInner u v := by
  simp only [vecInner, Pi.smul_apply, smul_eq_mul, star_mul', mul_assoc, ← Finset.mul_sum]

theorem vecInner_smul_right {m : ℕ} (c : ℂ) (u v : Fin m → ℂ) :
    vecInner u (c • v) = c * vecInner u v := by
  simp only [vecInner, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

theorem vecInner_sub_right {m : ℕ} (u vA vB : Fin m → ℂ) :
    vecInner u (vA - vB) = vecInner u vA - vecInner u vB := by
  rw [sub_eq_add_neg, vecInner_add_right, ← neg_one_smul ℂ vB, vecInner_smul_right]
  ring

theorem vecInner_sum_right {m : ℕ} {α : Type*} (s : Finset α) (u : Fin m → ℂ)
    (f : α → (Fin m → ℂ)) :
    vecInner u (∑ a ∈ s, f a) = ∑ a ∈ s, vecInner u (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [vecInner]
  | insert a s ha ih => simp [Finset.sum_insert ha, vecInner_add_right, ih]

theorem vecInner_conj_symm {m : ℕ} (u v : Fin m → ℂ) :
    star (vecInner u v) = vecInner v u := by
  simp only [vecInner, star_sum, star_mul', star_star]
  refine Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem vecInner_mulVec_left {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) (u v : Fin m → ℂ) :
    vecInner (M.mulVec u) v = vecInner u (Mᴴ.mulVec v) := by
  simp only [vecInner, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, star_sum, star_mul',
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- Inductive Gram–Schmidt orthonormal basis for any subspace `W : Submodule ℂ (Fin m → ℂ)`. -/
theorem exists_orthonormal_family_of_submodule {m : ℕ} :
    ∀ (d : ℕ) (W : Submodule ℂ (Fin m → ℂ)),
      Module.finrank ℂ W = d →
      ∃ e : Fin d → (Fin m → ℂ),
        (∀ a : Fin d, e a ∈ W) ∧
        (∀ a b : Fin d, vecInner (e a) (e b) = if a = b then 1 else 0) ∧
        (∀ w ∈ W, w = ∑ a : Fin d, vecInner (e a) w • e a) := by
  intro d
  induction d with
  | zero =>
      intro W hDim
      have hBot : W = ⊥ := Submodule.finrank_eq_zero.mp hDim
      refine ⟨Fin.elim0, fun a => Fin.elim0 a, fun a => Fin.elim0 a, ?_⟩
      intro w hw
      rw [hBot] at hw
      rw [hw]
      simp
  | succ d ih =>
      intro W hDim
      let bW : Module.Basis (Fin (d + 1)) ℂ W := Module.finBasisOfFinrankEq ℂ W hDim
      let idxZero : Fin (d + 1) := ⟨0, Nat.zero_lt_succ d⟩
      let uHead : Fin m → ℂ := (bW idxZero : Fin m → ℂ)
      have huHeadMem : uHead ∈ W := (bW idxZero).coe_prop
      have huHeadNe : uHead ≠ 0 := by
        intro hZ
        exact bW.ne_zero idxZero (Subtype.ext hZ)
      have hNormPos : 0 < vecNormSq uHead :=
        lt_of_le_of_ne (vecNormSq_nonneg uHead)
          (fun hEq => huHeadNe ((vecNormSq_eq_zero_iff uHead).mp hEq.symm))
      let sNorm : ℝ := Real.sqrt (vecNormSq uHead)
      have hsPos : 0 < sNorm := Real.sqrt_pos.mpr hNormPos
      have hsSq : sNorm ^ 2 = vecNormSq uHead := Real.sq_sqrt (le_of_lt hNormPos)
      let eHead : Fin m → ℂ := ((sNorm : ℂ)⁻¹) • uHead
      have heHeadMem : eHead ∈ W := Submodule.smul_mem W _ huHeadMem
      have hHeadUnit : vecInner eHead eHead = 1 := by
        dsimp [eHead]
        rw [vecInner_smul_left, vecInner_smul_right, vecInner_self_eq_vecNormSq]
        have hsNe : (sNorm : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hsPos)
        have hStar : star ((sNorm : ℂ)⁻¹) = (sNorm : ℂ)⁻¹ := by
          rw [← Complex.ofReal_inv, Complex.star_def, Complex.conj_ofReal]
        rw [hStar]
        have hSq : (vecNormSq uHead : ℂ) = (sNorm : ℂ) * (sNorm : ℂ) := by
          rw [← hsSq]; push_cast; ring
        rw [hSq]
        field_simp [hsNe]
      let phi : W →ₗ[ℂ] ℂ :=
        { toFun := fun w => vecInner eHead (w : Fin m → ℂ)
          map_add' := fun w w' => vecInner_add_right eHead _ _
          map_smul' := fun c w => by
            simpa [smul_eq_mul] using vecInner_smul_right c eHead (w : Fin m → ℂ) }
      have hRangePhi : LinearMap.range phi = ⊤ := by
        rw [eq_top_iff]
        intro c _
        refine ⟨c • ⟨eHead, heHeadMem⟩, ?_⟩
        rw [map_smul, smul_eq_mul]
        change c * vecInner eHead eHead = c
        rw [hHeadUnit, mul_one]
      have hKerDim : Module.finrank ℂ (LinearMap.ker phi) = d := by
        have hRN := LinearMap.finrank_range_add_finrank_ker phi
        rw [hRangePhi, finrank_top, Module.finrank_self, hDim] at hRN
        omega
      let Wsub : Submodule ℂ (Fin m → ℂ) := Submodule.map W.subtype (LinearMap.ker phi)
      let emb : LinearMap.ker phi →ₗ[ℂ] Wsub :=
        { toFun := fun x => ⟨((x : W) : Fin m → ℂ), ⟨(x : W), x.coe_prop, rfl⟩⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      have hEmbBij : Function.Bijective emb := by
        refine ⟨fun x y hxy => ?_, fun y => ?_⟩
        · have hVal : ((x : W) : Fin m → ℂ) = ((y : W) : Fin m → ℂ) :=
            congrArg (fun z : Wsub => (z : Fin m → ℂ)) hxy
          exact Subtype.ext (Subtype.ext hVal)
        · rcases y.coe_prop with ⟨w, hwKer, hwEq⟩
          exact ⟨⟨w, hwKer⟩, Subtype.ext hwEq⟩
      have hDimSub : Module.finrank ℂ Wsub = d := by
        rw [← hKerDim]
        exact (LinearEquiv.finrank_eq (LinearEquiv.ofBijective emb hEmbBij)).symm
      obtain ⟨eTail, hTailMemSub, hTailOrth, hTailSpan⟩ := ih Wsub hDimSub
      have hTailMemW : ∀ j : Fin d, eTail j ∈ W := by
        intro j
        rcases hTailMemSub j with ⟨w, _, hwEq⟩
        rw [← hwEq]
        exact w.coe_prop
      have hHeadOrthTail : ∀ j : Fin d, vecInner eHead (eTail j) = 0 := by
        intro j
        rcases hTailMemSub j with ⟨w, hwKer, hwEq⟩
        rw [← hwEq]
        exact hwKer
      have hTailOrthHead : ∀ j : Fin d, vecInner (eTail j) eHead = 0 := by
        intro j
        rw [← vecInner_conj_symm, hHeadOrthTail j, star_zero]
      let e : Fin (d + 1) → (Fin m → ℂ) := Fin.cons eHead eTail
      refine ⟨e, ?_, ?_, ?_⟩
      · intro a
        refine Fin.cases ?_ ?_ a
        · simpa [e] using heHeadMem
        · intro j; simpa [e] using hTailMemW j
      · intro a b
        refine Fin.cases ?_ ?_ a
        · refine Fin.cases ?_ ?_ b
          · simpa [e] using hHeadUnit
          · intro j
            have hNe : (0 : Fin (d + 1)) ≠ j.succ := (Fin.succ_ne_zero j).symm
            simp [e, hNe, hHeadOrthTail j]
        · intro i
          refine Fin.cases ?_ ?_ b
          · have hNe : i.succ ≠ (0 : Fin (d + 1)) := Fin.succ_ne_zero i
            simp [e, hNe, hTailOrthHead i]
          · intro j
            simp [e, Fin.succ_inj, hTailOrth i j]
      · intro w hw
        let wProj : Fin m → ℂ := w - vecInner eHead w • eHead
        have hwProjW : wProj ∈ W :=
          Submodule.sub_mem W hw (Submodule.smul_mem W _ heHeadMem)
        have hwProjSub : wProj ∈ Wsub := by
          refine ⟨⟨wProj, hwProjW⟩, ?_, rfl⟩
          change vecInner eHead wProj = 0
          dsimp [wProj]
          rw [vecInner_sub_right, vecInner_smul_right, hHeadUnit, mul_one, sub_self]
        have hDecomp := hTailSpan wProj hwProjSub
        have hTailCoeffs : ∀ j : Fin d, vecInner (eTail j) wProj = vecInner (eTail j) w := by
          intro j
          dsimp [wProj]
          rw [vecInner_sub_right, vecInner_smul_right, hTailOrthHead j, mul_zero, sub_zero]
        rw [Fin.sum_univ_succ]
        simp only [e, Fin.cons_zero, Fin.cons_succ]
        have hSumEq : (∑ j : Fin d, vecInner (eTail j) w • eTail j) = wProj := by
          conv_rhs => rw [hDecomp]
          refine Finset.sum_congr rfl fun j _ => by rw [hTailCoeffs j]
        rw [hSumEq]
        dsimp [wProj]
        abel

/-- A matrix `P ∈ Mat_m(ℂ)` is a self-adjoint (orthogonal) projection when `P * P = P` and
`Pᴴ = P`. -/
def IsSelfAdjointProj {m : ℕ} (P : Matrix (Fin m) (Fin m) ℂ) : Prop :=
  P * P = P ∧ Pᴴ = P

theorem selfAdjointProj_mulVec_of_mem_range {m : ℕ} {P : Matrix (Fin m) (Fin m) ℂ}
    (hP : IsSelfAdjointProj P) {u : Fin m → ℂ} (hu : u ∈ LinearMap.range P.mulVecLin) :
    P.mulVec u = u := by
  rcases hu with ⟨x, rfl⟩
  change P.mulVec (P.mulVec x) = P.mulVec x
  rw [Matrix.mulVec_mulVec, hP.1]

/-- Explicit matrix-entry expansion `P p q = ∑ a, e a p * star (e a q)` of a self-adjoint
projection `P` in any orthonormal basis `e` of `range P.mulVecLin`. -/
theorem selfAdjointProj_entry_eq_orthonormal_sum {m d : ℕ} {P : Matrix (Fin m) (Fin m) ℂ}
    (hP : IsSelfAdjointProj P) {e : Fin d → (Fin m → ℂ)}
    (heMem : ∀ a : Fin d, e a ∈ LinearMap.range P.mulVecLin)
    (heSpan : ∀ w ∈ LinearMap.range P.mulVecLin, w = ∑ a : Fin d, vecInner (e a) w • e a)
    (p q : Fin m) :
    P p q = ∑ a : Fin d, e a p * star (e a q) := by
  have hCol : P.mulVec (Pi.single q (1 : ℂ)) =
      ∑ a : Fin d, vecInner (e a) (Pi.single q (1 : ℂ)) • e a := by
    have hMem : P.mulVec (Pi.single q (1 : ℂ)) ∈ LinearMap.range P.mulVecLin :=
      ⟨Pi.single q (1 : ℂ), rfl⟩
    rw [heSpan _ hMem]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hInner : vecInner (e a) (P.mulVec (Pi.single q (1 : ℂ))) =
        vecInner (e a) (Pi.single q (1 : ℂ)) := by
      have hFix := selfAdjointProj_mulVec_of_mem_range hP (heMem a)
      calc
        vecInner (e a) (P.mulVec (Pi.single q (1 : ℂ))) =
            vecInner (Pᴴ.mulVec (e a)) (Pi.single q (1 : ℂ)) := by
              rw [← vecInner_conj_symm, vecInner_mulVec_left, vecInner_conj_symm]
        _ = vecInner (e a) (Pi.single q (1 : ℂ)) := by rw [hP.2, hFix]
    rw [hInner]
  have hEvalP := congrFun hCol p
  have hLHS : P.mulVec (Pi.single q (1 : ℂ)) p = P p q := by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [hLHS] at hEvalP
  rw [hEvalP, Finset.sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hCoeff : vecInner (e a) (Pi.single q (1 : ℂ)) = star (e a q) := by
    simp [vecInner, Pi.single_apply]
  simp [hCoeff, mul_comm]

/-- For every self-adjoint projection `P ∈ Mat_m(ℂ)`, `P.trace = (P.rank : ℂ)`. -/
theorem selfAdjointProj_trace_eq_rank {m : ℕ} {P : Matrix (Fin m) (Fin m) ℂ}
    (hP : IsSelfAdjointProj P) :
    P.trace = (P.rank : ℂ) := by
  obtain ⟨e, heMem, heOrth, heSpan⟩ :=
    exists_orthonormal_family_of_submodule P.rank (LinearMap.range P.mulVecLin) rfl
  change (∑ i : Fin m, P i i) = (P.rank : ℂ)
  have hDiag : ∀ i : Fin m, P i i = ∑ a : Fin P.rank, star (e a i) * e a i := by
    intro i
    rw [selfAdjointProj_entry_eq_orthonormal_sum hP heMem heSpan i i]
    refine Finset.sum_congr rfl fun a _ => mul_comm _ _
  simp_rw [hDiag]
  rw [Finset.sum_comm]
  have hUnit : ∀ a : Fin P.rank, (∑ i : Fin m, star (e a i) * e a i) = 1 := by
    intro a
    simpa [vecInner] using heOrth a a
  simp_rw [hUnit]
  simp

theorem selfAdjointProj_rank_pos_of_ne_zero {m : ℕ} {P : Matrix (Fin m) (Fin m) ℂ}
    (hP : IsSelfAdjointProj P) (hNe : P ≠ 0) :
    1 ≤ P.rank := by
  by_contra hNotPos
  have hrZero : P.rank = 0 := by omega
  obtain ⟨e, heMem, _, heSpan⟩ :=
    exists_orthonormal_family_of_submodule 0 (LinearMap.range P.mulVecLin) hrZero
  apply hNe
  ext p q
  rw [selfAdjointProj_entry_eq_orthonormal_sum hP heMem heSpan p q]
  simp

/-- A minimal self-adjoint projection in a matrix subalgebra `𝒜 ≤ Mat_m(ℂ)`. -/
def IsMinimalSelfAdjointProj {m : ℕ}
    (𝒜 : Subalgebra ℂ (Matrix (Fin m) (Fin m) ℂ))
    (P : Matrix (Fin m) (Fin m) ℂ) : Prop :=
  P ∈ 𝒜 ∧ IsSelfAdjointProj P ∧ P ≠ 0 ∧
    ∀ Q ∈ 𝒜, IsSelfAdjointProj Q → P * Q = Q → Q * P = Q → Q = 0 ∨ Q = P

/-- **Scalar Compression on Hermitian Elements**: if `P` is a minimal self-adjoint projection in a
`ᴴ`-closed subalgebra `𝒜 ≤ Mat_m(ℂ)` and `H ∈ 𝒜` satisfies `Hᴴ = H`, then `P * H * P = μ • P`
for some `μ : ℂ`. -/
theorem minimal_selfAdjointProj_compress_hermitian {m : ℕ}
    {𝒜 : Subalgebra ℂ (Matrix (Fin m) (Fin m) ℂ)}
    (hStar𝒜 : ∀ {X}, X ∈ 𝒜 → Xᴴ ∈ 𝒜)
    {P : Matrix (Fin m) (Fin m) ℂ} (hMin : IsMinimalSelfAdjointProj 𝒜 P)
    {H : Matrix (Fin m) (Fin m) ℂ} (hHmem : H ∈ 𝒜) (hHherm : Hᴴ = H) :
    ∃ μ : ℂ, P * H * P = μ • P := by
  rcases hMin with ⟨hPmem, hPproj, hPne, hPmin⟩
  set Y : Matrix (Fin m) (Fin m) ℂ := P * H * P
  have hYmem : Y ∈ 𝒜 := 𝒜.mul_mem (𝒜.mul_mem hPmem hHmem) hPmem
  have hYherm : Yᴴ = Y := by
    dsimp [Y]
    simp only [Matrix.conjTranspose_mul, hPproj.2, hHherm, Matrix.mul_assoc]
  have hPY : P * Y = Y := by
    dsimp [Y]; rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hPproj.1]
  have hYP : Y * P = Y := by
    dsimp [Y]; rw [Matrix.mul_assoc, hPproj.1]
  let WP : Submodule ℂ (Fin m → ℂ) := LinearMap.range P.mulVecLin
  have hWPpos : 1 ≤ Module.finrank ℂ WP := selfAdjointProj_rank_pos_of_ne_zero hPproj hPne
  have : Nontrivial WP := Module.nontrivial_of_finrank_pos hWPpos
  let fY : Module.End ℂ WP :=
    { toFun := fun w =>
        ⟨Y.mulVec (w : Fin m → ℂ), by
          rw [← hPY, ← Matrix.mulVec_mulVec]
          exact ⟨Y.mulVec (w : Fin m → ℂ), rfl⟩⟩
      map_add' := fun w w' => Subtype.ext (Matrix.mulVec_add Y _ _)
      map_smul' := fun c w => Subtype.ext (Matrix.mulVec_smul Y c _) }
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue fY
  obtain ⟨wEig, hwEigMem, hwEigNe⟩ := hμ.exists_hasEigenvector
  rw [Module.End.mem_genEigenspace_one] at hwEigMem
  let vEig : Fin m → ℂ := (wEig : Fin m → ℂ)
  have hvNe : vEig ≠ 0 := fun hZ => hwEigNe (Subtype.ext hZ)
  have hPv : P.mulVec vEig = vEig := selfAdjointProj_mulVec_of_mem_range hPproj wEig.coe_prop
  have hYv : Y.mulVec vEig = μ • vEig := congrArg Subtype.val hwEigMem
  have hStarMu : star μ = μ := by
    have hInnerNe : vecInner vEig vEig ≠ 0 :=
      fun hZ => hvNe ((vecInner_self_eq_zero_iff vEig).mp hZ)
    have hLeft : vecInner vEig (Y.mulVec vEig) = μ * vecInner vEig vEig := by
      rw [hYv, vecInner_smul_right]
    have hRight : vecInner vEig (Y.mulVec vEig) = star μ * vecInner vEig vEig := by
      calc
        vecInner vEig (Y.mulVec vEig) = vecInner (Yᴴ.mulVec vEig) vEig := by
          rw [← vecInner_conj_symm, vecInner_mulVec_left, vecInner_conj_symm]
        _ = vecInner (μ • vEig) vEig := by rw [hYherm, hYv]
        _ = star μ * vecInner vEig vEig := vecInner_smul_left μ vEig vEig
    exact mul_right_cancel₀ hInnerNe (hRight.symm.trans hLeft)
  set Z : Matrix (Fin m) (Fin m) ℂ := Y - μ • P
  have hZmem : Z ∈ 𝒜 := 𝒜.sub_mem hYmem (Subalgebra.smul_mem 𝒜 hPmem μ)
  have hZherm : Zᴴ = Z := by
    dsimp [Z]
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, hYherm, hStarMu, hPproj.2]
  have hPZ : P * Z = Z := by
    dsimp [Z]; rw [mul_sub, hPY, mul_smul_comm, hPproj.1]
  have hZP : Z * P = Z := by
    dsimp [Z]; rw [sub_mul, hYP, smul_mul_assoc, hPproj.1]
  have hZv : Z.mulVec vEig = 0 := by
    dsimp [Z]
    have hSmul : (μ • P).mulVec vEig = μ • P.mulVec vEig := by
      ext i; simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
    rw [Matrix.sub_mulVec, hYv, hSmul, hPv, sub_self]
  refine ⟨μ, ?_⟩
  suffices hZzero : Z = 0 by exact sub_eq_zero.mp hZzero
  by_contra hZne
  -- Subspace `ℐ = { T | ∃ G ∈ 𝒜, T = Z * G ∧ T = G * Z }` on which left multiplication by `Z` is bijective:
  let ℐ : Submodule ℂ (Matrix (Fin m) (Fin m) ℂ) :=
    { carrier := { T | ∃ G ∈ 𝒜, T = Z * G ∧ T = G * Z }
      zero_mem' := ⟨0, 𝒜.zero_mem, by simp, by simp⟩
      add_mem' := by
        rintro _ _ ⟨GA, hGA, hAL, hAR⟩ ⟨GB, hGB, hBL, hBR⟩
        exact ⟨GA + GB, 𝒜.add_mem hGA hGB,
          by rw [hAL, hBL, mul_add], by rw [hAR, hBR, add_mul]⟩
      smul_mem' := by
        rintro c _ ⟨G, hG, hL, hR⟩
        exact ⟨c • G, Subalgebra.smul_mem 𝒜 hG c,
          by rw [hL, mul_smul_comm], by rw [hR, smul_mul_assoc]⟩ }
  have hMemAlgOfI : ∀ {T}, T ∈ ℐ → T ∈ 𝒜 := by
    rintro T ⟨G, hG, rfl, _⟩
    exact 𝒜.mul_mem hZmem hG
  have hCommZOfI : ∀ {T}, T ∈ ℐ → Z * T = T * Z := by
    rintro T ⟨G, _, hL, hR⟩
    calc
      Z * T = Z * (G * Z) := by rw [← hR]
      _ = (Z * G) * Z := (Matrix.mul_assoc Z G Z).symm
      _ = T * Z := by rw [← hL]
  let leftMulZ : ℐ →ₗ[ℂ] ℐ :=
    { toFun := fun x =>
        ⟨Z * (x : Matrix (Fin m) (Fin m) ℂ),
          ⟨(x : Matrix (Fin m) (Fin m) ℂ), hMemAlgOfI x.coe_prop,
            rfl, hCommZOfI x.coe_prop⟩⟩
      map_add' := fun x y => Subtype.ext (mul_add Z _ _)
      map_smul' := fun c x => Subtype.ext (mul_smul_comm c Z _) }
  have hInj : Function.Injective leftMulZ := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro x hx
    have hZx : Z * (x : Matrix (Fin m) (Fin m) ℂ) = 0 := congrArg Subtype.val hx
    rcases x.coe_prop with ⟨G, _, hxL, _⟩
    have hConjX : (x : Matrix (Fin m) (Fin m) ℂ)ᴴ = Gᴴ * Zᴴ := by
      rw [hxL, Matrix.conjTranspose_mul]
    have hAdjMul : (x : Matrix (Fin m) (Fin m) ℂ)ᴴ * (x : Matrix (Fin m) (Fin m) ℂ) = 0 := by
      calc
        (x : Matrix (Fin m) (Fin m) ℂ)ᴴ * (x : Matrix (Fin m) (Fin m) ℂ) =
            (Gᴴ * Zᴴ) * (x : Matrix (Fin m) (Fin m) ℂ) := by rw [hConjX]
        _ = Gᴴ * (Z * (x : Matrix (Fin m) (Fin m) ℂ)) := by
              rw [hZherm, Matrix.mul_assoc]
        _ = 0 := by rw [hZx, mul_zero]
    have hNormSq : TruthMines.Core.LinearAlgebra.hsNormSq (x : Matrix (Fin m) (Fin m) ℂ) = 0 := by
      have hHS : TruthMines.Core.LinearAlgebra.hsInner (x : Matrix (Fin m) (Fin m) ℂ)
          (x : Matrix (Fin m) (Fin m) ℂ) = 0 := by
        unfold TruthMines.Core.LinearAlgebra.hsInner
        rw [hAdjMul, Matrix.trace_zero]
      rw [TruthMines.Core.LinearAlgebra.hsInner_self_eq_hsNormSq] at hHS
      exact Complex.ofReal_injective (by simpa using hHS)
    exact Subtype.ext ((TruthMines.Core.LinearAlgebra.hsNormSq_eq_zero_iff _).mp hNormSq)
  have hRangeTop : LinearMap.range leftMulZ = ⊤ := by
    have hRN := LinearMap.finrank_range_add_finrank_ker leftMulZ
    rw [LinearMap.ker_eq_bot.mpr hInj, finrank_bot, add_zero] at hRN
    exact Submodule.eq_top_of_finrank_eq hRN
  have hZinI : Z ∈ ℐ := ⟨1, 𝒜.one_mem, (mul_one Z).symm, (one_mul Z).symm⟩
  have hZinRange : (⟨Z, hZinI⟩ : ℐ) ∈ LinearMap.range leftMulZ := hRangeTop ▸ Submodule.mem_top
  rcases hZinRange with ⟨qElem, hqEq⟩
  let Q : Matrix (Fin m) (Fin m) ℂ := (qElem : Matrix (Fin m) (Fin m) ℂ)
  have hQinI : Q ∈ ℐ := qElem.coe_prop
  have hZQ : Z * Q = Z := congrArg Subtype.val hqEq
  have hQZ : Q * Z = Z := (hCommZOfI hQinI).symm.trans hZQ
  rcases hQinI with ⟨G, hGmem, hQL, hQR⟩
  have hQmem : Q ∈ 𝒜 := hQL ▸ 𝒜.mul_mem hZmem hGmem
  have hQsqInI : Q * Q ∈ ℐ := by
    have hGQcomm : G * Q = Q * G := by
      calc
        G * Q = G * (Z * G) := congrArg (G * ·) hQL
        _ = (G * Z) * G := (Matrix.mul_assoc G Z G).symm
        _ = Q * G := by rw [← hQR]
    refine ⟨G * Q, 𝒜.mul_mem hGmem hQmem, ?_, ?_⟩
    · calc
        Q * Q = (Z * G) * Q := congrArg (· * Q) hQL
        _ = Z * (G * Q) := Matrix.mul_assoc Z G Q
    · calc
        Q * Q = Q * (G * Z) := congrArg (Q * ·) hQR
        _ = (Q * G) * Z := (Matrix.mul_assoc Q G Z).symm
        _ = (G * Q) * Z := by rw [hGQcomm]
  have hQidem : Q * Q = Q := by
    have hDiffInI : Q * Q - Q ∈ ℐ := Submodule.sub_mem ℐ hQsqInI qElem.coe_prop
    have hZero : leftMulZ ⟨Q * Q - Q, hDiffInI⟩ = 0 := by
      apply Subtype.ext
      change Z * (Q * Q - Q) = 0
      rw [mul_sub, ← Matrix.mul_assoc, hZQ, hZQ, sub_self]
    have hSubZ : (⟨Q * Q - Q, hDiffInI⟩ : ℐ) = 0 :=
      hInj (hZero.trans leftMulZ.map_zero.symm)
    exact sub_eq_zero.mp (congrArg Subtype.val hSubZ)
  have hQstarInI : Qᴴ ∈ ℐ := by
    refine ⟨Gᴴ, hStar𝒜 hGmem, ?_, ?_⟩
    · calc
        Qᴴ = (G * Z)ᴴ := by rw [← hQR]
        _ = Z * Gᴴ := by rw [Matrix.conjTranspose_mul, hZherm]
    · calc
        Qᴴ = (Z * G)ᴴ := by rw [← hQL]
        _ = Gᴴ * Z := by rw [Matrix.conjTranspose_mul, hZherm]
  have hQherm : Qᴴ = Q := by
    have hZQstar : Z * Qᴴ = Z := by
      calc
        Z * Qᴴ = Zᴴ * Qᴴ := by rw [hZherm]
        _ = (Q * Z)ᴴ := (Matrix.conjTranspose_mul Q Z).symm
        _ = Z := by rw [hQZ, hZherm]
    have hDiffInI : Qᴴ - Q ∈ ℐ := Submodule.sub_mem ℐ hQstarInI qElem.coe_prop
    have hZero : leftMulZ ⟨Qᴴ - Q, hDiffInI⟩ = 0 := by
      apply Subtype.ext
      change Z * (Qᴴ - Q) = 0
      rw [mul_sub, hZQstar, hZQ, sub_self]
    have hSubZ : (⟨Qᴴ - Q, hDiffInI⟩ : ℐ) = 0 :=
      hInj (hZero.trans leftMulZ.map_zero.symm)
    exact sub_eq_zero.mp (congrArg Subtype.val hSubZ)
  have hPQ : P * Q = Q := by
    calc
      P * Q = P * (Z * G) := by conv_lhs => rw [hQL]
      _ = (P * Z) * G := (Matrix.mul_assoc P Z G).symm
      _ = Q := by rw [hPZ, ← hQL]
  have hQP : Q * P = Q := by
    calc
      Q * P = (G * Z) * P := by conv_lhs => rw [hQR]
      _ = G * (Z * P) := Matrix.mul_assoc G Z P
      _ = Q := by rw [hZP, ← hQR]
  have hQneZero : Q ≠ 0 := by
    intro hQZ0
    rw [hQZ0, mul_zero] at hZQ
    exact hZne hZQ.symm
  have hQneP : Q ≠ P := by
    intro hQPeq
    have hQv : Q.mulVec vEig = 0 := by
      rw [hQR, ← Matrix.mulVec_mulVec, hZv, Matrix.mulVec_zero]
    rw [hQPeq, hPv] at hQv
    exact hvNe hQv
  rcases hPmin Q hQmem ⟨hQidem, hQherm⟩ hPQ hQP with hQ0 | hQPeq
  · exact hQneZero hQ0
  · exact hQneP hQPeq

/-- **Full Scalar-Compression Lemma**: for every minimal self-adjoint projection `P` in a
`ᴴ`-closed subalgebra `𝒜 ≤ Mat_m(ℂ)` and every `X ∈ 𝒜`, `P * X * P = c • P` for some `c : ℂ`. -/
theorem minimal_selfAdjointProj_compress {m : ℕ}
    {𝒜 : Subalgebra ℂ (Matrix (Fin m) (Fin m) ℂ)}
    (hStar𝒜 : ∀ {X}, X ∈ 𝒜 → Xᴴ ∈ 𝒜)
    {P : Matrix (Fin m) (Fin m) ℂ} (hMin : IsMinimalSelfAdjointProj 𝒜 P)
    {X : Matrix (Fin m) (Fin m) ℂ} (hXmem : X ∈ 𝒜) :
    ∃ c : ℂ, P * X * P = c • P := by
  let Hre : Matrix (Fin m) (Fin m) ℂ := ((2 : ℂ)⁻¹) • (X + Xᴴ)
  let Him : Matrix (Fin m) (Fin m) ℂ := (-(Complex.I * (2 : ℂ)⁻¹)) • (X - Xᴴ)
  have hHreMem : Hre ∈ 𝒜 :=
    Subalgebra.smul_mem 𝒜 (𝒜.add_mem hXmem (hStar𝒜 hXmem)) _
  have hHimMem : Him ∈ 𝒜 :=
    Subalgebra.smul_mem 𝒜 (𝒜.sub_mem hXmem (hStar𝒜 hXmem)) _
  have hStarHalf : star ((2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
    have : ((2 : ℂ)⁻¹) = (((2 : ℝ)⁻¹ : ℝ) : ℂ) := by norm_num
    rw [this, Complex.star_def, Complex.conj_ofReal]
  have hHreHerm : Hreᴴ = Hre := by
    dsimp [Hre]
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
      Matrix.conjTranspose_conjTranspose, hStarHalf, add_comm]
  have hHimHerm : Himᴴ = Him := by
    dsimp [Him]
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_conjTranspose]
    have hStarI : star (-(Complex.I * (2 : ℂ)⁻¹)) = Complex.I * (2 : ℂ)⁻¹ := by
      simp [hStarHalf]
    rw [hStarI]
    ext i j
    simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    ring
  obtain ⟨cRe, hcRe⟩ := minimal_selfAdjointProj_compress_hermitian hStar𝒜 hMin hHreMem hHreHerm
  obtain ⟨cIm, hcIm⟩ := minimal_selfAdjointProj_compress_hermitian hStar𝒜 hMin hHimMem hHimHerm
  have hXsplit : X = Hre + Complex.I • Him := by
    ext i j
    change X i j = (2 : ℂ)⁻¹ * (X i j + Xᴴ i j) +
      Complex.I * (-(Complex.I * (2 : ℂ)⁻¹) * (X i j - Xᴴ i j))
    have hIsq : Complex.I * Complex.I = -1 := Complex.I_mul_I
    calc
      X i j = (2 : ℂ)⁻¹ * (X i j + Xᴴ i j) + (-1 : ℂ) * (-(2 : ℂ)⁻¹ * (X i j - Xᴴ i j)) := by
        ring
      _ = (2 : ℂ)⁻¹ * (X i j + Xᴴ i j) +
            Complex.I * (-(Complex.I * (2 : ℂ)⁻¹) * (X i j - Xᴴ i j)) := by
        rw [← hIsq]; ring
  refine ⟨cRe + Complex.I * cIm, ?_⟩
  have hPXP : P * X * P = P * Hre * P + Complex.I • (P * Him * P) := by
    conv_lhs => rw [hXsplit]
    rw [mul_add, add_mul]
    congr 1
    rw [mul_smul_comm, smul_mul_assoc]
  rw [hPXP, hcRe, hcIm, smul_smul, add_smul]

/-- Pairwise orthogonal decomposition of a self-adjoint projection `P ∈ 𝒜` into minimal
self-adjoint projections of `𝒜`. -/
structure OrthogonalMinimalDecomp {m : ℕ}
    (𝒜 : Subalgebra ℂ (Matrix (Fin m) (Fin m) ℂ))
    (P : Matrix (Fin m) (Fin m) ℂ) where
  count : ℕ
  proj : Fin count → Matrix (Fin m) (Fin m) ℂ
  isMinimal : ∀ i : Fin count, IsMinimalSelfAdjointProj 𝒜 (proj i)
  mul_orth : ∀ {i j : Fin count}, i ≠ j → proj i * proj j = 0
  left_absorb : ∀ i : Fin count, P * proj i = proj i
  right_absorb : ∀ i : Fin count, proj i * P = proj i
  sum_eq : (∑ i : Fin count, proj i) = P

theorem exists_orthogonalMinimalDecomp_of_rank {m : ℕ}
    (𝒜 : Subalgebra ℂ (Matrix (Fin m) (Fin m) ℂ)) :
    ∀ (d : ℕ) {P : Matrix (Fin m) (Fin m) ℂ},
      P ∈ 𝒜 → IsSelfAdjointProj P → P.rank = d →
      Nonempty (OrthogonalMinimalDecomp 𝒜 P) := by
  classical
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro P hPmem hPproj hPrank
    by_cases hPzero : P = 0
    · subst hPzero
      exact ⟨{
        count := 0
        proj := Fin.elim0
        isMinimal := fun i => Fin.elim0 i
        mul_orth := fun {i _} _ => Fin.elim0 i
        left_absorb := fun i => Fin.elim0 i
        right_absorb := fun i => Fin.elim0 i
        sum_eq := by simp
      }⟩
    · by_cases hMinP : IsMinimalSelfAdjointProj 𝒜 P
      · exact ⟨{
          count := 1
          proj := fun _ => P
          isMinimal := fun _ => hMinP
          mul_orth := fun {i j} hij => False.elim (hij (Subsingleton.elim i j))
          left_absorb := fun _ => hPproj.1
          right_absorb := fun _ => hPproj.1
          sum_eq := by simp
        }⟩
      · have hNotAll : ¬ (∀ Q ∈ 𝒜, IsSelfAdjointProj Q → P * Q = Q → Q * P = Q →
            Q = 0 ∨ Q = P) :=
          fun hAll => hMinP ⟨hPmem, hPproj, hPzero, hAll⟩
        push Not at hNotAll
        rcases hNotAll with ⟨Q, hQmem, hQproj, hPQ, hQP, hQneZero, hQneP⟩
        let Rproj : Matrix (Fin m) (Fin m) ℂ := P - Q
        have hRmem : Rproj ∈ 𝒜 := 𝒜.sub_mem hPmem hQmem
        have hRidem : Rproj * Rproj = Rproj := by
          dsimp [Rproj]
          rw [mul_sub, sub_mul, sub_mul, hPproj.1, hPQ, hQP, hQproj.1]
          abel
        have hRherm : Rprojᴴ = Rproj := by
          dsimp [Rproj]
          rw [Matrix.conjTranspose_sub, hPproj.2, hQproj.2]
        have hRproj : IsSelfAdjointProj Rproj := ⟨hRidem, hRherm⟩
        have hRneZero : Rproj ≠ 0 :=
          fun hZ => hQneP (sub_eq_zero.mp hZ).symm
        have hQRzero : Q * Rproj = 0 := by
          dsimp [Rproj]; rw [mul_sub, hQP, hQproj.1, sub_self]
        have hRQzero : Rproj * Q = 0 := by
          dsimp [Rproj]; rw [sub_mul, hPQ, hQproj.1, sub_self]
        have hPR : P * Rproj = Rproj := by
          dsimp [Rproj]; rw [mul_sub, hPproj.1, hPQ]
        have hRP : Rproj * P = Rproj := by
          dsimp [Rproj]; rw [sub_mul, hPproj.1, hQP]
        have hTraceAdd : P.trace = Q.trace + Rproj.trace := by
          have hSplit : P = Q + Rproj := by dsimp [Rproj]; abel
          conv_lhs => rw [hSplit]
          exact Matrix.trace_add Q Rproj
        rw [selfAdjointProj_trace_eq_rank hPproj, selfAdjointProj_trace_eq_rank hQproj,
          selfAdjointProj_trace_eq_rank hRproj, ← Nat.cast_add] at hTraceAdd
        have hRankAdd : P.rank = Q.rank + Rproj.rank := Nat.cast_injective hTraceAdd
        have hQpos : 1 ≤ Q.rank := selfAdjointProj_rank_pos_of_ne_zero hQproj hQneZero
        have hRpos : 1 ≤ Rproj.rank := selfAdjointProj_rank_pos_of_ne_zero hRproj hRneZero
        obtain ⟨DQ⟩ := ih Q.rank (by omega) hQmem hQproj rfl
        obtain ⟨DR⟩ := ih Rproj.rank (by omega) hRmem hRproj rfl
        let eSum : Fin DQ.count ⊕ Fin DR.count ≃ Fin (DQ.count + DR.count) := finSumFinEquiv
        let combProj (k : Fin (DQ.count + DR.count)) : Matrix (Fin m) (Fin m) ℂ :=
          Sum.elim DQ.proj DR.proj (eSum.symm k)
        refine ⟨{
          count := DQ.count + DR.count
          proj := combProj
          isMinimal := fun k => by
            dsimp [combProj]
            rcases eSum.symm k with i | j
            · exact DQ.isMinimal i
            · exact DR.isMinimal j
          mul_orth := fun {kA kB} hNe => by
            dsimp [combProj]
            rcases hkA : eSum.symm kA with iA | jA <;>
              rcases hkB : eSum.symm kB with iB | jB
            · refine DQ.mul_orth fun hEq => hNe ?_
              exact eSum.symm.injective (hkA.trans (hEq ▸ hkB.symm))
            · dsimp [Sum.elim]
              calc
                DQ.proj iA * DR.proj jB = (DQ.proj iA * Q) * (Rproj * DR.proj jB) := by
                  rw [DQ.right_absorb iA, DR.left_absorb jB]
                _ = DQ.proj iA * ((Q * Rproj) * DR.proj jB) := by simp only [Matrix.mul_assoc]
                _ = 0 := by rw [hQRzero, zero_mul, mul_zero]
            · dsimp [Sum.elim]
              calc
                DR.proj jA * DQ.proj iB = (DR.proj jA * Rproj) * (Q * DQ.proj iB) := by
                  rw [DR.right_absorb jA, DQ.left_absorb iB]
                _ = DR.proj jA * ((Rproj * Q) * DQ.proj iB) := by simp only [Matrix.mul_assoc]
                _ = 0 := by rw [hRQzero, zero_mul, mul_zero]
            · refine DR.mul_orth fun hEq => hNe ?_
              exact eSum.symm.injective (hkA.trans (hEq ▸ hkB.symm))
          left_absorb := fun k => by
            dsimp [combProj]
            rcases eSum.symm k with i | j
            · dsimp [Sum.elim]
              rw [← DQ.left_absorb i, ← Matrix.mul_assoc, hPQ, DQ.left_absorb i]
            · dsimp [Sum.elim]
              rw [← DR.left_absorb j, ← Matrix.mul_assoc, hPR, DR.left_absorb j]
          right_absorb := fun k => by
            dsimp [combProj]
            rcases eSum.symm k with i | j
            · dsimp [Sum.elim]
              rw [← DQ.right_absorb i, Matrix.mul_assoc, hQP, DQ.right_absorb i]
            · dsimp [Sum.elim]
              rw [← DR.right_absorb j, Matrix.mul_assoc, hRP, DR.right_absorb j]
          sum_eq := by
            rw [← Equiv.sum_comp eSum, Fintype.sum_sum_type]
            simp only [combProj, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr,
              DQ.sum_eq, DR.sum_eq]
            dsimp [Rproj]
            abel
        }⟩

theorem exists_unit_orthogonalMinimalDecomp {m : ℕ}
    (𝒜 : Subalgebra ℂ (Matrix (Fin m) (Fin m) ℂ)) :
    Nonempty (OrthogonalMinimalDecomp 𝒜 (1 : Matrix (Fin m) (Fin m) ℂ)) :=
  exists_orthogonalMinimalDecomp_of_rank 𝒜
    (1 : Matrix (Fin m) (Fin m) ℂ).rank 𝒜.one_mem
    ⟨mul_one 1, Matrix.conjTranspose_one⟩ rfl

/-- Partial-isometry extraction from a nonzero corner `Pj * X * Pi ≠ 0` between two minimal
self-adjoint projections `Pi, Pj ∈ 𝒜`. -/
theorem exists_partialIsometry_of_nonzero_sandwich {m : ℕ}
    {𝒜 : Subalgebra ℂ (Matrix (Fin m) (Fin m) ℂ)}
    (hStar𝒜 : ∀ {X}, X ∈ 𝒜 → Xᴴ ∈ 𝒜)
    {Pi Pj X : Matrix (Fin m) (Fin m) ℂ}
    (hMinI : IsMinimalSelfAdjointProj 𝒜 Pi)
    (hMinJ : IsMinimalSelfAdjointProj 𝒜 Pj)
    (hXmem : X ∈ 𝒜) (hNonzero : Pj * X * Pi ≠ 0) :
    ∃ E ∈ 𝒜, Pj * E = E ∧ E * Pi = E ∧ Eᴴ * E = Pi ∧ E * Eᴴ = Pj := by
  rcases hMinI with ⟨hPiMem, hPiProj, hPiNe, hPiMin⟩
  rcases hMinJ with ⟨hPjMem, hPjProj, hPjNe, hPjMin⟩
  let Y : Matrix (Fin m) (Fin m) ℂ := Pj * X * Pi
  have hYmem : Y ∈ 𝒜 := 𝒜.mul_mem (𝒜.mul_mem hPjMem hXmem) hPiMem
  have hPjY : Pj * Y = Y := by
    dsimp [Y]; rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hPjProj.1]
  have hYPi : Y * Pi = Y := by
    dsimp [Y]; rw [Matrix.mul_assoc, hPiProj.1]
  have hPiYYPi : Pi * (Yᴴ * Y) * Pi = Yᴴ * Y := by
    have hLeft : Pi * Yᴴ = Yᴴ := by
      calc
        Pi * Yᴴ = Piᴴ * Yᴴ := by rw [hPiProj.2]
        _ = (Y * Pi)ᴴ := (Matrix.conjTranspose_mul Y Pi).symm
        _ = Yᴴ := by rw [hYPi]
    rw [← Matrix.mul_assoc Pi Yᴴ Y, hLeft, Matrix.mul_assoc, hYPi]
  obtain ⟨c, hc⟩ := minimal_selfAdjointProj_compress hStar𝒜
    ⟨hPiMem, hPiProj, hPiNe, hPiMin⟩ (𝒜.mul_mem (hStar𝒜 hYmem) hYmem)
  rw [hPiYYPi] at hc
  have hTraceEq : (TruthMines.Core.LinearAlgebra.hsNormSq Y : ℂ) = c * (Pi.rank : ℂ) := by
    have hHS : TruthMines.Core.LinearAlgebra.hsInner Y Y = (c • Pi).trace := by
      unfold TruthMines.Core.LinearAlgebra.hsInner
      rw [hc]
    rw [TruthMines.Core.LinearAlgebra.hsInner_self_eq_hsNormSq, Matrix.trace_smul, smul_eq_mul,
      selfAdjointProj_trace_eq_rank hPiProj] at hHS
    exact hHS
  have hRankIPos : 1 ≤ Pi.rank := selfAdjointProj_rank_pos_of_ne_zero hPiProj hPiNe
  have hNormYPos : 0 < TruthMines.Core.LinearAlgebra.hsNormSq Y :=
    (TruthMines.Core.LinearAlgebra.hsNormSq_pos_iff Y).mpr hNonzero
  let alpha : ℝ := TruthMines.Core.LinearAlgebra.hsNormSq Y / (Pi.rank : ℝ)
  have hAlphaPos : 0 < alpha := div_pos hNormYPos (by exact_mod_cast hRankIPos)
  have hcEqAlpha : c = (alpha : ℂ) := by
    have hRankNe : ((Pi.rank : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hAlphaMul : (alpha : ℂ) * (Pi.rank : ℂ) = (TruthMines.Core.LinearAlgebra.hsNormSq Y : ℂ) := by
      dsimp [alpha]
      push_cast
      exact div_mul_cancel₀ _ hRankNe
    exact mul_right_cancel₀ hRankNe (hTraceEq.symm.trans hAlphaMul.symm)
  let sNorm : ℝ := Real.sqrt alpha
  have hsPos : 0 < sNorm := Real.sqrt_pos.mpr hAlphaPos
  have hsSq : sNorm ^ 2 = alpha := Real.sq_sqrt (le_of_lt hAlphaPos)
  let E : Matrix (Fin m) (Fin m) ℂ := ((sNorm : ℂ)⁻¹) • Y
  have hEmem : E ∈ 𝒜 := Subalgebra.smul_mem 𝒜 hYmem _
  have hPjE : Pj * E = E := by
    dsimp [E]; rw [mul_smul_comm, hPjY]
  have hEPi : E * Pi = E := by
    dsimp [E]; rw [smul_mul_assoc, hYPi]
  have hStarInv : star ((sNorm : ℂ)⁻¹) = (sNorm : ℂ)⁻¹ := by
    rw [← Complex.ofReal_inv, Complex.star_def, Complex.conj_ofReal]
  have hEstarE : Eᴴ * E = Pi := by
    dsimp [E]
    rw [Matrix.conjTranspose_smul, hStarInv, smul_mul_assoc, mul_smul_comm, hc, hcEqAlpha,
      smul_smul, smul_smul]
    have hsNe : (sNorm : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hsPos)
    have hSqC : (alpha : ℂ) = (sNorm : ℂ) * (sNorm : ℂ) := by
      rw [← hsSq]; push_cast; ring
    have hOne : (sNorm : ℂ)⁻¹ * (sNorm : ℂ)⁻¹ * (alpha : ℂ) = 1 := by
      rw [hSqC]; field_simp [hsNe]
    rw [hOne, one_smul]
  have hEEstarIdem : (E * Eᴴ) * (E * Eᴴ) = E * Eᴴ := by
    calc
      (E * Eᴴ) * (E * Eᴴ) = E * (Eᴴ * E) * Eᴴ := by simp only [Matrix.mul_assoc]
      _ = (E * Pi) * Eᴴ := by rw [hEstarE]
      _ = E * Eᴴ := by rw [hEPi]
  have hEEstarHerm : (E * Eᴴ)ᴴ = E * Eᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hPjEE : Pj * (E * Eᴴ) = E * Eᴴ := by
    rw [← Matrix.mul_assoc, hPjE]
  have hEEPj : (E * Eᴴ) * Pj = E * Eᴴ := by
    calc
      (E * Eᴴ) * Pj = E * (Pjᴴ * E)ᴴ := by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = E * Eᴴ := by rw [hPjProj.2, hPjE]
  have hEEne : E * Eᴴ ≠ 0 := by
    intro hZ
    have hPiZero : Pi = 0 := by
      calc
        Pi = Pi * Pi := hPiProj.1.symm
        _ = (Eᴴ * E) * (Eᴴ * E) := by rw [hEstarE]
        _ = Eᴴ * ((E * Eᴴ) * E) := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hZ, zero_mul, mul_zero]
    exact hPiNe hPiZero
  rcases hPjMin (E * Eᴴ) (𝒜.mul_mem hEmem (hStar𝒜 hEmem)) ⟨hEEstarIdem, hEEstarHerm⟩
      hPjEE hEEPj with hZero | hEqPj
  · exact False.elim (hEEne hZero)
  · exact ⟨E, hEmem, hPjE, hEPi, hEstarE, hEqPj⟩

/-- Partial-isometry intertwiner `W` between any two self-adjoint projections `P, Q ∈ Mat_m(ℂ)`
of equal rank `P.rank = Q.rank`. -/
theorem exists_proj_intertwiner_of_rank_eq {m : ℕ}
    {P Q : Matrix (Fin m) (Fin m) ℂ}
    (hP : IsSelfAdjointProj P) (hQ : IsSelfAdjointProj Q)
    (hRank : P.rank = Q.rank) :
    ∃ W : Matrix (Fin m) (Fin m) ℂ,
      Wᴴ * W = P ∧ W * Wᴴ = Q ∧ W * P = W ∧ Q * W = W := by
  let d : ℕ := P.rank
  obtain ⟨eP, hePMem, hePOrth, hePSpan⟩ :=
    exists_orthonormal_family_of_submodule d (LinearMap.range P.mulVecLin) rfl
  obtain ⟨eQ, heQMem, heQOrth, heQSpan⟩ :=
    exists_orthonormal_family_of_submodule d (LinearMap.range Q.mulVecLin) hRank.symm
  let W : Matrix (Fin m) (Fin m) ℂ :=
    Matrix.of fun p q => ∑ a : Fin d, eQ a p * star (eP a q)
  have hCollapse : ∀ (fL : Fin d → ℂ) (fR : Fin d → ℂ) (eMid : Fin d → (Fin m → ℂ)),
      (∀ a b : Fin d, vecInner (eMid a) (eMid b) = if a = b then 1 else 0) →
      (∑ s : Fin m, (∑ a : Fin d, fL a * star (eMid a s)) * (∑ b : Fin d, eMid b s * fR b)) =
        ∑ a : Fin d, fL a * fR a := by
    intro fL fR eMid hMidOrth
    calc
      (∑ s : Fin m, (∑ a : Fin d, fL a * star (eMid a s)) * (∑ b : Fin d, eMid b s * fR b)) =
          ∑ s : Fin m, ∑ a : Fin d, ∑ b : Fin d,
            fL a * fR b * (star (eMid a s) * eMid b s) := by
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => by ring
      _ = ∑ a : Fin d, ∑ b : Fin d,
            fL a * fR b * (∑ s : Fin m, star (eMid a s) * eMid b s) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ a : Fin d, fL a * fR a := by
        refine Finset.sum_congr rfl fun a _ => ?_
        have hEach : ∀ b : Fin d,
            fL a * fR b * (∑ s : Fin m, star (eMid a s) * eMid b s) =
            if a = b then fL a * fR b else 0 := by
          intro b
          have hIn : (∑ s : Fin m, star (eMid a s) * eMid b s) = if a = b then 1 else 0 :=
            hMidOrth a b
          rw [hIn]
          split_ifs <;> ring
        simp_rw [hEach]
        simp
  refine ⟨W, ?_, ?_, ?_, ?_⟩
  · ext p q
    rw [selfAdjointProj_entry_eq_orthonormal_sum hP hePMem hePSpan p q]
    simp only [W, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      star_sum, star_mul', star_star]
    have hSwap : (∑ s : Fin m, (∑ a : Fin d, star (eQ a s) * eP a p) *
        (∑ b : Fin d, eQ b s * star (eP b q))) =
        ∑ s : Fin m, (∑ a : Fin d, eP a p * star (eQ a s)) *
          (∑ b : Fin d, eQ b s * star (eP b q)) := by
      refine Finset.sum_congr rfl fun s _ => ?_
      congr 1; refine Finset.sum_congr rfl fun a _ => mul_comm _ _
    rw [hSwap]
    exact hCollapse (fun a => eP a p) (fun b => star (eP b q)) eQ heQOrth
  · ext p q
    rw [selfAdjointProj_entry_eq_orthonormal_sum hQ heQMem heQSpan p q]
    simp only [W, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      star_sum, star_mul', star_star]
    have hSwap : (∑ s : Fin m, (∑ a : Fin d, eQ a p * star (eP a s)) *
        (∑ b : Fin d, star (eQ b q) * eP b s)) =
        ∑ s : Fin m, (∑ a : Fin d, eQ a p * star (eP a s)) *
          (∑ b : Fin d, eP b s * star (eQ b q)) := by
      refine Finset.sum_congr rfl fun s _ => ?_
      congr 1; refine Finset.sum_congr rfl fun b _ => mul_comm _ _
    rw [hSwap]
    exact hCollapse (fun a => eQ a p) (fun b => star (eQ b q)) eP hePOrth
  · ext p q
    simp only [W, Matrix.mul_apply, Matrix.of_apply]
    have hRew : (∑ s : Fin m, (∑ a : Fin d, eQ a p * star (eP a s)) * P s q) =
        ∑ s : Fin m, (∑ a : Fin d, eQ a p * star (eP a s)) *
          (∑ b : Fin d, eP b s * star (eP b q)) := by
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [selfAdjointProj_entry_eq_orthonormal_sum hP hePMem hePSpan s q]
    rw [hRew]
    exact hCollapse (fun a => eQ a p) (fun b => star (eP b q)) eP hePOrth
  · ext p q
    simp only [W, Matrix.mul_apply, Matrix.of_apply]
    have hRew : (∑ s : Fin m, Q p s * (∑ b : Fin d, eQ b s * star (eP b q))) =
        ∑ s : Fin m, (∑ a : Fin d, eQ a p * star (eQ a s)) *
          (∑ b : Fin d, eQ b s * star (eP b q)) := by
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [selfAdjointProj_entry_eq_orthonormal_sum hQ heQMem heQSpan p s]
    rw [hRew]
    exact hCollapse (fun a => eQ a p) (fun b => star (eP b q)) eQ heQOrth

/-- **Spatial Implementation of Trace-Preserving `*-`Algebra Isomorphisms (Specht's Theorem Core)**:
any `TracePreservingStarAlgIso 𝒜 ℬ A B` (`A ∈ 𝒜`) is implemented by conjugation by a unitary
matrix `U ∈ U(m)`, so `IsUnitarilySimilar A B`. -/
theorem specht_unitary_of_tracePreservingStarAlgIso {m : ℕ}
    {𝒜 ℬ : Subalgebra ℂ (Matrix (Fin m) (Fin m) ℂ)}
    {A B : Matrix (Fin m) (Fin m) ℂ} (hAmem : A ∈ 𝒜)
    (Φ : TracePreservingStarAlgIso 𝒜 ℬ A B) :
    IsUnitarilySimilar A B := by
  classical
  obtain ⟨D⟩ := exists_unit_orthogonalMinimalDecomp 𝒜
  let r : ℕ := D.count
  let Ps : Fin r → Matrix (Fin m) (Fin m) ℂ := D.proj
  let Qs (j : Fin r) : Matrix (Fin m) (Fin m) ℂ := Φ.toFun (Ps j)
  have hPsMem : ∀ j : Fin r, Ps j ∈ 𝒜 := fun j => (D.isMinimal j).1
  have hPsProj : ∀ j : Fin r, IsSelfAdjointProj (Ps j) := fun j => (D.isMinimal j).2.1
  have hPsNe : ∀ j : Fin r, Ps j ≠ 0 := fun j => (D.isMinimal j).2.2.1
  have hQsProj : ∀ j : Fin r, IsSelfAdjointProj (Qs j) := by
    intro j
    refine ⟨?_, ?_⟩
    · dsimp [Qs]
      rw [← Φ.map_mul (hPsMem j) (hPsMem j), (hPsProj j).1]
    · dsimp [Qs]
      rw [← Φ.map_conjTranspose (hPsMem j), (hPsProj j).2]
  have hQsOrth : ∀ {i j : Fin r}, i ≠ j → Qs i * Qs j = 0 := by
    intro i j hij
    dsimp [Qs]
    rw [← Φ.map_mul (hPsMem i) (hPsMem j), D.mul_orth hij, Φ.map_zero]
  have hPhiSum : ∀ {α : Type} (s : Finset α) (f : α → Matrix (Fin m) (Fin m) ℂ),
      (∀ a ∈ s, f a ∈ 𝒜) →
      Φ.toFun (∑ a ∈ s, f a) = ∑ a ∈ s, Φ.toFun (f a) := by
    intro α s f hf
    induction s using Finset.induction_on with
    | empty => simp [Φ.map_zero]
    | insert a s ha ih =>
        have haMem : f a ∈ 𝒜 := hf a (Finset.mem_insert_self a s)
        have hsMem : ∀ b ∈ s, f b ∈ 𝒜 := fun b hb => hf b (Finset.mem_insert_of_mem hb)
        have hSumMem : (∑ b ∈ s, f b) ∈ 𝒜 := Submodule.sum_mem 𝒜.toSubmodule hsMem
        rw [Finset.sum_insert ha, Φ.map_add haMem hSumMem, ih hsMem, Finset.sum_insert ha]
  have hQsSum : (∑ j : Fin r, Qs j) = 1 := by
    have hSumEq := hPhiSum (Finset.univ : Finset (Fin r)) (fun j => Ps j) (fun j _ => hPsMem j)
    dsimp [Qs]
    rw [← hSumEq, D.sum_eq, Φ.map_one]
  have hRankEq : ∀ j : Fin r, (Ps j).rank = (Qs j).rank := by
    intro j
    have hTr : (Qs j).trace = (Ps j).trace := Φ.map_trace (hPsMem j)
    rw [selfAdjointProj_trace_eq_rank (hQsProj j), selfAdjointProj_trace_eq_rank (hPsProj j)] at hTr
    exact Nat.cast_injective hTr.symm
  -- Equivalence relation `rel i j` on `Fin r`: `∃ X ∈ 𝒜, Ps j * X * Ps i ≠ 0`:
  let rel (i j : Fin r) : Prop := ∃ X ∈ 𝒜, Ps j * X * Ps i ≠ 0
  have hRelRefl : ∀ i : Fin r, rel i i := by
    intro i
    refine ⟨1, 𝒜.one_mem, ?_⟩
    rw [mul_one, (hPsProj i).1]
    exact hPsNe i
  have hRelSymm : ∀ {i j : Fin r}, rel i j → rel j i := by
    rintro i j ⟨X, hX, hNe⟩
    refine ⟨Xᴴ, Φ.dom_star hX, ?_⟩
    intro hZ
    apply hNe
    have hConj := congrArg Matrix.conjTranspose hZ
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      (hPsProj i).2, (hPsProj j).2, Matrix.conjTranspose_zero, Matrix.mul_assoc] at hConj
    simpa [Matrix.mul_assoc] using hConj
  have hRelPI : ∀ {i j : Fin r}, rel i j →
      ∃ E ∈ 𝒜, Ps j * E = E ∧ E * Ps i = E ∧ Eᴴ * E = Ps i ∧ E * Eᴴ = Ps j := by
    rintro i j ⟨X, hX, hNe⟩
    exact exists_partialIsometry_of_nonzero_sandwich Φ.dom_star
      (D.isMinimal i) (D.isMinimal j) hX hNe
  have hRelTrans : ∀ {i j k : Fin r}, rel i j → rel j k → rel i k := by
    intro i j k hij hjk
    obtain ⟨EA, hEAmem, hPjEA, hEAPi, hEAstarEA, _⟩ := hRelPI hij
    obtain ⟨EB, hEBmem, hPkEB, hEBPj, hEBstarEB, _⟩ := hRelPI hjk
    refine ⟨EB * EA, 𝒜.mul_mem hEBmem hEAmem, ?_⟩
    have hAbs : Ps k * (EB * EA) * Ps i = EB * EA := by
      calc
        Ps k * (EB * EA) * Ps i = (Ps k * EB) * (EA * Ps i) := by simp only [Matrix.mul_assoc]
        _ = EB * EA := by rw [hPkEB, hEAPi]
    rw [hAbs]
    intro hZero
    have hPiZero : Ps i = 0 := by
      calc
        Ps i = EAᴴ * (Ps j * EA) := by rw [hPjEA, hEAstarEA]
        _ = EAᴴ * ((EBᴴ * EB) * EA) := by rw [hEBstarEB]
        _ = (EB * EA)ᴴ * (EB * EA) := by simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = 0 := by rw [hZero, mul_zero]
    exact hPsNe i hPiZero
  -- Canonical minimum-index representative `rep j : Fin r` of `j`'s equivalence class:
  have hExRep : ∀ j : Fin r, ∃ idx : ℕ, ∃ hIdx : idx < r, rel ⟨idx, hIdx⟩ j :=
    fun j => ⟨j.val, j.isLt, hRelRefl j⟩
  let rep (j : Fin r) : Fin r :=
    ⟨Nat.find (hExRep j), (Nat.find_spec (hExRep j)).fst⟩
  have hRelRep : ∀ j : Fin r, rel (rep j) j :=
    fun j => (Nat.find_spec (hExRep j)).snd
  have hRepEq : ∀ {k j : Fin r}, rel k j → rep k = rep j := by
    intro k j hkj
    apply Fin.ext
    apply le_antisymm
    · exact Nat.find_le ⟨(rep j).isLt, hRelTrans (hRelRep j) (hRelSymm hkj)⟩
    · exact Nat.find_le ⟨(rep k).isLt, hRelTrans (hRelRep k) hkj⟩
  -- Choose partial isometries `Es j ∈ 𝒜` from `rep j` to `j`, and `W i` from `Ps i` to `Qs i`:
  have hExE : ∀ j : Fin r, ∃ E ∈ 𝒜,
      Ps j * E = E ∧ E * Ps (rep j) = E ∧ Eᴴ * E = Ps (rep j) ∧ E * Eᴴ = Ps j :=
    fun j => hRelPI (hRelRep j)
  choose Es hEsMem hPjEs hEsPrep hEsStarEs hEsEsStar using hExE
  let Fs (j : Fin r) : Matrix (Fin m) (Fin m) ℂ := Φ.toFun (Es j)
  have hQjFs : ∀ j : Fin r, Qs j * Fs j = Fs j := by
    intro j; dsimp [Qs, Fs]; rw [← Φ.map_mul (hPsMem j) (hEsMem j), hPjEs j]
  have hFsQrep : ∀ j : Fin r, Fs j * Qs (rep j) = Fs j := by
    intro j; dsimp [Qs, Fs]; rw [← Φ.map_mul (hEsMem j) (hPsMem (rep j)), hEsPrep j]
  have hFsStarFs : ∀ j : Fin r, (Fs j)ᴴ * Fs j = Qs (rep j) := by
    intro j; dsimp [Qs, Fs]
    rw [← Φ.map_conjTranspose (hEsMem j), ← Φ.map_mul (Φ.dom_star (hEsMem j)) (hEsMem j),
      hEsStarEs j]
  have hFsFsStar : ∀ j : Fin r, Fs j * (Fs j)ᴴ = Qs j := by
    intro j; dsimp [Qs, Fs]
    rw [← Φ.map_conjTranspose (hEsMem j), ← Φ.map_mul (hEsMem j) (Φ.dom_star (hEsMem j)),
      hEsEsStar j]
  have hExW : ∀ i : Fin r, ∃ W : Matrix (Fin m) (Fin m) ℂ,
      Wᴴ * W = Ps i ∧ W * Wᴴ = Qs i ∧ W * Ps i = W ∧ Qs i * W = W :=
    fun i => exists_proj_intertwiner_of_rank_eq (hPsProj i) (hQsProj i) (hRankEq i)
  choose Ws hWstarW hWWstar hWPs hQsW using hExW
  let Uterm (j : Fin r) : Matrix (Fin m) (Fin m) ℂ := Fs j * Ws (rep j) * (Es j)ᴴ
  let U : Matrix (Fin m) (Fin m) ℂ := ∑ j : Fin r, Uterm j
  have hQjUterm : ∀ j : Fin r, Qs j * Uterm j = Uterm j := by
    intro j; dsimp [Uterm]; rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hQjFs j]
  have hUtermPj : ∀ j : Fin r, Uterm j * Ps j = Uterm j := by
    intro j; dsimp [Uterm]
    have hEadj : (Es j)ᴴ * Ps j = (Es j)ᴴ := by
      calc
        (Es j)ᴴ * Ps j = (Es j)ᴴ * (Ps j)ᴴ := by rw [(hPsProj j).2]
        _ = (Ps j * Es j)ᴴ := (Matrix.conjTranspose_mul (Ps j) (Es j)).symm
        _ = (Es j)ᴴ := by rw [hPjEs j]
    rw [Matrix.mul_assoc, hEadj]
  have hUtermOrthLeft : ∀ {j k : Fin r}, j ≠ k → (Uterm j)ᴴ * Uterm k = 0 := by
    intro j k hjk
    calc
      (Uterm j)ᴴ * Uterm k = (Qs j * Uterm j)ᴴ * (Qs k * Uterm k) := by
        rw [hQjUterm j, hQjUterm k]
      _ = (Uterm j)ᴴ * ((Qs j * Qs k) * Uterm k) := by
        simp only [Matrix.conjTranspose_mul, (hQsProj j).2, Matrix.mul_assoc]
      _ = 0 := by rw [hQsOrth hjk, zero_mul, mul_zero]
  have hUtermOrthRight : ∀ {j k : Fin r}, j ≠ k → Uterm j * (Uterm k)ᴴ = 0 := by
    intro j k hjk
    calc
      Uterm j * (Uterm k)ᴴ = (Uterm j * Ps j) * (Uterm k * Ps k)ᴴ := by
        rw [hUtermPj j, hUtermPj k]
      _ = Uterm j * ((Ps j * Ps k) * (Uterm k)ᴴ) := by
        simp only [Matrix.conjTranspose_mul, (hPsProj k).2, Matrix.mul_assoc]
      _ = 0 := by rw [D.mul_orth hjk, zero_mul, mul_zero]
  have hUtermDiagLeft : ∀ j : Fin r, (Uterm j)ᴴ * Uterm j = Ps j := by
    intro j
    dsimp [Uterm]
    calc
      (Fs j * Ws (rep j) * (Es j)ᴴ)ᴴ * (Fs j * Ws (rep j) * (Es j)ᴴ) =
          Es j * (Ws (rep j))ᴴ * (((Fs j)ᴴ * Fs j) * Ws (rep j)) * (Es j)ᴴ := by
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = Es j * ((Ws (rep j))ᴴ * Ws (rep j)) * (Es j)ᴴ := by
        rw [hFsStarFs j, hQsW (rep j)]
        simp only [Matrix.mul_assoc]
      _ = (Es j * Ps (rep j)) * (Es j)ᴴ := by
        rw [hWstarW (rep j)]
      _ = Ps j := by rw [hEsPrep j, hEsEsStar j]
  have hUtermDiagRight : ∀ j : Fin r, Uterm j * (Uterm j)ᴴ = Qs j := by
    intro j
    dsimp [Uterm]
    calc
      (Fs j * Ws (rep j) * (Es j)ᴴ) * (Fs j * Ws (rep j) * (Es j)ᴴ)ᴴ =
          Fs j * (Ws (rep j) * ((Es j)ᴴ * Es j)) * (Ws (rep j))ᴴ * (Fs j)ᴴ := by
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = (Fs j * (Ws (rep j) * (Ws (rep j))ᴴ)) * (Fs j)ᴴ := by
        rw [hEsStarEs j, hWPs (rep j)]
        simp only [Matrix.mul_assoc]
      _ = Fs j * (Fs j)ᴴ := by rw [hWWstar (rep j), hFsQrep j]
      _ = Qs j := hFsFsStar j
  have hUUstar : U * Uᴴ = 1 := by
    dsimp [U]
    rw [Matrix.conjTranspose_sum, Finset.sum_mul]
    have hRow : ∀ j : Fin r,
        Uterm j * (∑ k : Fin r, (Uterm k)ᴴ) = Qs j := by
      intro j
      rw [Finset.mul_sum, Finset.sum_eq_single j]
      · exact hUtermDiagRight j
      · intro k _ hkj; exact hUtermOrthRight hkj.symm
      · intro hAbs; exact False.elim (hAbs (Finset.mem_univ j))
    simp_rw [hRow]
    exact hQsSum
  have hUmemUnitary : U ∈ Matrix.unitaryGroup (Fin m) ℂ :=
    Matrix.mem_unitaryGroup_iff.mpr hUUstar
  -- Blockwise intertwining `Qs k * Φ.toFun A * Qs j = Uterm k * (Ps k * A * Ps j) * (Uterm j)ᴴ`:
  have hBlockIntertwine : ∀ (k j : Fin r),
      Qs k * B * Qs j = Uterm k * (Ps k * A * Ps j) * (Uterm j)ᴴ := by
    intro k j
    have hLHS : Qs k * B * Qs j = Φ.toFun (Ps k * A * Ps j) := by
      conv_lhs => rw [← Φ.map_gen]
      dsimp [Qs]
      rw [← Φ.map_mul (hPsMem k) hAmem, ← Φ.map_mul (𝒜.mul_mem (hPsMem k) hAmem) (hPsMem j)]
    rw [hLHS]
    by_cases hRelJK : rel j k
    · have hRepKJ : rep k = rep j := hRepEq (hRelSymm hRelJK)
      have hCoreMem : (Es k)ᴴ * A * Es j ∈ 𝒜 :=
        𝒜.mul_mem (𝒜.mul_mem (Φ.dom_star (hEsMem k)) hAmem) (hEsMem j)
      have hCoreAbs : Ps (rep j) * ((Es k)ᴴ * A * Es j) * Ps (rep j) = (Es k)ᴴ * A * Es j := by
        have hLeftE : Ps (rep j) * (Es k)ᴴ = (Es k)ᴴ := by
          calc
            Ps (rep j) * (Es k)ᴴ = (Ps (rep k))ᴴ * (Es k)ᴴ := by
              rw [hRepKJ, (hPsProj (rep j)).2]
            _ = (Es k * Ps (rep k))ᴴ := (Matrix.conjTranspose_mul (Es k) (Ps (rep k))).symm
            _ = (Es k)ᴴ := by rw [hEsPrep k]
        calc
          Ps (rep j) * ((Es k)ᴴ * A * Es j) * Ps (rep j) =
              ((Ps (rep j) * (Es k)ᴴ) * A) * (Es j * Ps (rep j)) := by
            simp only [Matrix.mul_assoc]
          _ = (Es k)ᴴ * A * Es j := by rw [hLeftE, hEsPrep j]
      obtain ⟨c, hc⟩ := minimal_selfAdjointProj_compress Φ.dom_star (D.isMinimal (rep j)) hCoreMem
      rw [hCoreAbs] at hc
      have hCornerEq : Ps k * A * Ps j = c • (Es k * (Es j)ᴴ) := by
        have hEkP : Es k * D.proj (rep j) = Es k := by
          change Es k * Ps (rep j) = Es k
          rw [← hRepKJ, hEsPrep k]
        calc
          Ps k * A * Ps j = (Es k * (Es k)ᴴ) * A * (Es j * (Es j)ᴴ) := by
            rw [hEsEsStar k, hEsEsStar j]
          _ = Es k * ((Es k)ᴴ * A * Es j) * (Es j)ᴴ := by simp only [Matrix.mul_assoc]
          _ = c • ((Es k * D.proj (rep j)) * (Es j)ᴴ) := by
            rw [hc, mul_smul_comm, smul_mul_assoc]
          _ = c • (Es k * (Es j)ᴴ) := by rw [hEkP]
      rw [hCornerEq, Φ.map_smul c (𝒜.mul_mem (hEsMem k) (Φ.dom_star (hEsMem j))),
        Φ.map_mul (hEsMem k) (Φ.dom_star (hEsMem j)), Φ.map_conjTranspose (hEsMem j)]
      change c • (Fs k * (Fs j)ᴴ) = Uterm k * (c • (Es k * (Es j)ᴴ)) * (Uterm j)ᴴ
      rw [mul_smul_comm, smul_mul_assoc]
      congr 1
      dsimp [Uterm]
      rw [hRepKJ]
      have hFkQ : Fs k * Qs (rep j) = Fs k := by rw [← hRepKJ, hFsQrep k]
      have hPstarW : Ps (rep j) * (Ws (rep j))ᴴ = (Ws (rep j))ᴴ := by
        calc
          Ps (rep j) * (Ws (rep j))ᴴ = (Ps (rep j))ᴴ * (Ws (rep j))ᴴ := by
            rw [(hPsProj (rep j)).2]
          _ = (Ws (rep j) * Ps (rep j))ᴴ :=
            (Matrix.conjTranspose_mul (Ws (rep j)) (Ps (rep j))).symm
          _ = (Ws (rep j))ᴴ := by rw [hWPs (rep j)]
      have hEkStarEk : (Es k)ᴴ * Es k = Ps (rep j) := by rw [hEsStarEs k, hRepKJ]
      calc
        Fs k * (Fs j)ᴴ = (Fs k * Qs (rep j)) * (Fs j)ᴴ := by rw [hFkQ]
        _ = Fs k * (Ws (rep j) * (Ws (rep j))ᴴ) * (Fs j)ᴴ := by
          rw [hWWstar (rep j)]
        _ = Fs k * (Ws (rep j) * Ps (rep j)) * (Ps (rep j) * (Ws (rep j))ᴴ) * (Fs j)ᴴ := by
          rw [hWPs (rep j), hPstarW]
          simp only [Matrix.mul_assoc]
        _ = Fs k * Ws (rep j) * ((Es k)ᴴ * Es k) * ((Es j)ᴴ * Es j) *
              (Ws (rep j))ᴴ * (Fs j)ᴴ := by
          rw [hEkStarEk, hEsStarEs j]
          simp only [Matrix.mul_assoc]
        _ = (Fs k * Ws (rep j) * (Es k)ᴴ) * (Es k * (Es j)ᴴ) *
              (Fs j * Ws (rep j) * (Es j)ᴴ)ᴴ := by
          simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    · have hZeroCorner : Ps k * A * Ps j = 0 := by
        by_contra hNe
        exact hRelJK ⟨A, hAmem, hNe⟩
      rw [hZeroCorner, Φ.map_zero, mul_zero, zero_mul]
  -- Sum `hBlockIntertwine` over all `(k, j) : Fin r × Fin r`:
  refine ⟨U, hUmemUnitary, ?_⟩
  have hBsum : B = ∑ k : Fin r, ∑ j : Fin r, Qs k * B * Qs j := by
    calc
      B = (∑ k : Fin r, Qs k) * B * (∑ j : Fin r, Qs j) := by rw [hQsSum, one_mul, mul_one]
      _ = ∑ k : Fin r, ∑ j : Fin r, Qs k * B * Qs j := by
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]
  have hUAUsum : U * A * Uᴴ = ∑ k : Fin r, ∑ j : Fin r, Uterm k * (Ps k * A * Ps j) * (Uterm j)ᴴ := by
    have hUtermPk : ∀ (k k' : Fin r), Uterm k * Ps k' = if k = k' then Uterm k else 0 := by
      intro k k'
      by_cases hEq : k = k'
      · subst hEq; simp [hUtermPj k]
      · simp only [hEq, ↓reduceIte]
        rw [← hUtermPj k, Matrix.mul_assoc, D.mul_orth hEq, mul_zero]
    have hPjUtermAdj : ∀ (j' j : Fin r),
        Ps j' * (Uterm j)ᴴ = if j' = j then (Uterm j)ᴴ else 0 := by
      intro j' j
      by_cases hEq : j' = j
      · subst hEq
        simp only [↓reduceIte]
        calc
          Ps j' * (Uterm j')ᴴ = (Ps j')ᴴ * (Uterm j')ᴴ := by rw [(hPsProj j').2]
          _ = (Uterm j' * Ps j')ᴴ := (Matrix.conjTranspose_mul (Uterm j') (Ps j')).symm
          _ = (Uterm j')ᴴ := by rw [hUtermPj j']
      · simp only [hEq, ↓reduceIte]
        have hAdj : (Uterm j)ᴴ = Ps j * (Uterm j)ᴴ := by
          calc
            (Uterm j)ᴴ = (Uterm j * Ps j)ᴴ := by rw [hUtermPj j]
            _ = Ps j * (Uterm j)ᴴ := by rw [Matrix.conjTranspose_mul, (hPsProj j).2]
        rw [hAdj, ← Matrix.mul_assoc, D.mul_orth hEq, zero_mul]
    have hUK : ∀ k : Fin r, U * Ps k = Uterm k := by
      intro k
      dsimp [U]
      rw [Finset.sum_mul]
      simp_rw [hUtermPk]
      simp
    have hJU : ∀ j : Fin r, Ps j * Uᴴ = (Uterm j)ᴴ := by
      intro j
      dsimp [U]
      rw [Matrix.conjTranspose_sum, Finset.mul_sum]
      simp_rw [hPjUtermAdj]
      simp
    have hAsum : A = ∑ k : Fin r, ∑ j : Fin r, Ps k * A * Ps j := by
      calc
        A = (∑ k : Fin r, Ps k) * A * (∑ j : Fin r, Ps j) := by rw [D.sum_eq, one_mul, mul_one]
        _ = ∑ k : Fin r, ∑ j : Fin r, Ps k * A * Ps j := by
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum]
    conv_lhs => rw [hAsum]
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    calc
      U * (Ps k * A * Ps j) * Uᴴ = (U * Ps k) * (Ps k * A * Ps j) * (Ps j * Uᴴ) := by
        conv_lhs => rw [← (hPsProj k).1, ← (hPsProj j).1]
        simp only [Matrix.mul_assoc]
      _ = Uterm k * (Ps k * A * Ps j) * (Uterm j)ᴴ := by rw [hUK k, hJU j]
  rw [hBsum, hUAUsum]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => hBlockIntertwine k j

end VectorInnerAndMinimalProjections

section SpechtTheoremAndTersenessRecords

/-- Combining the `2 g + 1` Hilbert–Schmidt isometric transfer with the minimal-projection proof of
Specht's theorem: if `ℓ({A, Aᴴ}) ≤ g`, `ℓ({B, Bᴴ}) ≤ g`, and `TracesAgreeUpTo A B (2 * g + 1)`,
then `A` and `B` are unitarily similar. -/
theorem isUnitarilySimilar_of_length_le_and_tracesAgreeUpTo {n g : ℕ}
    {A B : Matrix (Fin n) (Fin n) ℂ}
    (hLenA : subsetLength ℂ ({A, Aᴴ} : Set (Matrix (Fin n) (Fin n) ℂ)) ≤ g)
    (hLenB : subsetLength ℂ ({B, Bᴴ} : Set (Matrix (Fin n) (Fin n) ℂ)) ≤ g)
    (hTr : TracesAgreeUpTo A B (2 * g + 1)) :
    IsUnitarilySimilar A B := by
  obtain ⟨Φ⟩ := exists_tracePreservingStarAlgIso_of_length_le hLenA hLenB hTr
  exact specht_unitary_of_tracePreservingStarAlgIso (Algebra.subset_adjoin (Or.inl rfl)) Φ

/-- **Specht's Unitary-Similarity Theorem (Wilhelm Specht, 1940)**: two complex `n × n` matrices
`A` and `B` are unitarily similar if and only if `tr w(A, Aᴴ) = tr w(B, Bᴴ)` for every two-letter
word `w : StarWord`. -/
theorem specht_unitarilySimilar_iff_allStarTracesAgree {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) ℂ) :
    IsUnitarilySimilar A B ↔ AllStarTracesAgree A B := by
  constructor
  · exact isUnitarilySimilar_implies_allStarTracesAgree
  · intro hAll
    exact isUnitarilySimilar_of_length_le_and_tracesAgreeUpTo
      (subsetLength_le_sq_pred ℂ {A, Aᴴ})
      (subsetLength_le_sq_pred ℂ {B, Bᴴ})
      (fun w _ => hAll w)

/-- If every self-adjoint pair `{A, Aᴴ} ⊆ Mat_n(ℂ)` has length `ℓ({A, Aᴴ}) ≤ g`, then `2 * g + 1`
is a valid Specht terseness cutoff in dimension `n`. -/
theorem isSpechtTerseAt_two_mul_add_one_of_pair {n g : ℕ}
    (hPair : ∀ A : Matrix (Fin n) (Fin n) ℂ,
      subsetLength ℂ ({A, Aᴴ} : Set (Matrix (Fin n) (Fin n) ℂ)) ≤ g) :
    IsSpechtTerseAt n (2 * g + 1) := by
  intro A B
  constructor
  · intro hSim w _
    exact isUnitarilySimilar_implies_allStarTracesAgree hSim w
  · intro hTr
    exact isUnitarilySimilar_of_length_le_and_tracesAgreeUpTo (hPair A) (hPair B) hTr

/-- Sharpened self-adjoint-pair Specht terseness transfer:
`(∀ A ∈ Mat_n(ℂ), ℓ({A, Aᴴ}) ≤ g) → τ(n) ≤ 2 * g + 1`. -/
theorem spechtTerseness_le_two_mul_add_one_of_pair {n g : ℕ}
    (hPair : ∀ A : Matrix (Fin n) (Fin n) ℂ,
      subsetLength ℂ ({A, Aᴴ} : Set (Matrix (Fin n) (Fin n) ℂ)) ≤ g) :
    spechtTerseness n ≤ 2 * g + 1 :=
  Nat.sInf_le (isSpechtTerseAt_two_mul_add_one_of_pair hPair)

/-- **Freedman–Gupta–Guralnick Corollary 2.8 (1997)**: any uniform upper bound `ℓ(S) ≤ g` on
subsets `S ⊆ Mat_n(ℂ)` implies `τ(n) ≤ 2 * g + 1`. -/
theorem spechtTerseness_le_two_mul_add_one {n g : ℕ}
    (hBound : ∀ S : Set (Matrix (Fin n) (Fin n) ℂ), subsetLength ℂ S ≤ g) :
    spechtTerseness n ≤ 2 * g + 1 :=
  spechtTerseness_le_two_mul_add_one_of_pair fun A => hBound {A, Aᴴ}

/-- **Pearcy's Quadratic Specht Terseness Bound (Carl Pearcy, 1962)**: for every `n ≥ 1`,
`τ(n) ≤ 2 n² - 1 ≤ 2 n²`. -/
theorem spechtTerseness_le_pearcy_two_mul_sq {n : ℕ} (hn : 1 ≤ n) :
    spechtTerseness n ≤ 2 * (n * n) - 1 := by
  have hTransfer := spechtTerseness_le_two_mul_add_one (n := n) (g := n * n - 1)
    (fun S => subsetLength_le_sq_pred ℂ S)
  have hSqPos : 1 ≤ n * n := Nat.mul_le_mul hn hn
  omega

/-- Real-valued Specht terseness transfer: any uniform real upper bound `(ℓ(S) : ℝ) ≤ Bnd` over
`S ⊆ Mat_n(ℂ)` yields `(τ(n) : ℝ) ≤ 2 * Bnd + 1`. -/
theorem spechtTerseness_real_le_two_mul_add_one_of_real_bound {n : ℕ} {Bnd : ℝ}
    (hBound : ∀ S : Set (Matrix (Fin n) (Fin n) ℂ), (subsetLength ℂ S : ℝ) ≤ Bnd) :
    (spechtTerseness n : ℝ) ≤ 2 * Bnd + 1 := by
  classical
  have hBndNonneg : 0 ≤ Bnd :=
    le_trans (Nat.cast_nonneg (subsetLength ℂ ∅)) (hBound ∅)
  obtain ⟨N, hN⟩ := exists_nat_gt Bnd
  have hEx : ∃ g : ℕ, Bnd < ((g + 1 : ℕ) : ℝ) :=
    ⟨N, lt_trans hN (by exact_mod_cast Nat.lt_succ_self N)⟩
  let g : ℕ := Nat.find hEx
  have hgGt : Bnd < ((g + 1 : ℕ) : ℝ) := Nat.find_spec hEx
  have hgLe : (g : ℝ) ≤ Bnd := by
    rcases Nat.eq_zero_or_pos g with hZero | hgPos
    · rw [hZero]; simpa using hBndNonneg
    · have hNot := Nat.find_min hEx (Nat.sub_lt hgPos Nat.zero_lt_one)
      have hSub : g - 1 + 1 = g := Nat.sub_add_cancel hgPos
      rw [hSub] at hNot
      exact not_lt.mp hNot
  have hNatBound : ∀ S : Set (Matrix (Fin n) (Fin n) ℂ), subsetLength ℂ S ≤ g := by
    intro S
    have hLtReal : (subsetLength ℂ S : ℝ) < ((g + 1 : ℕ) : ℝ) := lt_of_le_of_lt (hBound S) hgGt
    have hLtNat : subsetLength ℂ S < g + 1 := by exact_mod_cast hLtReal
    omega
  have hTerseNat : spechtTerseness n ≤ 2 * g + 1 :=
    spechtTerseness_le_two_mul_add_one hNatBound
  have hTerseReal : (spechtTerseness n : ℝ) ≤ ((2 * g + 1 : ℕ) : ℝ) := by
    exact_mod_cast hTerseNat
  push_cast at hTerseReal
  linarith

/-- **Main Theorem 3 (Uniform All-`n` Specht Terseness Bound, `n ≥ 2`)**:
for every `n ≥ 2`,
`τ(n) ≤ 4 n log₂ n - 4 n log₂ log₂ n + 6 n + 1`,
improving Florian Ito Sprung's July 2026 bound `4 n log₂ n - 4 n log₂ log₂ n + 10 n + 1`
(`arXiv:2607.16679v2`, Theorem B) by `4 n` for all `n ≥ 2`. -/
theorem spechtTerseness_le_uniformShortcutTersenessBound {n : ℕ} (hn : 2 ≤ n) :
    (spechtTerseness n : ℝ) ≤ uniformShortcutTersenessBound n := by
  have hTrans := spechtTerseness_real_le_two_mul_add_one_of_real_bound (n := n)
    (fun S => subsetLength_le_uniformShortcutLengthBound ℂ hn S)
  have hEq : 2 * uniformShortcutLengthBound n + 1 = uniformShortcutTersenessBound n := by
    unfold uniformShortcutLengthBound uniformShortcutTersenessBound
    ring
  linarith

/-- **Main Theorem 4 (Asymptotic Specht Terseness Bound, `n ≥ 16`)**:
for every `n ≥ 16`,
`τ(n) ≤ 4 n log₂ n - 4 n log₂ log₂ n + 3 n + 12 n log₂ log₂ n / log₂ n + 1`. -/
theorem spechtTerseness_le_asymptoticShortcutTersenessBound {n : ℕ} (hn : 16 ≤ n) :
    (spechtTerseness n : ℝ) ≤ asymptoticShortcutTersenessBound n := by
  have hTrans := spechtTerseness_real_le_two_mul_add_one_of_real_bound (n := n)
    (fun S => subsetLength_le_asymptoticShortcutLengthBound ℂ hn S)
  have hEq : 2 * asymptoticShortcutLengthBound n + 1 = asymptoticShortcutTersenessBound n := by
    unfold asymptoticShortcutLengthBound asymptoticShortcutTersenessBound
    ring
  linarith

/-- Strict improvement of `uniformShortcutTersenessBound n` over Sprung's published July 2026
Theorem B (`sprungTersenessBound n`) by `4 n` for all `n ≥ 2`. -/
theorem uniformShortcutTersenessBound_lt_sprungTersenessBound {n : ℕ} (hn : 2 ≤ n) :
    uniformShortcutTersenessBound n < sprungTersenessBound n := by
  have hnPos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  unfold uniformShortcutTersenessBound sprungTersenessBound
  linarith

end SpechtTheoremAndTersenessRecords

end TruthMines.Results.PazMatrixAlgebraLength
